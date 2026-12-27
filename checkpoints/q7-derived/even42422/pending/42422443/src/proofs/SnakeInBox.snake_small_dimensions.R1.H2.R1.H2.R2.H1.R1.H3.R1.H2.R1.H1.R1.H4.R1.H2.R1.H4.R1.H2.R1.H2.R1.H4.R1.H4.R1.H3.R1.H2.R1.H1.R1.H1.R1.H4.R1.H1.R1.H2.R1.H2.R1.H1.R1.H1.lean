import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30776 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342709) (lf 129756465823826) (lf 155653)) (node (lf 1333096278779019300) (lf 116553870049296) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 133605361361107) (lf 116553870311476) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 127558114336872) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 878304192388087836) (lf 1062957271447437380) (lf 13624500363)) (node (lf 11363716797751741530148) (lf 7822284264148849655836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733439179) (lf 963880279473832008) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 8560235083095773691916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848892909928580) (lf 963877534318641198) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16912957596) (lf 900812292504485928) (lf 16912957596) (lf 16912957596)) (node (lf 16443580645) (lf 122606686879780) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 13153894436) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850932691550222) (lf 109964249989192) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 114912455614661) (lf 113254932774956) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930661) (lf 15839518828) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 11409227818) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3473791) (lf 8707691962986127622194) (lf 1597579)) (node (lf 102816082649227) (lf 900825483422728208) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972254741) (lf 138546787582004) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582258228) (lf 1044912086343516172) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10470137988) (lf 92369915838504) (lf 8707809069770579001418) (lf 10470137988)) (node (lf 135801968320663) (lf 837761893560320040) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944788) (lf 9298239993616737894484) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050861) (lf 114359141695508) (lf 17249050861) (lf 17249050861))) (node (node (lf 1515669) (lf 8053489699) (lf 1515669) (lf 1515669)) (node (lf 12953526433) (lf 95661001654316) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 14967078948) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 909828284765110308) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 963886874261880867) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 1135039055815114796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 1062972119552196658) (lf 138554371817700) (lf 138554371817700)) (node (lf 3391821) (lf 107764085456946) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 107214597963792) (lf 8707755016679445807160) (lf 13221666949)) (node (lf 131403384971431) (lf 1135026961187029008) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 102262635069498) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 9395961868) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 3490021411) (lf 1099005860212703320) (lf 1224996691971784716)) (node (lf 66524816023593) (lf 837761893560385576) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 122609506287628) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 134150351650836) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 927843788759089210) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 113254932578348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 12819185706) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 127558113624100) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 756690501989793808) (lf 1466531) (lf 1466531)) (node (lf 1495254455082844172) (lf 900815588086579246) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16040911023) (lf 945863686705791044) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 129754720993336) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646725) (lf 131954482479120) (lf 9003056044246666379320) (lf 1646725)) (node (lf 133603213598867) (lf 927827290380140572) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 9298086860234290741312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955257345633878072) (lf 8560172032700990390284) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7748434236364146507923) (lf 117658683621420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 8855256902879259574312) (lf 12550758555) (lf 12550758555)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851)) (node (lf 1056893) (lf 1098999265290518548) (lf 1056893) (lf 1056893))) (node (node (lf 10805813397) (lf 107215269232704) (lf 10805813397) (lf 10805813397)) (node (lf 118211393167559) (lf 954865381221548076) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 13289119814) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 129753513033766) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952352403462) (lf 92364077334544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132505178595529) (lf 102262634922036) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587536) (lf 1062960575552520266) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3211625) (lf 13960298570) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 15838576728) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 954858784151683088) (lf 128105521160359) (lf 128105521160359)) (node (lf 8043744303020015894674) (lf 138546787221556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867123) (lf 81373255860236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 107212853313564) (lf 1098999268511744068) (lf 15944059559941)) (node (lf 93696104730989123407855654) (lf 927827290380402716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 954876376337989708) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711438235534573676) (lf 1062926485121859596) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1499287) (lf 1135002774548742190) (lf 1499287) (lf 1499287)) (node (lf 516151) (lf 92367030419496) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 105015306240036) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 14093533220) (lf 3383707) (lf 3383707))) (node (node (lf 1564833) (lf 117660831105100) (lf 1564833) (lf 1564833)) (node (lf 14027399367) (lf 131948912148524) (lf 14027399367) (lf 14027399367)) (node (lf 68726792429613) (lf 1004410480989077554) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227973) (lf 134151828045866) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 95668450910254) (lf 990902980641898546) (lf 1089541)) (node (lf 1053944579064422562) (lf 1135012667535654928) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12544308436063486509076) (lf 864791189114060854) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 139104664576213) (lf 93467883945996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301739535) (lf 837761900606865448) (lf 1062970471895367754) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 954855485616783400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763703452) (lf 122607492390962) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980549853) (lf 93468420816916) (lf 16980549853) (lf 16980549853))) (node (node (lf 1946378259) (lf 138551552344116) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 900815587817930796) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 134155384815652) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 1098979471933243428) (lf 3473693) (lf 3473693))) (node (node (lf 4362346513) (lf 1135023667417153620) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 900815587817979950) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211047) (lf 1004413779926663224) (lf 7584211047) (lf 7584211047)) (node (lf 3440975) (lf 14765408306) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1171591) (lf 107215269134352) (lf 8560199078488010473528) (lf 1171591)) (node (lf 1071961176664260774) (lf 7379454319987958022172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653250196) (lf 7822320312737077985344) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 134149814779916) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 100066497314860) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719529) (lf 927833887449972776) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 120959097995276) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 8560090972305744085012) (lf 2056431) (lf 2056431))) (node (node (lf 10477894764999764770828) (lf 963872585778118714) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026937276696404162) (lf 131948911951916) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404873) (lf 860288695306485802) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522857) (lf 1099005860212703268) (lf 3522857) (lf 3522857))) (node (node (lf 88255274414894044227608610) (lf 900805692213133328) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1504262753983479822) (lf 95665565302830) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1657386792662171752) (lf 1062957277017636932) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408225) (lf 13960249412) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 138551552344080) (lf 9002902928456405270596) (lf 1138699)) (node (lf 1089973376418857106) (lf 1080949679992438812) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882133) (lf 9298122889031309770816) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 936857583540027404) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801187861) (lf 131952334995500) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 7896044225443127574568) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 909832138022010900) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 120957419438116) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832378013) (lf 963877535526600768) (lf 14832378013) (lf 14832378013)) (node (lf 118211393151111) (lf 954868679756480556) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 1704127) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 7453313359374526644262) (lf 3506487) (lf 3506487))) (node (node (lf 127005875314855) (lf 981877083783626768) (lf 127005875314855) (lf 127005875314855)) (node (lf 131955422773448) (lf 954868679756480564) (lf 131955422773448) (lf 131955422773448)) (node (lf 1990771) (lf 14967079120) (lf 1990771) (lf 1990771)) (node (lf 3342701) (lf 127556905664586) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 16376365172) (lf 1335429)) (node (lf 1400875) (lf 5100699664) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 963886874261880884) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 9395535884) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 42334217805837) (lf 963877533110681628) (lf 8707773038774536716358) (lf 42334217805837)) (node (lf 101717107957911) (lf 85769960652828) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1135023662652096588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599029) (lf 1098999264753647628) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159239) (lf 107215269134388) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 954855488033030184) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 107764957872164) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 15838576676) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 138549404860492) (lf 1564827) (lf 1564827)) (node (lf 15638012101) (lf 1080980466318344236) (lf 15638012101) (lf 15638012101)) (node (lf 110016824868412175078228012) (lf 114362028539954) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162439) (lf 8707691958588081111082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 92369915805712) (lf 1098999267303784498) (lf 2483200005)) (node (lf 24741897609229) (lf 116553870311440) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470319301) (lf 900819986133090358) (lf 134704470319301) (lf 134704470319301)) (node (lf 138554908754132) (lf 990885385905455116) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 11745222795) (lf 927848736896958504) (lf 127557308317784) (lf 11745222795)) (node (lf 31339772813353) (lf 1134999473395957800) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 860280996711710732) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 108861583835156) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 107214598144054) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 1080959575597105196) (lf 1614019) (lf 1614019)) (node (lf 66527500755017) (lf 1004403883113906214) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 1098986069003108388) (lf 3178789) (lf 3178789))) (node (node (lf 12953329821) (lf 1135024766928781398) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 7822239238048180518958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1044940129259290680) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 107764488110136) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208351879) (lf 113260637044752) (lf 990907379091128376) (lf 11208351879)) (node (lf 1466419) (lf 9297915703657241051164) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 9298059838636526469184) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 936849886958518284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 105564055535660) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897448) (lf 1080956277062271016) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876131) (lf 122605478903828) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 990899680093700116) (lf 2023647) (lf 2023647))) (node (node (lf 1279039888305586188) (lf 102265521111098) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026937276495052932) (lf 900819985864507436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789159081) (lf 1062972119015325738) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408175) (lf 101166210285606) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 1134992876326060048) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 954858786567913518) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 1004418178912763974) (lf 132507192107241) (lf 132507192107241)) (node (lf 3514795) (lf 129755526299716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 85766403620892) (lf 990902981849858116) (lf 9597722763)) (node (lf 64325255864371) (lf 7822203199355556839452) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 963880277192048712) (lf 5973385289) (lf 5973385289)) (node (lf 16980599019) (lf 909804096448970764) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981059645083369476) (lf 138551552344108) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953542813) (lf 864783492532666408) (lf 12953542813) (lf 12953542813)) (node (lf 7047258149) (lf 1004418175557320724) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 801734195516096548) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345229) (lf 1080971125838446656) (lf 14832345229) (lf 14832345229)) (node (lf 8486466154191170060422) (lf 109956263641132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1564760) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 1044956070969933862) (lf 3359035) (lf 3359035))) (node (node (lf 8486285992611741450374) (lf 95660598984720) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026216531) (lf 105561169854516) (lf 63228026216531) (lf 63228026216531)) (node (lf 111830139851395719213236274) (lf 1062972121699680338) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3482023) (lf 1704024) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 7305739413381651562546) (lf 1335431)) (node (lf 32438747488267) (lf 864791188308672528) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158341) (lf 981902372551442484) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 891789696731217932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85771370446980) (lf 1080971123422527516) (lf 120960239353930) (lf 85771370446980)) (node (lf 135802102669463) (lf 9298113862040845713436) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766869) (lf 131949449314380) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 765693303332306964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416376981) (lf 116561319460916) (lf 12416376981) (lf 12416376981)) (node (lf 1441222253865320504) (lf 8855419032465845207080) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040927463) (lf 122609640030244) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 114361155076132) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 1080977173353726030) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 117655797940268) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416036) (lf 105015306551346) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457353) (lf 1044956071238369322) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1220741) (lf 95668450738192) (lf 7748515317645549535288) (lf 1220741)) (node (lf 1433647) (lf 116556286296080) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 954863184614424630) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 92369916461096) (lf 1098999269451268178) (lf 13892968591)) (node (lf 66524279136297) (lf 8043564134837543878696) (lf 66524279136297) (lf 66524279136297)) (node (lf 23623368736) (lf 860288693293219852) (lf 23623368736) (lf 23623368736)) (node (lf 974959) (lf 9932832788) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 1135014320695902262) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 102258474123308) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 122606687289382) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 134154378182692) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 864786791067549742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 1099000916973879352) (lf 16175194287) (lf 16175194287)) (node (lf 3424597) (lf 115461069619256) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 117660831105040) (lf 1044956072177893432) (lf 13356032135)) (node (lf 63225878470707) (lf 837755296490553372) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 981890277923455040) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 936856484028383244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 13086851116) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 7379517376979811090472) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892515) (lf 14966489108) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 990907376675209236) (lf 1827007) (lf 1827007))) (node (node (lf 10537361549) (lf 900827140743299136) (lf 10537361549) (lf 10537361549)) (node (lf 56630151012359) (lf 963870381587218476) (lf 56630151012359) (lf 56630151012359)) (node (lf 1049465172316979368) (lf 12819300408) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195187) (lf 115459861659686) (lf 3195187) (lf 3195187))) (node (node (lf 30239724199943) (lf 819747494782369808) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092566125297862) (lf 954863182198259764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 1062972120894373958) (lf 132507057856721) (lf 132507057856721)) (node (lf 3228003) (lf 14765572166) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11476787339) (lf 89620667072540) (lf 945863679793578052) (lf 11476787339)) (node (lf 31339638464533) (lf 85769960456220) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495457864) (lf 1135017065582264392) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846315707) (lf 120960238845964) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295408787) (lf 864786796906020910) (lf 14295408787) (lf 14295408787)) (node (lf 12886425756) (lf 8855301938875533361192) (lf 12886425756) (lf 12886425756)) (node (lf 7852564549) (lf 1062954525352886292) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 120957687906340) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 1135014321366990912) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 981894675969933356) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 15570108479) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 101166478721066) (lf 3408193) (lf 3408193))) (node (node (lf 31338833174565) (lf 105557411594256) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 963880277192015924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 129755190755416) (lf 16443662515) (lf 16443662515)) (node (lf 3178869) (lf 16376266868) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 134154512400466) (lf 286725)) (node (lf 1333122668064743462) (lf 131948911886352) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120410819158163) (lf 117653516156980) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 1099005865245966440) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 1098986069003272260) (lf 7453250302387237781643)) (node (lf 11363716797751741530132) (lf 864776898415689756) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139091) (lf 981894677983346760) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 8707809035685718540300) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 981891932828155950) (lf 5838921751) (lf 5838921751)) (node (lf 16913006748) (lf 9298059825442386935848) (lf 16913006748) (lf 16913006748)) (node (lf 15638241477) (lf 122606955348004) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 13288128548) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 113260637044812) (lf 1319067) (lf 1319067)) (node (lf 128106595147973) (lf 116553870311468) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 16376127604) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 14765342762) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3506559) (lf 9002839868166017318962) (lf 1335443)) (node (lf 129205167055019) (lf 105558217064464) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610133) (lf 837769591349788726) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434528969722038816768052) (lf 1062926485121433612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 783718705078321192) (lf 120959835766858) (lf 1171471)) (node (lf 7010591510958326464662) (lf 864783491727196200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510666338460) (lf 9298239994716249522262) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249050845) (lf 81369766330388) (lf 17249050845) (lf 17249050845))) (node (node (lf 1515681) (lf 10939727924) (lf 1515681) (lf 1515681)) (node (lf 17248559289) (lf 819750793317302316) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 127556167467044) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 114361557778468) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 963886881576763476) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 138546787581996) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 1098983324385181746) (lf 138554573168868) (lf 138554573168868)) (node (lf 3457357) (lf 13960101938) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 102265520603152) (lf 9002902921859335503928) (lf 4764852231)) (node (lf 131403384971407) (lf 1135039055815114768) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364884) (lf 8855392020763685584954) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 14765096972) (lf 16577880247) (lf 16577880247))) (node (node (lf 149535729000462) (lf 10939170860) (lf 1062977070173093992) (lf 149535729000462)) (node (lf 11511308769138242404404) (lf 864783491727261736) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 942183) (lf 1004418175020449804) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 7231925398996240449556) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 927848738104918074) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 116553870114860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 14966669354) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424553) (lf 129757136912420) (lf 3424553) (lf 3424553))) (node (node (lf 29140078370853) (lf 85764859985936) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 7822320302841473335342) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1004418178778546244) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 134152767569976) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490266245) (lf 10939727888) (lf 9003074058645175894072) (lf 13490266245)) (node (lf 837769598262853778) (lf 954848888547016732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 8855392024062220468288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 8707745985290935238668) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 117660831105068) (lf 1220629) (lf 1220629)) (node (lf 16845856939) (lf 819747499211669544) (lf 16845856939) (lf 16845856939)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 9003056024455457079316) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 927847087293972544) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 1080966172666970156) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 14966898758) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 134151559610406) (lf 3359031) (lf 3359031))) (node (node (lf 100617059377319) (lf 927833887449874448) (lf 100617059377319) (lf 100617059377319)) (node (lf 131955422773448) (lf 900825483422728244) (lf 131955422773448) (lf 131955422773448)) (node (lf 1153054011731837136) (lf 1098989372571549770) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3260777) (lf 115462277578826) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 16375513176) (lf 1106053)) (node (lf 15637749927) (lf 100059182432272) (lf 15637749927) (lf 15637749927)) (node (lf 8929188018558074372242) (lf 954876376337989684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159669) (lf 990873291277369356) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 24740957921293) (lf 927831143905607708) (lf 8707908145663846449220) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 954848888547278876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 963886874261880908) (lf 120410684874907) (lf 120410684874907)) (node (lf 1711438235534524524) (lf 1098955282677694476) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 1761431) (lf 1135014320159031342) (lf 1761431) (lf 1761431)) (node (lf 516143) (lf 1134999473396219944) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 122607492284452) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 720932) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 119859854393420) (lf 1826977) (lf 1826977)) (node (lf 15638012103) (lf 8053686316) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 891817741525762098) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260741) (lf 6789203553321033809962) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 107215269134371) (lf 1098992670234017842) (lf 1409392645)) (node (lf 1053937981793255562) (lf 109956263641104) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510330785989) (lf 7822284278442500816950) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 7231889365801174908940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301723147) (lf 864783498371137576) (lf 1098999268914397258) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 963862685005742120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297895580) (lf 860268902083624972) (lf 138553297895580) (lf 138553297895580)) (node (lf 16980484317) (lf 97866467393556) (lf 16980484317) (lf 16980484317))) (node (node (lf 1946378251) (lf 837769597188259894) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 95662612267052) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 12819152934) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 909834881834975268) (lf 3490077) (lf 3490077))) (node (node (lf 270353) (lf 981902379597906006) (lf 270353) (lf 270353)) (node (lf 981897982089117834) (lf 954858784151732270) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 122609506648120) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 127555295051826) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 109962102112272) (lf 8707773031077955321912) (lf 1237127)) (node (lf 1071961176664260750) (lf 756690504405811228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 7896107289032050409536) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 6789203536828359393292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570207763) (lf 107214597963820) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 954855485616848936) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 1098983321835044876) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 936849887495389204) (lf 2056415) (lf 2056415))) (node (node (lf 1279039888305635348) (lf 963877535123947578) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 954873085387358340) (lf 8053489708) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789404841) (lf 882810541734133802) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162411) (lf 1099008059235991588) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 85767007469584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1504262753983447054) (lf 7822347324439237607470) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1657395039200723052) (lf 1098986074036666436) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440993) (lf 13154058308) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 878294296783290396) (lf 936859786321412164) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 85769960390684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401673) (lf 981890279936835648) (lf 5973401673) (lf 5973401673)) (node (lf 8389615675) (lf 8707754992490189996044) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931262867980292) (lf 10939727916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 8855274917277769089064) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 114362028294164) (lf 7315726437) (lf 7315726437)) (node (lf 1056881) (lf 1062940778772611108) (lf 1056881) (lf 1056881))) (node (node (lf 10537312397) (lf 981890282822516800) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489772093634) (lf 1080969471201902636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 1827024) (lf 15906726091) (lf 15906726091)) (node (lf 3211577) (lf 990893084231794726) (lf 3211577) (lf 3211577))) (node (node (lf 127005875364007) (lf 1080956277062172688) (lf 127005875364007) (lf 127005875364007)) (node (lf 16107839688) (lf 963875879145439284) (lf 16107839688) (lf 16107839688)) (node (lf 7852679251) (lf 134155385569396) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 129755928952906) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 129757942218856) (lf 1597573)) (node (lf 32438747504683) (lf 116553870114832) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972369477) (lf 981901273039798324) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 801717702841630732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017446539126980612) (lf 981874339434151964) (lf 120959567331398) (lf 81000834017446539126980612)) (node (lf 135802102669491) (lf 7896161312436369653788) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1080981565829988428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 8707908114877520871436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642887) (lf 10939367476) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 8855401018067335692328) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 122608700391460) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 16375513124) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 138551552344140) (lf 1826971) (lf 1826971)) (node (lf 15638077641) (lf 116556286296108) (lf 15638077641) (lf 15638077641)) (node (lf 110016824881924623227781164) (lf 122609506598962) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3211591) (lf 8707746001783609655338) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 107213658325008) (lf 9003056040948131495986) (lf 4630683653)) (node (lf 59926403964965) (lf 8053686288) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 900819989085880374) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706416615636) (lf 8560054939110678544396) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 13892706443) (lf 963862690173468712) (lf 127558114476136) (lf 13892706443)) (node (lf 66524279136309) (lf 783718697629237288) (lf 66524279136309) (lf 66524279136309)) (node (lf 23623368792) (lf 12818939916) (lf 23623368792) (lf 23623368792)) (node (lf 1056879) (lf 111060607123476) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 1080963977066709046) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 95665565057068) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 1004410480183771174) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 1062958370958917668) (lf 3195173) (lf 3195173))) (node (node (lf 1581217) (lf 119859854639194) (lf 1581217) (lf 1581217)) (node (lf 59928551710789) (lf 819750797746552878) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 1062954527768805432) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 108863999754296) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 113262784528400) (lf 8707809059874974351416) (lf 13355835527)) (node (lf 32439284441139) (lf 783712100156801052) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104419557713690646) (lf 927847081589702720) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 70926621024345) (lf 8707691942095406694412) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12013707411) (lf 107215269134380) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 92367030222888) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004393986301149204) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 9002893894868871446548) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 1135009371618508858) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 100060658843692) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 1098983323848310826) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 107763280150566) (lf 3457327) (lf 3457327))) (node (node (lf 30239724216359) (lf 92361929850896) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 9298113871936450363438) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107217) (lf 122608834773062) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539297) (lf 134153572876356) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10403029131) (lf 107212853051420) (lf 9002920942854914785348) (lf 10403029131)) (node (lf 29140480991253) (lf 864776894657495068) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 981894675969966152) (lf 8120901717) (lf 8120901717)) (node (lf 16980599003) (lf 990902978091761676) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371454885892) (lf 95668450787374) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980123835) (lf 7822284270745919422504) (lf 16980123835) (lf 16980123835)) (node (lf 7852630117) (lf 105013293285396) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 882798990016725028) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 105564055994432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 927851479636181036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1826904) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 8707908129171172032550) (lf 3391803) (lf 3391803))) (node (node (lf 8486322021408760414342) (lf 3490021392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 1135012667535654964) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 1098993770618060882) (lf 16577896691) (lf 16577896691)) (node (lf 3506545) (lf 1802448) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 7748461271151486107698) (lf 1597575)) (node (lf 58827831894059) (lf 963870381587218448) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 117655797940276) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329300533) (lf 909804095509135372) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9463480452) (lf 107212853674012) (lf 1044949476316086346) (lf 9463480452)) (node (lf 100617327796375) (lf 783718697226567720) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 138546787582028) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 9932406804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1515671) (lf 117660831105076) (lf 1515671) (lf 1515671)) (node (lf 11806492703664705568800) (lf 1080956277599633448) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 12818513956) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 97862440861732) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 113262784872526) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 1135024762163740716) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399416036) (lf 122607492595762) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162443) (lf 1062970469747884074) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1613957) (lf 10939170832) (lf 990899682509619256) (lf 1613957)) (node (lf 11142328850567594852366) (lf 1135023662652096528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134705007206549) (lf 7379562422871689527354) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190347636870) (lf 107213658980392) (lf 127558113624152) (lf 927837190347636870)) (node (lf 35737953542185) (lf 8855220874082240544808) (lf 35737953542185) (lf 35737953542185)) (node (lf 193522637144096) (lf 1004403881369075724) (lf 193522637144096) (lf 193522637144096)) (node (lf 14093889000144529899582) (lf 14765162516) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 12550627475) (lf 12550627475)) (node (lf 46734412161093) (lf 105557411659820) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 122610311807014) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 1062964968028782628) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 1135039058432458864) (lf 417827) (lf 417827)) (node (lf 1495254455082893380) (lf 7822284274044454305838) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 12348751928) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384583) (lf 119857706909712) (lf 1062970470687408184) (lf 1384583)) (node (lf 92487031301390908245950482) (lf 864776894657429532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 1080969471202000960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950812216) (lf 7748515293456293724172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 113260637044780) (lf 12013756563) (lf 12013756563)) (node (lf 12550824107) (lf 819747496258879528) (lf 12550824107) (lf 12550824107)) (node (lf 1990891) (lf 860285395295158292) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 120956211888148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 105558217064483) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848834) (lf 1080963973643681836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1080992019110232232) (lf 14966784056) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309875) (lf 11140792358) (lf 3309875) (lf 3309875))) (node (node (lf 56628540203047) (lf 837761893560287248) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 100063611633716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 1099000917913403462) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309923) (lf 127556637229126) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624270987) (lf 107212853116956) (lf 990907379896434756) (lf 13624270987)) (node (lf 64325255864357) (lf 819740899189112860) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 7896161336625625464904) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044949472155336716) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 878307492130979886) (lf 10537312389) (lf 10537312389)) (node (lf 16913006778) (lf 864783495485456424) (lf 16913006778) (lf 16913006778)) (node (lf 7852564517) (lf 1062972117538930708) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 1044928579017981988) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 963880282359513160) (lf 221207) (lf 221207)) (node (lf 57730333745223) (lf 1080973869248479276) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 15570821224) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 107763548586026) (lf 3440961) (lf 3440961))) (node (node (lf 57727112241189) (lf 109955994976272) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 1080973869248479284) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 129757338239064) (lf 16577880275) (lf 16577880275)) (node (lf 3195253) (lf 14093582418) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 1802328) (lf 155655)) (node (lf 1333122668064743460) (lf 8053424144) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 133604958691475) (lf 131948912148532) (lf 133604958691475) (lf 133604958691475)) (node (lf 9224480056519836713138) (lf 1099008064269221996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 878307490923020316) (lf 1044956072983199812) (lf 1155085)) (node (lf 1499191) (lf 900805692481929244) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 9298239987019668127816) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619436) (lf 120955675017228) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1237139) (lf 95668451344430) (lf 1237139) (lf 1237139)) (node (lf 532543) (lf 954855485617045544) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1564708) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 13556596772) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 113262784528460) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 117653516156972) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 16376389748) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 127554758180906) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 10939293712) (lf 9002893911361545863218) (lf 1597587)) (node (lf 129204361715851) (lf 954868679756480528) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 7822257256844736544822) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 1098955282677268492) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973575) (lf 92369915904040) (lf 1062960569982320714) (lf 1140973575)) (node (lf 9076653869361651925158) (lf 900812289283031080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 1135039055815180400) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 1044916484390027284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165808402580) (lf 8053612596) (lf 101165808402580) (lf 101165808402580)) (node (lf 1153027620231119008) (lf 837765192095219756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 129757338239012) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 120958627545124) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 981901280086278228) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 819750793317351470) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 115460666966066) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 107214866432016) (lf 936859785516105784) (lf 4764917767)) (node (lf 131403384938639) (lf 138546787581968) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 954865383637680186) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 127552744914956) (lf 16577781975) (lf 16577781975))) (node (node (lf 149535729000460) (lf 4496719916) (lf 1099005867192123496) (lf 149535729000460)) (node (lf 11511308765289750364200) (lf 900812289283096616) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942187) (lf 105012756414476) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 936846588960456724) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 954865386523361338) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 117653515960364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487591464) (lf 860285396771553322) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457321) (lf 134155183489060) (lf 3457321) (lf 3457321))) (node (node (lf 24741763391493) (lf 85765396856848) (lf 24741763391493) (lf 24741763391493)) (node (lf 61028197556295) (lf 900815591039369262) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 122608700555332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646761) (lf 13087211536) (lf 7453376426261984362564) (lf 1646761)) (node (lf 1089973376620322978) (lf 963856087935975452) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973401685) (lf 954868682172563520) (lf 5973401685) (lf 5973401685)) (node (lf 8389615731) (lf 9002893890470824935436) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465171) (lf 119857706909740) (lf 29139004465171) (lf 29139004465171)) (node (lf 16845856923) (lf 7084387486198430908456) (lf 16845856923) (lf 16845856923)) (node (lf 1597603) (lf 891817739512496148) (lf 1597603) (lf 1597603)) (node (lf 8658034801) (lf 11140382756) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813389) (lf 927848738507571264) (lf 10805813389) (lf 10805813389)) (node (lf 127008023060679) (lf 900825483422728236) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 13557555274) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 6789203551122010554406) (lf 3424567) (lf 3424567))) (node (node (lf 96218610196615) (lf 954855485616750608) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027440328) (lf 105558217064500) (lf 14027440328) (lf 14027440328)) (node (lf 1153054011731804368) (lf 122609641062482) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3178861) (lf 13556711498) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 15571058792) (lf 1138821)) (node (lf 15637881001) (lf 105557411659792) (lf 15637881001) (lf 15637881001)) (node (lf 8929206032956583854226) (lf 963883575726948404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329415253) (lf 8559955859918876213260) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42333143965709) (lf 927848736091652124) (lf 9003056050843736145988) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 963856087936237596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 1080980466318344268) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 1044956069225103372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 102265520603188) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 7896161319033439420456) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 105015708942372) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1802276) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 131954482479180) (lf 1269911) (lf 1269911)) (node (lf 128107132035269) (lf 963886874261880876) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 1004411580500721714) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293509) (lf 7453313361573549899818) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 89620666875920) (lf 1098976173398622258) (lf 2483134469)) (node (lf 1053944578863022218) (lf 109959216431120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134705007206611) (lf 864791192066850870) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513980628) (lf 7305676342096147333132) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301723143) (lf 92369916100648) (lf 9003074068540780544074) (lf 5301723143)) (node (lf 1515577) (lf 1080956277062205480) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 122604942032908) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 101165002326036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 864791194952532022) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 954858784151683116) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 14966636582) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 1044942872669356068) (lf 3522845) (lf 3522845))) (node (node (lf 532513) (lf 117658683899990) (lf 532513) (lf 532513)) (node (lf 1053955576127045770) (lf 95665565106222) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 105015709204536) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 129754318340146) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1368199) (lf 109964249595920) (lf 1062963873617641528) (lf 1368199)) (node (lf 1071961176664227982) (lf 8855193845887406506012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 8043681241621995257920) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 7231952416195958210572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 102265520603180) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 963862685005807656) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 1099000914021089292) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 7748515297854340235284) (lf 2056383) (lf 2056383))) (node (node (lf 1279039888305635340) (lf 981886984287633466) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026930679425286276) (lf 138546787024940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 122609506533418) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309867) (lf 93469628776486) (lf 3309867) (lf 3309867))) (node (node (lf 88255274414891845003001860) (lf 954848888546885648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912858300615) (lf 7896161322331974303790) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200723048) (lf 1099000917779185732) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473761) (lf 14765555780) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033271307) (lf 85764860043292) (lf 7748542345840383574084) (lf 5033271307)) (node (lf 31339638579237) (lf 1134992876326191132) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901719) (lf 1135012667536113728) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 936859782563315724) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 13087211564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260044443) (lf 837761897721184296) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852597349) (lf 122609506353172) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 1098969576328445988) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 981891934036115520) (lf 121506572181645) (lf 121506572181645)) (node (lf 7896134315035445444742) (lf 105561169854508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 14094426194) (lf 15906726059) (lf 15906726059)) (node (lf 3277113) (lf 8707691956389057855526) (lf 3277113) (lf 3277113))) (node (node (lf 6715398561535624495238) (lf 92367030124560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 981890277923356724) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 115461539430482) (lf 7852679219) (lf 7852679219)) (node (lf 3375473) (lf 134153975529546) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 134155988795496) (lf 1138823)) (node (lf 32438613270539) (lf 8053489680) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327403610195) (lf 1080980466318344244) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867061) (lf 828739301008506892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017453136196747268) (lf 981891931620196380) (lf 1098987168514900038) (lf 81000834017453136196747268)) (node (lf 101717107859607) (lf 8855392004271011168284) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 117655797940300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599021) (lf 9003056020057410568204) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429905047) (lf 13086851124) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 963862687287787560) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 122608834625572) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 828760191729549348) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 981897981551394894) (lf 1237135) (lf 1237135)) (node (lf 1044949476249747652) (lf 1135023662652096556) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104396091627) (lf 945860937054306354) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260743) (lf 8707755008982864412714) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 10939105296) (lf 7453367412465659838520) (lf 4630814725)) (node (lf 59926403964941) (lf 963886874261880848) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470319253) (lf 954863182198439990) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 97865930522636) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222791) (lf 963877533915988008) (lf 120960372637778) (lf 11745222791)) (node (lf 35737953558569) (lf 7084333443002902364200) (lf 35737953558569) (lf 35737953558569)) (node (lf 23623041056) (lf 860285394758287372) (lf 23623041056) (lf 23623041056)) (node (lf 1007735) (lf 13959856148) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 100066497855542) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 1135002771930857516) (lf 1663171) (lf 1663171)) (node (lf 57731273269289) (lf 1004411579695415334) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227941) (lf 1062960569982205988) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 1135026963804553306) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 7822257252446690033710) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 1062972119954849848) (lf 16175194343) (lf 16175194343)) (node (lf 3342675) (lf 111063023042616) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 116561319460880) (lf 9002956965054864048184) (lf 11208417415)) (node (lf 63225610018867) (lf 85765396987932) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 954868679756578880) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 9002839847275296391180) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 109962102112300) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 1134999473396023336) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990887) (lf 860280997248581652) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1098992668220751892) (lf 1958111) (lf 1958111))) (node (node (lf 10537361557) (lf 1135014320964337722) (lf 10537361557) (lf 10537361557)) (node (lf 47834058006599) (lf 927841584031383596) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461608) (lf 12819251250) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506479) (lf 108862791794726) (lf 3506479) (lf 3506479))) (node (node (lf 30239321546759) (lf 783718697226534928) (lf 30239321546759) (lf 30239321546759)) (node (lf 131405666967695) (lf 864791188308672564) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 122610312069190) (lf 132507192074449) (lf 132507192074449)) (node (lf 3162467) (lf 13960265798) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476770955) (lf 783715955829489692) (lf 120960239304772) (lf 11476770955)) (node (lf 64324987412517) (lf 900805692213329948) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426865737) (lf 1080973869248512072) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980598971) (lf 9002920912068589207564) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645553156100) (lf 819750800632234030) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980074653) (lf 7896071247040891846696) (lf 16980074653) (lf 16980074653)) (node (lf 7315693637) (lf 122605479329812) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 891806189405683748) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 107215269593152) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 954873077803057196) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 1802431) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 9003056034351061729318) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 100059182366736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 109956263641140) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 1099000918718709842) (lf 16846332147) (lf 16846332147)) (node (lf 3539313) (lf 15570960488) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 990893085037101106) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 100063611633680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 131949449314356) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 114358604824588) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10470137994) (lf 1134996726765027356) (lf 1062963874825601098) (lf 10470137994)) (node (lf 135801968418983) (lf 92362466754600) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 963886876543598676) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 801722100888141844) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319061) (lf 119859854393396) (lf 1319061) (lf 1319061)) (node (lf 1441222253865320480) (lf 9298239969427482083368) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257863) (lf 14965997604) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 120958224842788) (lf 3277077) (lf 3277077))) (node (node (lf 1826959) (lf 1135020366734786638) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 1080983764853276716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957302051044) (lf 120959098306610) (lf 131957302051044) (lf 131957302051044)) (node (lf 3293515) (lf 8707908131370195288106) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 13086654480) (lf 8707746009480191049784) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 117655797940240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704470204565) (lf 864793388137316410) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 111060070252556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 1135014319756378152) (lf 129757136912472) (lf 1224996691971784716)) (node (lf 66524816023605) (lf 783718702192640040) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 882810539720867852) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 127553281785876) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 878307492936286266) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 109955995041836) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500509225) (lf 1062972118746890278) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 129749620555812) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 1495237412451287052) (lf 864786794020339758) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943791) (lf 909834889686761540) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 14765457464) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 119859854393360) (lf 1098999267706437688) (lf 1646727)) (node (lf 92487031319405306755432466) (lf 900805692213264412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 105561169952832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643491687329514818043960) (lf 882782498684698636) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161240211) (lf 113262784528428) (lf 14161240211) (lf 14161240211)) (node (lf 12550824091) (lf 7822239234749645635624) (lf 12550824091) (lf 12550824091)) (node (lf 1925315) (lf 1004400583371014164) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 1098959680724205588) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832345243) (lf 105564055633984) (lf 14832345243) (lf 14832345243)) (node (lf 98531217785703672605851654) (lf 100063611633708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992018976014504) (lf 13154902084) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375413) (lf 14765309990) (lf 3375413) (lf 3375413))) (node (node (lf 88859811084653856798556166) (lf 864783491727163408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 864793387331960884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314385) (lf 122609506795594) (lf 141303419314385) (lf 141303419314385)) (node (lf 3342691) (lf 129755660517446) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11476885643) (lf 878301993364799516) (lf 8707809066472044118084) (lf 11476885643)) (node (lf 64325255864341) (lf 7379562406379015110684) (lf 64325255864341) (lf 64325255864341)) (node (lf 1558312547387064346) (lf 954873080219074632) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 16846250171) (lf 1062963870664851468) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295474325) (lf 107214061273134) (lf 14295474325) (lf 14295474325)) (node (lf 138551351525532) (lf 900812289551695912) (lf 138551351525532) (lf 138551351525532)) (node (lf 6778560549) (lf 1098983322371915796) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 11945787428) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 963880284506996808) (lf 221199) (lf 221199)) (node (lf 57730333745221) (lf 109959216431148) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930667) (lf 15571083368) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 108863060230186) (lf 3473729) (lf 3473729))) (node (node (lf 57728185999399) (lf 5100634128) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 109959216431156) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 134153237332056) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 14765670482) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 286739) (lf 3424633) (lf 15570108504) (lf 286739)) (node (lf 12416524455) (lf 138546786959376) (lf 12416524455) (lf 12416524455)) (node (lf 8929206034056162730178) (lf 8053686324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 1099008066416705644) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 89620667269148) (lf 1062970471492714564) (lf 15944059559947)) (node (lf 31339772796967) (lf 900805695434719260) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1135017065582624840) (lf 138003542139083) (lf 138003542139083)) (node (lf 1711438235534573684) (lf 1044912086343942156) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 1237127) (lf 107214061633582) (lf 1237127) (lf 1237127)) (node (lf 516155) (lf 1080956277062467624) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1826852) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 1703972) (lf 3482023) (lf 3482023))) (node (node (lf 1319055) (lf 116561319460940) (lf 1319055) (lf 1319055)) (node (lf 128107132035271) (lf 119852807847980) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 882810542271004722) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195205) (lf 129753781469226) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 10939293740) (lf 990900781618610226) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 105561169854480) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308436063486623764) (lf 7379562420672666271798) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 112434676557187076642734132) (lf 91268860657676) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3154255887) (lf 819747502097350696) (lf 1098989367538155594) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 92364077367336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 1826879) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980549869) (lf 91269397528596) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269787) (lf 138549404860468) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 864786790262095916) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 134153237332004) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 1062950674377408548) (lf 3440925) (lf 3440925))) (node (node (lf 270365) (lf 116561319755860) (lf 270365) (lf 270365)) (node (lf 129206509461643) (lf 864786790262145070) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 1004411580903374904) (lf 7584211051) (lf 7584211051)) (node (lf 3408207) (lf 11946098738) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 105564055535632) (lf 990902981044551736) (lf 4765048839)) (node (lf 855780147877691534) (lf 756690502258327580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 900825483691229248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 129751768203276) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 13086654508) (lf 1099008066215379052) (lf 1204243)) (node (lf 11511308769138242388008) (lf 92364077432872) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 106994141370981130044981282) (lf 122604942458892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 801722103438393364) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 954870335869190202) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 119852807651372) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205353373736) (lf 1004400584847409194) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506473) (lf 1062977062656868388) (lf 3506473) (lf 3506473))) (node (node (lf 55528357437477) (lf 864776894657298448) (lf 55528357437477) (lf 55528357437477)) (node (lf 1504245711217672206) (lf 954858784151928878) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1974385) (lf 1044942878508122180) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 111063828348996) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109962438164612) (lf 138549404860432) (lf 8707755023276515573828) (lf 109962438164612)) (node (lf 1089971177395601554) (lf 981870486713892892) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106603593) (lf 9298113881832055013440) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615723) (lf 7453376395475658784780) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004465157) (lf 119859854393388) (lf 29139004465157) (lf 29139004465157)) (node (lf 102816351084699) (lf 7379535391378320605224) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1004411578487455764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056889) (lf 801731996492808228) (lf 1056889) (lf 1056889))) (node (node (lf 121506840682637) (lf 954870336271843392) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 105558217064492) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 14966931530) (lf 16040960235) (lf 16040960235)) (node (lf 3473719) (lf 9002812839971183280166) (lf 3473719) (lf 3473719))) (node (node (lf 127005338443943) (lf 963862685005709328) (lf 127005338443943) (lf 127005338443943)) (node (lf 16107839694) (lf 927847081589604404) (lf 16107839694) (lf 16107839694)) (node (lf 1153054011597586640) (lf 14966980696) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3244397) (lf 14765604938) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 15839494252) (lf 1204357)) (node (lf 127555698237606) (lf 109955995041808) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056095482002) (lf 113257751363636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415221) (lf 9002677717688710758412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217707533) (lf 954870333855924252) (lf 9003074065242245660740) (lf 42334217707533)) (node (lf 101717107957927) (lf 1080949679992700956) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 116556286296140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 1062970467734618124) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 105564055535668) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 8855392010868080934952) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 122607894986788) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 15570108452) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 13087211596) (lf 1269903) (lf 1269903)) (node (lf 14027399365) (lf 981901273039798316) (lf 14027399365) (lf 14027399365)) (node (lf 110016824881924623630434348) (lf 909832140035276850) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3342661) (lf 990893084500230186) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 107212852920336) (lf 1044956071775240242) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1135017065582231568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 9298023804341949300790) (lf 121510330785941) (lf 121510330785941)) (node (lf 138554908754148) (lf 936842190377009164) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 107213658619944) (lf 14765654104) (lf 5301985295)) (node (lf 35737953558581) (lf 92367030157352) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 1004393985764278284) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 107762072190996) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 100066497495094) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 963865983540641836) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 1062957271447273508) (lf 3359007) (lf 3359007))) (node (node (lf 1319069) (lf 117660831383638) (lf 1319069) (lf 1319069)) (node (lf 1053962173196812426) (lf 7084369475098456277038) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 122607895248952) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 134152364916786) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1630343) (lf 13086851088) (lf 1098992670636671032) (lf 1630343)) (node (lf 8781505959233624260750) (lf 756690507358601244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 900825486644019264) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077753) (lf 7453313345080875483148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 107214866432044) (lf 10134659219) (lf 10134659219)) (node (lf 12953526441) (lf 981877083783725096) (lf 12953526441) (lf 12953526441)) (node (lf 1876163) (lf 105013292859412) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 882786896731209748) (lf 2023663) (lf 2023663))) (node (node (lf 1279038238836817932) (lf 1080966176089964602) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 864791188308672556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388457) (lf 945860936517435434) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 97867675353126) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044026257412) (lf 85769960259600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912858300559) (lf 8855392014166615818286) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200706664) (lf 122609506762822) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490145) (lf 127556503011396) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033517067) (lf 89620667007004) (lf 909834882774548548) (lf 5033517067)) (node (lf 31339638579221) (lf 783712102170083356) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882121) (lf 954873077803089992) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599027) (lf 7748542315054057996300) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981059645553156114) (lf 138549404860460) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9224227823600260169882) (lf 7379562412976084877352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 945860935041040404) (lf 7047258181) (lf 7047258181)) (node (lf 1056833) (lf 11408850980) (lf 1056833) (lf 1056833))) (node (node (lf 14832345237) (lf 1080969474624847936) (lf 14832345237) (lf 14832345237)) (node (lf 8486430125394151096454) (lf 1135012667535654956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 14966997074) (lf 16040943819) (lf 16040943819)) (node (lf 3326265) (lf 9002839861568947552294) (lf 3326265) (lf 3326265))) (node (node (lf 8486322024707362447522) (lf 1134999473395925008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618231379) (lf 1080969471201902644) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 122609640079442) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 14094565458) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 134156257230956) (lf 1204359)) (node (lf 58827831877675) (lf 138546787024912) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369429) (lf 1135023662652096564) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306044981) (lf 882782497342259212) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 85771370446980) (lf 1080953531236483100) (lf 945870284513755210) (lf 85771370446980)) (node (lf 135802102669479) (lf 954848890963263516) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1135024762163740748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 9003074034455920082956) (lf 16980599005) (lf 16980599005))) (node (node (lf 1237141) (lf 113262784528436) (lf 1237141) (lf 1237141)) (node (lf 1441187619047669792) (lf 9298122875837170237480) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6912794663) (lf 14966980644) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 882803388063301668) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 1080977171206242382) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1080981565829988396) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1004418177570586674) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293511) (lf 1062963872678117418) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155205) (lf 13086588944) (lf 936856486981173304) (lf 1155205)) (node (lf 59926403915789) (lf 1080980466318344208) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206597) (lf 100063611813942) (lf 134705007206597) (lf 134705007206597)) (node (lf 138554908639444) (lf 101164465455116) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 13892706439) (lf 1080956280485314600) (lf 1098993765584666706) (lf 13892706439)) (node (lf 66524816023607) (lf 7822203205952626606120) (lf 66524816023607) (lf 66524816023607)) (node (lf 193522637144096) (lf 1004400582834143244) (lf 193522637144096) (lf 193522637144096)) (node (lf 1007727) (lf 115458653700116) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 107214598504502) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 100059182432300) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 1004418176765280294) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 129756331606052) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 1135026965952036954) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 7379562416274619760686) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 1098983324787834936) (lf 16175194319) (lf 16175194319)) (node (lf 3391829) (lf 13960151096) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 117658683621392) (lf 120958627807288) (lf 13355901063)) (node (lf 63225878454323) (lf 819740897712635932) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 963875879145537600) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 7305793435686459179020) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 10939367468) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 7084369471799921393704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892547) (lf 12819005460) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 945837291514511380) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 900825489529700416) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834057990151) (lf 954863182198259756) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855486620552901755048) (lf 14966734898) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162419) (lf 13960003622) (lf 3162419) (lf 3162419))) (node (node (lf 56628540153895) (lf 92362466721808) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532717255) (lf 900819985864507444) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347177) (lf 1062958376529264710) (lf 141303419347177) (lf 141303419347177)) (node (lf 3195235) (lf 13288276038) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13624254603) (lf 878297595318222876) (lf 1062963874422947908) (lf 13624254603)) (node (lf 64324987412501) (lf 85767007666204) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 109959216463944) (lf 8120901705) (lf 8120901705)) (node (lf 16846315739) (lf 945870280353005580) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312403) (lf 837765199141748782) (lf 10537312403) (lf 10537312403)) (node (lf 16980123805) (lf 8043645199630836695080) (lf 16980123805) (lf 16980123805)) (node (lf 7315693605) (lf 120959098060820) (lf 7315693605) (lf 7315693605)) (node (lf 141304157569216) (lf 114360618139684) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 270359) (lf 1135012670153392192) (lf 270359) (lf 270359)) (node (lf 48933166964805) (lf 963880277192015916) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 1827036) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 97867943788586) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 102258474057744) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 954873077803057204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 127556167467096) (lf 16443662547) (lf 16443662547)) (node (lf 3391859) (lf 15839395948) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 8560118010396182773810) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 1135007169977434128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610181) (lf 1135039055815114804) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582389332) (lf 120955674591244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771370446980) (lf 1135014318951071772) (lf 8560235117180634153034) (lf 85771370446980)) (node (lf 135801968418967) (lf 819747494782402600) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053717661) (lf 1080980466855444564) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 882786895388770324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416458901) (lf 131954482479156) (lf 12416458901) (lf 12416458901)) (node (lf 11806492703664705568800) (lf 1134999473396580392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 14765514788) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 1044932977064558628) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 1135020368882270286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 131949449314348) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573168874) (lf 1062954527366152242) (lf 138554573168874) (lf 138554573168874)) (node (lf 3375437) (lf 101167015591986) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 100066497314832) (lf 9002893914660080746552) (lf 13221601413)) (node (lf 96218744414351) (lf 1135024762163740688) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 900822185156345914) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 13959790604) (lf 7986667575) (lf 7986667575))) (node (node (lf 149534722342924) (lf 95668450738220) (lf 134155183489112) (lf 149534722342924)) (node (lf 66524279119913) (lf 819747494782468136) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 1004411577950584844) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 129752305074196) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 107214866579514) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 5100699692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751488355205487820872) (lf 1099000915765919782) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211559) (lf 134148203937828) (lf 3211559) (lf 3211559))) (node (node (lf 1400995) (lf 138551552344184) (lf 1400995) (lf 1400995)) (node (lf 1495254455082893324) (lf 9298023799943902789678) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16040911055) (lf 122609506746436) (lf 16040911055) (lf 16040911055)) (node (lf 3277145) (lf 127555697705016) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384581) (lf 131952334995472) (lf 8707908139066776682552) (lf 1384581)) (node (lf 102816619585683) (lf 85767007600668) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 927847084408291392) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 990899679556829196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 116561319460908) (lf 14161436819) (lf 14161436819)) (node (lf 16845856947) (lf 7896026211044618059816) (lf 16845856947) (lf 16845856947)) (node (lf 1925283) (lf 860288693830090772) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 1044956069761974292) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 105558217089088) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 864793387331960876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 14966882372) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 127554489745446) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120682653817520134) (lf 900812289282998288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 954865381221548084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 122609103208522) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178857) (lf 134153707094086) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13624369291) (lf 837759151358033948) (lf 120959433113668) (lf 13624369291)) (node (lf 64324987297813) (lf 864776895462899740) (lf 64324987297813) (lf 64324987297813)) (node (lf 1558312547386998810) (lf 9298113886230101524552) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 16846119099) (lf 990907376138338316) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408773) (lf 954870335063883822) (lf 14295408773) (lf 14295408773)) (node (lf 138551351525532) (lf 7896107275837910876200) (lf 138551351525532) (lf 138551351525532)) (node (lf 15906709733) (lf 1099000914557960212) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 12348489764) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 109962102505544) (lf 188431) (lf 188431)) (node (lf 1477237858288345158) (lf 1135017065582231596) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 68726792478765) (lf 15839256684) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506497) (lf 13960036394) (lf 3506497) (lf 3506497))) (node (node (lf 57728185999397) (lf 113254932512784) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 1135017065582231604) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 134155384815704) (lf 16846315731) (lf 16846315731)) (node (lf 3309941) (lf 127557442535506) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p30776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e280855524131354317474390121d0a903c10b239d1d9640487649837306c3f8863f02061d9c146520580a2067a876d0ed04b5480e60e92018b72177a18cc3190ef620243a18200a3ff188c8fec3430f1a1ffa8fdc0c923a547e68cd87fea3ef014483c81f0a3eb141c1a851f38b2a165c27351f18db609140cf51ef80b214a41b95079816a02c4013434386520d0a76bc4d7003607c2767c6ef096d3b3676784150846107c7664ecf9dae107420c8ece9daf3b5c212907888170cdc205436582160d928f6c12d029547ae20e907a82ef1b9c8f183ef0f821f0c40e88170f8e1eec8c8817708a147a627f8558a3cf1b9c23991d923cb069c3e9814b0e5b1e0c39651cd835a47328f1c1310cda0fbc23e51e18a3e15628efc5b50b66139a8eec31102120a8a8edc7cb100f202440351d9834e12da73ac3b3077239d28ebcee12112106c85c51d58d7e1b1c35651d3865200cc07891950685102e301840aa3a30cdc198844486cb12bc322836508c1473e2578709238a191423050039fa63b0420d90028817037c20551cd8dde12dc8ab831ca397135c00d81f2a393035420651c7a382471602681f2a38712b42578406a383149c29186da84b706ec12d51bf866e035420551518de245428dec337081546ee08482a8a37306f428f81ee8f37029c18485ad0dd645842e6874f8f361d3a8dbc0a7047946d62bb8081045946ce36e86150d0d0936189824ca36313bc2a151af849246b62e085bd09cd46ae2268478a35306e4035821e945728ac542808b16e11d2e11a874a9ce739cc72f83b31d1d469e36f8686a34b042c22f5087876a421a8d1c02f233d468631885f70881467e27a83448e970ee427a8563065206e4035802f043e1d2c1a2478d8f8a1e328cec0cb006209fc20e90fb2209466e3e2871ea333070408380d703e6135413351978a0a1a9c31751958f1e1c863ba87208d03134c26a86808e1314a4384519381d2052a8c8c473096d463e053918d8f9a1c563f887150185462e2d6830b014e08ea8c4c5ad0b0a172a8c3c6e30635461637584b8a30713dc2b181b900d644bc10e91818fc21cc28bfc5ed08460324078825b22fb1d5c38d517b866612c42578372a2f301bc10e4757901e1d5a8bbd17709f613dc84751779e5e13cc798517581be103a145c30905150c7e182831ea2e70ccc02980b906e545c61478708a2df01dc1d5516d8eee427640e874e829312e40a490778f9241ae40b8724814319c433784e6813b027400680a083e306f40f84709837a1c22736cff707663f8272cce6d20ee39648354e6d9cda0ed41d98e7c9cdb42741dc8e6ca2d70c3419251698a0215528b3c17d01814596097847e9cb30edc1d98e58a2c716b42e651618b5a074c11e43db896202e41ed515f80ee0eba8aec6770802124a8adc1ad063e456625c91578efe1f3e3e887ce863f06b418f51558cda04c416b5153861e19f48a8c5b30db5453e256830f0cfe1b6a8a6c0410699452e30180df04cd45262f986328fcb131c3f28590a28f09dc21280c901e5451627881cca287145c023835ea2830e4c033513f8b72178a89ec037013144ee33a86daa2731bc435651378fce1cd289ac6ab0b3d44ce26784c907120dba3f2c7e5101e1f52898c41101e144be0da802d046e073a896c563046a1632895c1b302491c760d781248dff1e2c37f871d01d944a604b815302be067a893c00b01354496170819ea2470d04890c591223f1e243f3c8030fcd44760ac8096a227059404b474ba2261d2a88dc16d223300f404c51178c9204541535115839614ec2c65113901e1e12888c0cb01e1443e08e8117033d443627c8033084a0d12885c5d70ba21b6a884c6010cfe09a2883c41d019603ca882c4fb04fe073a881c649022a117a880c0f321ff1cdc87ec7eb0e3943ee39b86ff0e3a03c287cc03f069943de2db85e2a1eb061c0c2824d0d9e0aa2879c5b9049943c63398492a1cf01d404b4593866a439a2c7c51f04120a5402a81f2897f164c25f858e8bcf047c08c819e8bc3178436085e6a1cf15dc04083ac8007000c00090e6819f0344067819ea1df116432550ed8eae203c3fc43db8b860f6a875c313049543a625885c307bd40f60e0903ca1cf17b412d479789620f6a3a0c7410f8a1e5a3cdc81d0fd91e46407879a8df71bec3c847a38fe21e8a3cec3310f391f86407874a8edf042c0cf47058e0a1dba3d9c6ff0f651bf637e87e0a1c7140c87147938dfa1e4a872c79b101e1f9239fc8110e7d438e198838d06991e76284843d06a1091e18982468e071c0c3ce473d901e1cf2870c0c521bf1f342d1c7f10e29044e0878113004d167e2d184cb0b3d0436088810d004d43760838105004d436e33981390925436605380c2985b162c04783be95c7178c27f85e48e1301640f9431d860a0c72383c5ad0dd6029c0d584b90f8e1f3438487070f821c543f7847f01820edc2e5463781a6099a318c637099a18c256bcad7057a0abc15d8ae295af2b5c61682b115f52b5e15982bf15ad3e1e71482371f0d435e7088f11046a3bba86ac1bd047e089a869c2371c9128d651c846d146940f606985f904cd40d681e904b077240d281ec3b7076a40f20e5c1b50395434636286c3219f014402a819ea19b00fc1a850cb807a0402864c4131db10cfe1948421067d42f685e83b91d09) (ReplayFast.packedGroup 6 0x29e2920c1a7097245643e48bf120d64902929c6eb0b06494c8f78a14a4a71f243e687f70fde494a92ac6ed0639494e34486b70b95494606192478e2e1dfa100c201248e493e17b8bf1249b06b48ac524b8dde0c72923ca79040228549238c06a49347bc83bd0770299491e0d3808d22b22fc41798be1025a489a8acc6ef22b149160848124a4871fbc2e6524185e62d2c5f08091240704b40a64bdb829a41dc25c47f58f021fd23a3c7f309750806100921a863305f416c420198421b843a382f117c219ac0d7831915a645ac15682cb17b628540d584b90f961f243a187f70402081434481d30a5a14ec2bd9203175948fe90380668e8f1d1c181523d8b5617323a3c747239d48ee25c87f38f9e1fca91cc719018548de2dc90eaa46b170c87552338b6208f28cfc0f10e421cba3a3ca79055a069c61086e106322b4c7859231040a467c3a3523186ea0df41bd8f011e0648be01d922d809e019a801cecd200548ae2818348a453030c38c85cca44f053406292258b461ca2911c7b30f15488607e8448a43f1a2490ec7f70f9146368c691ee86330c6490dcbf118421b8c0d69159a2b20c7290cc0f90249485e7e08f791f621d2c71b5215836245aa870d0e10971481e024804b033d47de0048700a3e313fc2aa43198632473e0d9916aa38f43848f751bb8182172c38cc7190fe946de27c91fe86330c645f882ad18421b8c18251af86c211828d1c0a901850c6618c8b4b142a3c340b88e11011e301a8cfc7cf09712ff678084f91e250c66569831905962f6c0e98bad03a22ff40308a1514f22d2c0458e1121ce025c0588246a33b1fbc2e551998b7209228c8c21105b1462606f860304d10c661568318a30f002c00b8100a3070c4c8f85129807a44a2891c3292245092e0de824aa2ff06f490341778c7605da8bcc3112375456e18991aea2a306f48e35147837645fa0a4c1a7029145160de91f6a22706f48e751058dce464287ac6df23110c16182915aa10f0edc84348238772468a410c67122a10d4619a8350903f0c2c8db481d8212466240dc305230d205e0da919c902b0ca48cf4811846e460a407c56522f1202637a85e29007062487a47fd806244123f8c1b522891f4601b91128f8b00cc8a347ad806e450211dc30b0475087e0dc821e843b06e410e43a1865a0e823c1c1a921b10d6e195835a86bf0cac1af428d86120a320efc1b703bd07760db81dc83c306dc0f0423d861608f21cec32d07390a26184828885ab0c1c16a41cd836a07320e4c1b50391073e0da81ce84bb06ec12e431b860a0c6a18bc305062d0d061948340867f00cc19f434586520d121fbc32f07ed0d76195835c87eb0cbc1fa47818f061e023a4c7830e911c663c187188e571f4439547758fa21eb238bc7d10e2d1cee3ba873a8e1f1dd438740098f8a0022386c7c50e191fbe3f887ee8f571fc43d547998fe21e623a9c7f10ea51ee640487b88ec320243b047bd90121ef22f8c8170be11fde40b88148f87205c3e147b7902e1eda3d0c8170f411dce40b87728ebf205c3af47d9903a1f620c0c81d03011f0640e87c08f4b20743d24771903a1dc23b1c81d0ec51fae3f587fc8f7f1fac3df476d8fd61db2385c8030e151dae408876a8fab203c3ea46f9901e1be23d7c80f0f5d1aee41086ba8fbb207c35d47db90461aea3ecc81b0d7517c63fb85f0898f1f6426347d78fae131a3eac7d5098d1cbe3ee84c68e031f6c26341818e5e0602004c70100111be637c80088e4b069c25c87c9102e1c94096814b102a19ac34387c7103a1dc413b82d6a427010421c91c285af0c1c16b42d9860e0b621cfc32d073d0fe619783f8a193108486451f5866247d2767c1ad1d9d43c625690f0a38b06f48e250cd866243328d2c4af2349472619b91c8a2e314a48b851ef835646128e5c6ef063d45be19a916ea2eb180c8ba515f866a457a886c329221944be27b912ea267013c8995109838244228aac30722a9450e1959142a29b0cc48a650f9866243e28aec4ad22b943ce18990f2a1b7127486d424986260922127c313049d0f7e25883de844f06fc113422b837e08aa114c1bf04510d3e198834e869b0cc41a6448f895a123a1a5c3310695470e198835086930cc41a443b1866a0ec21d5c33507550ea619a83a88c6f070431b43d989620f621eec4b107b90a9618882a485530c4415442ab86220aaa203c337080d0bbe18782ee83e706f40f941ef837a07ba0fac1bd03e908b60df822ca1ab01e486a42638382098a133c1c104cd103e19b840e88130cdc20441ed837a07b21b8c33306e1118e257846288c312bc230445f895e117a151c31105450a9e18882a684d70704135426583820992134c1c104d108be0df822e86e70ccc1b9436f86660dba1b5c33306d50db6199836c875b0cd41d643af866a0eba206c3370819116e257845a88bb12bc22e4497895a125a249c4ad092512462568490892b12b424a51b5866647ba8a5c3372385445e0df91b489cb13948e55103895e440a871c1c12295306e1889116924700fc871458f837a163a3cec0410f391d16280862e864b01440f8431986320c340d983250632248c56982cb17b60c2408d8ee50402473c60d8744849707b40f985230495484606a810086332b4c6108bf1060a1b8c18c520f80660d0a906d19506851c7e3e2871f01e1)) (q (ReplayFast.packedGroup 6 0xbe29aec5f904c94d6e0358094a6b301dc04c470b8e161cd299fd33f03994d5e2fb93558a0218ca9a9c16d21954d462fb934f8d4a18d29a6c64d02514d2e03a8226a69303c487f87f0a68f14241a451b186f2143c8d853458bde03341fb5343a1f607329a0c1cf267f188c99ec7eb0e6d4cee341814705f94ce601d839106994cde284803b23854cd62f68622a6671a9c17d53318bee4722997c31106264cb602681eca65716b42e55329860e19ac3ec53278dda0f060d483c0a48349e40e5504f837e06f41244f238c024902144c63d04a60acc14446898cd61a22765cecb209e09fc79153258c5218ac8d65249815e4922991d1a526431afc36785dea58719a437081a72586301a98fc37d23614c760a1867f09254b1637092c4a48f491c18d531b8c8e0aaa98cc39921314c5e3779314a1a31b04868824ca51b06ac9465315835612ea146c63f02060a32989c7730fb94c4627e8342a61f3c440ff9012a61b044c230530b8fde1ca2984c1a7025e41de83b84b6a60f18f414653059c8a08dc787523d9c6e08dc77f50a98a7248f2852cf0b201208dc7205087822a118a838c66924d539ce31d865a81bb39cc8439071077242a206cc0dd01b2067a840c66b24d93a268528e89076a4202981c5870b062e8a85ed0bd20fd4c061c7929ca5ff0e4c2ad52fd861e04dc0cf52fb8d7a19e433e8ae309cd4be62e180b907b94bde1188d04a577040c95d412b842604aa97ac2d925ea0c72925c2130cda04c492582d925eb1dcc3bc52f38ada08aa978d16d04754bbe0d6924a943b0abc50e52ed8bf218ca975c1a923161bb484e877706354ba60458e10a55f04bc8c9455d8cda4aba2adc55b09921572973c0a903464b9660392e3a1be0302970c0f901fe009a96fc3fb08bd4b46968813d04c54b7603b9288a5b7141431752bd8b864af296cc24725af065415552d1a1c64b4413252d58aea08b2969c1a7180d4b463008492a59f1b1c88482a68f571eac3e652cd84a64552965c0d304c54b2608a8460a58f19ac8d3921d23dd4b1625b92c3a43a1a1a935c6e124d54b0683c824ca57f0cdc19a8490a57b02e412652af8426462c95782d8a57718fc14552b987b6445c91a52b78282125290cc05b00be437490c8026a56b18740748ee08f531b7c0d18585011646ea229c4530f514ace09e819ea5630b248b592a98d7e1b0495452af8ee61d428cec58512431b848f789210f9a1adc8ce52ad807a439a955c10b235d4a9e0f18249048e1b3c95352a983c60934953c195055148d605c92348e9b1c3c3c7400980121d32952c6fd0f0d4a8e01f91f4a54300e49038026a53f487425b529d80760d2a94dc52506e14a66835814ca52f39b47e452958996136c31943598456089c2bb8358a52719c41165291a1be3072947c7c30f911cae18e814d0e561dfa946c0a901814a2e03a9289806e026a943d27906854a160998135004d4a0e08584608f4f1f0c3d352818a7648a28c8c5ad014e1f1c3e6909d0b461fbc8c59191018149fe1da8fd0a4fb190436d5271873249262d883c8a48317f436d521f8b6208ea8e3c1ab238d464611a85caa2cf150c37e8732a2b33f341da8fe698430fec24986c708bd307605380c0981f47bc3e685a30f9241ac04681a322cd301e37084b897e3168c86c4be18ada08a23b7c4af0edd2eb637a85e4969706a404783c08f331e643e64a1581f603dc0134129825228523dec21305b107160d59158825306ac0e281ab02520bdc17892711841114e3de84528e8f1d1c2e54a7987f64692490c6eb243e47ba391c03f069516f6123824d0b7a08b2094ca1514f2301c9248c1d1696022c0d18921248204a48ac86af014605f405480a717e205346078bad05e61c8c2db919117c104a64909249183a1bc453c8b4b0116068c09480c10b461df492583a117e1492653c89210dd6492293dc1cd24f31cec3c75277a1be12ea937c0a7042603048c59257a13a1c42929c66d073211fa927c0af079549269208c06a4371bd41d04e2f8cfe125a1d0c1b307412b4e0d3808b23de49243e6817d0b460302492c497092a0fec255492194f2308437081a7142a301c04684b90f921f3483585a322cd206608482a68ccf029c1e0c31d248e0302130c6790276098417743bf8b5a495c3fa85ca87430b3c8b5435982861252100c72d1031071e11b8e2e825704c433682d8825304a4603924f034e04ac0e2d15917e104ae0d3925302520bcc5a58be1012204b40a687230e5241ac3b885a30f9212e435782d90422084c5d685b921d6028c0608a148253486c610812905e22f843358b4b142a06ac9374129924224946108a7924a61bd41008b4b15a6071c0e28c070dc2069c25c87c90fee1e8483587c70f4a02442c5926d078205340a883bf0d161adc33386690cca05f4094812b084a188c3fc87910faa1be41d08359079549d602681f0a4e708cc7a6527196962f84335926f980e49b6370858b24d7487c25c5167a2ce0532934c51f03e1499e2838348a4cb491c18e526382721252930c52906e1464687587712321497e3538448a493069c924525d835e03f40b95239835602a42d592390b95496e38b80c2863319ac87a85ad04261fb484e8771063208ea2e7c1430cfe12522e4c5cf0d66172292cc1a70971495e0d29254a4a7301c60e86eb24a63084920924fa49e) (ReplayFast.packedGroup 6 0x43ea0ebc1d71ab9076e00e809a83b313ec2f681cd04b61d5c39841d5842e08540ea41d79a0a095c10d8cab198a095c65a81d91962032413984fd006a0ca40dd830f06220c4c5ec8bdf175609640e981cd0e621cec0ed41d5836e07540eb91f683b303241398cc503760c3c188831317b22f7c0ec8baa8437086c5ab8cdf884235c25abccf7236233f420f8cf28e570694395421b84364d946a0421b9aaa086c66b8bb116ae086c6c14b57819213f401a8329037606dc18783130bda08643fe81cd16ae07540eb81d3176a085410b91f68433032487d41d9843207625d8c27504e633f210dc21b176230968d88cf6976301bc0dd831319be33bc13980c916ae2eac0ecc4fd006a0ca40db81d303b24e125abc30f06220c4c6128bb104262d5a677c30f061a4ccc6cf4cdf89fa00d411983b3068a1e3c39d81cf04e646c46ce421b99be13f401a83291b1e33a41398df91bc208cc10d4cdf99be35fc353911099bf08cc8fd8cdb19be1cc43d78cf702e21aa4254847b090233bc066911499bf13f401a8311061a073c0e5826d03ee0b4466f51fb846613f401a832923623674139821b839e086c39851b1861e0c340b8915f8d520bf288ac5ef07f1086e0dd81b7061e0c441898bd917be2eac12c821a8e5f0ecc2b0859083b706ec0db830f0626076c0ec872f0df2157c034822e998b108466251118a0a37ce2b585a09bc714149a84db7863632f63c0880c84d71c84078425784ae3412004c009101d095e128826b09fa13ec12b426b9aba352c1358cb319ae32f46bd4dad8ac6163265ed36d197a106c21293491be532f601a8de3197a36b413f81cd0e72466c6db8e05828e03d26fbc015013536de18783111b7a098a6d6ccbd006a36b49a1830f062209e46db4cbd997a06ea6f6c345223e16326f1c311061a08341684dc98686488c1fb4dad818e36b26dbd35d1b6d370606391d29aa7107406590fa9a9f07e49a14d4b861e0c44965421b83b6086c3ea4ce1839a32f60fc8d5884d70c3c18892cb19ae32f401a81bb03f64db46a587f10e72466c3c6826b084a0d0c1be91111bd909ae187831104d64d74665426b806a06ec0fd87f10e72466c670826b061e0c441898075045e136c132426ba6da0c3c1888d4f1aa6032c20d85f901e609ac0a38dbd801e007404c4ce1806a06ec0fd87f126da0c3c1888ce126ba37ca670c1bb0a220c3c18880cb083609942f485f919c1352e187831104fe09942fc8d8299c30ca40dd81b70e621ebc3ea83f90ac6159423d8e0522be378a65ec251061e0c4465e92cb04ae09fc6704cbda6da37041978cbd037614440fd8251036e0c3c188831304c64b2c1328257018e007467085e909b600c420e822f0fe2352c39887af0faa0fe42b1856508f637248af8dbc9b8f08dc0e541c9839236ce89b858c9a5708cc6a04d1f8a1e15020ddcd2b1a3e06ea6d6c0cb061e0c449b6826b0bf237ca691c27b0399347e1888313041646e210fc7e1043d344626985a083774e240dd8d1f09e213bc6884d1f9b8e13f469141bba71206ec6954d1ba6561d3c40f4d0d856a30e2611c505269d131e3c585ed0fd6188a0ddc1bb098e308c0948d232362343432a8d1a898f06ec61184c71a3d349e21291fa9a3f46c46d681289a13193c09444c78376308c6fb8d7b1ac235742638379006a14141888313039a1ce43c68343082218cc26a938c999f136c3174c23984636cc6848ccf23623432667c30f061a09c41378d27199e1a9c17e816f1a3d36ce18883131b6644541369379009a07d426a9196a6f336dc8d8c2071bad44566118da31bf30c3c18693329baf0c446e5c30d05a136ce61182751aa9361e01b807702e202626a4d287039906ee0dd8d5518470c3c18883130d9b099413184d5002e07d212bc30f0622372c9ae8d86837706ec6bd425580d6024a0ddcd051aba37dc01a81bb1bae4cbc10381f71b6609b43f887330dfa46c432a8df8837709546b293910376158c6a041bb84aa35940dd85ef04ae131e0fb932e84af00d46fb8311062601340fa84d32726072c39c878d1ac235b41bc8341077235d49bc8cb2837700d41948c2303760c3c397873b265e07dc3f881cb04da08cc3669117040e352212ac0350652308c0dd839707661584366825704aa1c0439784c70f1a1cec3f391150681308e18883130a1a4e32366c6cd061e1b5c18883132726134c2bc81f5002a089a12bc3b3006a37dc0e787390f1a0d041bc8d6084ab0c3c188825704aa308a9c9c30f062608cc1148d40a7230c3c189938f8aee020411753899a560c44189938909924e3602681f4a717158c3ea5389a6ce34ac1888313271201940f65389809a34aa9c3c56507394e1637c873103994e0e26983aca6930c3c188935c9bfb13b413b8dfc8f671ecc3ca516789e2459c3f84707826219b43834e03819209cc9a44dfd8bda4dca6fbc311062636c6294805903e936b66d68db11bfa193c6fb4db18caa19447014dad9b5a36c43268db6a2bf15ac8af5381870a0d229bfc01501314df62819212a6f701b439c870d01294de6240915ea6ef013c1b853758d5605c417f53738c9a108c311536f8a124dba9b8c39124554dbe21b90cca6db0c3c18880df0c0609aa9b5c56b0b314da6281838d26cf00ec1a65365861e0c4c9a55363861e0c4c5f0536181e247e4311535f82d6))) (q (q (ReplayFast.packedGroup 6 0x3364288850f1a6234e432a84bd098634f49d3932b23ea34cc208803527a5484e0cc818b01c60492697cd8d236a34ba69bc4af096234dc8da8dd09b4f143c28892129a6312bc2588da7236a34c2909d34d1a7132be25784b1195d46c610391c4a353048466c517b89b613342d05123806a3522703c4af09624f526dac0750455362e66c93b11aed36060698d6782d6432a6a8c6fb1b15350e25784b122bd34f621a932a9a4b1e7466c4d03851e099237cc4ad096201dc1d843e38daa1b0c25885df07c50d5e1bd83791b8906e60dc84eb27150cb613382ee812b0cb48d88357012a33421f8c42d266502561f88357065a35f4690939d1a06158c11a806b09d61be4689802f077234741be809499f715f429f4095a2461a0c04a44a585a61d2a1f9c61919410fc66928357865a35f42528d4306ae33ec1f983f1274637c21f9c4af096214442878d3c87e30fcc9ce8d5109e206d425684b107e2157c1d443f3a73a354401684f10e62072c0ff81211b690fc619787e10faa46a42f785eb05a636849e18e0686af33646a1856300d60cb49ce84a51aa200b46be84f1036a12b425893a307560ea46b7801509a6132c8bd8d630a1e0d5c1dc8d772426357a1abc32f095e12b42588b8717022e141f9835707e247da37cc4390df1350e196939d1a85354611b82311aa112968d8832d9aee33646839261005a35f427881b51ace360411b93dd076e158403693d7094a104421c843b06594f766e381ff27b949869ef84ad24c14f7e6be841108764ebc0168d5f1b0a35cc1be93d71ade13c432685eb23fe09ec9eec1211ab51d369528342812b12b425084a70822051c1a2874d01294f169e28786a75b1134640432d865a1cc439c878d275a370c6e68d330bd61f52252c4ad0e721cd438687e7012a16440a3868309494f6e27881ca9a7b37648da8d3ca73705bc256843b27354f662b6822ca7af10bc99553d58a22143c680cd01236a34529e9c37d23fd4f462fc843b18454f3e0d68ecf8dde0c6c8ab8ecea79b0e3c9e553bb895a10dc9dd53cb89620f92673c6a90c69334e25784b10a22143c66991b519cd4f269e4864f0c9a36ba9e4cdff0caa36e29e3c0a924ef06ac93b80c29a6712bc25885110a1e34cc8da8dba9a7312bc2588d39236a374a8fac4af096234fc8da8dda9bab01048fa4d3b895e12c4288850f1a7646d46ea53c58dfa14fa9e1c5f92783034c13453bf8a0a1a9c6a7425989fa0962672c5f919c94ef625684b122dd4eee35484a086bb011c28b835ca77317ac8fc9106a76f476c32f5395828e4e529dac04f22f54ece25784b1276534462648d10a767013c1c2836ca7631a94256843b09414ebe2839212a75b0ed41a253ab8a0e4ea61c79366a74f10cc99553a5868a49e412c53a3895e12b425883ab075200749d0c4db081d09ae135878ea73f10e4251539d895a12c4040857707614e6e35484a4a73317e413453978056032c197841b0dfe208a9cac683094d1be625684b107560ea400684cb238502b635984b8815702ac05686f8a7270b6c17d5391895e12b4965538d85b60be29c4c03524820d129c2c0f123f347e431253798332062c21c8124a43f02bc90f5375a69e12e2978c0af0b624bc29b9c50726cd4d4637685ab0352490e921831aa69f1fcc2e653138cda4c4c966431f8dda0c7a921d2430ef94d0e208841319864cae25784ad26554cce2fb914aa657035420452cb866e45d2930c6ab02de12928fdc27f039932be65f91b5195d46c625684b122fb15ac1d4515f809e0db2345c6e10d1545662b08ded89ea37b289dd1591c8544c67048eb3076a3aba88ac1bd041d444602c9260a20b0f841ee50fb8c264414843d1db0cb53816378913a9bf30b341544de1819217b413b80f122fa09726d1d2a50a81367e1be84ef1b3b19540fe85429b3313b49b941dd808e07726cac2370ff9364628e836e9b1f0b6c88b4d8b800a0d7a6a9c673091d353e2b685a09a8b15ac1d64d2b8c3e160c29f4cfd8c9a14fa67cc22b09a607c267bc577075d33ce1e1839c99df128409c84aa99d712842558ce98272125a672c2db04d1338625084a319b70bd4134439d80da15841ce4cd58ac608d48d44cc9851e07ca1cec3b70739331614782668f6b09ac3da4cb9a1f644ba658c10b08b932ae3249086984b132c26483cd06de2ec600a83ac96af013c1b94259806a073a10dccc9061e0c340b7915e842f12048e44215841a04920ebcd5d03ae341412b8217042a104412c8bb10e72466c01a830f061a335c70282f8842b13f401a8b57042a46c410d4215984a2ec410a8d54976313f401a8ce103750856064803504292d5e20881bb196a32ac65c80c904e6353a10bccb31a0a35740eb8257042e37e42248219861e0c349ba4217a6ca13f401a8329082206ec0db81970da6085c12c821919b6335467c8cfd0466158c2f681cf0e621ce43ea878d0a1a145c1a2834319ca0ecc1ba8ceb19d201dc1e683ab25be0daa10cc21704b24d942088b571afe4d9427e8035043234ac0e74b5784b213f401a8411037606dc6a28d9f1b4608cc3fe8d530e7236543c6834506860ecc6ce8d911b1e12048b78d99079a0ddc6c542599762336c13f8da2842f46c410b821b99ee09cc6ce421789fa00d410b8739233633dc89880c91b39085e188830d039a07dc16842158822) (ReplayFast.packedGroup 6 0x78c6fc53b38c7a197a9d8c38b009e36429d3d1db09754e965588583154d3cae5b58b6f0b062d9a70dce1b1e560edc70b4e1b87720ecc70d53a38c3a18645d14e97a11e42b41da8e96a73f01d404d538b81ae099a9afcaad160e162c58e4d2784ee349a9a1c04f06dd09763ab825c9b47368c1a0533f848208a299ec13301c1072627b81c8997300b465c52fb8d924bea815c1a9205514c601a85309a9313bc6a441d984ea076287dc6dd21f545661d991589c0700c47014d1b8b5a346a997d30520250efe37683be8ccf06a4333417788da05da8a8d32f22a1451e13b9146a203036c8804dab835636aa6c5c4fd1b15371e0168dc69ac700c46b143e389de0f8a69bc2771a6d38161878e049b2b06d46ca4d9f8a22367a397c4f50e5d434605a90d0a4e302bc93852538262494a8b0c30b22c14ce627e9338a65708d49954de3885a378a882c6f522d534e62088d389bf304246fc48238b6e4412194c32910451ff60da87fca66310d499850db895a436a99cc03506814cce17d8303026e0bba365c41d0d954cae035931f8ac60872964c481075d4ace2de8226a4f705bc0805261819e0402909c649259147fe28c851b0db546d62819338a353140c87c50fb88e643ea145c63d051545d603a807121d51eae25c87ab079545be09c84928c0b1b3c364860523bd45b626b84cf0aa50db602b836c830b06340c28172876315bc1d8514b8a420dba819c053033d0f1e05483c6a0570c5c8b6881e9dc703246c04ec59d8a09cc13f902a9d8b3b5413a8ec49d933b8c819827f1d913b8e13a82731dc5433e8e090cf03e544060c9819121db3c8c13450cd837a0ccc29480a0934311b44d04dfb87de3b626f4c2530505377e2bb8081093a0eba6d7c5bb09cd36ae05392e323dd0c163778304891301fc24483ae9b1700d49d24d6f80ea08b26abc6c10d921ab269ec4ad256534e620b8423084237349998dc29a6b04bc6534d21834e052a654c1ab180d329e0d3814c93431b9c73946f9893e05ca365c03104fe4ee2329c27f04ee342a1f1c379241d010e021824b8a124eec9d48de88087334c1958533095a12c429683571abe13bc021809519b2362c69e824b07c6331c68e8dfb1bde366c0da80350bde194c3ea878506820ecc8b78dde8ca7157c2b086f91bbd0f8e125852d0086336469e80951abe13bc669835707c632dc6618cad268617bc066844d006a37221f1c24b008633641f181210d86062c8b5935e87eb11349a243e38d96064c177816b25590d6e952931e8497334c1a9852d008633646c58d3d1a5a40f4147824b072a1b5436184b10a5a177c1f3424b86ae092c6f3852d07c5092e29683e3095e36ac32a8c81089a3792021c0431a6a357c2778cd306ae092c6cd80c923a609cc68e424b9a5a357c69a8cd306ae13bc9c88def1a3a032c8e98279049636ba0c0c0cb0192365a055c0c904e6474a022c2cb0249010e6af8d3519a60d5c277803306861e2c3df878f0e421e143d786fb0a6602ac1f8835b06be11e400280450086194c07681a709721f1c6b783f5025e329c0c0435b81560fc4669844d1add02ae6af8d3519a60d5c27780e3033212bc0c584ad024a02ac19b9175219a031c8e98d571a4102ae6968d351abe00cc669835709de0d0c3c787210f161efc3c287af0df6038c1958533095e11046b7844d01960d6c1af83f507ee268405580450bde092c6548d38961b11b458650cd895e12b4703c5f7081d37060328c809b4f17e43174d81806244040e64d6384f207326abc2731aad34ee37393089a730dec07691ab0ca604bc0d381810f8e12e269bc0c90bda43b46fe480f836a1ff48c0880e84970134103828f19921354132828f0db206741254d09851e332426a8d089a6b34d469b8d391b9a108c6e24d39884a10846ff4d379a6e34d420893331b8610846f74d379a6a106c20b8dc49a6b34d420884cd229600ec1a5838f1bce105c6f24d3588220d241c78de70846105c6f293331bd5340625784b11a0134c606981009a5f14248664d25851e0b42669ccd31ac53426132824b85b6092a669c4b1095e46d46964caf84fa34223adc03721cd14d620e86228a671434288850f276a14cc66c8535195e34bc0908d308a6b1434288850f276a14cc66c8cd31a6214d43ad91f5087634ea669d3b51a4914ce288850f0a66143469a8e0704e609e46578cd31a6134be299826d1c0d32be25784b11a5d1d6e299850f0a2214b404a8cd9195e381c1368d811b1914d6299827b1c0d14ce28785110eb634e2298c4bd098614c48ff83430a6649ea298c4bd098614c429a933e9a674cf40e64d259a6a334e103804d19911d6e288850f0eb6369c8fa475ba4c2143c28884bd095e12b43ad8d371a7a4ccc21885f719a634cc207837d1b811d6e8d492612426143c28884c30a1a4ecc69a91b1040e013466482851b1a381c066825b0eb6466c692803101e146a6699837d24c2484c8d484bd0196474a930c50f0a22104499591f52666498469b84131a654cae2878511082a108c69b8d3b27ae3362930c4110a1e144429693331a6e105c04a8d3b26de32ba909c50f0a2214b469c9213012a32bc9308d372656104c20a8d3b1a664dbc8fa532b8a22143c698852d2426381c0ff8cd9012a32bc69c84bd095a35246998d3b02da4e7a6a4c03506fa3522930d2131c0e)) (q (ReplayFast.packedGroup 6 0x47de02391f684b3096427e8035250d536e27c8f489eef08cc7bb54d98196106c8e954d784b249e499c54d589f6405aa69c4f509de3d1a845c4f109ee13f484554d18a4607c2a67c511299b07ec8b34bfd97fa13ec27e8fd2a99717b431254c984663aa2a63cf8104664022a62d00b084a3ae2a61cfd31f96108c75754c18bd61892a5fcff704663dfa28cc5190aaf13fc2ab54bd8dd64dd2a5dcb0108da2bfaa31c47728c53e761188f9c8f3307043cc54b9806610948db4bb38c062ecaa5bc4f522ed52d678382371c7d52cea5994b51fb60ddc7e754b586f60df47e254b39fae3f2c1bc9006a9633c3c7c28233202552be7bd82331e013df678182331ef952b67e48fd506f23fd2a55c6eb269d52a6a168537269d529e76c84191da134860978d20a94b1bb418d425589fa0952a51ce450c9e3922a50c6ed0b951fce3f985c8a93f3eec803864f20151d1e375874682a308c40a8549d81be1112a4dc669025e11f2a4cd2df094d51d609e9474a92f100425554958a0a369aa23c661288d50163739404a74f1b9c23693a71341524e0c68195010643720bdc28b02f60b5a9ffc4990d592f6e0d58bdaa58b184c23992c4a43b48748d94bdb811a2f6a65eccbd27fd5226131801d2911524602381dea913098c00b94888ecf1d4c3b3548f8c2a1b740d482bd103632f4739548d97e60acc617548b8fee1a123ccc799004d5176107805b03e9481636b86d528ba48140fa53bb8dce18ec23693baa91302ec3cc52e386c2484a5d9c0df08192e9615e82b71749287697184b494330abc5d94a0b941628645134a0b943a0af415b8a0a943b28740945487a8ce118a3d5c6e10f55521630a86191475520e0d593d2a7cf1ba49f354818026008404c4a1b8c76286aa3fc0d5087d51f68c493c308814dfe008801f0131393e005937e8f331b5c36a80d71c9d0dfe3cc837ea8f714dc22954798a420dcaa3ad475092d51de2fc8266a8eb125420184aaa8bb0154a2e54458a420daa3afc75f0ef14c36a22930ca8b317e4a2c4981930211dc236897c98670af46194981935e11ac4c0547389fe512aa2ec6d70d921b54360945ca8e30bbc17e546f8ade0eb2a36c6d70daa51ae0398071033d50a636b86d50482090ca1451258dae1b54a2a8c7f224951a606d82dd04c5519e029836ea8cb094c95d546388d62c52a30c07d033d50ae3f9942aa8bf14849a1545da38207d23aec4730eb9516e22084490bee18baa2cd2b10889515e0df81c112d6321449d42018cd204bc10054558ae208a2604c5850b0e302296cc1bf037a070496c4b5796ae0e52a29c1d30519171615e93ce854b135426d85c48403052c10091b282230a9c152811103e151462a885e08813127c2045193825a464aa27c1bd03820a9232ed1db0cb9513628c8554a89714642a954498ace16726d7c5bf1b5d119e2338b7716fa11a45ba4e0f8c3203a40468e0ea88f139ca22c3370666116a958c1c1066e180c27342c985924ac40f18802a88723ac47684e6a8830af454e4f1b84ee3c6a23ac47708d62e62233c47508de119c5c94475971a11d45cc543f8a6e14f4556543d8bee18ca358c389250519861fe91a48cbb1984358865ca8771aa431854398dc212ca843c0bb033d271e30a86e7287120160d389c68ebb1b9c30c90868503094c31e8281100a1d740bd943a900b0a043ae875f0ee2201416b86af0cb150ee3b1828aa87312cc3e587c9100e1fdc32d86b523654c26048930898ff01e41154bff990e31fc30c8bfea86f326c30c8c088f4f494c3d3927086ab02bc0818354a53f187409442d58cd60b521e5d29f0d110d561aa863f0795421e84384b2a86b1274931543385b608a2a18c3e50bc14f9697184b8a6271b9c25d51e5811a297278fc01d002e02ea78cc1150555114608184508b7b4f942de430986124c4a764d1e509713a963738b1a88a73b2475284531e913b167628f391d4209dc78c445384ee09fc78f43cb88a60f2a858c477216150be24a848f027a46f2a16c6eb097550ae37584b29d4b3b247525429a7de067a81ac0350689393e06d819e9c9b40d47298e4d0766393aa13c14302761032a12c1150551508e01a81cca8431b041d04255806a09520eec51703b9507e0b88d56a803036ca00470b834a206a12ad2412671054601682550e16072a0a7c14f02ea05428f3c0e923cd50760468aa6a83709fc2128d8a8e4b1b843925419885e4d4aa0bc36f016a091a50cca1905662832a0ac1710605504e02a81f2a823046c0cf4e9984ee3a62a07c077013550368c482aa9e6b04d409f83009c473cbc71183b51e69502e646858519214f4e37393d298f316142c38c78992732642368c92990b050c1774c75990a162c63a540980b207c29f8c05527e1501e2c2858716154f9605893e4a80b185484384ba87e718541f953ef831e4fbc1235403828604e4180540185ba09a29ffc6dd0c2a196a9fec58f033d4fae9f58b5d055e2db29fdc2db1add4fe613b8ee6a7ef05ac04e53f5859e156a9f9d11f10294fc614a81f2a23b01cc88e47998f3212ea9f7c2e100fa16f29f6c2e104594fae15982bd169d4fa65a68583167d4f9e0d693d2a7cb01d412353e385e609a2767c1ad08ee3b3a9f0c49f01394f7e2e183e6972b2d0c5ca861517254f760b8809ca7ab036420753d388ee4eee9db84baa773) (q (ReplayFast.packedGroup 6 0x5e628491c2818b00e42f740bf817e05e406244b78c2216043424429896e10a43db87c88dc71b8c097872aaaeb02a4993447f89724a3c23f552187663f32113c2771e2504461138229003a044211dc5a504751fce3f991eea8c3089c03c9460a86f0b048e5534f8dd64d3c6db51918dd646446db411189a6136c134811092bb548494f943684b725844ae8026819b033412d55738ad60ebaab8c4df09a21682ab7c1bf1f0e235aab6c1950249409616881249da73a7c81282731da5536e27794daaad7035422f53038b0e162c6504ca5a6062e7c2c58ca4aad3134c2658554aacf135c2678554aa07136426885549f2706fca8143838a0614741c185589cc7477c2ef4e179c2e3e4c79782311cc5547e1e693b09b6713dc6d98dc6a3ef2d4c5b382b71715455e2888540a203042418886db05560bac88043558b620d522c8c5630b2134ce0db91f690270e4c1f246d589f634cca6046878daa1b0ca8f85de82f70acc129866b0dba18540bd88130d0d44ae167912a8ec71bd42ef417b8ec61dc40bd47c39b6e455ca5247bb8f861eeaab2c3130b821b6aab1c1a720ed558628e836aaabf00e4080555182825542a9ec0372a79557626d8634aab701ec1d65559827206bc0b943a38cee139c1d18494aaaf0d8441151af8d821afc8d7555586c24aac36783d8aaa701048e15551827a009aa25c5b72895553e28e9376aa9b063c24b4e2f8ce6125a33dc1431c5d19de33b867b09cd552e2db8796869f01041a7554980fe0ebaaa3c51b0c82139aaa2c6f10bc50d46215803b06a14d6601f9358aa87134c2ce47e38f7e1f8a691c1ff1a4555060b6953e842f10bc10b553f806e4d623dac0310f6954f603b8026aa771efc3ca553980e201dc3cb553788224a72a9ac1ff1ac517be06a802684b717bc12d52818dda4a0267bc08119ed54be02c952e83b7003c0ed4ec38022007c04d4e9f9d3e09fc13a8ec2aa6754c44f98091138954c6046808f14a9479604791e4aa5f14a41b74b7f96fe2cf430a8b7ca5ab19142304f1785c64b5274fce9f04ee3c5aa8ec5b921e65474124552d89a6132c2ac552b9e4609925ffcbff253e2fdc30a8c7ca68313ec9a04919923226a44df86191251246694f89a70c2a24629fed3fd21e54a7e309929eaa53164c05883acaa4f403c7f383b71c8554962ff85fb0db5548e32086db0bfe118aa90cc9118021854647551f8a0e0d32058c0b121d55476058822ca8cf364428e946700b243caa8dc5b922ea4a22a8cc1712279545e2fa85f30db554561be900aaa27068c045814caa2319d41775233815e48ca40fc5b103a6207a923c1a9248d5036324940ca35f0d848d7819507b9491e92380c29b6f1bac98a49a18dce0af46db89a0874b0e941ef51618a721b9405391630e9e4582a5dc3892459195e37293150f961f3440387ef0cae3bc635c85cc9d333a6477851f989f21f142f691f8a50316b40539280a147428ca5d81ff03fa3b92a22c36b288a543e29286daaa1b47fc2a9550b8a0e0d3aa84c0fb01ee0c4c83c819f026a2852a7ecb6516fa2dec55289fb29fa2dcaa83d04f004e41e4026824caa0b14dc5685503837a093aa61c0110032019a57fcaff1605381e2248e0708810c760d4831ca1ff491c06040eba1fe03aa779cef3298a530aa80c4d528cd53fe7e69011084a3aeaa7ec53926a12bfe57f8ac4a91f019c024804f07b9428e7df90a31dfd2bfe57f8b0113be523c577405386e2014c3cb54fb9f9a3ff420d8ebaa9f301041a554f78d921af42ef54a98dca52a2a06c1152426440c61b940ca9eb1b2435e85e2a5eb0424155525584261bb42d69255047605e40be92f4a4ab1d4484e87730eee0b640ba9254a9e7487c92487750ea903d62a5854f0141010e0218d7c81df00ec033400181ea000407754d389fe134c2aa53758dd6069c9ba4e7f883639fa120c24129cd52de2128258a8e739141188f84a86b3f3c72283b51fd11b2e27d86caa49706b4925542589fa534aa04c57b296d4cfe2e89472a49f16c49274f378ae24cfa6e3c4f71b8d39f633994348cc319043304c818c92509261bc52928111c7e065871e95b739f479b846519010ad656d82b529e6317215ac2b5058230daa79c2b9185152aea55942ca9773d7c0fc8f0ea8c7518ca5d514b87a2452a28cc5d10a31428e0fd8f509edf3f047d883b91c6d39468268e51077240da742d07f1d0a0ed48514ee983fa07fc7744f299ede07ec7944f6b9ed641640fd8f24a1af527c328865520293e1e86b94a11f0e08c47234f9783f63d8279bc4731cfb31f42368c7a838f071c7cb8e7d04623cda779d4c31c57107c2108ec09c2f385c11b82351de5385e71582331c2d53c610187430ef553be2b783a89f3b08c412c4e939e8e3e7474954ed9e0e09647e454eb9e16401c0fd8f5aa9d313fc2ce54e39e163e048058eb91c82538c7f243d78a420f5c9a154e7809a5342a72c4f9006610948fe86269c4f39140fd8e26a9c708c4407523b9e0e3fd40fd8f569f2f071c7cb4add856e2b727c6c52303dd3bde375923b0b951fd63fa94a49c3b15842b18f8c838f387411981c69c3b387411a8ef6a9c30c145b254df860a2bba56dcb0915e20adc56d54a1a1ae08cc7c34cb9819232e29c3d3cf15451fd63fa94a080df01bc9c354dd882e42e276cc423082a3b62943c5072891) (ReplayFast.packedGroup 6 0xbcc1169236878b1bcc26e83c505e61aac34243c58de6008426e8335066e0bcc34b822d0c1a553491b43098612008426e8013106e025c1e2822d1f0e1aac18043c5878a1f24184882f05e64b4c43443c5861220bc41b8337066a19ec42e812f20d6329c048884e86130c2443282f705e21acc434432785e25472184c865107a0ccc19b8cab10b218ec23686e7059220cc15f95ab10c214e49db84b2840302b419383c92b56210410088650c7a1b9cadc885309c2009419983350b5e21749f182f3107a21141298309204e0f14814420190d221942708025099e0cd419b86b30cf60bc442e882f107a099c31781a70c2a08047a2827320611ace420884502f620f21e4c3c90d660194ab346b390ca0f2443086b30a72019441946b390ca1accad888588d6711b485d43c9ab7221948b68861109a14dc1f490b0864f02b419382f70d660f223d0c5a10d091e7e2c389928d6713842678331066e18bc21f43c985ee0f22342d201041254721e4c4e1099e18b401084dd0662004c19a809b0b42510406e8993131e184c8084327815a00840098099064d0ef67a28f1d04e23c921ddcfa9202209d4786432787920c9cadc83bb0a2616bc34283e7077a023473c46858de61a54179860d804a006c01084dd09ae5474116814503e648dc0c3819d032a45ac14b91828b5f0cd419b8d528a27133c26e85a087930cc419a80dd07770c9c44488af11b24ba40e18914864f56e41988335064e0eec267802109ba16742d082f3045a547491b8187040e44121e3c91510f6247409495311a750eee06e898d0b721bd440492010aa20f92193c32707750ef619a888d11124c6444a43bb8b8e133c26e859d06620cd406e8993067b1bcc1d043278b8e56e426784dd06620cd4341859b01ba23644c28889015216ac3d440ad909256e44b2896109c2133c1988333066a0cdc0d595c30f4225b433d893d015a0c9c4bc86e10cd612e43e4906b0fee0cf41e289750776221424d89670c5a184c34283b320d10eee0469202867b21240d5832712f21b8425c87c7066e0cd43d0896d0cf624f49948975066656f2193c3370f4225b442481ab2b7225944b080a921b6221404689750dce4f92056c7a112da570c42481ab2b7225944b080a90042004c19a8337015a0c9c1de833d0d661b841e489790f4a436c24c87c70132259c25a84131cdd0cf642495b912ca02a40d593e5064f56e44b28849015225840d595c3015a1e844b6923910560cc419a8337010a02344428e7d093633a44bc89670cc61af437084b90f8e1f243d287f7078e0f2428985af064e15ecae28e58864f171c1938335066e0eec342833b067a1064309860d0faa428484b87df0bb214fc84f40ad8f3e1e8c3d287cd015a0f223d0d5b912ca25841cc8849035602a4ae384b90f8e1f243d287c10f420f2492988d3185a1adc49e897922ca0bd444255c78dce25d2ae2c8132401570eadc896512c2008400983352b82026495f896d07323f9a4b4c46d2b6225a2ae0c331066a44eaadfc47712e94a5e04693e4a473258442495b912ca25c4198833507ce1bac91c857b252d52a623b94a8ab7b18e431d928312d156e62e195b8ab7719ec4b655b986660cd405c83deab6f0cc419b95b2ab6b0ccc19a85b707bd56ce85a907f083242faad8c333066e32c2ad7c21324ad0f662db83d8a57f04e495f544186620cd406e8986a4af4a3492b921ea1d302e4874414b825a069c373846d23b21f2c3e387c9100e1dc48359155029609bc739c2771ce54bf65519441155d388e0d792fc9c37386c71155ad806e48b2ad5c1b30dea56a6165916aa93311dc2388c64a807444495e915e8d3f1a7c34986da8d03526425542e5a8060b9434055a788ee1712ad2c2a92b4714943249376ab430b2c8ee5563825a0244ab1559fa21e05caacec6bf22f10dfe375853708ee0dfa573cae702f62c0a95ac1a71d9149060d3926a96172c145858ac7256a292a74fc5b728bd1e5674f87948acf159c2b486daa10f51ac8434ec789fa4902751cedd1d4609d4763559b8d7e45aaaccc4731595333e2658cceab2f33ecacac0df220541161d99044ab27019461b558184f2108489154258bee1032845c0b32b013cbe84594251e5e13ac7965241806a49041a15591835e5424092558f830e04928fed2bd0b2540fe2398465162940e681c8415207d439e0b890e68c4b47f4312558d8956129cac5c481088951d6a3a84a6ab0715b4ac1558988da315aac3d1750135561635f86cf0bc91c7e20b871eab074f641148079049956061d38796a24713f489154798b6e51e2abfcff91fe2107c7e4447d825e11f2abec56d1add483615c8bd4a3cb06ac9894f198de24802769c10928253676906800099f7192478c47d7871e019a3d8cfaf04e63b023caced31e611e4e2888d9c8c3f47944fd44878ae6121c1d7435f99ee48d41d54007889a143c195864d082a17ac3d88007000a0d7c3ca86fb0f261fac3ef87d719f6187aabdc43929f134ae61283cd069a002c006938306dd1ec62f5850f09e6113432683f70f621ebc37e87f91a5555e61c6922aaaef078c126528f812e071a23ec1a7230a4a3c23e555d899655728d0d1a10c5d4d8621b943aa4fb1204998426b806609aa3dbc4d5099a1562308c4af24f917be22492c9088916062f580cb26c104f609e84030921))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc2ef493d89ae1712223c49f088d24de0d689a08b5f12642d7425b86660cdc31d825a92533de477f82331f81247e0d59190923b0af48e5491b9ef23bfc1188e3691e3566c8bc47279176133c270862f23a2006c0d9802109ba02b411584cf0e4e0484882859a9177135c8e6489b89ae221212dc63d04b51c9e26b88b111091666a4587c889af56c4478859909ae13842678331066e119423689a71302226c21f844101c604a431785af1366348483587790e4e472c15d806511751c9e393876500361bcc1d08911803602b448384e1004a22ec76b88fb126e042416593e3054523ee158945291e3166444888fb1346069c19b84d706621104071843f09c2133c4d7862f0dce16bc4d5812f1d9123668648ed1082e41ea2ccc8d90b32244246cc4d7112b0cc419b889491973ec47da83b31f81135e465948109ad232e0b884d68d6740e420f841320a906360c681248b33119423689a689af1acc22589810d6623c446c84cf09ba135c355859889af1acc236846511e20cc419984d7072a0f8448d81a7134e266c43280a9011a4f9446586e1073226fc24c89b292371acc47888d908da11942bd89a710ca226c0d5849f093626fc83889b289af1acc23688f111b2138426784dd09ae1764432891b011e510a48dc333066e39dc2268e6891e31acc236898e91b30cc4199833711e2247446c83b7123e396a478c333066e246c47883b51d061134735491f889a395a46cc33106660cd419b88d8923b0ee41d988ca92370cc4199833720fa113483348cb86660cd419b8e67089a39ba359d5b112221384267891b135e1acc448816f11951ace4d886dd066a0cdc359867b129626240968bdb10b1246e19883370d52127c24c8445112226ac07181a7025e3b2437389ae9223268c47dc473135d1c563e680a90e2923c61998335066e4284226909091bb02b448048d9a0da113483248d3811a36aa10fc06d076a00b427e82310aca0d1410f8784919718bc8e8472b81161caa3acc7591e1522c6a638f0a8eb33e041188e408327064c36d473f89fa508a066c287019a1d6439f8706915f56c44c4489989fa4e22442c0212512221244ac0fd088122360d58a1c910b236426784dd06620cd4742885310fb1aac2d0482b86620cd4415908290a73a24429906f076e3972439c101078921ae884848e90a70ecc1dc8e70909b15841d9858c90930ed4720483789fa072a415ce8b076a429a3cfc2bd12351d1e7e583b31fc91c1e28b9490878b0cc419b8ecd21063b7420d90b684b724e465589b0840315eca5040bd8116307200dc82b003625c442480ad11f602f46d588490f3e25e419b825b12da436c100425b9092096c23d80ad11f6006c4b888490f3e25e44b084a30e0e0bd449e425b8f3e25e424f820192c2023444240bd909206ac05688fb003625c42d682010af61d1c4b489748037009400d80210026096c3cf8979015a23ec42480a7106e06ac42689652b6a0f141f0818f12b256fc25a87cd0b4621844298967093e221404680bc90c30cd419b8e2e90a71e7c4bc833b0d52104425184e1004a0cc40b78ce10f2a2442426c849035602b447d8335066e234c0478c1d24ae1c4410987a5127a49c4add4837ab8220ae010801301351e7e3708849035612e43e685a3015a436447d468583564f921e2c333066a0f62193c881113e05ec43e430985b61ea2100c331066a03744b040ad815a0804342879f064e0f14184891f2b72133c26e82f71252231c2cd858507ce3fda184c30905ee23c4476817b05e2233a184c4cf002656e401084dd06120bd411683e70b3a026c0e34309861256e426784dd0b3600841988013066a0f9c04d8e59131a46744c947a1835646321e2c3272b7221ec2708285004a099c00d84d7078a07cc43582b10f42428c7db839307d11e8644c886b10f6226cab387a10a721aa4404c12108a51e8644f886b113221ec27084cf1136559c31785390c2a40521e2c2cf10f6008426e8013078a227c17986ab045a21cc272c0971f0d0f1619b81b322d61afc44d82b3138e11b48d28890864f0a1419383c5243621aa1e2c6f5099e13740d882f705e24414a8e87a109c90c9e00d84dd09ae07dc0f983270036135c0fb81f321e621ec0c39105055a065444d8809138e0f1444f480986660cdc236845d11211f7e37287de8f3f1a14056879f04011f7e05485ab0a7248a23cfc4cf004213743ef8809105605c4178822d0f3e20da420c29703e520de16588ca905706c426784dd220a166c415483383563bda415c4e1004a008426e817105e208b41348f870f52232a404c333066e21f443d81b319560b241659105112221ac44c889f099e1374199833710e6166c0e185851e663cec2268f3c8fbf1bcc17b887d036656a23cfc5a11f0d1a1605682010d0a1e7a3d4c1b305960424acd82a68f470b2c08492ce8f3f0c243cf87a3011a23623d1d5b911ba4b9c478479f861256e43cf81470042004c04b87a311624ba40e189168f47022c26784dd06620cd471e8e3925ce264c2d083b31c8d1e7e90d83090116051c0108013012e56e426784dd0b361e8c72385850f3d1e8e045899925ce26f2359c147094d1a160568201028e0f14adc81470042004c04b84dd06620cd417986ab045a0f9c72c928f11b118369128d3487931bcc8e743c5804213741e29105030e) (ReplayFast.packedGroup 6 0x754479851311ee0b2c16788f51146094c2d781c3117d16be0e081211d39075648288f30c2e182c28988f7105207040de81bf01c6039413f80e704ee09f474c8ee71e2a0b2c16788bf11ea07544514599920a1854479451385e20bcc45f81bf26fe55c47c3433182860cc2270c6e9248d12d629c84b48037006c98b44dd8dce4eca26bc9ed08da279a267c51f0416471225ac1ad0b5602f2259c077223112a62e985db2a2d12462398b0c891f144427881fb0a85114627e84ef1e1d0f1e01983c687df07ec70143cb8066032c1e3c6ff06850f161828be4866f1bbc923433584ea4d02199c41f082a41ea198c1c1037e19fc1774307834e4a5a0bbc497092219cc255414d8026065405980b7018a04920a4ce3d1f8e0ee47f540bd8dda490a056c4f90685027e31f8450804b022c1098e2880431dac399401ba1be1e0a009c013013e009400d82f5127d004e0128889004a006c25a80bd00420cc40098335066e24fc4c3814d109e026433d86e7025e128c056808b1cbe39fc0a440ad829a04bc01280bd015a261a0a6c02500360cd419b893f0cf6262a04fc025017a261c04f84e1099e02f43168025096a264c4c58613029a0fbc457414d89ae0cdc85b409f804a006c19a83370cf624fa012c02502ee027c01284cf09c202f4319814c82ef0cc419a8fc6829b0cd419b8fe3066a10647f6414b8dce12ca012c02502960cdc19a867b0036436c44081a710c2049c25a86e709ae12cc3e4906b066e0cd433d8881119e02440a6414b896a006c19b8335004a19ec04f80bd09c2133c31689550c2605da012c025013e02f426b84e1099e052c31684a12b6d052e26b80bd00420cc400983350296026c17a84a31d09052e2d795b50146006c0a58844804b006c05e83071286265401284a305ea1282012c4b50dce027c05e84d709c2133c19880250c5a267c3098669078a4222012c01b1286027c25a80bd09c20094267833100260cdc31989170c320bd408091d6860f0e6425a86e709ae12cc3e685a310ba239c047928c8297135c0a5888484b7403ca908fe6815b12d48f388c6813f12d405686e9017a0cdc19a801b128e19ec4d288df013e223c097872b10a9027e05e809f1352006c17a8946815b02f425a84d7015a23fc42a879f11bd027e05e801b128e1a0c19b83350cf6128427084cf017a1a0c31689190665006e18380bd013e006c25a825b0dba138426783c70c5a2464447833106660f2c2478513211d123e19883350af605c419343cb8cd6135c19a83c5079605c473a43cb866a144c85643c587661664a1c4333899e13741988335215642241d985a1218d0c9e74b8e7520e60edc732417789ae05dcadb430789c2133c05e83c70c5a135cadb801b04b612d430984e1099e02f41e3862d02ef12ac26b83071055006e12d809f078e0b4c25a80bd09c200940bb888f078a006c134887b0f520c9a0bbc48f257e096c05e84b506660cdc4c3898b02ee262465583ca891f0cd419b80bd078e128467484b504b6261c1e2801b004a1e8c25a825b079724c40bd8914878b19ac0d692c484b70f1c1998337091e32ac4d884b5017a26a412d8177136d0c1e0b683c484b70f1c04f889f066e123c1e584b504b60c1c26b833519d212a4363899f0dce12cc3e387d30fb21e042d8890b015a4ee4a1b88bc891f0f1c49c809f113e0f2c25a825b060e135c37384a9133e12cc3e387d30fb21e042d8848f121512a61e38993096a135cadc890b10d21e7c442448f815a0adc8e543cb866a0cdc331866d19d226da04fc09f096a1b74335812d09ae069c1e590770af60214393409f878e051c05e809f0952138426780bd0c5a135cadb89a8813f051c1e380bd00420cc400983350956123c331883d0a26027c06e483d896a02f44c98987034e4b12393c0bd078e051c25584b506620cd4a2080dd034e4b144c943c7878e0cdc86d8727017a223c00984d709c20094267863310e51c9e25a84d70e4e20f437381a723b21f248359193122920f625a86e70e4e00841e38013066e436c04c8861024e12d405e84e1004a133c319810110b2479c41e485989ae383cab188c68e4f0f1c4308127096a02f44c388550dce2f6a1e3c4b5017a1b9c45d801b0e4e12d405e84d709c20094267833100260cdc17b84a30c6604048eb8619078e20f23cfc1ab23ca023c948472789ae261c46f956305ee223a228c3ef08a112d6432889b131e135c0d584b50f9a168c0478c1d120e56e4946899a891f0cd419b849719de123a0a5c08f111902f605e88651176006c05e80ad120e135c0a5921b1372247c476414b817a22ec0568907014e1c9c0d581292b6226bc488925b0ed102f626b814b2b6202f442c80650356479445a87cd0fa6168c3c080c3286e029c46e40bdab62052c39384d712fa21640d591e50f9a168c05e879f1d9d02f6056801b12020bdc47180bd112121de15b8ece905f14f415c94828b5f135c267802109ba0cc419a859d2512214a0a5c4d70dce052c98a87d30f021f342d1889b0e4e16bc43b882f05ee4bbc00d48778356022c60e887725de02b243bc4d711fa4c24481482f89ae1b9c0a593150f9a168c0d5889b10f6222449e808f015a307443b414b91361b9c39385af09ae21740a5849f105e4c24427414b8e4e16bc42e84d7107a2254417814b0b8a2114179801a9297)) (q (ReplayFast.packedGroup 6 0x754053830b025e05d446688db104e0bcc2d888ef11864b4c37090710cd21eac96187c708fe4ad42b087d90c3603920bac1ab03aa022c3068c1c81cf009409581d5061620b442888251086069c05785b10662216c097883511d20bcc433883b25a61b8483886690f564b0c3e3847f256a16242bf87d901cb183c451839b01ce039428a8d32804b009409581d5105a214441a81a7025a084c90f87550ea21f3c3b987bd0d5e12e2012c01f0256004404b889702ea07540df888b004a236a0bac2d305f207540ba886f05aa1d54919921b1142074c26fc6ff11910b5638b8829251905d60ea821324ae022c3dd412b83aa04ac17882f702ea219c4778953133a084c92b808f132105d609582f1003e075411c8019017605d417b82f103620c340e081bd05aa250426f894919f624ac35d86170c7a254235dc669129a04e43b744df85e20bdc16a894109c6008c00f84df08961aec30b86630cd225341d6926319d2126c8de46bb8c76254230bc1d50b621b840d5830b0fb21c448d142d5835619ac16a88db24da260a16ac66b0dc2075418581c1037a16c416a87550fb6487c109861711c233ec395461789c6134426f84d90c76510a16ac1ab0ed505d60ea830b038206f44288835108620ec2d886e10cd6084c90f87550ea21d4c3e787750ee61aec92782d50f7a094c0ba883f097633ec30b412b825623a69268846825723a449881d512c625dc17a893b11a2084ca79921f072e1d4473e8773025625aa498c93103a923a60ea88e9126324c497748e992c61b8438ac1ab0e2a12e2395c8ef0e56232244bc85f1272225c0ea8997127a26ec926896f05e223a44a78213243e1d543e78ca8927b075417b82f512de253c47492ef04264bc249cc85f132e24e44dd893d249a25ba49ec1d505e623a44a7808b2b5d24e6973808b11d10c7618e89318efe1c5c3c1491f84f604a218cc3191085246602b9032922f18a4200843e922b23540b9491191ee05ca486c0810aee08aa485c0b7004d24260d592c4864b0bbc0cf823f064911fe09781a708fd16be21a93568a8f00fc04d43f981960fe21aacba717c62f9c5ea835517d5151621791be897b151c25e85448a431484a87409f8b5e027a483c2bd197a206a009c0132b21241600992c0818b004c0624903802654f21d1c013074519de00986769203004caa348ff8026398a47ec0132aa123e6009950691ef004c94240f5802603d247ac0132a111e66009879891e7004ca4948ed802636ba302c0130c09239e009932491c7004c50a48df80264b8246ec0132359235e00992fa91ab004c95048cf80264862463c013228922f600991f29177004c8ef48b58026456a050c01301410436009810c89cf004c86e41138026044a013c013004d0d7e00984e68163164c1af94ef016120e612e8839037a428c78994eb084622d212ec25d066922d60908e9a866b06f48518335024222d219ac1bd21460484753425d837a53ac452883903aa070412e81d3066a07047878efd1a6e3c4a19ac03103f63eac8a3901484bb07540e081bd037e3b947af8f4f1e9a3d8c01885ed019237f432683350ff2084c12e48a581c620e40e088a508a607ec113c2271df920e60de90a303ee07540df88af0d3a1a9ca7588bb1dde3b940e9883905a20bcc4958213119120e608d81c1037a0aac36785df0a2620e245dc8af0d5222f445d48bf88ee235245ec1fb201922ee0de8f5c916b3a6c0fd8ebc915f1344271862e915300c419ac5ed066922960e081bd11463bb41398f66914707040de827f27f1227e0e081bd23ba24b244dc46d2399225687882fc912322444bf846d12f5224623b846b1359064e0c8819290b3133442c44b5858212d2417c63d105d1f5e01d87d6911f19cc9ff47c3835a1f0a446c4f11a4522260d4928090ab50a442a488588d60d5241bc035106d22062dc957690f713f4a6d48758dea44fa439c4f12a6921a60d494a490cb01d478b45bb8b76422a430c3811a552176009823903aa41e242cc4d528b10a06159828090af0ab486b48558ae24492427c42329b9148e2919204908b0694957483da97e3c1a41cc1c1037a33ec47084e309a2137c26c846d288515760ea890d0426230a098c1310ab920ae0478587237520a604688d68f77023c443474f8b5a1bac8c5874f0b951ea631e94828f4704e424d925c8ef300bc9ad472b918623ac0bd88cc8dff07040de95a089cb007c0df801109c9185e227885683ab1bfc0ea86170e560f9a37fc6ff03aa07040de81bf209e091c36786c9031e4b6417787791152229c3d188a48ef30754926904f0d9e4b643608779074224b23bcc1d5209e06f40df924d0ef207043648247031e0bbc49d890f0f47094c7d14779a842413a3b5c71723451cae0de81bf23311bfe0ea81bd037e466437f4727aa220be237fc1bd03ee540c91d46ed8152491a31fcf6d20be07ec793462d8152138230bc0b90b863e4a2d7c7bb23c516661c484608a27137c268859d037e3b0c7c34317a0d61de418b41d583aa23e40e2883883ab07040de81d52b4223d20eac1d50a2623dc27181c1037e24142cc88f304a60acc8118f8b1e2a465c2d790208c27540c85145af846622fa2ccc51311ee070416788f31146094c45f81c31df9075647981d51212185448241d583aa0bdc43a41d58b32242437981b322d6) (ReplayFast.packedGroup 6 0x13f410693b10f6e184c1ba8dc88f6735dc9cd8cd88e53104c763455d9aee0fb41f893d70ab91b46069816f10591b0e00e822c8317062c6ad4439887209cc683466786f61eca2cecd770d5212b40b884a6887333646bb939b031604842ce8db8833312bc81f866683170ab40cc818b024a20a415686c3031645ac3f187f5007210e415d82bf01a61b4407e80e3095a12c45418c5f18d6069c69087290b46468c51346d1a4f635da21cc82b0fc635dc4048d2902de1b4468093d71a321fd406984af104e1134328955f162a10e468983771b81202641587e30fea034c6bb93d70da20ab436184af031609ec6fa8d3f23ea05bc413844d2abe104421c8dcd09fa00d41bb83430f161efc23c93c9057a35f4105916b15e91fd63fa88091b4920ae1568199031620a409246d18da20ab40cc818b02491f8e3f18d2904fa33423f1c27904f633fa368c829104e20a43fa8d7727ae1b443f18d191a52342c20a865101a605bc41580391a2620b621c8100905712c49d88d1506ee1ea4a9d91aa8fc709ec6c246d1855a1b440cc81d1055220a43fa8d7727ae038c6be80950caa20ac13d8ccd1bea36940b680d32196099c208937909aa37349da837d1b3e1f8c6ed482b9afa195407180951aee4f5c15686d1033207441548d191a5232b4685841502da034c865826726f2135468993b506fa367c68a87e38fc646aa414d39b1aed209e6ff827b1a3903c6064826f01e120961198590901309ec68547f584e209b469447b3889a1ea43d993448ed713f413c876a8fbb36241398ce28fb314cc67e47bd86ae12bc258915f1b751eee0198d9c8f5737c46ec87a9889a450a3d2c56d0d4e166a2aec4ad095e1574965858919e11dd627d827529951d4e2f585ed0ea634623b9c4af095a36849658df08ed740d493c873e8ea74e44685475184ee47e2135c26b22191cae6a18dd28e2735f40fd8d068dff1cfc27e927920691aee1608d0c8ccf12bc2488b108ca72a4c2368a968c4b0254661461b8062533230bc1ad08da18ec48346139b2e11346c645f18be21f72307c0371bee019a306c01500cd16c623693ce8b3b09d468745899bea09fc68c455d8a2a33fc668827519b914563298da504e634a2289c4db099a1672272c3931b7d138e0058df689bf11cc8ec439b80fa048ca08425d816602dc46f414f89fa00d420c8624804b14046d34011804a20ec0a78025003e06fc00888c3124e097448782f305ee157443c8097011638a212ec6ef118607540538b4b1225053e0128ec30d0655c40df8f871185039e04592e4804b0974a61814f004a039c1f0858884bb0194073921b04ba07541cd897310c6029c19b439b81ce486c1cd88472b4e212a1cdc0e7243609740ea81ab0dce0e6c23b918f09750e6e0ea80a7248e255a12ec0e7038206f4156921b23ba0e6c12e82bd12590e6e14282b304b90cd670a8e5504ea392a12ec935055e25ca073c14f01ce217c431825d066a20c4a8184e2866b0974073885f10c6053c0e0833500ca0484a3d884a866b083412ec0e709a2136412e911500ca154a12ec1bd0c2620c2073c1c1037a039c12e893523ba0b3445c9503114a0cd212ec4df029e07040de839b19f64774166950309ca070412e8839024218643d844e59156226c45944e3838214e4404439b89be053c1cd44df81ce075405384df0dfe24cc2d686e5035620ac49740e789ca053c0ea80e703a6145428984e3059e22b2289c0e70382144a28ac4e5050a053c7618515011e023443782f705e21caa2c4c1c10aff3e8c7fc82751e0d13960a7828507371394032839a8a2b07047088e3504ea3922272c2d115ae138a1cdc14f01ce139426c84d10aa60754053814f04720704a2e82ad0242114c19b839a8a270a1c7d7827b1df913960ea80a70a26074c4968933035213942d692eb0fea4c9c11a88c88a27075405388ab116e06a427285ad25d61fd499382351141039e0e081bd01cd139615d82af114d138e0e082019f863bfc13a8f9e829f00940a785b709c613948cb84d10c5e1a742ef820107c2144c296820d0742227c423897312ae0acc3d445138dde473401285b703aa138c0df919704020f8428a8667010a3e1c2894515837a07048e6889119f60c54431884b14163b3a289c8bf11d513960a780250032004403385b707c208020a7c8af0d521a9c0a784e526fe55bc4378835011a390a0a7c2f70a26053a1cdc97312ae14dc4b74331835e497407e818c818306ac06043198dd61732100c4e309a2465caa2862e81cf3d3c77282751ec50096012820101ce009437581d510a2219c926884705ee0bcc41688351086084c90f87550f9e496216ac3fb08b9039e01282d5249a075442380e7105a4b4c3e687ef21ea20d216ac025040307540bac0a70f4104ae053925081cf07541788319106903967608eab04ea3a6a012c1d501ce029c012812b01ca05d443788830dde2d2c4434175835607540ba82d5011630742d187cd0efa4b4c9778977127619d4a2b417582ea053e92688d0824f41aca8940e5803e04ac008809701ce00940df81ab01ca21bc43f833105e6224c44e820120e103960d581d501ca0b540458c1d0e221c4c2d187a520d61f34969839b1282254c4a69257249215741cb8673194e053c09380e9092a12644a2439b86620bcc4da42d5919a0cc447240e58356))) (q (q (ReplayFast.packedGroup 6 0x26a48ac4ad06bd244e47b819e8f63034c01342278f62089a487ce4106f638ea483c0a10d5923d613c827d1e2523be13c8f0691d7139c38e48e99e26434c80b48e5a7d62cdc59d82b7025123864fc89f5056e281246dd4b51fed2356941847491a31afc36785e2919b09e413e8f388f6309fc3d848c99efa3f72461c4fb006247ea45fd23d1f8122e698e938e916f08dc2b08db29167184c09448af80fe01ec36c48ad9c7e3c1c1188f7e91571624133489d913a22ac73582311f2922ae11982371c59229ea78831a914b19dc24a41458ce60512451cf0b1d7209cc7d348a1a312173c965461388ee184a44fcea304fe09cc816489d9c323ccc11a8ef491373be470f82351e8511d623a8b7d08da2dda44bc0d9004d224e09f813b004d224622c929a911713fc9b54887a8be52b2441d11122e6564a43fc3110212067a43cc0b307d121be480930c90cf0b6c8c448638216049242fc4fd2069216e42e824e80ab0154028819e90a3037c3018cc4815713f4055484b89f2483a3e2c4250f8a4654056484788764d4a422d4a71dc1210e05c8822907f01f40cf483b84fe52da41ccc7918e920d61d683ab0ae6124a192cad7157e04a415b8ac28087010c192483180862462290c0430a410e6e021839a905b010c48a44a9808612a2415c0432a5520a60219086904f010cacf45678086159a410c0431c451a7e021869e8027010c009481380865182404c0432ac91fd602191008fc7010ca9147dd808643b23ecc0432a191ef602188f48f67010c9fe47ab808651aa3d2c0432a491dce02195168ea7010ca22472b808648fa36dc04324c11b66021910e8d0f010c8674625808647fa2f3c0431c0916260218f2281b3010c06c455d80862352299c043240d139602191828963010c89444af80862082256c0432381105e02191508813010c88543f18086454a1f1c0430bcd033e02180ce8733010c36d419f8086067a18bd03f162106960d2831710890d5e0d7818502490676021952527a90606021891906dd025632891b68087010c04a837503390256021835703020e646f383931afa13bc1f18def29b235dc67a8095198e05b60b6809c87c7010c6bb93d719ea0d5c6bb83f1272237fc0dc8d9a8733010c0ced3cb1bcd010e0218417073206742268de507320d5c1bb8d7707e24f5c9c88deb1b2606e4676404387320d5c1bb8d771afa010c1f193d719b235dc25784ad096202740ed840887c7010c1ab8d7d09de0e640ce844d06ee0ce40c08d771a3200d404e814702da336469c8d9c80870e640ce844d1aee010c66c809527ae330a021c35707320ddc0ce844d0c4a010c6be818107c61e2c3f584e50a6634a432685888a670d5c1cc83e30f1e1cec0c0912f1b0a0d5c1cc83e30f0e1bf43c587eb09de0674226837703021934a728dfd0fb21a0c3b985c70b3d010e6be8d7707e2010c2998d1889cb35dc66183f1272233346fe8cb689630d5c19c8d39006613bc0c08d77095a129c0a38d9c87330d5c2588d7d06fa334c27283990a663452272c4b11afa334c1ab837d1a860e242728d170a670d5c0c081fb224512c625893b11b9e105e258881287330d5c19c8d77082e104c2ae419d8d0e0e640ce835706ee1a1c1cc8181095e2fe41c98ddd273a4ef436c419d9afa14cc66c809502421cac32a819c8e5736a49de8cba8a670d5c277853306ee0ce40c08d3907c6474c6a887848e27013410592688db30d5c0c084e51a2e33047ce8d4c8d0f060425784b1181918961ab83391aee105c2098d3907e21892272c357067235dc20b841307e237921ccc399030212bc6014399830212bc256839918310d5e27291b506ae06046be8687279a4d346f5468789ca4f346f344e59b8a06042728477025113962728181095e0674309c46d17f1139627283571b9a06049a68d7c8b3b11ac64e45178a2e1f520a7c5eb029d16263a994b88abb0fc46e8451588da304221cc4cd0aa9105e6bb8d39082e373467f841327ae37d220bcd391aee107c20a8ce327ae370a125c46d025106e627c8d26833b060409441998bd606e20c5c4d50c6506060c5812119b215740c084b101c6162421c8199276246d4222819d089a376c13f8d14833b06042ae8589082e12bc1258c7b07260672125c4af08ee32720cec181049506660c0843901c615740cc819d1afa12bc222861300ca2b6a0cec03b030212c4032868707d2092a0ccc181033a10e4071855d095e0664a318445071e35aa21cc1811bfe09fc68e424b9bd609fc68b419d830214540c586d9033a07dc3898d2d009a34220c0cd7707e21aa43d981810b3a092c21c80251afa010c68c8d1d1a26106c01984ef06861e1437d87a91a2a4ed42648da6887310e40c08d0a8b3b06046bb86a90872167421b85090c6a17e4685459d830235dc35484390b3a184c6be80251a15184e1ba837d0f7916760c08d1c8a8308dc1dc8254830306041abc24b1abd06060c08d7d067215041ba835706fa1caa2a0cd73067206040218d7d03f613c4299859d0f6600c46bb86a907e234e41a18ec70f0a1e3c3c386fb0e761bf42a085c70c2652546d384c9276a1eac11b8cc30f5232fa309c181008635f40fd859d087232dc6e382311b42351c28287a483031ecc0188d770d524e6c0c583f1087212c4280943b004a4d8431784111b2e366c3ee81810bd2) (ReplayFast.packedGroup 6 0x12b22c0c41d0b01001e27680069b3b1b9485445cb8dd6172a25bc6e5096d366e11b8db29b2f3a6c75482311c1124be8038f0b1f9624bc7ad4d9383a640aa6c6d3cf16cd186e288861a9b133f247f083b51c7d36167808fd1046e38e26c0ce9b1d7e08dc7044b85971611b45c24d7da08a41326bbceaf1e0209cc7d049898022262235dc6bb18560ae46324d73ab1231726b5c07900fa1b626afcfcb1d723c2c41d900a9ab71114224849b081d354e7e98f0104fe3aba3a5d0091f963e043a58e4091533f4c7d08f0111523aba466c8cd1d95354601b80990c1b00343064d278bf2349a6a6c6e70dc231b2086c2a7289e04326a3d0991cf20ed483a49bd937a15626a1cd431a8e0af467e8b089a8f2bc415f8c5c9a872b1c67e8be49867350c62345459c7e3f241dc8ff683e300540f84497892e1514452495992b20abc6194b118a124ea256ecb1115ba2bca6a1c47718b934fe1d99046985f30bc0cf4d3b81b6067a69cc1bb03f2341269bcd7f077232ca196c01d027e0cb23f1c10b25061b4c3f14d338dba185432c4d2d86fa3eaa695d499189e11cc62446058dae1812620c4db0aea31e41cc4a158226117a4c4c8bb14291c965488c9b0e4a3102422d1d7131247ac4224adb95b6167623884770b39120e2558483088934a65b28b7d057a2cf245ecb7d16ca0adc5a846118b2e1bc445e80a10c21329e6538c809307260c1cc422781c6089a693c5f701c1348e2dc8f8c9a3b06f43638947082d346615f8cfd16d9345e16f82649a2b484c16843ab80fe0eaa689c05503e1343e74d81fb1d4d34360e98b368cbb1b9c30c865d09bd33fe3b9935498d331a4238847316f933f615d82c1025126b636389ac973333f467f8465173133f667e8b929a1721fca0091dc8e4f1c9c1814d09928e14aa65fc8f7197d341e0e881ef095b06ec2564d0184962d1267fc47319fb11b45c64c6996ea11dc5c94c61a79e2cea10dc21b03ad30be47e9548977f00746a2488598a231846178c69110a2efa242c449088a057424284a699eb074c9194cf188922b6a677cac715822b2455987a7159d33b6638846d18ed1f8e3f192d506bd33a6322852a99c707e47ba42ff810623dc09f82fe8f3316e4a7346058f32009c06c860499c3392466ecf1304623e2266cce271c21334e7838fc91fe23ad47db8ccd2b0133467ea8fc906ee3fc2666cf071eae07e47db4ad7861e067a192cad70649331e71c8f0104623dea661d2731dc924be01a8511125d330611982371c6524be0fd892e997f224c17f4cbd84f6448a65dc113021a31e265bc4e7004e033c0924cad8aea08a2655c509069908d671082351df532a66598d7f046e3412176c311022a19240cf82ed0731329ea979212864b0c9409482c1241932769268c46990b52bc7e84c7b9a8235fc1198d0498f3146c3254c75a8aa1d8a639c49f089131ae9649002985b4d8c6164c5f8b2a165c0508996987f1a542b485a0978331cc5e08c47249630fa616cd4125ee32ca613c4ef09d63f4260ecf791f8208d471b4c1980663a6a608c4fb1b012fde094847717ed30361828c54927f13dca6a48cd927e233413d8ed4980706cc8824bf9928e20625a5c1952b1d1ece1898061024621743d9458f832a163c1264b15806e019a586c07d27d92bd696b90f295270fac97c4a8384460b6c513c947055509ae212826a943b06c48824a158af20d7a1ffc3ff08b92726a4b84a6937f18948b44985930a0fc414982ee937b478498d49bb8dca197a4dcc4f909fa50247a549b78a021dcc31749b580ee0f7a4d9c7730f4a11124d8cdb5107919e6aca8c1a87e30c3c1cc83f10cf126be369819708c126b62bc890092cb2594409499f8aea267a4d5c0d7115526a633f8c84934f1bc42ef46358a0a12a431a49a58a0a333c2cd49a38ee64b6a4d0c1590f56449c414499f85c608a24cecc5117c6185462744918ee618cc264864a862f124418b499b80aa07b241ac83501b925ee34b897a9333165437885970d2a265e4a38398932b0c4c12490eb00a2263a4c9c05103e523e600a88f89323105c851430781520c1a4c7c4ad03e526361cc84ad128e07ca4c5c29707312626422842523ad261e0708026930b15a433cc67906bd23e600588f893071844322835e930305f4183497f8c7a0acca02445388a61e541be889f9d46227c78d8f3e92fb136c116467d8356242435a90fa84c30984177867d06bd25ee3518398928f191c321835e844308e40ea831304420b844a349798d220e624bbc67711fa12522b9c573073125d61be90a492e7438c6584827835e209a4b8d583049125be2b6835e92db0e6417785890c9525aea428a1292d30b8417c496785c201f49ec496585c2067a4b1c6950d420e624b0d2bd07c9256661382b3189d224602b889092af01e405d49558d8a1b5c2ef49538b4219bc1af49518122023c4e4494f811629f234fc5670d3e16824a6c07f1a89210629388409293022c53f44a383a206ec2c4829d0ace0d7a0bbc1770945251e273819e91f3005c47c494595f611b457a494382ce056c0cf49418bce453c250493f919a3a8249ec1af0edd24562cb86f109521a3448a493b8a1e24ba49cc6990ee524d61ef83e69267151ca249174926300fc9cf492f89de368a496c12302361eaa495c1230236067a493d2f3073701e41cd49198f56)) (q (ReplayFast.packedGroup 6 0x3c4c12a8fd2a04f48d4a9788b52a02091a811ce111d8e38e26d9cf0704aa3f2220dcdc92262106ca1a8db301e613b487e919b0f161ffc1a18dfd1f413fb6a4a90e308893aa60e881ed03763aa48c34feb90ba43aa7c6c07b1a890bae148829305d6064c0cf4c37986e07b47c6805107bd3f9e81e90e30881242e059890a9fc70f7405995728a571b042954fdda5ea0b42674c36719d12efe20391bd177e50ba765c4891d95058e68c845e82af058c0ab819e9f8f1934a674f9d8c4a47c2175c19f05d63a621eac87b09f613c484642a584c620ac1328ae707aa0a927cbc01719913e56884916e9f27440c1684d1b8d7e346a199d5b30666422420990b88b9314e42e44f8b8a72458a7bed3cf15e5346e36386cf13052f665ec8bab1596305450981d30dd6346a3a0c08d017d1c1e3a087069a331b1c36786d3130531b62b5954895af2b5c1334c2f8ad60f3c6174bc7978e28c461a8c8f191a458458241679a324bf20adc16702b620a21a0c3410b1905160f784ad0cea051261cc4c909a613549e08bf8828b07440dd81ef03da266c2568015002e05124a5c94b0bc12b7656e8831057a0abc61c4c2ba91a31b256ec83118560acc63246bb8d762b724a5c94b07c93dd600a93d89edb4c848bc4ed1a2f20c924a4c94918ef0c145b34949860a25224a8c9511465039e0d580e6929f49344a74a4994922a9223fc66d08fd20c60948be9056e2f62135c0c904d50606418819f030202cc0134c319862311c15b8c7697af251c8bc4acd864a356225fd3f3097d25664ac8acc907f01e441f4acd82522f5c15b8be285732b34768812905722cda7b3cc7f12c928ae06987dc8c3f187c5154bb189a62ec24a8c08b1521187e4a8861e86e355841b88015016e55cc3cb40f581ea44e27aecfb11dfe24a412a4f4b9176178a7a2c01701762b9a765c3cf033d25264a48a22929f253c51049e19d96292c04589e0936b01c44da4f438ac637b21a0d11f06813cfe03d819e9e7b24e434685211b413cee33a82f89e73296c04689f89a7f416c69f903a9e671aac92f4f238c5218ac1af4621888a115c3104a3d8f56026251aca3d14691d1e3a390089e3b16e44824f1b87fa111276bced715de2b1415e8b0080a7014cab04a3d88e6119451e4515825211cc28a4d7d9afa40da29dc53b173d3c569d28aac858f194448f4021858e00840e649cd9e2a024404789cc9e2b2a2c0458a309493277c0458a489df712b4689436baa5e0daa77ccae704cd3bd69268afa9dcf0104a85422184420c02448c89107bd3b86085921325aa07ca76ec3e711b512c60df803d00ea4d9427384b0959b2abc54f82b31539092e1258acc9daf33f462782bf17c5346667e8d1916753b566fa82f89da30afc1588b5c8a2b14540944ecd816e49a21b6c62506bd0dae640836b06da14941544ecb8122023c4e0424f8b86093a313c6a70b41093e05c824e8c43111422484550d01130631384c10c413b2613d8f0a9d87031c1e34ea982aa0152751d1030e12116c22e852728253a862c285c89d3b09c477e4e9995ce09a274bd40726bd3a2e24584429d130c145b44e838c9a186a73fc16902ba067a661ccc31ec1098609d82609cf305940ac819e9cef399473acdcd025134ee264920896fb09a415287dc95cf035c69d4ad995b22b9c5804b7b954a2df429c8b7a9ce315cc1d44e6fa79e2b0a735c5cf231139a622284490bde12049d04ad781b6035c56b82649ccf3ae4805827f1e15399647a8eff1d5a09fc7e14bfb82523994562853917f5399629e95049cc715cc1d741e19c46011e7728f03008e14440f04e5f9f9a403c1dc8e429cbb164c0a44df585b63e1a0a4cdf50291396e7dd8fb11caf10847564e479dfe3ab41398f9e9c7b562c22445738ade15ca71dd3cf17d137266e48033005e382247ac8f51d3609ec76048ef91de3ad2263c4c71e1d38ce7e48f071ff220ec75a480990124fc42724e2f83f63d8a716c37d1fe938a6069949c939327242224e279d6a09fc7fc4e2383f63a9c1398f4e9c433c2c12a8fca9c3309fc9a644c79d7a09fc80a422797fa131c072c22701c9385671f8fe1076e3fda707c3cd27064d0a702c9af1305265e18889969beb37d493f8e469beb0ecc6fa4dffa37a400a6fbd46f090e0e626fac3b71c7137c67e58e41077240226f7d235222e43a26e2c0351b8922a697c8592898f22a46c583451e26131c77e4deb9f2e3c426f3c4cf0e120e526f2c90d1f0d10e626a84389bbb4044802841f1f99376e75d84232021376661689629ba73d7480681fb1e193746a6994e89b8337047e74dcfa17641fc1bc90929b9b215ca4f8fbf0c9a3f0a6e4ce3900563aba6e2c02f1c21370e5478539152137067a981fb1e011f163e28efc9b7f323c5828539191936ee26495429b730e249094db59d7a3c3c1398faa9b673f4c7f683b51c91212627793c50685106e7f288491f950f2e20d83ca829b061c0a6400786f6001a3dec1af0f79302660493e89a7314948774d1d8d7e34724d5c1971355220e29488828f8b00cc3e2482589ee209248bc499122d241682789048ea310943a8485989b6216245ac0111169345e69c8d588c03180468b44df8dce137a6d7c035262136ae1c2922e9b530e2caa74da5890210ac26583af003a13342064da38022009a6d0c5970b2a00441af44ad83a2) (q (ReplayFast.packedGroup 6 0x129c1af848307f631024d2ce5d1f0d2626091811b006e28f2241c5490a9a272425384831311264e7e4908f1fe111462288f0109e23f3a4c3cfdb22863d7a4c2d4731e1d25ce909897292830194152492797d6455c26348d78b2e16546848c5e9157039432948319b76144ca24864b12c509de7048e4904ee38d23e2c011004e33a404b47a7a0ca22aa33fcb41167e2c845a387a71671194e3298f011d5e3b8c7d04653a2461f1478942efa46e264c12442a5854a1a9c32942a585de374432982a50d0604841ba8ff91f923c1c7f88ff51d6a193471394e48ca70bbc2cf441ba34a2d5a177c2ef0d4e0e56282917b0c5d0bbe17782a506431aac7f942ef85de0044030805d197e344417d82d1064213fc2eb85d108350c86177811b06060bec41082d1054a5614190892705b608fc57a4321854a004468882ef05f6235c168812106ea261c99942ef861a0c8441882a50596046c19081211bce018402e86f5061a0dd48bd82ef028e0bc4132839507163bcc2f288550ca50e568bd826506ea0e5427f8d4f1de6194e3298cc71b2e2ff407287ba8ca70394a7642efa2f63444008830111ae0bbc87194691fda0b6c77c84ab23320cb498e80bb2ae616dcaaa867685df344418088d722f6194c2a68ae3072a561442a9479234a0bbc31094268ca7353c011832d004d14565cc8d5e8953029c05789fe8837353c4c242a58a2a1a9c15282d102120c4420d85150d560484224806100ba048c156801107ce0ec461784a88a2b167c20dc41b0ba60a9400882d1209a266220dd17b25b6048415280110836048c02e80610762244418144a99bba303220dd17b0bb2174c2ed83e1054a0ab41ba84a9062204249ee830305f639fc0518f8d0712484c20d894105260a5c28a8317113e39ba20dc1470822111424d8d5b2596031c072841b025228442708be489530a9416843b1824602140eb8830854b004415286a725b6333c25489a4854b0c8c190830d059619fc51a82f705e61a5409091351bba3e7404e844917b21b3c08d84170b3221544e38263054a4b4400e8239246a0ec4a718653062d28d633f859e8ca733643298a3501162e6233fc2cb06460c8418680110ba6176433f82f70b2a165c17986ab0d2a02744c1882b21264cb45f08121138f112428a8317113e1d6454e467f824217641658d11238a45ec2e983e106460c8418682ad06ea004408d805d00c20e2441889c7089224441808dd3161644ec2b585930752351433f832c938f34448bd9097028e0bc413289712b06426467789c701ca566409449c78eb2271a677c49b01ca33ba84cc3d51de603948278dc10f76365a84bc3010956129c16a864b229d2f662bd9093105603945ec5093862626544b889670d0d1f1689187c51d35271e54e8aaf138e2ac2848c00b002e0d8a847c4211d693816abf94ec88b7346422d8e0497f32fe45eb4f799c6e3bfc7bc8fb5043e3ec2846cff51e0e07fc7db508b8d9e43aa4c0c98117b5422693a8c392659421e0ca80129c1f0c947db4dcb864a3ef24c3c28f17b91456a7580e50a2914ae35f852a8beb23dc4c344a98bea14142ed85d30952265c6e54d6b835243fa4e4c9c909552fe62518bf89ac335ac46f4ce991ee038262fc31118bd24562ca891499533464a2342618712383a011c02304c101460288d608b7f16fc6744c7f887650ea616cc2d195125b62b88c7e8f6307043d842ff802a0bfa241c673090519de187896c892f19dc24b44918d7e1242021c30f008526b636789ac988315c46204c5f8de2317a541c1bf1505249e9b18926922b06f448a49338a0e24ca443c375110d128e0e084a28cbb11cc32e50838fd613021b1c36320d9053e0a78f068f87296c53487c3138541fe0468a0097d72fac7b1507d81162cfa4e2c08f13893cfe8fe890c98ff090c63f4c6d98da3cfcab948318236018448c409f8a2a20c48e6809e906320c471d507b86c243a283cc8dd21d541de030805d004d346635f8d18a0eb06ac50648058356201250ac3e71199058e50a811302c541ce82e90570c9a4162573cae704c51b2e3658fee9dcb01340774ddb9bb6401249ac93507d530de38490e9186d3b6e48588ed0f2d3a0ea00817297bb2f747f84beb9d4e09fc7724bdd9d6a3fe47838ff51eae09fc7414bd5a312110a04fcbdd17da2f5404f8bea883b3b6c85f841d216941be12e87969ac308fc0f64935870224d23d4c1bb1ac21ea46b6502ba0560b42826c31105a13cc666284d519913cb677983d51abe40d4826825920dd21ee0b081550a650f561ea887b1e6213b4796495783564e9a44bc0110736255c44b45ff8022009c1cd824688b717fc22d506f8f763a6a16fc29305be0e62836c90b07b9413e779904ea0d33c3444c8fcca0cf3f2444c8f06a0cb0c3c131504fa09e357a82fc04f0712452a0b1c6bf02c5413e072904f025219347e982591e25413e7e78ebd202a06e47d5504d9f9e3f4c7808e831d5d411e6ae8d7106fa35ea716cff11c5a3f22822c38907d540fe8138db0a07327644ed817b13dd40de21f9037081d409e91a90272a5e1324a0b414f9ff23f240a78fee920324049414c0da276303281bd47f0891091e42e8246a06b3b9412c8f528cb71b9c32d5033a2e60932818d23519ee43a2645cc8f08da322a816cfcb1d8e3c2a366c28f0d9940ae4a38fdca053) (ReplayFast.packedGroup 6 0x24bc658428994d60a2452d82b114d2270c0d48a55057a52941e2c77f0f9e47ba158c9c30512296c0d486ef24ca270c8d180c30146298453583c505622974aab8a64856311b415843c588ee0ac61fd8a6905620f14ad58a5a8563295c2d38a4714aa0ac49e78a5b051329ac1448a5e8b4f0fec534921b16150f169e783c514d5028618986f10732179c05081e72a390fee53585c707f6296c1e287c287f7169c19e83fa8b4f0fec3418a6b138606aca1687d30f021f343f7887110da291ca1b85c90a72296ca5586570512169c2d484f30fca182c52a43fb94d6270c0d5942d0fa61e0453686b514ae295430a891d14b60fec1648a470a72195a1fdc9c3035650b43e685a307f51ad65368a6b138606ac4bf8a5487f7436452943c5857a2952144c3c514d20a2435a8a6c878b1c2c53682898de60e8437389c3035612e43e687ef148e0f142e4828914d10f162bd8a55057e1b9c4e181ab09721f343f787c70ee21bcc17983fb14b229a429c8d9d078a17349dd8a610c0e186435c8a6514c6520c4478a5d14ce4b8c9668a5687f71b9c0d584b905131f1c3b887cb0eca29541798a592436300cad58a47055a295ca3292cd0c7a0a245328a670eba07440e9867314c6294c24c83fb27de124a35ac6e7138606ac25c87cb0f92201c3fb87550af6295430a91b30d6a19a490d8a67148e0afc87d8d33274e298c2968a6502164c8496f47558d16185452a470b8b0624844e146c38dd63a9230bc3871b2117167c38df50d86098a185cb211a1a2a72145cfb111323bfa13bc9b111b5084681d90510826415a081d0df017d02be4f680af13ce178499092830206084411dd05f0ec508464ee83891d9e277a081c2ad1806040c4ee40af93da112c26b80af13de357c4ee85c513ad02be4f68683015e1d8c11d40af8b72275418585a513de0a2c13b89c1015e0842145c44b0f9e135ca1c427793da18ec36e87db0cd6276c178823b93ba185c4eb421193da27743858103857a275a057c5b913aa0c2c2db89e3015e16944f7844b180656ac4eb82ad13da276481c82770dba040c17889c11a161d543b487db04760a2c334821104a226a44f44d5f8ec6300c15685b913aa16dc4f180af2b560bcc4eb89d313b2276c10994650ece08ea385c70b0efe342e3e792d29a130054006914099df440c22f908b1b6133a61cc8293105533062a88ada993700b40e54c99837e139c116822b10ba2082643c00f002e019a641c5d30c212c8e5918b4f003627d2620c04901750fbe7ad83ef200d0d9e1b38ca88a6339247088e451c7239043268531109130be02a884093173a5c78a45c3a57a170c4c54c0d84b23c3a5e0c6e7178115d62ba822a97b339241dc8fd297831bac5cf4b858d724f4a281c50306992dee0488e0b1d2209fc70f4b71a79e2d92543c99f10aa0e62371ca87189e320c3718c8696af4c0ca054b0ba39a296a57acca51936161464c4ae38c421114224897b08ab115429285fb0c9529464718124943749345f2437399f64c6c1b949ffa3b626ea173c3df032701fc1738192938f473457949b9a53e4e8c5a6497d937245da4bcc69d12f112462c28a5080b306f402c8026891b12441cc434f8a120d3a1d6c07f07590b9e24683ae831713240c5407d80fa0b9c4be8e9892ab500c81845fd97822dc229dc2cb23ba45e42fe8d0a864f0ecc44c42a385460a9c2939274858f214c7268327058e386a241c48316f650fc29d4949a61e3f0249fc4e711be04921fec3fd1ed524be8af93430c8a469244ad31d1129225e410815910fe0992275c93f1e2213ac7874859849639ba242caaf155611b49c34483955e50fc55242359d2608d46608e9287df3c2c7d383ef1d71101607288b287fb3d040fc8f7087e314249b343c58f961f3440387ef1de219621d8cfd122463c4213bc63d143507ae1f88a2a8087048402141b1a49a2b0a021c9410362514402186f1088a00442f085e3227e15242a685b30e264ac40f5902a8087010c0f582d1242606c44a0838b0bc1010e4a081b103d60b4408484450892171c2f088d129ea152413b830305f605740b4849b2596010c57a4277888a104438982ab1c52216496591891c7a09dc6ad809c84ef37d44ff8e59170907ae4a086f5036221d4186844508220dd400885e10bc643dc2a4854d0b664ac445d80e507fa10140d981eb1a020174030811b112e009ca368f8683d73c2c75c8fcb01563e9a0d8c44903d6127c4a086f1111e11140d88277259636e4871427792820f841568393013a1bc44aa93211ce205244a48277078907ae1d884490906129c4a084450362004449792cb090a0e4c0d794f7264201947ee805d00c2046c16881eb11ee010c17d492f80ca0e2468a4485888a4b2c1c981af128211141f0837512aa017403088970909120e22481b109360c0a0d8c941090624bc0d8419d833a3c7c207492f8726111417991890dea1d8c900945506ea12167c3904e89074f7422441b1928200442248483094e121416786f505e206c449783931e362b8a497c44523120f841c986f5061a171c1ba94f726421d8c9008e7128aa3bec0a4892f1f0e03946804483888a1004224849b1c7a1bd418683011616120c18489c696171bd4571c50b11fd28d61828d7293ff37247f2900922b23f2a4e4c8d12505271e2ea854d0a92112422289b32b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc40298011041e074425681bb1b423c8c3d2814e912b17942db88868d8b1d644c2864d19c1106613f86fe864f063c0c381728433360c20c8d6c832335c43628d051aea08649b28d5d0322550463d8d830dae35fc6b2841f064d21f606a94188daf048468b46c582d61b1436b819b26b224d46b446c58d8a21f409081bb03a2083a43ecdd713d11b1609086d70d8a21f402985e31ae200f44ef8393135e345ca31487da6ca07dc0c886d70d8a00f44f38c7b0bc6248c6ae8d0512fa20dc39a809b0fce01dc2e38d65109a35fa0c8c311207a064221ed2a3128106469b28191061a05ac393434f887a0d3a436cf0d1c8608dc80740f3806603cc8ca83448d2706bc008806100ba046c73f89108d133aec21090048c9701e44364611871e2f722fdc0110ab9175e03c8c408b7708d444e83791c2d15fe2b6883f0459152672c8b531656074c55342eb8b120baa29ac2751f8d114e801844518f90b861658ac713ae2b5436e837508ee50e43e487f705c22acc3cf8a9c85c3275c0d586f503660c342dc87db175a15ec1f2926b0d1248d495e866315820b8434344098d7e0a4c3d343918bd614d21b8c19503cf00dc48c40a1862616542cb80110ba6028468d9403257a25546f781e702860bd46d086ab05e617ec44a434da68652b2029c391041a014a0a7c43f229a110a029c4530722152c2a889e70bb2175c2e884ff00220d34349840906e2192c02987a50b121dcc8bd8683236a33442bf814e86e3279c00884ff0722152c349840908a615442ec8d1b0ada0dc490d91b5099e254c66888bd1f6d0dc64f3801109fe0e442a586930812346c2e88611069a114c2ec845527621e5c2dd81871fe600444678cea869b13fc1c8855113ce17442eb80110a9615ac1af87a50ee60d342ec86930b42260c1b889170a923304857454989fe15ac43e437186e23f8c8be434d8ad645341a692670b4200342218499075d114e22980110ba20e442a58c5f0aa2279c2ec84ff0d261684204856b0ada192402986490aa2152414e91b512a611d47f84953915a33449fb8cd28a93082c8ee4453859a0e46229895318060e442ec8e0e8723114c2a489e70bb2175c2e884ff002226645238391071601746018bf9021215ac18183d9002606bc4d08d891a863eda523c45312a70e444a046938ad2254a229c5d909fe54b42d089e7148e1a4c2e8801123d2147433786c70ce60db48da85d70b420044643860d0c1e1f8c7318d471bb240dc2298b82948f175c27f86250ab127a618683111599279e2ec8d6893c7443413e90830f15212e212884a858b0a1416249df871648b24ecc1f91ac527561c7957a9387082c4e0c04d16291f4601b911d0c1a1f4439542ef89a615b417749b181ee4cf24a1c4e7128525fe643826892730044007801703b62442493ce8303b609a2316c167168204a44f9862d1675241e26984cb252a241a490cd6f124122aea7f88aa92432c340b9491d81ca48d4448cb4314262eac6098c1502622f7a438c02d26f6326a436cf1712da0e623f2cbdb167d1f6e37a92008a6306544484457a0fe2e0a1dfc507077e250422b44d1807204921dfc3bf08af02fc1f543bf817e0efc1f390452062115c28284ff1b99115e09483bf017e115c1f383130a0a02e43558531013a141c2688ddd0fb600e436c805d11f91f6e2248b93152e2dec64743fd9ed63ba41fe445388221f6a1dfc0bf0b3e15ec27f85050a0e02fc29886ab08a60efc35091ce877f37746e68bd118ca327c1df8a9688a7141428380bf0d560f9c268843f08921f941878039029a047402e84528fcb14c435091cf05f11f6e8de83328a6302fc28385310f8725041f5474f8d9e568c1ef45318a0a02fc27f91350a62141c6e68ddd24422e4a3a6c06507d514c622b850509fe02fc17a86ab07ce141c2bd90451b9a37746f78e7701fa28e464f8c4517a2084e109874e88af02fc2cf44538db204fc65b426b8a62371471c40bf89fe02fc13585970bb6141c282845708a648540b78dcd1bba49346324677822e1ef222bc26b01fa02fc2cb845398060c0a135c4ff017e141473b40db8602287417d40bf8bb6174c283850509fe250413582cd0242036c27f85050a0e174c4a080bf08924f7422284110b8e13240728dc90a62114c59e8b3f13e6411ca59808d22664ddc22b828907a639fa229c5c7082237242988449088a132461687c3296644cc9bb845707a639fc57140bf81b613fc28285070b2e2504779845301ca284c60b8c01011e02fc2d187cd17ee50e2229cb4308a62dd206dc4ff0a0a141c2e985db128209ac10384cd09921d341338265003a005c06d830f02460bac30082db233219dc05d83d312e51d3627f85050a0e174c2ed8941059a09ae2e384cd0e9a09ac643826704d20b7e18882de84d7048430785c71b923bcc072853104d61d563e18b3c84d752cc3aa8c251f9e40547d58ebd286a09aa3e1cbf5011e283a3aac53d025114c67228e391c820df4298474d82460484307874d1de6039454e89d7158e023c71a8e451c12380c708474d8e16048426684e91b923bcc3a694b3208e44cc1e982eb85d62b5a3a6cac5124e1d346a9470b899a13247cb8cc486db1bc4280868d0b2a174449c836c8d6b438c98e92d083330cbc0cc460ba57a519a2e4c38f268d169e1c4911087f73a6478f82688563) (ReplayFast.packedGroup 6 0x3fa476f82c51e1e09fc3038031076642141db8e8d007e42cc70084f70b6640bc301804b039a1ce439b919b0fd6000426081470ca2025c839404b83ee1f5c02580491c9e06bc44b45e383ee183a162cf0f04fe3fa41db8e8d07664214859858b0ffa1ce48cd8001028e1ff439b876d04fe38049d4838f0eb644f472784c901de3e64039807103ee203c495823920b2517432882c48b6703242f693848b3b127c24e8bb285630e3c2158cb10562417c1e98953126915fe21b85c88aeb1ce4018827f0e3d152645e8e7a8337066c325453d89ea213229dc6d3185d0d8e0d9853a803300641b143598aea0d62204c6cf0811041608289b08a631b3c29843a581660e920dec1f309aa06f4264907903d913660d6880485ff003417f434189ea0d021c1cdd91f0d0d8e0058362865b136461c430b8de23cf2170c70706b908ee2f280530bc5074e378894a817f16dc1f240bba9ee004437886ad0c5223fa04cc0bf0176178404c838f0ec616dca184099817e02ec3b18c030236048411d95ab2436348c2db93210dea480415681b3061a074c04c8a871f0e2e64a7582e081330c3404c41d38ec616dc37a9201061a074c04cc7ab006e310473c809883a710442f0876320be348c2db93210dea4804156830d0b8e2a1ca598dc91f0e0c2c021860703a602bc5558957155d074e7978f871b823364a7583430f121f9c196838303a62ccc2368b2e87072d742368b58865b3d347b083b91b590c2e59e8b7716522dcc5528b5113f623ec3b3881e85c32a745558aaf0c760b8213bc46d15be2c5c0bd8ae8847702fc05d9321250602fc05d823b0bc102ee05f921b0dea300c0d9830d017609dc18585e30fa23e1c08d88548617486c13b830d0fa2175460180bf243609dc3db80bb2a5a1bd4ad581b3061a3e1c586822905c60e6463c810b0ede3d9c05c83e485df1e3c6f0873b1dfa3eb46ca8e3484ef02fc37a839301760bbc13b85e285df02fc1c9887481770bbc05d8129017e300c15686f5061a2d344f9832d0cfa2d0c18588750b720e344db804286170cb405d8c03055a0bbc5a689f3025219f41ba80bf243656ac8dc830b206a3d6c1c6838313923402196c0bb025256ac59b89f3243614f454e42ef81760bdc17982ef14aa2ce4096832c8a7b20bc59e432d93e604a437387e485df02fc90d86f5061a0bbc34885010c4a15641c985e3227e09de2d9827685df300c17982f7017e486c37a81b305de54b429e82f305ee0c342ea832d045308a4116858f107d0bbe17982f7017e1bd4177838d0a790bbe05f8c0305e60bdc05d86f500860bbc29ec5e3227e5154196c09d1f0d0bbe1f0809d214a23a44d28d85083e300205dcc03024202ea170caaf0eba2aa2152c1d304a63d3a05dcc0301760bcc17b80bf24361bd4ad5830d00220a94348850126ba18942ac83930bc644fc46885b328aa22ec79185f7234a01844518b991f0e025e4968096854b02ec37a82f32b560c340d980bf054a175441580e4854b178c89f90f7291203920adc0d5196102ee6018121061a1bd40ad85d5243656ac60181b3054a20ac30087a705d6162416d832d002e265405d83e1190d0a9618686f502b617544db80e482b7486cad58c030242056c3db8c870e8a099c762415b817e234437a90f727624a0c8da8c03023604842f1913f03660c34008854d00c2017445d82a50bee17e48d082e1125a056c89e42e1817e1bd4a7a90f711a2486cad581b3061a004417080271bee26c4a3a42e18bc6348c89f883f1f0e3cd40cf807b0a923d5a152c37521ee44fc2f18043054a24b441f8f870a290a960088c410c0909ae0208433242102fe02982e1054a300c90d86f52b5606cc18685c70b3a17944d18a490242046c9d58c870f4e039409487d11de609ac2bf82f1017e295c99686870a7a277c59e40bf817e0bba2bfc5c727563bcc13580bf060215fc0a3889505df0bbc2d048959de64cb41f786870a7a193466e8f2c8d0f26141858f5e85c30a9490d86f52b56300c18686870bb216744d182e1149222545624a49a756250244acb011606225430a82f1013a292472442e185c20a9418686f50d0e17642ce89a31806486cad5837514b2294e64387a685c304a434385d90b3a486c1708c028d0f294c152cc0324361744343859d0549225656c8ac4854b174c2d985d10dea16842838505054a22545628b01160618547fc4687ab56486c69185d32475167690d86f52b5606cc34a859505ee0bcc04e8687028a2f842ce85d3247622b452e8e3e8b3b0bcc34a86f50d4e165c3558c03061a1794674859d14b527864f08a5d851250744e94a5ba436300c09093a9089203946ed8aca8b3b1bd42cb86950022165418689830bca486c17b95ab03660bcc34381450d4e1aac6018121275253ac22482a50b3a33c2343d21b0dea56ac0d9830d0b722654a8e8b0d0d0d296609080e494af15b49b18f6694a7014c5d6452588be1174292836e948f06bc48849e98a0e37ca38cc0c30e320c624f3c6e70dde313a4efca0f011629d24d7c4111bfd2686a9c9288909f213c20e45138b3e144c0ed8cdb01390e8e8ae83a292a710ac991494380ee004401b89432a7d245e15e8b48919f09b47d748bd876e426a0a7c065029e165c9b3414f8d56053a44ec20f095a51720a7c14f02423cca0a7c6951fe6174c03285970b2a)) (q (ReplayFast.packedGroup 6 0x44f41b98509008f52cc0234453800a07dc851811b024621541cd8f1707321dcc1da81e107220484318862f09d214246e0844108a60c0c89e82cb008e1154a594453800a063c0a38173006e1f4442e83751d850ed60028855049a2592023d2bd008e090e04c83e724750786208943b1ba5011e188824319b20e44015823903ee428ca75811b02420b447ee828519f64c6c35f86cf0c86465c81985df008e2414030803b1b82114421083430f0a1cf40f0932f1b6a30320f0c1f703c22fea023c1f70622090c8518fdd0d9e0b4467d811b263640cc321828519b20e44015823929d6048406383b5150613a42848dc108420d0c8e987851b6a388c39e8046876b031c1da83d58d52374a121c0052146048c2fc82db04ca3a6413482cb0526090c0638979076b0e4431782fd0c6213a4284814708220f1c6e0431183ee428ca75811b02420c4464383b50812219c22f94031166131c5f581fb1e263c0c784864d27590ed61888cd92146048407287548623428c090805d00c20c4406383b505b603945ee838f07aa114a1dac0052146018402e8311018e0e6c08d812302422154ac1822d1e2e13ac26d83b501ca1844229c391214604846e08ef323a50ed60028ce90d7e0c8c9c682fb12f63a0a1c8d0a30242343c75e4007800e3af21bdce5f062700140a48ecb0a89001e0038ec0862300142ff430f800a2462186c56b1d963512143c09905a109f6069884684af00147b3421b939a115c144421998aa319c2c18c6283af373422941bb9fea3edc7fc8caf1d6906667fa850f1fa9065e27b84f12025016633c8058832316e49ef40bf817e0faa0a8c511033103ce2348e02805f1544915400581e6335c682802f1ab205446c193491aaa09cc0028509032e0c44369830d032235c4168851700ca117c309419181e6335c68281511b064d246aa8273025105466b881511a0a03cc66b827f006206ec0fd87f10e6e15d43f58d6d1bfa4db46aa40f381e6075c6c140f39a0a1b5c0c88c2d196600b40798d7b27b61cc437d80050a120d3c28b8d7106ea0e143d441d79a0a06440798d7b196600b46a58d55000a06ec6b8853506ea55ec6ba402f805e05466bd80f3a36a0012017c30f062200bc6aa935d005e35546a58cd726da35b46c184ed0c9e09f41c888010e7621cc682402f83760a1c0fe852d055a07441888d05041e09b455f4005837605440798d5903fa00146ae802f010a05440dd80f31ab207f46828c2d27b61ccc37e825681e7075c09080f283af357410c8c2d1ad2075c2e387c31a6d0866042857e83af06ec0a88d5d09de14b468281fb106e1ccc37e904722ad062602d805f004d05460a88d7b0312075c6ae80851a6e35a42ec821a83130544079c1d7010a335c0798d5503123572079cd5d061e0c349b693491ada08646c180cb09f244343c587eb062603cc99d94c0862709fc68241899a0a30b4139837b1b1505466bd8191196605446bf80530312086e6ae83b51aea3594355888a83130c4c0c4819702a235fc52b8d41032232cc6ae8d0509fa1b5c0178c2d03961ce43868779028e0c3c18682f882a3357468284fd0dae0644659802f185a072c39a87e701c60c3c189830d077205446a0938f1aca21c499d872e82a313f401781cb0e720ee439a87e70e1a1cc43f081510a921de2002c1d70322086c682800504f6332a12bcd9f1ae100160dd85111aba095c10d8d0503ae00d43f881910e62332c65a873d050e001210dc21b0aff06440eb454983460ee4896932b19aa1de42c886df23da4c2c8b145438d1e1a6c256453184e24cd228bc431287913062ee85d5136d02be05789ea891f11b4989437b99be3572195c0c7004d08f663594fe844f013c1c2806683cf0cac28b41df852a266a0ecc90d102632b4a2a8531073107362d6823c836b0c4432484ae821f23e4033400583b200140ef40079d7219340038eaf083e0df42748e9b1b5e1e2c3c387eb0dfa123c75381e70c0e3aac0729334800f001c1c78eb4800f3a6c08780071d75043e0fb81fb1dca3a9a003d29d1d6a1424760842b1d6e17ac75c864d0822141c75f84e9044e188c072810f1d6225cc1bd8007089a31c2087c50909d23b042158eb70bd6104475c864d044e188c73280e5065e3a6c0da85071d7e133429688611d6615840878ea70a221f543988dc7039a3822087d52f2222331468183d3021e0b6c67742278a123b0475c864d1d36141c75f84e90a5a20043fd873b0dfa371c70482271d6221840e642278a1e0dec2a141e79d3600d419c86071de63ae41be8daf0f1e1cec4468ead040e45c47588eb50a1e0ce4113852d0c0e3a6c01a8daf10921e3c2e3873b111a3ab41f5894103ce3afa113c64d1d71079e75e804d03ce3abc3eb8eb483cf3a6c760857b067200d46d7878f0f161cec3df888d1d5a3ae432681e71c1236041dc822722e221442608eb083cf36bc76080350f1e1cec4468ead0246046c66b81e6898346ac75b43818bf2339a1a8c5751b290ac66d28350809715ec158932f1fd20ecc1db82b11cc215240258f0f0702275470643819d0e0e042bf8e9487031ff42ba80971d010b16091811b0f565462158d3dd009507361c090f909921c8c1589376812f10ac980404ba1763fa41db8e8d27ee3fa41d9908521664c047f483b3210a42cc0258b112189012e20886070886) (ReplayFast.packedGroup 6 0x1843c4810d08191e2650480d90ef3028c3d0477397a22f3c3b38ab70a7228240d581b305ae07545d582bf27762f34085812500ba1f7c5e592ab06c21b3c658876d0edf1c0c062476780ca0b5e5e18bd105ae02645dd84770ecd0b5e5e88bc308ee0b5a3b6c10b08ba05341ef42d7979e1db45e88bc3165a14dc50486e7262a1f343f787c70ee206ac75094ab0cae097c5e986b705e60bdc5d58bb514e209c416b476d97761d9e9e78763857a2eaa035c52d00d516ce02a85b287e730541f98c9e8ebb1854830475b8b0a3bda3aac6f10c69199e7cf8fbb1f723efc7d986671ea11d4e79d86ac883b10744278ed91d811cd64cb87a685af04b416b472f8dbe3c5a395ca13182a2fa4aba8c0a8e3f397c6ef814883bf077c0fc81ff1ee5077e7a381fd1dd5001600281de8453001411441d9800a0762260c00509811c3e002892a8bf700142fd4693800a1a4a386c00512851c1e002892c8e0700144574701800a21ea36fc005107d0dc6002837086db00141b646db800a320a36cc00519d10bae00282ea8b8700142e1448d800a123203ec00500f91b5e0028ae68da7001468941eb800a07aa34fc00510610676002819c8d0f00144cc4679800a3582332c00518d9055e00281568c9700147654643800a28aa31ac00519fd0c2e002830a830300140c0462f800a3bea312c0051d31184e0028e7e8c23001473c4573800a15ca302c0051ce1180e00289628bff001431a45f1800a260a2f6c00512f5179600289b28b9300144d145b3800a263a2d5c0051335164600289148b13001449e4055800a01522c0c0050d3d14860028520873700141cd457f800a20b22bac0051055159e00288288abb00144134549800a159a29ac005102514ce00287dc8a2f00143ec450f800a1eaa27ec0050f4913e6002877289db00143a944eb800a34f2257c0050db51296002876e88d3001436c445f800a189222bc0050b11036600280d888ab00142ae4453800a14ca1f1c00507c5033e00280ce873300141cc419f800a067a227c00513190fee00286f10ce618921eac005002244e42578f22876b00145be801d1e890e960ca948687232dd45bb8dfb16f10d761828aa2865f0034a37432b807234c2188c37d2b010c360028988858b0b3c19182c5013200144df869124150b1609091b501324fd497f83751c65097ea5485371709090e16a9030845f15b4113c3bf0b41088e002883f196d079e00281af12250786002805f196d004e0848012821b0e94013400f801e097c08641b78b6e08ea049d0272425011e00281f721460484091806b0126404c023804b247603846e083b919b20b146e940e1800a00ec1c793a92602183439584cb0a120ebc2448e8a808f07dc0358047012652c40708dc11e1e53ac1c884211b16506c7c29013032e00c41a287890fce20943c282731e86158c0f0837500c206dca5d923a836f1b7c37d8f5f036e35e44c38fdb089a113c0f3835d0cca16ac2f841e1800a0e440358f0f008e024ca5880e11b8207dc85194eb0842362c0908db5283640548098f85190e1f449cc84a519b10386023824300d6024ca5890a302424d9c28484c7167d024e035809304463f3a049cdd3214653ac1c8842100d63c3c023812127ba1aac4c280932836362c80a94951b69024e00281f721460ce44a0860d27ba01ac08d8123286a0c3491d406b808e0e4485194eb01c2336401581e1044e3704228837d06861e2c3df806b1282374c91d809306fa11e422583eb0b8e212428685110a1e4ddc7aa409383ee428ca758391008e038466c81e1044e3704228806b0d56004432683b50a0a369c667902b0132167a035c37d00560d0c3c487e70f1e1c3c3c287e1045e01ac7c38deb07724cac6d681750125089e6e9800503ee428c01d8227024648ec1c787d70e564d9c02484cb09120f9405f83de83c30e44a758411084610841da81e11b8103861c894eb01c2108c21083b51b824dbc6e940e1800a428c01b811b024628f400281f721460c4408d8e7900920382188c005214624b401b839129d6046c0088dc108a20df418881471cf20f1c024832a862300144c490a2845f3d340fd8eee808f0014023803721460e6c04d4047800a0e4466c802b214653ac02383b508460e6c197822f25e60c449ec837505a64dcc6f08d2d1b8108bea758391008e0ed4211822f269a3c3c8098cb91f550ed67898e2f20290dce0519246865f0014851839b10ce0b6c9ec839119b200ac117804729d613ac1b9832f202a3ffc9978816865f07ec7b1832f1eb10dce7878f131e120cbe3268580845f001402381f721460e6ca7581230242131c5f580e503f6144491881b710ce0b6c7898f0909da0cbc2f5928919b20c44979938f045e37ac782855f09b61c041fd870319e5090e1c7923a84474eac91d41e18b9248ea070c7d72475011e00290a30736011c11583d5199d011e00290a30246046c1da839b03c24af40238223199e1aa4070824305f10386002818f072207dc85181230242051c0b980370fa221741ba8547018e370422883c6808f001485181f7073608b416d8373008e114c35f83231fb9011e00290a306e618c41cd822d05b64af4091811b076a063c42a8121086e10b4070890500c200dc497804686e700140fb90a3073608b416d92bd0246046c1da804900220bcc17a82d12056))) (q (q (ReplayFast.packedGroup 6 0x3e1c4748d8112fa361438f83cb084a300458281c301ca4624784407d80aa06bc001859d05ea05cc9b8813512823e1c78b8921227255a202ac1af05ee0564002887f05a100160d783708007167417b80030d7e1bc435086a300fa02140b281590126066c072813105a2042443f850f0426001405c8ddb0e55001603e80030de20bdc2ce86bf0d421a8c04994b1033603945fd813102ca0b44084850f04263f740ac80050da64aac26a8055127246f2109c54718e5015603e816505ee000c2ce86bf0d42024c0cd813105a2042428781591fba015437894b101ca2fec03087c4826304c4494419b9cee0bdc2ce80030d821a8417a807d012646240cd81650d06051c16882910d9a0a14308850f008e330c620860f07860dd417088c907a612020cdc2491a4a39da049c07d02b2059417b82f500061afc351934b1ade434426984db012646241328625083a065411f804705520ab422191a5062e3df2049c0e501260ab4098c8190649024e049823f03e6184414a8fbc812704a47ee8dcc80fb000c350859d0d7e1b0435186f1070623a46c0932f195e22fc0d78173031e01f4072869317f5000e04980030336167417a81af02121cbc29a86df10aa09149ec92bd0bbe3b72049c1310006066c2ce82f51f0e33844c28d970d5606bc65781731236063c349875928c6024ca0641318006066c2ce82f50022011c0d881311e6e3e1c4c286ab009a1e64523806117f504c62ce819b008e06c400182f50262084c3638297054204a40d782a30a0a091617a86df047e4f6430986ac84270bd42ce819b0006011c09885ed07320e0c0c28671045a0e6c1534131853a14cc1cc8383003a4a4a001c19b0b3a0bd417b816502e2056409882130006115c493421380aa5344122887e8007000c17b82f50b3a066c0b281710262056400882130d2a55f434386030c5e14ec91a83e72119084e2ce817103360bdc17a8165026206c46ed80850d5a177c33988650426247439542139cee112414a850f0a8d000e2ce819b05ee0bd40b28171026206c41428683028e2b0c97787770ee2084c7d48ddb000603247868c112021000e7608e9b1d7a1dd43fc88010eae1cec00187f084270bd456082512312455486d8ace836303941478e648263021402381b11aae1ab42ef86630ce62194124821301ca399447a825105d6028c18f89dd15ca2be457b813115690c7e18f8b1915d6492c55d431f863e1ddc3b88571264e276a2b8d25522aa2ae2109cac315822b4492a8ab28363011c04280110af606c456189d7158215c40d689710d0e2acc9378ad08363039473282910a1e151c4a0860e83370bdc0cd86c9036215ec109808502ca05642d980470ae20b4473245718b4a2b0c4eb92ef0efe1df438b87ef251a172c56485b715a1084e0d886ab03361b2420b859d05ea0bdc02381af02e604e4a3493ef0f8506c60cd86c90b3a0bdc6ab816902e205742d98047036203947c385710b89066e2ce82f500220bdc2ba85d10426189c34b86730ce21b2c023819b04921f0e0728ac315822b3c9258ab283371b1c4cf819b04991b2e2ce82f50d961be67c381af12411b2e17a859d02ca05646b785ab246a0f9c41e462785ea167417b80110aea174410986ad073205a40ae86270a4e193e02a81f28c4f011c07281b0842715d42bd86950c060394313804712e2275c5688ac104262aca313cd070a4e07cc7ba89948ba3177c34a86030b2a165c0728d19064a0b444c888588b3b16742e882f50c4e46240724627a1b6400c20e817102f1174617b82f50ba22da424f8bd501ca16722e8c59d25de1ddc3b885d101ca0bd45b082512312455486d8b8e8ba3167417a849f17aa03922cec2f71676059c1824567860a2cea27cc6df045912067838eb50d963fe220dc10903cd0eb61a786f9268d0c862ce9002855f2d9c1578b5283af174c19081d68753417479282752039075e2b585b707523fcc24081d713d217442da85b70d9e106a0ebc56b0b6e0ea47f9848128de3e341d685d109f227a4443870f0e06075a282c91b130a193c66e94a289f314143134181834e253c9268c5114424b4c07387c902fa4a62002c00500aa159a0afc50109f20d7a02bc057002e00f40a9815f03011eae4e080468f534f0c69882f50c611e9628085dd08be15623c4c3cd07c915761be84ef068510ce21994f88a7b0e74872853c899b227c71d44a187260faa203c06100ba238c4754385a36a011a0e3cc09169230142c58c1e82f3104494e845502de10440e3845526e206bc01d8385071e01948e181790992133417b84a1080e042c9099024894301743518697002223dc03281af196212840ca81250aba011c36988411011157618b8ff089431a4c73b445588224a741c78ff2838f10440d78011094254dc02e8061070a0e3c47b91c312221574266850701ee11542068079196210440e38b99215d1dce1828b6e81d700c407581ce8ecf004407d811703cd1d8e0d78011032a01240598a508c83004402f805b03cd134600883d3009e079a1e2c0fd29f10b5e08581af09a2079a086c2d71776026408642d785ae0c12086c64114122f3c0868bbb078a21a2320c10d17760b5e3b18bd0821b2f3c16b8bd1141206ac3b38ab70a721dcc15693bb179a19045e592ab0d9e0432320c1ab0fbd043602e8361196219040d98bcf03aa) (ReplayFast.packedGroup 6 0x6ec0eb8b3b164e2d7c1528b4e83af472c3bb909d03ae27cc5908b41103e2cda0ebd1cb0ef61d8414181d704a62c946c989f683af1bbc5aa86ed13e906ee0b38a9d15462a7c55091cb0ebe37a20c8c0fb000601e417a8169022e03dc0d7818505ee1afc36386cf0c6a05540cf885d0c5e14d40238f8702ce0d720c2c6a7000503ae06580ea82d3000c353805482cb3eb478882731d7d058634e86910731054e0b58f86820f05ac85240f58d520612049c8b129f640b202ac0550126027e08d81af02d1024e02a815900061a4434e81af0022024c1cc809f0c2221fc07a807500ee45d42bc889d0a36057a07ac10703c1036606c8c191e01036601a80311d5d024e02a8093013f01c402f809a812701540ac816b00061a4434e82f5035e0bdc43f80930b7a064479b8fb7107a2392049c4a510fe148c44e80651b5246d405f8cd119a501e60a980f7035e17ec08b850e80ab015404f812100f101f60d786df193101e600180fd05ea06bc34e815500f23e1c03e8635022e215203ec20f21aa11a203cc15500061a4434e80f701fa01540d781f7002201e43678635041e269c2568065075a15fc234870310f202cc1a680dd1b6501e60aa800301f6015407e87a901ee06bc00882f7103201941d6857f0e06397c73e8b3f17060abc998821080ab1aa4001403f9d5e3acc1d98ebe800701e40b780790d5600fc02a80650005015603e805507d6233201fc07902e200fc03e849f00aa39d4296812901262c844f98b43169206ac23985ad295501f602a800300f2127c01f807d005e39da03ece65025239dc7798551021a30045a18a1317ee1e7a03cc0550006004403c80d900fa39da06cc00300ca094203cc0790e02055400884690166238a03cc07907ce3fca03cc011000601f417a803f05ee03f407b80791aae075c2e985b70b2e554c6b38e7d1a8e221c03285fc80fb014c07a40798de2000c11d805500ca045c1f287630c8100fe001807d007e01e404f80f701f63c7442e81e50ecd01e6a8d803f85ea01f402a8003002201e46ab803f049243ac0f29086807f000c02a807d05ea06bc88b8e7d0412248426984cb09b600fc03288630aa6103c10790d501b100fe001805500fa0bd4104809f035e24841128161007e0bdc223884502c900fe008803f11d501e603c81d9037608260aa80f701f6217423441bb80fa01e491a8055000607dc17b8147013e021449981bb1cca53fc8c484470e5506ee4998e6517fa53fc3298375267e0fa40dd41d9835e01f4001801112e243ac0f2818f032a1ef40b9816980be0c3a03cc1af00fa15b4abe8079161a11a40b9416595ba3ef20b0c1af00fa01540018109254e4ee436f91d505ea4f62058d235016101f6001807d00ca06442f681690d2e1a8c24e83e5246a4af4818895508b2091203ec6a30d560bd489f92b90d5605c40b7805505ee285446d816480ab01f4001874d02c2015409082f711b63c1c7138165a49a2cea0b0c0550242000c355809f830a06bc0b9818f0c8101f617a80550242000c17b86f100fa053c35586950b2e165404f81610c05027e00886cf128e346436c955901ca027a03ec6f105ea015409082ad00060bdc03e86c70d9e475499088d10db2127c0b482090aa255e41f292bd03b23e1c7448c7718d22dc419d879518c101f637882f500aa0484156800300220bdc0b28d570b6e16e424e849f0c0a51547c3867f1d1231dc072807d260238520b2c5ed01ea269a03ec32129fd015617a80550006076c166826280ab084c0388547024205c403e8055000607dc0a3816506ea09461f58ff284270564387416592fa22aa03ec6a100aa048434181470d2a0594109839900fa141c2a3850f0532042c34f421380aa4a1c02a81210d06051c03ec94100f904467fc8eb51f921064783407d87d6144c7d18ff91d6a1d447e4405582420ab4001801105ee1bc402a85970b2a053c0ed843d254601f434a811102c3174c7f941118be21cd420294ff099901f635580558006004402a817101e90156378941f0bbd001607d81e68007000c090807d05ee059c02a8111000605bc002807d05ee3f0c00880f701f603f44858dd51f1a44ec7d88d8d083e2e0a002c0050223000c380876680fb000c0aa846905ea000c02a816b022201e448d80f700f901e603c93d880fb0bd403e800300aa1a84321869502aa058408882f701f6217431791dd064901f602a811100060bdc17a816b02c20554109819f02120044192891b27b201f45f04213800605540b0816b0d921b04367811105ee06544b6819b12360aa4192419b89ca18ba088c12100050156001812100060bdc0b7805502ce3ef203ec0150ced0156001816f23aa05540b082f502d6004417b8f87117e0c94084887f022202d43de400385ee0bd42ce800300aa01f40cd91d504261bc4ab4843904a21be2109c07d0336167435682130b3a015403e819b0d5a19c433791d505ea0bdc128c1651ade04c45a58624842706147c381af0e5d066e03e859d00aa0bdc0b4817102ba22fc1928b4b10fd024e7c382f711b6286c1f5838d0e3d01f600186a10d2a13fc22f855500a6000a02ac2f700220bd4001805500fa06bc2ce82d12a5a042427c860f1f0d01f6350869509fe1464a9686d923c240aa02ac00300aa46d4639405586ea000c2ce82f5028e015403e86ab26e2)) (q (ReplayFast.packedGroup 6 0xbe2a7855100a607dc8048e411e1637c41db802d1b8e45340178fe5200a1cc439c8eb908220ac421b87af23363fec0c8900a833b136c22d4197a02e08cc7c4419184fe17ac1fc86d5220e11ec9ca4169828e0c0a0acc7a705be14ca07ac46307a60e9204dc3cf188100068da820b041a154402981f70b8e026c45f8f871b02361479f80f5236a0524210876b1c223c1478883290f0a1e441ce83c327620004781814706ee187a000c3290f1e1c849cb8f09000209bc4338efc813746d42a780530a96004401b92dd013a138c0ed939f013622c447b807127ba16244bb8e07198104d68da820d00a607dc09a8929251622fa09ace5b051504ce90d93f71bf23e1c8fb413180a607dc7838131041a3edc0998039026a419ca5f939f11b504d60fb8131041a3edc0998fc91fe255fc20985af1fdd04ce7e48f0711de264c37f413180a63fdc783854f0aa2152c0fb80110b8e46a48a6802f1c7e3ad42088d9b1b8e13142af85610ac61cc41af8fe11efe1ebc67b847b08020fe47f74107917e0a2a07ac8531c823c2c80488b71fc903ae08392ad1161037646d8f871e2e1e9206bc9f3164206ac23b918f23c9024e3aa863080f3024c20880d70d521a9c05d80eb1fce51f416982db05e637d403c829300ca059c90b407980f21a9c06b80bb0d52024c075947d0c5637d41798fe70bf250040e0816111760194a268167008e45e438786c313a60dcc551407980f2035c34e8691095a019493a40798d52024c075947d05b63f9c31585f900f222d414e8160812717e40e086a90d3a1a9c483935501d6035c00180930176397c06e935d0d6a171417980f481bb0cac36780dd22f20a6c0328125048206cc7c382f902ce0b4c72d921681bb0a3c02382cb1cbe0dd417c8df51c420b3455784731551024e35385f926aa1a740b0800303821aa4483818b01d6035c1ba94010d220cac05d80dd01264e2c9ae826721c612342e291c505b60bcc00e845d06c23e4c0b38047106a3d72049c2930c920a7c14e840b024a011c40183172866024a06ec06501af1aa435385f901ae4d7435a82f505e6037409886330a1202ec85e90a501e904c606b86a90261037606b85f90d520374319813181d63f9a06ec0d726ba17e4133801d05b61aa435a90e3207a1a9c26585010c56142405d88d918d2385c11a83af06fa037463740d78bf2500435486a70266035c0b08293053e0a7409885010c56142420590f1000602ecad2832b15b6102c6e790a505122dd459e80e9072104c607586a70d5217e4319947d05b60b4c2088133017637d423a874a81af04cc354869d0d4e1a442fc81c1017603ac06b81351176145c31988ed28fa13b416d82f3026237d4a5994fc826b1a9c05d86a90c5605642fc897e81af1a9c05d8003026617e435481350c5605649e1826901ae44ac17c41599bea119c802413583ee1a9c07580bb02661aa434e86910bf2070445d85170c6623b420884ed28fa0bcc6fa94b31cbe34a4166828a826719240b092132206462435485f901be04cc20683d70b9d04ce2fc869d0d22484c290864902c2070431588ed268504c60b385bb1dad03d6472828916ce2e1c59f81a5170503ae58886a91fe502ee001809c80f308e40ea88dc8007000c34881af00f2127c07e82f5000618a4208818502d20bdc07580f502c202ec0c8925d06623a0c349813505a20a5c959864907de04167c384748177000c07580f5035e01e424f80fd05ea058434e816905ee061431580bb0c5210440088159006e0414084810b2516046c2738d3913564b742d983250492199c4da8e7d033904160d7815908a600dc04280110a1e04943088027055a0b4436c853b0146565c02383ef0d86135c6b5894481eb01e424f8185000618ac05d8629035e05a400882f70d820bd447388ed28aa0ed436780fd035e539c0238fdd103204c44318325090903ae03c849f030a05a400180f508be03ac8b486cf07a903d634e800281d7000c03c862b030a05a422f839922d215641c988d080f303ac001807905ea076c9cc407981d6000c17a813301ea03ac03c818502d2000c17b81711a5e04140cb86891aed04160828166832f159c082c689190903d617a80eb035e05a400182f701ea17dc0cb810505a24d54084869d0d2205640dd8649052e011c18b89c68377066c7ee4197800604ce94a8d6e820b01e40c2816905ee041435d8e4712522d0a082c079035e491207ac2f705ea03ac0b48003020a03d409986bb1032477432392950d9e00dc93a8d6f1fd504ce0b88fbc81eb041417b80eb010a06bc0c2816900060b4408486110146063c07a853b0d7e1b3c31a85df008e279457986c3078103d60c58fdd006e231a075c079035e0614001860705ee03d40c8819f027204cca1280eb02c221547c381bb032e2da45c98937234a2e320cbc00300f203d40d78191033e04cc3548139284a065a0ddc185035e000c03c80f50322067c075813302c221547c386a9027250945a1819788aa53ea075c1af000617cc03c80f50322208431286bf030a1b3c31a819f026604e4a1281470d52065c7c380ea832f4a5449040eb9d763c347fe8fa9032e09cc0754191831e1aa40b94079822e03ec07b81af000601e43d4819105ea038c0c281690006181c00882f70d3a1a440b081550336169442a819f048e0aac7c3890b02ce) (q (ReplayFast.packedGroup 6 0xb4c06c8df51b0a360447482ef068902e61c985dd0002048c2dc88f90c2e547c813860b017230dc1768228821f015c04c85b90b1e014c89f88d10de211849d892b901722084181405780ae17747db80570de21bd435f80010b72004447c8ed1099e004c181405780a644fc00085b900ae0e4c01c810e80af08d4029913f236a08ec00085b91a12300c1c987b7190e2d2c87984cf1836500c4d7805715b6227c7dd8be919fa2b2a02bce6900ae0f9211dc053227e00042dc8501072647845a5824c846b08d4029913f000216e41c98a52846b16e4029913f00020e4c0878109190e00e40928187100648dc14e839905d214ca112c06507c9088e0d58718842f085c5888fc2842f181c9d58fc1042e3f0c7568fbd260210ac7dd8eff1c6e0d447dc4217924639da10ac3890f1102ee05d859e84271a641cc421180021e920ecc15f0f4a147c33a951c828b051438481d91bdd05160f08003028907f630094690b6507960c782e683b330dc17981d9246a07860f785ab05ca341a0ecc577161a0b8c2d941d78dde35320e4c68f0d360e620ddc0010bc106960d28211013206ea0d2c1a5151a11b454841bb834a2a34548846d152207245258dc3151e06ec0d28a8d0c7626ec40587cf03c2272a0e4c1e514fe06ec54881a50b622a320ddc1bb14fe2a440f28a4b057e29da0d2c1c914fe06ec54881a5150a11dc0e493cf14fd07264e581a51522075c0e48a7b034a2a1454881ab04be56ac54741c9839207f40d28a8510ee2a420e4c1a5152218f45428a8f03b214dc53f82b727cd06960e481a48423473453f42098dde1bb20fec09914fd0796548921b00ca07620f0c46d1b6d075e0eb8a8483b32a140eb8a85151e272c0d5825e83af06cc15689cb0dce11dc98a87cd0fde4414547853722c629bc53b82bf0566292c1648a7a837706ec54841a5834a29fa0e4ca910366019452589cb00ba018400881ab01322a3c6e187df15120d849718ee114f61e6c53780b921d2093c25288fd19ed06960328a4b034a0b0454841a59396017403281a515124aac1b08a910d9e3b844e581a9034a2a24377831b0efe1c5c08593cf066e1e0c23980a314de2a2c1ef824f05aa33da0ddc2bd14ed069605484e1152106360c1818c833b322c239846519290656794906083233d940fd901e830b102c64090e282c707f4776413585e20cb2022c1b302120112099c64d006209fc46191670e6e130c3f58d9882630e1c2ad412b9c565312089c7450a021bc41b68f4a820f1f1c3e687710b460b640be80c2820b06cc8b586f3020e399466786310822044c08294771b4e525416982f105b636f428492170b8a0ae2089c1b322d61bcc04c8e652416041c69d91c5008e1b040898e471b6a218c45184d70caa2c6c0ba8abc822755b4126410783664912082cb4b0dad04060de804681d750ac18c40cd82064792049c7072511015e1ef90e91d9901563748d6a801b061404e400580920f7a000c0010a9e014c0fb921b00ae001420891b51f963c2c44c86ff298e003485288a3271a05c402a945a800b153c2a88349000a015c90d800103ee3c2c75c8fcb012631543b593ce812703342db800501263bca066c0010aa20f9409840578002154402b80b799da11ac23b8c9480af0004002921b0aa2042c10a81a1030e04d4106820b190243cc6188c3308ee4bbc5e4812b14650016002820b0002153c2a880530a9607dc008820d26ee02dc8048f0b1eb63eec7eb80570ac23f94381805b00721ec40628fa71ff609b406640b78aa2014c0088cc1022e016c08e867911be143c08240578b8e4024785800d1f76072413d826d20163e9c017c0791b4d0016000854f0aa2014c0fb80110b8e00148048f0b09ee003401781c90b1a1fa4106873b1f7620dc13d8fcb069e402a017c55f0ac2158c7f28f81010200e44378163009e0312006c0eb214900162a8802f00ae02dc0068015003a3644059810b000a10442a8854f229a082c000805303ee004410693f70cf2041c4d68132800b00440028100816f015c017854f0aa2014c008810b016e469446889ad07ca0da41e9820d00be047411140b780ae004405b804f11c502de2a880570226035400880b70189044e008842f11be0da41f28ff280af042c02b855100a6064423040b78016040202bc02f002216dc1ef8195016602dc062845c805f15440298011005e00f403b811300ae4c3446884b3034a0f9202bc02f00ee004401e811300a6015c1e6836911a255ac0134057805e00442a5855106de015c259402f8416153c2a880530a960044017860b1bca31a4654819d002a0e9c6c8419d8022016c46f419187ca2342017c54f002200bc2bb8900805f00042a8805303ee3e1c634841101fa32c4135842f20d100062a7855100a600440c88001229a397c2a2814903761e242ee802f033a085c658402f80a615442a78001229a06440a4820b03ae4af46f28475005d075e0c8802f0aa2014c1f288d10a8a236c281800b1b2223520ddc1910aa2014c2ea85b70a8a38541978502800306ec0c8802f0a9e1544029854b002246d402f805b000215140a485dd0baa0f943c485e506be15cc1d38cbb004e0ffc23a41bb805e15440008c68834b0f3c30841918aa200bc10693f7000202740d7886308e900be2a7855100a600bc87c8ff10e8e0f941e7870d2009) (ReplayFast.packedGroup 6 0x9ae76382699cae3eea128c4ef04a1099e1338ba5143204a2133cbaf174e0acc5de42319d1e08c47cd410f9cbe1514087814884cb0af46004201840204ac74e8f1284c709c4709425d8bd6105422683f682db242c013816d0f2d09060089091049a41ba0f8c38f07d506662dc85b50b6e07c4a37419384820ea20b6c07f033d01666408059261903fe05c871281bb004407f88df01f2037209ec9b9172904462b994d10325043e2c985770c9503ce1c7802081934eac010404f8a02043a002c04f0009025612e8b4a80db04f443540218332008201ec509005d00867d1803d00423fe499b806c807b00f475a8f0704e6032404a806d00423fe47f8841108623fbc6d58fd50f6a0fd204ac0951fea00847fc806d0a1200f475a8ff103ee04440b68f571e0e00c41a4938106ea3f540cc8fa304e61fc430d87310df603cc8a14199822201b40108ff90a124bb20b6cf07007a3ad4018811103ee02547fa80211ff201b42848ff106924e04103837503323edc32a827922cd04460108ff900da10dc7f94095a36a01b6783806d00423fe4280803d13263f2475a80950156099a04ac37504ca3342036ce2d007a264c7e48eb51e0e01b40558fa280db00f41318f071f92264c71680211ff217e403680471d8e465c03c883d11b6333c9fd406d840e0a3c6628de7190d0086088802100da3f2478384fb007a3ad413f80951c5a011c0dc94d91f4621447f74095804201b47e48f0709f600f475a827f1fe2108c04a87bb028e027471f82831282187a04ac11103ee01b47e48f07007a3ad41ba8cd10a3a56b404a941b23d2236a088c02100da3f2401e8eb51e0e09fc7f884230c0e0444891826906ea334410695ad012b1514029855a80433c1c27d803d1d6a09fc0188ff11f6e194404a924d0041025601e8eb51f6e3c1c7f884230ca201b47e4827f04c607dc66684cf0e260a1405c80950f1e1c1467e82c2812b147c6d7885f06ea270c2ab854480db3fc48da8ff50c9a00f475a8f0704fe04a201ec095007a3c1c0908ff11fea3fe4326891f1f6d00f63ce8ff300da3f2478380951c5a05b48918daf0f1e1cec01a8ff5007a04847db888d04da3fe49e88fa282db0484846403d812a38b47e4806d1e0e3b1c41e88db007a439a036c0951e0e3fc40b68fc92afe38b42098ff31fde01b40b6957f1fe23f242098fef1bc63fca0b6cff304d63fbc04a8121211a05b2135cff1082a1e747fc416d85623f849d78f07012a3fd4278887d04d638fc46d8e15028e21c204acff1012a3fbc13e841302da3f2213ec0951fde3c1c7f88ff302423edc145827d1ff217ac27d86510c461ffc4008039236a1e3439d8fc91b5e1cfc1ba8cd103ee48b213ecf07012a3fbc7f8850104fa3e8c1488fc904a63f5428e838b021d0a467f9843b26e109f67838ff302423edc145879d01a64f4413e8fc90a8a0a42145c27b04da3fe47d1850108760e020b6d37d1fe502567f98ff1085e0a2c7fc829309fe4ebcabf81211f6e194404a8c7d0022334402793b1289605343b78796812b3fe47838fb704f600449d78fc9006a55fc27f8ff106ea32f404a8e0502da33342f488ad0a3e25ba149c121085e0a4c9b88fc885270a2c7fc8f071f6e09ec06a8ff10672107c1488e6d2a821512148c6ff1b1607dc66688db107a00e428f88c709610a2e06a8f070bee49f428082910f3a3f24145806c852317dc2178c228517334401c93b100223b6a036d27d1fc23fdc2b08e6d266211ec99c87850f220e7c034806d223638fa141cf071f92151446d94d684d33f247fa8eb51ff2389c13494ad2245098e84682631d6909a62968fc904d2081c8b88e2d03723e8a134c52d008e3d5c7e485111c5a3fc4425864d06b5099e7d1802580f20092132c51d021d098e7db8f071f923fd41888ff084bf1044a7f91c90665084e346821284a70ddc1fa92231b5d09461be8793254a1572126c70311bd092602e80611125091e046808f051109160d289c505110906156812b077908ee02687d70416085c9fb88bf071e10cc7dd83eb264611d211ac4d30996043a0ecc10b184105a68da8e451c220e3c0b48ee50242011c7048e41121e04cc5888e4882d307dc8da8e451c2239044878b111c9204cc0908e0882bf012c861412b84f6233a087c5590002154a06ec6df1fd502e600085b911f246d402b812100a602e46d480dd227e234466886f1021e04ac0b48061013216e447c81210b1e004465f815f0f6505a6021851482bf349c3a2412b81ba3fc400080530b7223e402b80b901ba23446d4810f00c246d4668958700c244fc37891b50242036404c85b911f200442a28d851b0232fc210833f0f661e3c063872102d203b2087d1b51b522c542a2810f016e4292087c8d51fe1037605c8da900ae000404c85b911f2048402980110bba34241c987ad2a5a043c06e822d2a3a37bc7c3851f0c5a057c0d840dd80ae043c1c980b90132048415681d90252037459e8b4508de318206ec0dd00ae043c00085b911f21eb468485dd00a63e1c78b85c30b25037602b8001024202641c9810f03b216e447c87ad1a1202e46d491b500a643a40a4862d1b0a0374095897d04510766000952d0bba16e40ec84c105be03920ecc5dd000216e400885e703b20a4c072410f80020a1c02b40b980ae000404c810f072654b405c8d148453))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc9b9809903520084a5983bf0bb60f341e9870f05a21d3c3fa8549073243342d041a980a63742086c1a918de019408641a9835207361ba82848353043490d8c55191e0994767410d960a323c08681a918de28c437381ab08ee12ec3e98781039906a601083930351073604c943718a906a6647810d00421b9c1f08c8914622c14023804d07124f1c770819c828b0744453410d821a31541228304821b00841f3810d036645ac1658bc7028a4af2086c1cd035204343798c90839b1bd462a8245191e3b3c63786bf00424f3c358819c83531afc62a8245191e1ba451881a906361dfc3e78c8d1b7e4d4464491e51d9e06749558c6e821b28c45828c8d191e0a340869161054e029c61a87ed213a07340e881b3059623c2146c02107d636fc0108a31191a0f9c95e828d033a03ec1b291c4851b323c341895d0cad09de01c8b4b07b90606a708181060a29f212fce771b9a4f041008128849b1a247e6424b89420082123c07d2abd07661268a4d048e09dc0ec8b0f049a29344f582f115d619ac484829883b3097c58e81d90dc2092a0ecca4d05322b4413b81d905662b8403e804483b304bc12f8b1d13d6076458c8669053e2c1a0ecc29904be2c745688615149a27ac0d58139093607649d38b1284ef493457c425f80062934126c6c3049727ac4c08b06848f000c58e4245960a0b04647420380062a020f1c07d1a6105ee59d81291d9e2cf20b7c29904ee092a0aac003051104be5a4817b140604bc5cb8b9f178211b40aa82cf05962ab45ad816f03c61da20b7c12f172e11b4501816f1016078e3e791e482df0ab414681d100d64eca0aac12f172e2e7c2368bc102f6055450181ab02de4c543e587cd0e861d9440385a3048a2d6c06180a3014e0d8c59881d103c62ab424182bf040509161598ead1ce64aea0b7c065008a0ae47dd4155978201f4144817b02de05545d0416f848e280a0aaca0300fa0a241798b63025a2f6c5c4412f825e2e440b78155051105ee5b582a1060905565cf8b4901d205ec26f84730c321f2c3dc8155084d05ee31c864916b62e7c26f84730f96201c5a482b30c32196a0b7c00302dd04be0b7800302de280c144817b09322e745c48bc1025d05ee1448a03013a0914721416f974205bc144824d140505be0b782ad060a2dac1658b9f16922d6c0bd825e8543245c5cf425f85e22d8a126cba1048f1b844c08b88848b091c0458b8883ab0914a9982a0824f32940934161847207544738160846303941ca816483af049402e824c8383274c14489e103821b9c14c41c1834e43820c2ce091c92109471c410183ee04020b7c07d035e218a0b5c07d06ad05561f691a482a722e467b40fd81a610240e040fb87ce4b8c1f540f7808e036e6e6829880fb075c07b80fd01f6004408b807d0242000c06d882110ba242c17881550bae054a0aac631027a059c7e140db80fa045c07b80fb035e05540cf885d0a6a054c06d4135913608c411982371c61036e090800302de03f406d8631027a417206dc0f701f6075c08b81af02aa067c42e812100060bec09a92152b3a0ae203ec12101b6000c03e859b077e008203ec1d701ee03ec08b81af02aa067c42e800300fa3444369407d81fa01f40eb80f7022e06bc0018631143a036c0b5816f0022097c0c28f951f7a0c940b38bd719c2141c332913b12b9097e8ee8dca826b05540eb80fd035e3aa409a86d281b703f46ea80db01fa05bc07b80fb022e06bc0aa819f10ba0044001812109a615ac26588a52aba136c12f82b105e24f041008890856303f407b80fb022e06bc03e8155033e217426d816f0022134c2b584cb114a000caae825f021a036c090816b0af60bec16990111ef20fcc15885ad1065036e07e81d700fa05bc0aa801100060484269856b09962294aae84db02d6287406d82d31baa097c89d8d431ef101f608b80f701f615b403e41d78242075c90d80f7035e05542fd806508d221e401042b1942628e415e8a2484cf242c1f241d780ca03f4157800300b600443b381170f7a03dc07d890b03ae0dac9098adb1f7618c480588571d9204a20ebc0a3022e18c407182b10a4a0fb40eb8bff12b23f0a0ebc2671f7634ac23881d708ee491c51c426794162b74133847103ae006c98a87cb0f7230ac94f8426856318c456d915f1f7625645058add04ce006c0eb81ab06aa221430e909521820de421442af80ca008400083ea855716e442d42a986663b9c20e4197832e3c4a129c41304a50a9e3728f8a83d707fc188400f803a003a00cc017003107060e081ea854b0484844401f803e0bfa0efc1df0c7d0a8e21289e2837f061c1b84195837e19e20b1c195054607fc0b14263866a04ac1318e248547338c7a442a1a0fa284214dc0910c3254ca048c247140a02444e7412795ea2e2a073c0e725a605f409387c885332abc14d8b1b0532293c56989ec825f04bc5ed429ba49a026457d42999dea0a6414d8b1b155e46744f6429f835649b214dca1d13da2c240d58003163e0a6c1788aaf21022bb214dc9ed0356000c58f86e109721f4c3c082ad10362bea14cc003163d0a4e1f280208523069c2c2875b0d6e4902145c3e700410a161f5802084fb46d40108285071e4fdc1a78dcd069e03241e2827d0252080476a8b8a850b0e3c9b382838a1239da13ec09907d509c617d800305f1) (ReplayFast.packedGroup 6 0xadc3e68bf1164d03de03e805d0345025604a815901ee053604c8324812b02540a6820e82b302540a6800d1ed9053e23b80cc812b053407b804d029e00dc58a921b004602549cf800d296232141be88b0812b0534026814f162a01cc01b801112621c8c87c8293013a076c05f8feb012a132420d945c829f01340a6800d029e00ec7c3834b26ce0654141414f81ee05340068099265e36144ba8022829b03dc0068001236a18340a68235029e013428f91e11da6300c033804f09d2008c01c802d060606bc7c38d851b0223a4087822d084a08a20a7c14d046a0004306800d0526053c7c3414d8002183a07bc0f727ee00340a6805b05264b749ee80a11f76062410b8d3f016d053630780f6822b129405b8fba81ef003445f40f5802223aa050c0370b6e00340dd948e810746d4039401b96da281400d8b3280e700342f04059801a06ea029c00d0b3d008e4ac82ad001a3b5c011805900024aa490040238046029c4f3805300e6313c625846d24ed01ce01189e7063901665db8bc5057a2ea2011c0231441014e156895900223b5c029805f010602140068ed7000253dc0108959022a192400882ad2426329c02c83d1079a01cc4d389250d02327437190050caa057a041c0210022014c08a8649000200349098ca707a20f344d386812a4e3272029cc8103d204543248c1b00be190401080f501be099a013c07d0e39008e51682bd141d007e3f18ada802701f4aac400d8026007c2db8603003e165401085db02b200442cb80130b6e1f8c1f09373000600342ec80271a3a011ca318022804f007c2ca85970022251c36380210bb6004c1f085d9002a028444e4023a966187c720401f802616dc0ac801f07be02cc0c7802107c2004400a876d0ec6053404a913d26e605dc2ff82a9021a2b6c742401f804215ac11340138042004c9ee80130ba60efc2ed858100a6005400f85950d4a03dc1128d1c803f004404c801f0ba60efc2ed85810d8e089c8bd8d111a9e15ac1f2815900220054030805d11e612aca3a84a705aa009c47e84971696020a00fc3bf002a000c03e82271a9e2d2c1f2856b003e101a009c1a9044a176c1df93ab0ba6056400883e500c20174009856b129a45f46a28703044e1f8c339849309fa3ccc5df401381320efc9d585db0ba6014c008801500261654006913b0046347422785910bce19bc12f4023801a000c2e981590022005402388d713c20ad471b40138bb602641df93ab0ba6014c0ac80110b8e005411385690026011c7e69005201a3c347de9581006a073c75d93f72275004e6888d4f002a105c93a84a300263fac01182fc835306a41ba815900a64dcca5641a98bb24eac0d441cf9fb224ec7e641bf80222f5a0d4c1592965068e5a582d68313004404e81bf05ad0566010805302b2062400a85a7041d05660c485db0ba6068c30181588347191400886db044e15b400a80530c920e2481f820e8313176c2e994bb0072062418585c88313014c00a8e7682b3152411340f7841e03da0abc7d70041038609180e082a707c401041339e22405c80981331d7d053e95e822a825b010436841138c6e2d2c56b40ff9152054a073cd7d00ee394206bc5ad014e088a064c277291d009612580250002140404c82d1021203240088ccf01fe289a064c50101320004168810900221bc40648635252a16e43898a268193026400082d10a0204244de80110c520e4c08940b9a9923a6a04fc51f00023b4a02bd137039d00b6010802d06ea000c0008d50805b0dd49b480b900ae027c11a85d90002171c341860d013208ac7c381671f763f0471b8f6f1f623bfc7e1802d083e12fa05cc375013e4da42ec85c70d0602e46f88fcb214a40240908dc51de612fa05cc375046a17640648f870172046c09182568193000414380030baa11d432485e7058a0be204fc6910421018e04f80c900c62a5451b8ca101ce2e42064c063152a032409682f31885032651b812f0116068c913406380c62e4204fd24d18c5018e0018b570b3e000c1f98631202d005e35786b70b9900560108063000608bc00a80c926e500560318003048a15ec00a809f0042176c2e9801700fa08c40ed8158802f06a41228063000645ec4a092db002a027c0a7800108a2171c0fb8cc7130a33846e28bff08220d0c3c386fd0d8a12f200ac063000645ec68892db1282005400b81a9048a035c010800108a2000c2e381f7029e2dfc7e990151e2600d40e587330dfa40448ab8d1f1ec63f7c0fa829506de06c41e98156829f000409080e9898e354c1be8e6681af250400b8b3d01ae04a204fc12900c6000c8bd92db03520914000809f0d89005e0318003048a0a5c8cc856d044e008200ac017002a00440c481a880c704840108245053e165c0d4814f00c6499c04e85d304260004074821b1c8a39241328e111c323822074c245053e165c0d4814f00c6499c04e85d30426061430f81d505363b0407481a506763f4a14dc1d505361864150c95117150a7e0d482cf0605018e0d482cf00c60c0a14bc2070351018e4a082450a0e06a40a780632385084e8a48212851b173c93182f884cb0274779821b1c8106a60d48245804229241f541a983520326064894083530a4c04c85b7048a00841df85db035230fc1cc41a980420efc0d4801105a2251c14b86490b2a011ca318afe848b)) (q (ReplayFast.packedGroup 6 0x35e51181ab0032314c8d185a30f9a288c0d5848f18b9021608e8af11446316c14280cf010a35ca067c779019d021662d80110e06317451181ab0a721f7c06b8c5320f62ee2009c08500262fbc3758a0d13022f92059c3610216090a047d34f285a1ae44ff4013802629cc0478bf317ca4b4c3e685a30e822832047c6f1011e2f8c0168138811f023c3738128811f004c5398a0d00322f941838be6810b29cc009c0030026021483a8a0d17e6040c603401381662f8c83a80ef00262fcc60387c90fee057c0478be90f462fb45f2815d20e1057e3458be502bb162c59d408f81de004c94f8bf2802701f450680131676127c3548be517d2023c0bc818481df01f40b5832701dd004e24e8012816702cc02d81cc82a30dfc1a98a92813f019404f40f580fa03d204dc07b013504de0068f1881ff0034a7b40ef82421a4a076d3ab0475039e21287ba812f025c06dc393004102ce1ba8097850a017e073815d0e1e046c04c805f0002009411a87b7236a321c168829302e206bc03e8ef3012e356c90983d30041025e14980d10626043202fc0d101de4c84039805f040e0b340c081af01ce0574229870f023605c403e81470526096c06d821b016613449b0929d2752025c0b480c7046207c420884cb000e00ac07685c504ae1c6c23a815081df06bc073815d08a603bc073815d04b60922073c0e7013209c2073c07d035e04dc049817281b7019410389608123024415040d181a2019402986a7001a092c00a805301b600540238dcd1cee00541e4811d022e04a410086a10d2a09c416e81fd053a066a068c00d0509020e48680e680db00343ed40439cd601b200cc3e102be020c06880ff00e616dc1ba801901a201840b691b5004a010c132416d8b6e046c091816d018e00340a385e120123ae48da802528123f2c77983c68107034404180ff9696208c1c580728107020c2db89a1001a17842a2802500860672068c03901fe06dc37a86f10d7a16dc00c80d10166552c2db8019036e1af437886f501fe1c0c068c07d0f62368c068947081ff00342db8019036e1bc403e85e1022e090408e838b0dbe0f6406284ab01fd097e17b825f00fa02640e3824b1316041402382cb1a7646c212fc57b05e20abc10287db18ea3e1a102c0650509044e1338113101a287c12f8a450c7a1b9c13b847708da28bc51f806513de0a0c32c8205142e026430380650216444c090804725fe0e2c4b98ec4840b0194102428380ca27bc29c8099148509de26e8099148614e44f782cf1f75099e5148a1f04be0c12089ca1f04be1e0408991cb1451044e50f825f02262912102ca17140e27bc0e18efe8227285c50381131f760b3c4f781c31e15044e50b81b3140e1d24396847308ee11b451d8a2f147e044c167809913de290c0e185390409044e330810b10c6044c071807d01f200444e883010dbe34844d48a4084bf29141598a1684b701cc38794b307a60a4a124c0c103020a1a122c4212011015e06c8f011ef635dc02b423381324fd20a8d00b1eb640247c0900702a23fea008c01120ed007e008801e846300442fa41d78022075a0b6c01102d908be0088248845b004420d41e78022079a115c011074508a60088366844f004449f422580220a92111c01120d9086e008890a8427004479140c5802203120fac011120507c6008930c83d3004446f41db8022139a02bc23300ae20920e9c587021905660ac88e0839f06a404f94b283773f4ca8a9014831310d406ac0d5048d06060d4828482fb1eb4010416f85760af414c4139801a252a060c0c10352026476b40c18376026451081ab0182313c09c8c4b274e000c4ce4139837602640608be3021205f461d8c4f144206ac0b78589027231343368003031231420b7c003014606ac5b2816f18a105f65f180031042028c0c040c1813206ec53e80c10b461f344f39258818306ec53e8a21188e0234060817d13ce2f6a0ddc31500460c120d4d24d035105be0b78c46830331446278a21004619f462481ab0dba06040c486850cd202143d18c4c835305dc90d899d0002003499081a90c6234ac80541a9804628840d5899d189e4e9c6258be318a2313c0c4866914f231320c4d21d180d05de006800103a505be04792e4829b003499041158596321ca3b40f7a81e096a073c5cf06b232b495b40bb801a02ea050d24d15dd027e0008e9f2436016c03bc00d134e0c0a02dc05b00ee019404a921b035e01f492288e480b701dc000807300ee016c03e801100be027c032821711ee06bc0068b4b1ede045204fc07700ca025402d8fbb031211d203bc1af001a05dc0a6809f026e114c03b8b1501de3dba03bc14d02ee004400680a1071e101c7b7800d00ee232a050c14d02ee0044006808301ce101a04fc14d02ee003404f82930b6e03dca4780a10076394207bc14d00fa085c0bb809f0c1a053403e8011001a03dc00588ea81ef2c547b7409f81ee1e6402e801100c223dc0bb81af00fa00345a58407024a21fc769809f265a1c244218073071e177c269800d0de234ec8ba9529058d03de008814d02ee003420380f70106039a07bc011029a3eec0d180f70726000c023816e82ef05dc0a6c14d034706bc03e9244831f02646a1417782ee00447dd80f7013228d20bbc1af00fa06345a5811482bf00348d790f682b306ac00d8b2323ca) (ReplayFast.packedGroup 6 0x3f4400683b11d8e09e40b28fc100f218c4667811b22560b347f394150b89003675f82451fa1002e000824a800b025c18140018042000400d800d000a0e3c0a48099249a0022000c00b000a00b40118049071e006400d800d00023dbc00489fd04122e02000c019005200b401e80db00da026c023806d0dea000493a804d003e149c08884690089012600c80010132059a01ec001038100b606d80728053016c011c0990046025c01180030b260ab400c800101fe4ccc143828f008e0d72011c5930132008ca7783ab00020c0c1388727050e1bc416f4023813200342c982ad0032008c012830304e21bc444783fb13520a4c74480210a9a4da42ea80fd1de5008e04c8001001a0ab400c85c700ee16e40cc8047015e2a6c4f08aa3053212a402a401f83de2ec40f640198032006c0068f868033164c005c019000b006c006803d000a00ec005801f1ede026400f800b012a00f4011802916da27e479c814e80530004011816f025211dc8e6401f803e00a404c8008805302dc8e6401f807a002c00280390216007c09281b3060a002200fc01f2426000402c401f80160a4c01e8005007600e4000860d001a2d2c016802900923eec02780b7021a08a42f7850b003e552a024c001031d00a60168001007a001401c800b1696063404a803b0052157c2699377021612940d98049056a19240da86810c4253fc0864049801a171c0548ead009e37b4793941b20c500b601e80050072002c5a5818d005a134c9bb84a5036600241828001007a001401c800b1696063401684d326ee12940d98d42805b002c149802d0002012426485290b7e06fc05b8fbb00b3026415a40498016000401e800500722d2c0c69377094a06cc004804915fa0a646a18ece8093000401e80050072002c5a5818d26ee12940d9860d005a01cc13080491a86013e13480a88093000401e80050072002c5a5818d094a06cc00481a1012a00a464e8d4301523eec1be80870dde0512016c51d009d002e04c800b00120ab4182400b807a001401d801b001a0524149811b024600f4002803b00360034005823506f5002e01682930002046c0918099055a00f4002803b0016006c0068073079e0304a6f810f020100b60108001007a001401c803b052600b467b85770236048c00d800d079e021438790bd00b2122c8798ea308822b6a016c001007a001401d80390c1a006c0068049046a009401685ef2b1a42f409a8c68809300f4002803b000218340108261296500160008067009a48b404c804900e6011c02f8293017e001414c80a12966373409080e080bf01240008067009a48b4655804701320004a5980a0809300040338099245a183400d800d236a012402780250b6a0a4c00280c9003e08446a184871cbd012601085dd0baa0004030812100ce01243878235236a48b4306800d052600140f2848923aa017a030c01b046a46d40008067190e0264024860d03b648b400682930b6e001411183af003e008c016805f023a11a4042848b087e01fa02fc01b001a56342f7823d00c100f602f805a8037024c0614001807a006c000813700da016c1814059a71e050c67b401b8036016403281a92436000402f94b31d3e01da02cc001003601940e7401b803600f6032921b00be05dc181401b80ca486c000814d00b2027c04a88d50112006c0ac8dcd007a206200fc2af003d028e79283fd04a9021e00685c7010e3c9c8ac8f20810f00342e3889903be4564051401f872602a419c80d1018a033497f88bf0b8e17542ee8293078638dc7b78fc10a7a04347da8087079a08d4280801f1f75021e05480871f85033612583930c1a016c89e40c5818a3bfc97f809900b6171c06888bf082202a419c80351ede3f0425f86830605031612580c380b60272054cfb1014f022401040a584720b4c112408981da46d410791b5071e03b47dd82172af636ac04440a39ed23c840fd9048811310cc65883fd28c5021e20f8fba810b1224325955b033d01fe19980619cbe0432004cc5d0dce0184004801918a61c545114009801201865118c4718ba11dc03f8af1105e03340308c29010a069402f81a2810b0314511407f9446311c62e847723ca1f342d187cb0eca06ac06180a302fe029c5dc8061110243cc61481d100fe0ab4983407f800209f404f94b280c3288c623847723ca1f342d181ab0186029c5dc86e7278e314c0a88c5a80130214030805d18b6288c08d80cf0236048c62d86eb144606ac4ad895f034a01fc06380ef02061c3c275813b18b230f492c91c70f4205d43368ad30112021c0528009020d01fe03f806500c2316c008839b01521c3c10d828a815306945118141027e316461e87a102ea19b40548bb908fa314c12790e907da0f6c75185a680ff316c511839701ae040c008807f00f61c3a081c1a50236048c62d86eb01de1c3c275813b18b211fc61e40ef8ef2288a06bc11b00c20174067c77903cd021662d8085035e069451191c7018b022c5b34085810a2d2c0c6806510fe12946b982b51f75021651181ab023a031462d86eb019e0a140328011010a1c0c9e3942d18a6463c5dc90e9208a0f6a062c039022e047451181ab01ae315c077805d003201940108c5315e216641c491a30c9211740ad8ee10e2230a4062909d19ea1b7c1558bb881df048407740d78242035c077c09516cd))) (q (q (ReplayFast.packedGroup 6 0xdf41bb806f2962232401083c30c2d014e00684f509c606f466189d91b3e05f47874045808a0c0a028c005006e138c020801d1b4601d40128b4b017600341168029001604040328082803b007407a8dbc8083024c00240318006021a012d3f70009001e9ee80f6800b00c40298031001a025400281b30082001c6c28dc5004a23a4852841f1f0e00340188651247a0b3c165823300ee0dd458685c5015a02bc3c581b90fd6360403e811907c6215412b80b501ba25ac000858501624ba454c40058082009447490a5001a00c40288651000a48f2028c041000e36146e2802511d2429420f800d09e63e1c0188073068a1e2c3f58051117e14c49c980ae80a300c40024041804a23a4852800d00624c143268094800f00944748f87214a0034018808b036646d498280070c9a0b3c165832302520a64023803300a2078403e80410441022e8da802511d23e1c852800d00624c14326812906064e4c03e80e48063002c01280d111d2429400693050c9a00c40538019025100c601288e9214a107c00d8d84804b034405b8025024203046c0800d260a3e1c3188ccf08222c3404582370062048c08d870f008e08fc12b408b9f0e333c58686311a7604846c0800d1c22022c04f925d26c210b405f8d84813f009418182cf03660b2c32780470922027a045cd3b004a051c0458303059e06cc165864f0226011c2c2809e81831aa443640b781a202dc63f886c816f02dc06888bf001a360400593050caa030c1e480c0818700341388df5015e09bc09440c1801a22fc9828655012902fe9cb8f08816f42949df8758816308dc3ba8e34815f3bf411b8e3481573ddc77e40a783a60002050c01b1cbd018e67b80b080030004031409f8002076204dc001024d0266000812e812b000457a4089800204c2043c001038d02160008218810700044c540818002120a03fc001241501ee000883880ef0004ab4407380023292038c00125fd01b6000855a80c3000437b405b802a15140a48e5f00b6081c026812302362104042856f0392333a02dc001002a05240068025055a011c02d812f0b0601b403082890006262c167877280db0054a1d8e5e80c3000400a800d025e160c0a485451cbe085401284112966408c04686a9140d016e79f8f86806300540068e411c2200c47018e3500b638e42ae878f0e7620dc00a8df500f209c412f830080b703cc1f84007800e038c73b400781e63734053805b000e55ec094827b2021001e003936680b700841c78f0d2af639da02cc0010032034402c800d00b60184093806d0c2a048401e406d80020034093802107ce04bc3758285055a281c16781ab131612e429c918f27762cd40598b9a80c30ab4068800d060a017e0008f2a80b7016c02c80d10126429202dc00100b20a1400c80d1001a00841f3805b06c225cc52c405b8002016c093846d1946161c64b405b800216142c58c9280b3000400c80d1001a0164093401980b6048400c405b80020a141ba80d1001a0064001809d00b6017c04882bf04020184474806d025a4042036cbd92051018613d86511e15017e724827b1c21016e04e8e3701220166000824b1b9900660108001050a0e3c00c844480870bcc37982cb0ae90066000801900b2010c1dd40598002006421780e500874b2c87180fb00410066068888f0de609c40a180190086061c2344043911e1bcc13881430ce6126414680590802100c00c8043135218dc43f807b0bf501663398499263a124c13881830de645ac00a888e808719cc24c8043092a0a344b380578de6223a021c019000612640418d8f0aee020488b8201161a0bcc00a8753023e43440f440198032015c6a94019800212640728e650d6a010c00a828f111e00643798271050a050c1a3802104564da4430852a80af126419c844880ab0dd407480011cca08342ad404981a2003201ec01b1fa6002c73281bb002a00347898049008e00f2024ce650092048c01940499cca3c4c005901500363f4ca8a81f7002a003401ec54101263922019c1b101ca0b4419181fc805b036402b802d0ac63e0a016c24d002100a600082848047150c109401f8002081200cc0010515004627a9121102900360009009001a054c7e8400d801a006480b80110826062480040118002092c00f8fc10032405c7888035001a00e4809894904a20df46a48f611d8e09b40268fad00f21ec400880711e6a11a200fc12100190066006801902423f0200cc001003e3d8420f8f11006a006200fc41f001a00e4026801f06ea0df4033820b2025007e0008f11001a04847e08023197900661288018802337d49e1400da01200041258ebf00363f44210801f001a0dd40199013184e15743c7873b1e2204cc1d888731d8e05947e08079002240041e58147061a37d4180401181be462400887071be9007e006805d00ca006c75f801f0016011c7888fd1201210848098c2706ea02ac7d68cc909921434014802f202d00a601984210aba1e1c37e864d107609fc07394e5052214fa00fc001004500368048001001a007c011c24b1291007e000800d00363f4475f824b084207dc6438f112026011c1be804d01563cc47d6400d9e22006c7e88ebf2012108400f8fc10016404c6a4837d02ca04cc763800d0c1e04546fa8270803f00040f58018803700040a940198496404a006cf111d7e) (ReplayFast.packedGroup 6 0x34c068800d278633941698f7b00224fdc71c401189ee00140048c9b23023352005c02901a200341ba800500120044763854104aa002c126842127ba3822008c0130052034400684f7000a002406c81cb0e721e3400e801b0e621cf40108389005e0194008870b0472005200dc02901a200341ba800500260024000801b04f23b1c2a08255049a38246c3803e803b036402a8d531de60d0a00dc013015209e475740159f8a07747a9400b81a21d1c6f88d870d11002600a81f7004600240028037004e034400d8375000207fc15d800d00163f3c00e94d6803707dc015801b009a00540118009190e019c01c8013057639946728e468037034400a81f7004600240028037004e0034005809900823e147df8fcf1c8a007415d82c129ae20444448a04802b00ac02681f7002a0e6c0118cf9006a08fc4b4870e802b048400a81f70046001401b8027001a13dc00d802b0066016c18186830d5201e401640338242048c01980128047004c0e181b303ee008c0ff806b009a0204000812105962104019932d2362062c0b08d3a8047004c0fb8023190e01b4023804d00ce00e40828f311b69008e0058013008e011409082cb098e46c40c584d31a76008c806404583ee009c0098e45020a000403e82bf012101060fb81ff0002020201bc1f7070a01340ab40358006048c090801300360b2c8d88d3b0065009e01385e301260002013c1f700161eac0fb805d001607fc0fc8f5f055a00dc013932d03e617048ba80f50139009e08482ad004e0272008c0050062001c00880030512019401a89d2802301940688010806b234c5534031800e00c40688005001a27c42c18c0f02aa2cd2018c005165500969268008803b3f3c1dc8e448037006c014801d012e000200ec02900360004002809901a200340018017001200140d68099003602f42d2800300c201f400982fb05a20b7c6da401b801205bc009401181060032004c01d000e004400d853900122894239814b0f96201c07584730a721bac35c80250cbd00260048007003614e43f98031011a00940d58007003614e4008808f08e6080c0424031a38e001a008c011003b00145b64011803a00240688011093200c2008c01d001203440088031800602740504011800e006c29c801d093e1364a5e85ad27c2002406880050022018c593401d81a20072015c00b008d009615f8012803b001402f800c803700145514017813614e40414013804a004c00d8005168627cc00380d10252005c5a3801d167a14dc23b86570c0e015c0438048803b012401880050252001c0328a9d0a72075404e800b1c89005e00289f3000e005c0ba8b20802f00940098129006a00743798005051201244f9800723de1f343f787c70f820e8454e85391b3a005c5a09165072e0f6c874808900962cfa00ec007000a0a2400e89f323de1f243fb906b0f8e1f040d588c1118a006c5a6949b0cd212dc6908d3520e2469c01580cb0afa18248cf4035800a27cc0d58003169a021c83840258252009400291cd08ee019459e4025800a001c4f9831502ce472c54e877f0e2e1e0c59093cf00362d0c094817b1a0212d40598b40803700144f9801b0512104400381c500260bdc1788b4d027a4b1c59c401b803604a200ec52f0b524dd200dc01b034e001c8c287d30f024bbc009401b8036007415683c8803b006c23981a7000e46143e58807028e001419e81d5153a14e40a3809d1c8a14b44dd86b926e9006e2088147095611cc802401180360522000c375015200940008ead1dfe36bc3c7873b000a1ff412c803d1dfe00041ba800b004a02a4002826b008e3ab40fb8259020a09cc7cf881d00f2009c18140018072009405480d106ea019402e8117023a00140008f271b5e3b1c12c87850fc2004483182752042078c3d881d7003a01a4287904b00163e4472981df0aca087c052821c8023034400080110876416a008c0d100020dd40548025023a3c9c0c490531b5e1e143d780051d8e01f401c8fbb065612bc81083f5268a4104225838b1106077a000ceff0152047408b807d00ba00e401283391f7603441ba80351b5e1e2c3df8001044e075c00e850f1c9a307470e94d704aa0d0400880410016011423c844b009e10fc4508192809f1a0c21784a70cf61c92022c5390eb90106012811d022e017401c8001044e143c054833901a2075c7268035003a307470e801106ea01a46d787850fc2019421d800b014601040cf822f044a08e498f8f8e80831a0c07c8065007234ec4634001823a01f401c84af000231fc7de4001804a091c063803903c6035400093f706ea00940548daf0f0a1ebc7dd804104c6150402290551f5e094c9a2904308960e2c4418162808b0dd401280a91b5e1e143d78fbb04ea406c2f5825d07ee4064225838b11060642020cdaf0f161fac3c7873b04b244bc2c28e4b0eea3952012c0a906723eec208804f004a03543594025809e02a47dd841303123ee200ec05d0329001e04c80058036009400280bb001a00dc2718041003a368c03a80b9125222c406c8007190a108427a83450f1e1c8407880450d0601440cb80790155014632882a2808b001405d800d006e138c020801d1b4601d464284f5004a036400388b1017210841a287870dfa1e3c39d87850f2224a40fa8b4b00a2011402981f700ca1dac03d8eef1e0a)) (q (ReplayFast.packedGroup 3 0x52012c683007a185404d401b82421a0c30a803d00fe0052007c005003a001c00f81b300260f248b586bf0d82041403e803900120c0415c8309001e05d400d40238c0e006200ec01f0049006e7f5803080030004140401580023c3a008c0011e15002e0008f0c80133bfc000c00101e600041f8800101e6000401d801300b20d2a000c01102420044005802906ea004c000826d0256062400280091f423e9c3948fa48023006c005802906ea0014009800901ca35dc7638255049a4f7402d400b80520dd400280130012002c01c81e308223b1c0088fd304f604840004011801200140148375001600e40f184111d8e) (q (ReplayFast.packedGroup 2 0x281400982bf0011002e0058121001d002e00e801f001e0ab416581ab002603440068015002e0044354800a8023001400e8011003e003c15682cb0356004c068800d0042005400b801901ca2e64634804302161b3c2cc4017800e00140108ba3156214e49dd8b9b22fe01c40234015800e1a0c012807f002e) (ReplayFast.packedGroup 1 0x2c002801d000e281400f89d30a72004c15f8009059627d400d8a0700060bcc14489f70cba00040118a0080130014005801f13a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30776 : (runProg 6 (evenMask 217) (s30776,get4 s30776 0) p30776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h46 h48 h68 h72 h76 h82 h86 h88 h90 h94 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30776 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R (R Z7555 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R (R Z991 u4 4) u24 24),(R (R Z4792 u72 72) u86 86),(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,⟨Z2115,(R (R Z5552 u90 90) u102 102),Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R Z6690 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4144,(R Z7761 u108 108),(R u65 Z239 65)⟩,⟨(R Z1310 u30 30),Z5141,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2326,(R Z5777 u124 124),Z2326,Z2326⟩,⟨Z3175,Z7024,Z3175,Z3175⟩⟩,⟨⟨(R Z510 u90 90),Z4348,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5275 u124 124),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2569 113),(R Z6172 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4584 u124 124),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1845,(R (R Z5382 u86 86) u102 102),Z1845,Z1845⟩,⟨Z2764,(R (R Z6396 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3619,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,Z7576,(R u65 Z30 65)⟩,⟨Z1063,(R Z4849 u72 72),Z1063,Z1063⟩,⟨Z2151,(R (R Z5586 u90 90) u124 124),Z2151,Z2151⟩,⟨Z2988,(R Z6914 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4190 u86 86),Z7806,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1387,(R Z5196 u86 86),Z1387,Z1387⟩,⟨(R (R Z2395 u102 102) u112 112),Z5851,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u94 Z3218 94),(R (R Z7046 u40 40) u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4413 u90 90) u124 124),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u94 Z1644 94),(R (R Z5313 u86 86) u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2632 113),(R (R Z6220 u46 46) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z7230 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z758,Z4649,Z758,Z758⟩,⟨Z1897,(R Z5416 u86 86),Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),Z6444,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3672,(R (R Z7491 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4000 u72 72),Z7658,(R u65 Z70 65)⟩,⟨Z1168,(R Z4897 u72 72),Z1168,Z1168⟩,⟨(R Z2184 u108 108),(R (R Z5678 u102 102) u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4257 u86 86) u90 90),(R Z7847 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1412,(R Z5223 u90 90),Z1412,Z1412⟩,⟨(R u49 Z2511 49),(R Z6076 u40 40),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4482,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1735,(R (R Z5332 u86 86) u90 90),Z1735,Z1735⟩,⟨Z2670,(R (R Z6294 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3505,(R (R Z7287 u46 46) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4751 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5464 u102 102),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u127 Z2850 127),Z6546,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,(R (R Z7510 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4040 u72 72),Z7686,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1280,(R Z5080 u86 86),Z1280,Z1280⟩,⟨(R Z2240 u108 108),Z5731,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3097,Z6998,Z3097,Z3097⟩⟩,⟨⟨Z455,(R Z4290 u86 86),Z455,Z455⟩,⟨(R u94 Z1481 94),Z5244,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7169 u46 46),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4520 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1796,(R Z5356 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R (R Z7318 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z943,(R (R Z4775 u72 72) u102 102),Z943,Z943⟩,⟨Z2062,(R (R Z5530 u90 90) u124 124),Z2062,Z2062⟩,⟨(R Z2908 u88 88),Z6622,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3794,(R (R (R Z7539 u24 24) u40 40) u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z1005,(R Z4806 u72 72),Z1005,Z1005⟩,⟨Z2131,(R (R Z5558 u90 90) u102 102),Z2131,Z2131⟩,⟨Z2966,(R (R Z6887 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z258,(R Z4156 u102 102),(R Z7765 u46 46),Z258⟩,⟨Z1363,(R Z5157 u102 102),Z1363,Z1363⟩,⟨Z2330,(R Z5789 u102 102),Z2330,Z2330⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z7029 u108 108),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4366,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5283 u102 102) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6182 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3341,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),(R Z4600 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1851 68),(R (R Z5387 u86 86) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2771,Z6412,Z2771,Z2771⟩,⟨Z3635,(R (R Z7410 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3915,(R Z7608 u46 46),Z35⟩,⟨(R Z1071 u86 86),(R Z4858 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2162 u46 46),(R Z5599 u102 102),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2997,(R (R Z6932 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z309 15),Z4206,(R Z7813 u46 46),(R u15 Z309 15)⟩,⟨Z1392,(R Z5201 u86 86),Z1392,Z1392⟩,⟨(R Z2399 u102 102),Z5902,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u94 Z3222 94),(R (R Z7068 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4420 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6232 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R Z7237 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z766 15),Z4672,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R Z5421 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2811 63),Z6464,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3683,(R (R (R Z7497 u24 24) u46 46) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4008 u72 72),Z7664,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1177 u88 88),Z5063,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2188 u108 108),Z5710,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4262 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1425,(R Z5227 u90 90),Z1425,Z1425⟩,⟨(R u113 Z2525 113),(R Z6086 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z7104,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4490,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1759 u102 102),(R (R Z5337 u86 86) u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2679,Z6302,Z2679,Z2679⟩,⟨Z3515,(R Z7291 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z886,(R Z4758 u72 72),Z886,Z886⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5479 u102 102) u124 124),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6562,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3759,(R (R (R Z7524 u24 24) u40 40) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R Z4048 u72 72),Z7740,Z194⟩,⟨(R Z1286 u90 90),(R Z5085 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2245,Z5742,Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R Z7002 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z478,(R Z4302 u86 86),Z478,Z478⟩,⟨Z1491,Z5252,Z1491,Z1491⟩,⟨Z2541,Z6138,Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R (R Z7184 u46 46) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4532,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1809,(R Z5366 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2731 113),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,Z7335,Z3578,Z3578⟩⟩,⟨⟨Z952,(R Z4779 u72 72),Z952,Z952⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z5535 u90 90),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2912,(R (R Z6640 u40 40) u46 46),Z2912,Z2912⟩,⟨Z3817,(R (R Z7543 u24 24) u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R (R (R Z7563 u24 24) u46 46) u88 88),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4817 u72 72) u90 90) u102 102),Z1023,Z1023⟩,⟨Z2136,(R Z5566 u90 90),Z2136,Z2136⟩,⟨Z2976,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z267,Z4168,Z7774,Z267⟩,⟨Z1370,(R (R Z5163 u102 102) u124 124),Z1370,Z1370⟩,⟨Z2343,(R Z5801 u102 102),Z2343,Z2343⟩,⟨(R u94 Z3210 94),(R Z7033 u46 46),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4380 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5296 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6194 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),(R Z4618 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1860 68),(R Z5400 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2778,(R Z6422 u40 40),Z2778,Z2778⟩,⟨Z3642,Z7432,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3982 u72 72),(R Z7629 u46 46),(R u1 Z43 1)⟩,⟨Z1082,(R (R Z4869 u72 72) u102 102),Z1082,Z1082⟩,⟨Z2170,(R Z5608 u102 102),Z2170,Z2170⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6942 u46 46),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4224,(R (R Z7824 u40 40) u108 108),(R u79 Z340 79)⟩,⟨Z1396,(R Z5207 u86 86),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6042,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4436 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5324 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2655,Z6248,Z2655,Z2655⟩,⟨Z3488,(R Z7256 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z787 79),Z4692,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z5436,Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6482,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,(R (R Z7502 u24 24) u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4018 u72 72),(R Z7674 u46 46),(R u65 Z126 65)⟩,⟨Z1235,Z5072,Z1235,Z1235⟩,⟨(R Z2212 u47 47),Z5716,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3087,(R Z6975 u40 40),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),(R Z4270 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5232 u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2529 113),(R Z6104 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R Z7133 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4506 u124 124),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R Z1763 u102 102),(R Z5342 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2692,Z6344,Z2692,Z2692⟩,⟨Z3538,(R (R Z7308 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z917,(R Z4767 u72 72),Z917,Z917⟩,⟨Z2009,(R Z5492 u124 124),Z2009,Z2009⟩,⟨Z2886,Z6580,Z2886,Z2886⟩,⟨Z3763,(R (R Z7529 u24 24) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4127 u86 86),(R Z7744 u46 46),(R u65 Z221 65)⟩,⟨Z1292,Z5095,Z1292,Z1292⟩,⟨(R u48 Z2253 48),(R Z5755 u102 102),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3152 127),(R Z7011 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4312 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u94 Z1529 94),(R Z5259 u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2545 49),Z6148,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z7189 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4544,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1815,(R (R Z5373 u86 86) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2739 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R Z7392 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z966,(R (R Z4784 u72 72) u86 86),Z966,Z966⟩,⟨Z2095,(R (R Z5540 u90 90) u124 124),Z2095,Z2095⟩,⟨Z2935,Z6668,Z2935,Z2935⟩,⟨Z3830,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z7569,(R u65 Z26 65)⟩,⟨Z1037,(R Z4827 u72 72),Z1037,Z1037⟩,⟨Z2144,(R Z5572 u90 90),Z2144,Z2144⟩,⟨Z2981,(R Z6908 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4180,(R (R Z7799 u40 40) u46 46),(R (R Z295 u72 72) u102 102)⟩,⟨Z1377,Z5177,Z1377,Z1377⟩,⟨Z2380,(R (R Z5814 u102 102) u124 124),Z2380,Z2380⟩,⟨Z3214,(R Z7038 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u76 Z594 76),(R Z4396 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5304,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R Z6212 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R (R Z7220 u40 40) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),Z4640,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,(R (R Z5406 u86 86) u124 124),Z1873,Z1873⟩,⟨(R Z2800 u102 102),(R Z6430 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3656,(R Z7483 u46 46),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3990 u72 72),Z7646,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R (R Z4887 u72 72) u124 124),Z1129,Z1129⟩,⟨Z2180,(R Z5636 u124 124),Z2180,Z2180⟩,⟨Z3018,(R (R Z6949 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R Z4246 u124 124),(R Z7839 u46 46),(R u79 Z346 79)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),Z6054,(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48)⟩,⟨(R u63 Z3241 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4468,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R (R Z5328 u86 86) u90 90),Z1712,Z1712⟩,⟨Z2665,(R Z6276 u108 108),Z2665,Z2665⟩,⟨Z3495,(R (R Z7277 u40 40) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R Z5455 u102 102),Z1943,Z1943⟩,⟨(R u127 Z2841 127),Z6492,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3710,(R (R Z7506 u24 24) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4028 u72 72),(R Z7682 u46 46),(R u65 Z130 65)⟩,⟨Z1248,(R Z5076 u86 86),Z1248,Z1248⟩,⟨Z2235,(R Z5720 u102 102),Z2235,Z2235⟩,⟨Z3093,(R Z6994 u40 40),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4280 u86 86) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),Z5237,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2533 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R Z7159 u46 46),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4516,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1784,(R Z5346 u86 86),Z1784,Z1784⟩,⟨(R Z2697 u124 124),(R (R Z6354 u24 24) u88 88),(R Z2697 u124 124),(R Z2697 u124 124)⟩,⟨Z3555,(R (R Z7314 u24 24) u88 88),Z3555,Z3555⟩⟩,⟨⟨Z934,(R Z4771 u72 72),Z934,Z934⟩,⟨Z2024,(R Z5514 u90 90),Z2024,Z2024⟩,⟨Z2897,Z6596,Z2897,Z2897⟩,⟨Z3769,(R (R (R Z7535 u24 24) u46 46) u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u90 90),(R Z7754 u108 108),(R u65 Z232 65)⟩,⟨Z1302,(R (R Z5113 u90 90) u124 124),Z1302,Z1302⟩,⟨(R Z2266 u12 12),(R Z5760 u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3163 127),(R (R Z7018 u40 40) u46 46),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4326,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5265,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2549 49),Z6162,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R (R Z7198 u46 46) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4552,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,(R Z5377 u86 86),Z1821,Z1821⟩,⟨Z2750,(R (R Z6389 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3615,(R (R Z7399 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z972,(R (R Z4788 u72 72) u86 86),Z972,Z972⟩,⟨Z2108,(R Z5545 u90 90),Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6682 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3842,(R (R (R Z7551 u24 24) u40 40) u88 88),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R (R Z7556 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R (R Z995 u4 4) u24 24),(R (R Z4796 u72 72) u86 86),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2116,(R (R Z5553 u90 90) u102 102),Z2116,Z2116⟩,⟨(R u113 Z2958 113),Z6706,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,Z4146,(R Z7762 u108 108),Z244⟩,⟨(R Z1311 u30 30),(R Z5146 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2327,(R Z5781 u124 124),Z2327,Z2327⟩,⟨Z3177,Z7025,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4352,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5276,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2570 113),(R Z6176 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4590 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1847,(R (R Z5383 u86 86) u102 102),Z1847,Z1847⟩,⟨Z2767,(R (R Z6398 u24 24) u88 88),Z2767,Z2767⟩,⟨Z3620,(R (R (R Z7407 u24 24) u46 46) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,Z7577,(R u65 Z31 65)⟩,⟨Z1064,(R (R Z4850 u72 72) u102 102),Z1064,Z1064⟩,⟨Z2152,(R Z5589 u102 102),Z2152,Z2152⟩,⟨Z2989,(R Z6915 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z300,Z4194,(R (R Z7808 u46 46) u108 108),Z300⟩,⟨Z1388,(R Z5197 u86 86),Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u112 112),Z5861,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u94 Z3219 94),(R (R Z7048 u82 82) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z4414 u90 90) u124 124),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u94 Z1645 94),(R Z5314 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2633 113),(R Z6222 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R (R Z7231 u40 40) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),Z4652,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R Z5417 u86 86) u124 124),Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),Z6446,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3675,(R (R (R Z7494 u24 24) u40 40) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4002 u72 72),Z7659,(R u1 Z101 1)⟩,⟨Z1171,(R Z4902 u72 72),Z1171,Z1171⟩,⟨(R Z2185 u108 108),Z5690,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6955 u24 24) u46 46) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R (R Z4258 u86 86) u90 90),(R Z7849 u46 46),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R Z1417 u12 12),(R Z5224 u90 90),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u49 Z2515 49),Z6080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z7097,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4484,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1736,(R (R Z5333 u86 86) u90 90),Z1736,Z1736⟩,⟨Z2671,(R (R Z6296 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3510,(R (R Z7288 u46 46) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z875,(R (R Z4752 u72 72) u86 86),Z875,Z875⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6548,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,(R (R Z7511 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),(R (R Z4042 u72 72) u124 124),Z7687,(R u68 Z183 68)⟩,⟨(R Z1282 u90 90),(R Z5081 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,Z5735,Z2241,Z2241⟩,⟨Z3124,Z6999,Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4292 u86 86),Z459,Z459⟩,⟨(R u94 Z1482 94),(R Z5245 u124 124),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),Z7171,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,Z4522,Z710,Z710⟩,⟨Z1798,(R Z5360 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R (R Z7319 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z948,(R Z4776 u72 72),Z948,Z948⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5532 u90 90),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R Z2909 u88 88),Z6626,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3797,(R (R Z7540 u24 24) u88 88),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z19 65)⟩,⟨(R u68 Z1006 68),(R (R Z4813 u72 72) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2133,(R Z5559 u90 90),Z2133,Z2133⟩,⟨Z2969,(R Z6897 u46 46),Z2969,Z2969⟩⟩,⟨⟨Z261,Z4158,Z7766,Z261⟩,⟨Z1364,(R Z5158 u102 102),Z1364,Z1364⟩,⟨Z2339,(R Z5796 u102 102),Z2339,Z2339⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7030 u108 108),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4368,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5284 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),(R Z6184 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R Z4604 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1854 68),(R (R (R Z5388 u86 86) u102 102) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2773,Z6414,Z2773,Z2773⟩,⟨Z3637,Z7411,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3930,(R Z7617 u40 40),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R (R Z4859 u72 72) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2167,Z5601,Z2167,Z2167⟩,⟨Z3008,Z6936,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z315 15),Z4210,(R Z7814 u46 46),(R u15 Z315 15)⟩,⟨Z1393,(R Z5202 u86 86),Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u112 112),Z6030,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u94 Z3223 94),(R (R Z7082 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4422,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5318 u86 86) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R (R Z6238 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3456,(R Z7249 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4676,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1919 u102 102),(R Z5424 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6468 u40 40),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R (R Z7498 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4010 u72 72),Z7665,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1179 u88 88),(R Z5064 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z5711,Z2189,Z2189⟩,⟨(R Z3068 u124 124),Z6959,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4264 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),(R Z5228 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2526 113),Z6098,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R Z7111 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4492,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R Z1760 u102 102),(R (R (R Z5338 u86 86) u90 90) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2680,Z6310,Z2680,Z2680⟩,⟨Z3517,(R Z7292 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z887,(R (R Z4759 u72 72) u102 102),Z887,Z887⟩,⟨(R (R Z2002 u40 40) u47 47),Z5481,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6566,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3760,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4124,(R Z7741 u40 40),(R u1 Z200 1)⟩,⟨Z1287,(R (R Z5086 u86 86) u124 124),Z1287,Z1287⟩,⟨(R u48 Z2247 48),(R Z5745 u124 124),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3128 63),Z7007,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4306 u86 86) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1492,Z5255,Z1492,Z1492⟩,⟨(R u49 Z2542 49),(R Z6142 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7186 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4534,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1812,(R Z5370 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2732 113),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3582,(R Z7339 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z961,(R Z4781 u72 72),Z961,Z961⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5536 u90 90),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),(R Z6652 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,(R (R Z7544 u24 24) u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R (R Z7564 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z4819 u72 72) u90 90),Z1025,Z1025⟩,⟨Z2138,(R Z5567 u90 90),Z2138,Z2138⟩,⟨Z2977,(R Z6904 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z270,Z4170,(R (R Z7787 u46 46) u108 108),Z270⟩,⟨Z1371,Z5172,Z1371,Z1371⟩,⟨Z2344,(R Z5804 u102 102),Z2344,Z2344⟩,⟨Z3211,Z7034,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4386 u90 90) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5300,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2606 49),(R Z6196 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3393,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),(R Z4620 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1863 68),(R (R Z5401 u86 86) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2779,(R Z6424 u40 40),Z2779,Z2779⟩,⟨Z3644,Z7451,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u72 72),Z7631,(R u1 Z44 1)⟩,⟨Z1083,(R (R (R Z4874 u72 72) u102 102) u124 124),Z1083,Z1083⟩,⟨Z2171,(R Z5615 u124 124),Z2171,Z2171⟩,⟨(R (R Z3015 u90 90) u124 124),Z6943,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4230,(R (R Z7827 u40 40) u46 46),(R u79 Z341 79)⟩,⟨Z1398,(R Z5208 u90 90),Z1398,Z1398⟩,⟨(R u48 (R (R (R Z2475 u40 40) u46 46) u47 47) 48),(R (R Z6046 u24 24) u88 88),(R u48 (R (R (R Z2475 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u46 46) u47 47) 48)⟩,⟨(R u63 Z3234 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4458,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5325 u86 86) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,Z6256,Z2656,Z2656⟩,⟨Z3489,(R Z7263 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4704 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1930,(R Z5441 u124 124),Z1930,Z1930⟩,⟨(R u127 Z2834 127),Z6486,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R (R Z7503 u24 24) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4020 u72 72),Z7676,(R u65 Z127 65)⟩,⟨Z1236,(R Z5073 u86 86),Z1236,Z1236⟩,⟨(R Z2214 u47 47),(R Z5717 u102 102),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3088,Z6980,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z440 65),(R Z4272 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5233 u90 90) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6108,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z7136,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,Z4510,Z702,Z702⟩,⟨Z1765,(R (R Z5343 u86 86) u102 102),Z1765,Z1765⟩,⟨(R Z2694 u124 124),Z6346,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3540,(R (R Z7310 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z922,(R (R Z4768 u72 72) u86 86),Z922,Z922⟩,⟨Z2010,Z5493,Z2010,Z2010⟩,⟨Z2888,(R Z6584 u108 108),Z2888,Z2888⟩,⟨Z3764,(R (R Z7530 u24 24) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4128 u86 86),Z7747,(R u65 Z225 65)⟩,⟨Z1296,(R Z5104 u90 90),Z1296,Z1296⟩,⟨(R u48 Z2254 48),(R Z5756 u102 102),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3153 127),(R Z7012 u46 46),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z484,(R Z4314 u90 90),Z484,Z484⟩,⟨(R u94 Z1530 94),Z5261,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2546 49),(R Z6150 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R Z7192 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,(R Z4546 u124 124),Z719,Z719⟩,⟨Z1817,(R Z5374 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z7395,Z3591,Z3591⟩⟩,⟨⟨Z967,(R (R (R Z4785 u72 72) u86 86) u90 90),Z967,Z967⟩,⟨Z2096,(R Z5541 u90 90),Z2096,Z2096⟩,⟨(R u113 Z2940 113),Z6670,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3831,(R (R (R (R Z7548 u24 24) u40 40) u46 46) u88 88),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,Z7572,(R u65 Z27 65)⟩,⟨Z1038,(R Z4832 u72 72),Z1038,Z1038⟩,⟨Z2145,(R (R Z5575 u90 90) u124 124),Z2145,Z2145⟩,⟨Z2983,(R Z6909 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4184 u124 124),(R Z7800 u40 40),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1381,(R Z5193 u86 86),Z1381,Z1381⟩,⟨Z2381,(R (R Z5816 u102 102) u124 124),Z2381,Z2381⟩,⟨Z3215,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4400 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R Z1629 u30 30),(R Z5310 u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2622 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R (R Z7222 u82 82) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),(R Z4644 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,(R Z5407 u86 86),Z1886,Z1886⟩,⟨(R Z2801 u86 86),(R Z6432 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3661,(R Z7484 u46 46),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3994 u72 72) u90 90),(R Z7648 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1153 u24 24),(R Z4888 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2181,Z5653,Z2181,Z2181⟩,⟨(R u63 Z3024 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4248 u124 124),(R (R Z7843 u46 46) u108 108),(R Z349 u72 72)⟩,⟨Z1405,Z5219,Z1405,Z1405⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6056,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7091 u24 24) u46 46) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4470,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1723,(R (R Z5329 u86 86) u90 90),Z1723,Z1723⟩,⟨Z2666,(R Z6280 u46 46),Z2666,Z2666⟩,⟨Z3496,(R Z7281 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4726,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5457,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4030 u72 72),(R Z7683 u46 46),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1259,(R Z5077 u86 86),Z1259,Z1259⟩,⟨(R Z2236 u108 108),(R Z5722 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3094,Z6995,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R Z4282 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1478 94),(R Z5238 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2534 113),Z6118,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R (R Z7163 u46 46) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,(R Z4517 u102 102),Z706,Z706⟩,⟨Z1786,(R Z5349 u86 86),Z1786,Z1786⟩,⟨(R Z2698 u124 124),(R (R Z6356 u24 24) u88 88),(R Z2698 u124 124),(R Z2698 u124 124)⟩,⟨Z3560,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z935,(R Z4772 u72 72),Z935,Z935⟩,⟨Z2027,(R (R Z5519 u90 90) u124 124),Z2027,Z2027⟩,⟨Z2899,Z6600,Z2899,Z2899⟩,⟨Z3773,(R (R Z7536 u24 24) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4136 u90 90),(R Z7755 u46 46),(R u65 Z233 65)⟩,⟨Z1303,(R Z5118 u102 102),Z1303,Z1303⟩,⟨Z2295,Z5768,Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7019 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4328,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5266 u124 124),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2550 49),Z6164,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z7199 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4566,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1826,(R Z5379 u86 86),Z1826,Z1826⟩,⟨Z2753,(R (R Z6390 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3616,(R (R Z7401 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z974,(R (R Z4789 u72 72) u86 86),Z974,Z974⟩,⟨Z2110,(R Z5548 u90 90),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z6684 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3843,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R (R (R (R Z7557 u24 24) u46 46) u88 88) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z996 u4 4) u24 24),(R (R (R Z4797 u72 72) u86 86) u124 124),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z2119,(R (R Z5556 u90 90) u102 102),Z2119,Z2119⟩,⟨Z2961,Z6710,Z2961,Z2961⟩⟩,⟨⟨Z247,Z4148,(R Z7763 u46 46),Z247⟩,⟨Z1341,(R Z5148 u102 102),Z1341,Z1341⟩,⟨Z2328,Z5787,Z2328,Z2328⟩,⟨(R Z3198 u46 46),(R (R Z7027 u46 46) u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4362 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),(R Z4592 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1848 68),(R (R Z5384 u86 86) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2768,(R (R Z6400 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3632,(R (R Z7408 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3895 u72 72),Z7596,(R u65 Z32 65)⟩,⟨Z1065,(R Z4852 u72 72),Z1065,Z1065⟩,⟨Z2156,Z5591,Z2156,Z2156⟩,⟨Z2990,(R Z6916 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z305 15),(R Z4198 u90 90),(R Z7810 u108 108),(R u15 Z305 15)⟩,⟨Z1389,(R Z5198 u86 86),Z1389,Z1389⟩,⟨(R Z2397 u112 112),(R Z5872 u124 124),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3220,(R Z7050 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4415 u90 90) u124 124),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1657 u88 88),(R Z5315 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6228 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R Z7234 u46 46) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),Z4656,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,(R Z5418 u90 90),Z1912,Z1912⟩,⟨Z2806,Z6448,Z2806,Z2806⟩,⟨Z3680,(R (R Z7495 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4004 u72 72),(R Z7660 u40 40),(R u1 Z103 1)⟩,⟨Z1174,(R (R Z4903 u72 72) u124 124),Z1174,Z1174⟩,⟨(R Z2186 u108 108),(R Z5691 u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z4259 u86 86) u90 90),(R Z7850 u46 46),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R Z1418 u12 12),(R Z5225 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2518 49),(R Z6082 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z7100 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z4486,Z669,Z669⟩,⟨Z1737,(R (R Z5334 u86 86) u90 90),Z1737,Z1737⟩,⟨Z2672,Z6298,Z2672,Z2672⟩,⟨Z3512,(R (R Z7289 u46 46) u82 82),Z3512,Z3512⟩⟩,⟨⟨Z876,(R (R Z4754 u72 72) u90 90),Z876,Z876⟩,⟨Z1989,(R Z5471 u124 124),Z1989,Z1989⟩,⟨Z2855,(R Z6552 u108 108),Z2855,Z2855⟩,⟨Z3756,(R (R Z7522 u24 24) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R (R Z4044 u72 72) u124 124),Z7733,(R u76 (R u68 Z187 68) 76)⟩,⟨(R Z1283 u90 90),(R Z5082 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 Z2243 48),(R Z5736 u124 124),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3125 63),Z7000,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z465,(R Z4294 u86 86),Z465,Z465⟩,⟨(R u94 Z1483 94),Z5247,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2539 113),Z6134,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4524,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1799,(R Z5363 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,Z7320,Z3575,Z3575⟩⟩,⟨⟨Z949,(R Z4777 u72 72),Z949,Z949⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R Z5533 u90 90) u102 102),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R Z2910 u88 88),(R Z6632 u40 40),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3810,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R (R Z7561 u24 24) u46 46) u88 88),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z4815 u72 72) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2134,(R Z5560 u90 90),Z2134,Z2134⟩,⟨Z2971,Z6898,Z2971,Z2971⟩⟩,⟨⟨Z262,Z4160,Z7767,Z262⟩,⟨Z1366,(R Z5159 u102 102),Z1366,Z1366⟩,⟨Z2341,(R Z5799 u102 102),Z2341,Z2341⟩,⟨Z3208,(R Z7031 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R Z4374 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5292,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z6186 u82 82),Z2594,Z2594⟩,⟨Z3378,(R (R (R (R Z7211 u24 24) u46 46) u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),(R Z4612 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1856,(R Z5397 u86 86),Z1856,Z1856⟩,⟨Z2776,Z6416,Z2776,Z2776⟩,⟨Z3639,Z7426,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3978 u72 72),(R Z7626 u108 108),(R u1 Z41 1)⟩,⟨(R Z1074 u86 86),(R (R Z4866 u72 72) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2168,(R Z5606 u124 124),Z2168,Z2168⟩,⟨(R Z3012 u124 124),Z6937,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4218 u102 102),Z7817,(R u15 Z318 15)⟩,⟨Z1394,(R Z5205 u86 86),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,(R (R Z7083 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),Z4426,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5320 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z6240 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3458,(R Z7254 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4686 u124 124),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1920 u102 102),(R (R Z5429 u90 90) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6474 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,(R (R Z7499 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4012 u72 72),(R Z7671 u40 40),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1180 u88 88),Z5070,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2191,Z5712,Z2191,Z2191⟩,⟨Z3085,Z6972,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),(R Z4266 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1428 76),(R Z5229 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2527 113),Z6100,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z7131,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4494,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R Z1761 u102 102),(R (R Z5339 u86 86) u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2685,(R Z6324 u40 40),Z2685,Z2685⟩,⟨Z3524,(R (R Z7293 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z888,(R Z4761 u72 72),Z888,Z888⟩,⟨Z2004,Z5488,Z2004,Z2004⟩,⟨(R (R Z2884 u24 24) u40 40),Z6568,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3761,(R (R (R Z7527 u24 24) u46 46) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4125 u86 86),Z7742,(R u1 Z201 1)⟩,⟨Z1290,(R Z5087 u86 86),Z1290,Z1290⟩,⟨(R u48 Z2248 48),(R Z5752 u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3140 63),(R Z7009 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4308 u86 86) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1493,(R Z5256 u124 124),Z1493,Z1493⟩,⟨(R u49 Z2543 49),(R Z6144 u40 40),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R Z7187 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,Z4536,Z715,Z715⟩,⟨Z1813,(R (R Z5371 u86 86) u124 124),Z1813,Z1813⟩,⟨(R u113 Z2733 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3585,Z7341,Z3585,Z3585⟩⟩,⟨⟨Z964,(R (R Z4782 u72 72) u124 124),Z964,Z964⟩,⟨Z2083,(R Z5537 u90 90),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6654 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3826,(R (R Z7545 u24 24) u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R (R Z7565 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1031,(R (R (R Z4824 u72 72) u90 90) u124 124),Z1031,Z1031⟩,⟨Z2139,(R Z5569 u90 90),Z2139,Z2139⟩,⟨Z2978,(R Z6905 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z272,Z4172,(R Z7790 u108 108),Z272⟩,⟨Z1375,Z5175,Z1375,Z1375⟩,⟨Z2345,(R (R Z5805 u102 102) u124 124),Z2345,Z2345⟩,⟨(R u94 Z3212 94),Z7035,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4388 u90 90) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,(R Z5301 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2608 49),(R Z6200 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z7215 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z4632,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1865 u108 108),(R Z5402 u86 86),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2781,Z6426,Z2781,Z2781⟩,⟨Z3647,Z7459,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u72 72) u86 86),Z7644,(R u1 Z45 1)⟩,⟨Z1086,(R Z4883 u72 72),Z1086,Z1086⟩,⟨Z2172,(R Z5618 u102 102),Z2172,Z2172⟩,⟨(R Z3016 u90 90),(R (R Z6946 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4232,(R (R Z7833 u46 46) u108 108),(R u79 Z343 79)⟩,⟨Z1399,Z5211,Z1399,Z1399⟩,⟨(R u48 (R (R (R Z2476 u40 40) u46 46) u47 47) 48),Z6050,(R u48 (R (R (R Z2476 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u46 46) u47 47) 48)⟩,⟨(R u63 Z3237 63),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4462 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2657,Z6260,Z2657,Z2657⟩,⟨Z3491,(R Z7270 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4706,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,Z5447,Z1931,Z1931⟩,⟨(R u127 Z2837 127),Z6488,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3706,(R (R Z7504 u24 24) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4024 u72 72),Z7677,(R u65 Z128 65)⟩,⟨Z1239,(R (R Z5074 u86 86) u90 90),Z1239,Z1239⟩,⟨Z2229,(R Z5718 u102 102),Z2229,Z2229⟩,⟨Z3091,Z6981,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),(R Z4274 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1469 u30 30),(R Z5234 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2531 113),Z6110,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z7157 u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4512,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1770,(R Z5344 u86 86),Z1770,Z1770⟩,⟨(R Z2695 u124 124),(R (R Z6350 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3542,(R (R Z7311 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z925,(R Z4769 u72 72),Z925,Z925⟩,⟨Z2013,(R Z5510 u90 90),Z2013,Z2013⟩,⟨Z2891,(R Z6588 u46 46),Z2891,Z2891⟩,⟨Z3765,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,(R (R Z7750 u40 40) u46 46),(R u65 Z226 65)⟩,⟨Z1297,(R Z5105 u90 90),Z1297,Z1297⟩,⟨Z2256,(R Z5758 u102 102),Z2256,Z2256⟩,⟨(R u127 Z3154 127),Z7015,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4318,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u94 Z1536 94),Z5262,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2547 49),(R Z6152 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R Z7193 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4548 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,(R Z5375 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2744 113),(R (R (R Z6386 u24 24) u46 46) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,Z7396,Z3613,Z3613⟩⟩,⟨⟨Z969,(R (R Z4786 u72 72) u86 86),Z969,Z969⟩,⟨Z2105,(R (R Z5542 u90 90) u102 102),Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6672,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3832,(R (R (R Z7549 u24 24) u40 40) u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7574 u46 46),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z4836 u72 72) u124 124),Z1046,Z1046⟩,⟨Z2146,(R (R Z5584 u90 90) u124 124),Z2146,Z2146⟩,⟨Z2984,(R (R Z6910 u40 40) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4186,(R Z7801 u40 40),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1382,(R (R Z5194 u86 86) u90 90),Z1382,Z1382⟩,⟨Z2384,(R Z5841 u124 124),Z2384,Z2384⟩,⟨(R u94 Z3216 94),(R Z7040 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4404 u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5311,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R (R Z7223 u46 46) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z755 79),Z4646,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,(R Z5409 u86 86),Z1894,Z1894⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6434 u46 46),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3668,Z7486,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3996 u72 72) u90 90),Z7650,(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R (R Z4892 u72 72) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2182,(R Z5654 u102 102),Z2182,Z2182⟩,⟨(R u63 Z3025 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4252,(R (R Z7844 u46 46) u108 108),(R (R Z375 u4 4) u40 40)⟩,⟨Z1407,(R Z5220 u124 124),Z1407,Z1407⟩,⟨(R u49 Z2509 49),Z6062,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4472,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1729,(R (R Z5330 u86 86) u90 90),Z1729,Z1729⟩,⟨Z2667,Z6288,Z2667,Z2667⟩,⟨Z3498,(R (R Z7285 u82 82) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4728,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5462 u124 124),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u127 Z2847 127),Z6538,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,(R (R (R Z7508 u24 24) u46 46) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4032 u72 72),(R Z7684 u46 46),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1260,(R Z5078 u86 86),Z1260,Z1260⟩,⟨(R Z2237 u108 108),(R (R Z5723 u102 102) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3095,(R Z6996 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z450 65),(R Z4284 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1479 94),Z5240,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2535 113),Z6120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R Z7166 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4518 u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1788,(R (R Z5350 u86 86) u124 124),Z1788,Z1788⟩,⟨(R Z2699 u124 124),(R (R Z6362 u24 24) u88 88),(R Z2699 u124 124),(R Z2699 u124 124)⟩,⟨Z3563,(R (R (R Z7316 u24 24) u46 46) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z940,(R Z4773 u72 72),Z940,Z940⟩,⟨Z2028,(R Z5521 u90 90),Z2028,Z2028⟩,⟨Z2902,(R Z6604 u40 40),Z2902,Z2902⟩,⟨Z3774,(R (R Z7537 u24 24) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4140,Z7757,(R u65 Z237 65)⟩,⟨Z1304,Z5138,Z1304,Z1304⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5772 u124 124),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u127 Z3165 127),(R Z7020 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4336 u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5268 u102 102),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2551 49),Z6166,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),Z4568,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1832,(R (R Z5380 u86 86) u124 124),Z1832,Z1832⟩,⟨Z2755,(R (R Z6392 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3617,(R (R Z7402 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨Z979,(R (R (R Z4790 u72 72) u86 86) u102 102),Z979,Z979⟩,⟨Z2112,(R (R Z5549 u90 90) u124 124),Z2112,Z2112⟩,⟨(R u113 Z2953 113),(R Z6686 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3847,(R (R (R Z7553 u24 24) u46 46) u88 88),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R Z4798 u72 72) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2130,(R (R (R Z5557 u90 90) u102 102) u124 124),Z2130,Z2130⟩,⟨Z2965,Z6712,Z2965,Z2965⟩⟩,⟨⟨Z249,(R Z4154 u102 102),(R Z7764 u46 46),Z249⟩,⟨Z1343,(R Z5155 u124 124),Z1343,Z1343⟩,⟨Z2329,(R Z5788 u124 124),Z2329,Z2329⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7028 u108 108),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4364 u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5282 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3335,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z744 79),(R Z4596 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1850,(R (R Z5385 u86 86) u102 102),Z1850,Z1850⟩,⟨Z2769,Z6410,Z2769,Z2769⟩,⟨Z3633,(R (R Z7409 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3911 u86 86),(R Z7601 u46 46),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R Z4857 u72 72) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2159 u46 46),Z5598,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2991,(R (R Z6918 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z308 15),Z4202,(R Z7811 u108 108),(R u15 Z308 15)⟩,⟨Z1390,(R (R Z5199 u86 86) u102 102),Z1390,Z1390⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z5898 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u94 Z3221 94),(R (R Z7054 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z618,(R Z4418 u90 90),Z618,Z618⟩,⟨Z1659,(R Z5316 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z6230 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R Z7236 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4668 u124 124),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1913,(R Z5420 u90 90),Z1913,Z1913⟩,⟨(R u63 Z2808 63),Z6460,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3682,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u72 72),(R Z7663 u46 46),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R Z5057 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2187,(R Z5708 u102 102),Z2187,Z2187⟩,⟨(R u127 Z3062 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R (R Z4260 u86 86) u90 90),(R Z7851 u46 46),Z406⟩,⟨(R Z1420 u12 12),(R (R Z5226 u90 90) u102 102),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u49 Z2524 49),(R Z6084 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z7102 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4488,Z671,Z671⟩,⟨Z1752,(R (R Z5335 u86 86) u90 90),Z1752,Z1752⟩,⟨Z2673,Z6300,Z2673,Z2673⟩,⟨Z3514,(R Z7290 u82 82),Z3514,Z3514⟩⟩,⟨⟨Z877,(R Z4757 u72 72),Z877,Z877⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5474 u102 102),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2859,Z6558,Z2859,Z2859⟩,⟨Z3758,(R (R Z7523 u24 24) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4046 u72 72),Z7739,(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1285 u90 90),(R Z5083 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2244,Z5737,Z2244,Z2244⟩,⟨(R u63 Z3126 63),Z7001,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z476,(R Z4296 u86 86),Z476,Z476⟩,⟨Z1490,Z5248,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6136,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7175 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z712,Z4528,Z712,Z712⟩,⟨Z1808,(R (R Z5364 u86 86) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3577,Z7331,Z3577,Z3577⟩⟩,⟨⟨Z950,(R Z4778 u72 72),Z950,Z950⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5534 u90 90),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R Z2911 u88 88),(R (R Z6636 u40 40) u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3813,(R (R (R Z7542 u24 24) u46 46) u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R (R Z7562 u24 24) u46 46) u88 88),(R u65 Z21 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4816 u72 72) u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2135,(R (R Z5564 u90 90) u124 124),Z2135,Z2135⟩,⟨Z2972,Z6900,Z2972,Z2972⟩⟩,⟨⟨Z263,Z4164,Z7768,Z263⟩,⟨Z1369,(R Z5162 u102 102),Z1369,Z1369⟩,⟨Z2342,(R (R Z5800 u102 102) u124 124),Z2342,Z2342⟩,⟨Z3209,(R Z7032 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4378 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5295,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6188 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4616 u102 102) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1857 68),(R Z5398 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2777,Z6418,Z2777,Z2777⟩,⟨Z3641,(R Z7430 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3980 u72 72),(R Z7627 u46 46),(R u1 Z42 1)⟩,⟨Z1075,(R Z4867 u72 72),Z1075,Z1075⟩,⟨Z2169,Z5607,Z2169,Z2169⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6939 u40 40),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4220 u102 102),(R (R (R Z7823 u40 40) u46 46) u108 108),(R u15 Z320 15)⟩,⟨Z1395,(R (R Z5206 u86 86) u124 124),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4434 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5321 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3460,(R Z7255 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4688 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1922 u102 102),Z5432,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),(R Z6476 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,(R (R Z7500 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4016 u72 72) u102 102),(R Z7672 u40 40),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R Z5071 u124 124),Z1181,Z1181⟩,⟨Z2197,(R Z5715 u124 124),Z2197,Z2197⟩,⟨Z3086,Z6974,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4268 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1437 76),(R Z5230 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2528 113),(R Z6102 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z7132 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4502,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1762,(R Z5341 u86 86),Z1762,Z1762⟩,⟨Z2686,Z6326,Z2686,Z2686⟩,⟨Z3536,(R (R Z7307 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z889,(R (R Z4766 u72 72) u124 124),Z889,Z889⟩,⟨Z2007,Z5491,Z2007,Z2007⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6576 u40 40),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3762,(R (R Z7528 u24 24) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4126 u86 86),(R Z7743 u108 108),(R u1 Z213 1)⟩,⟨Z1291,(R Z5093 u102 102),Z1291,Z1291⟩,⟨Z2250,(R Z5754 u102 102),Z2250,Z2250⟩,⟨(R u127 Z3151 127),Z7010,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4310 u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1499,Z5258,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6146,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4542,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1814,(R Z5372 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3587,Z7342,Z3587,Z3587⟩⟩,⟨⟨Z965,(R Z4783 u72 72),Z965,Z965⟩,⟨Z2084,(R Z5539 u90 90),Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6656 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,(R (R (R Z7546 u24 24) u40 40) u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R (R Z7566 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z4825 u72 72) u90 90),Z1032,Z1032⟩,⟨Z2140,(R Z5571 u90 90),Z2140,Z2140⟩,⟨Z2980,(R Z6907 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4178,(R Z7797 u40 40),(R (R Z294 u72 72) u86 86)⟩,⟨Z1376,(R Z5176 u124 124),Z1376,Z1376⟩,⟨Z2347,(R Z5806 u102 102),Z2347,Z2347⟩,⟨(R u94 Z3213 94),Z7036,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4392 u90 90),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5302,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),(R (R Z6208 u40 40) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R Z7217 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),Z4638,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R Z5405 u86 86),Z1871,Z1871⟩,⟨Z2790,Z6428,Z2790,Z2790⟩,⟨Z3649,(R Z7472 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3988 u72 72) u86 86),(R Z7645 u40 40),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,(R Z4886 u72 72),Z1095,Z1095⟩,⟨Z2179,(R (R Z5623 u102 102) u124 124),Z2179,Z2179⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z6947 u24 24) u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4242,(R Z7836 u108 108),(R u79 Z344 79)⟩,⟨Z1401,Z5215,Z1401,Z1401⟩,⟨(R u48 (R (R Z2477 u46 46) u47 47) 48),Z6052,(R u48 (R (R Z2477 u46 46) u47 47) 48),(R u48 (R (R Z2477 u46 46) u47 47) 48)⟩,⟨(R u63 Z3238 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4464 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5327 u86 86) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6272,Z2664,Z2664⟩,⟨Z3493,(R (R Z7276 u40 40) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4708,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,Z5454,Z1934,Z1934⟩,⟨(R u127 Z2840 127),Z6490,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3708,(R (R (R Z7505 u24 24) u40 40) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4026 u72 72),(R (R Z7678 u46 46) u108 108),(R u65 Z129 65)⟩,⟨Z1242,(R Z5075 u86 86),Z1242,Z1242⟩,⟨Z2230,(R Z5719 u102 102),Z2230,Z2230⟩,⟨Z3092,Z6992,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4278 u86 86) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),Z5236,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2532 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z7158 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4514,Z704,Z704⟩,⟨Z1783,(R Z5345 u86 86),Z1783,Z1783⟩,⟨Z2696,(R (R Z6352 u24 24) u88 88),Z2696,Z2696⟩,⟨Z3553,(R (R (R Z7313 u24 24) u40 40) u88 88),Z3553,Z3553⟩⟩,⟨⟨Z926,(R (R Z4770 u72 72) u90 90),Z926,Z926⟩,⟨Z2015,(R Z5511 u90 90),Z2015,Z2015⟩,⟨Z2896,Z6594,Z2896,Z2896⟩,⟨Z3767,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,(R Z7752 u40 40),(R u65 Z227 65)⟩,⟨Z1298,(R (R Z5106 u90 90) u102 102),Z1298,Z1298⟩,⟨(R u48 Z2259 48),(R (R Z5759 u102 102) u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3162 127),(R Z7016 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4322,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1542 94),Z5263,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2548 49),(R Z6154 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7195 u40 40) u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z727 15),Z4550,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1820,(R Z5376 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2745 113),(R (R (R Z6388 u24 24) u46 46) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R (R Z7398 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z970,(R (R Z4787 u72 72) u86 86),Z970,Z970⟩,⟨Z2107,(R Z5544 u90 90),Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R Z6678 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3835,(R (R (R Z7550 u24 24) u40 40) u88 88),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,Z7575,(R u65 Z29 65)⟩,⟨Z1048,(R Z4837 u72 72),Z1048,Z1048⟩,⟨Z2150,(R Z5585 u90 90),Z2150,Z2150⟩,⟨Z2986,(R (R Z6913 u46 46) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4188,Z7805,(R (R Z298 u86 86) u102 102)⟩,⟨Z1383,(R Z5195 u86 86),Z1383,Z1383⟩,⟨Z2393,(R Z5850 u124 124),Z2393,Z2393⟩,⟨Z3217,(R Z7043 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u76 Z603 76),(R Z4412 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1631 u24 24),(R Z5312 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z6218 u46 46) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R Z7224 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),Z4648,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R (R Z5415 u86 86) u124 124),Z1896,Z1896⟩,⟨(R (R Z2803 u86 86) u102 102),Z6442,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3671,(R (R Z7489 u24 24) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u72 72),Z7651,(R u65 Z68 65)⟩,⟨Z1167,(R Z4893 u72 72),Z1167,Z1167⟩,⟨(R Z2183 u108 108),(R Z5663 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4254 u86 86),(R (R Z7845 u46 46) u108 108),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1409,(R Z5222 u90 90),Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z6068,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4480 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1734,(R (R (R Z5331 u86 86) u90 90) u102 102),Z1734,Z1734⟩,⟨Z2668,Z6292,Z2668,Z2668⟩,⟨Z3500,(R (R Z7286 u82 82) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5463,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z2849 127),(R Z6544 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3729,(R (R Z7509 u24 24) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4038 u72 72),Z7685,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1273,(R (R Z5079 u86 86) u102 102),Z1273,Z1273⟩,⟨(R Z2238 u108 108),(R Z5730 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,(R Z6997 u46 46),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R Z4288 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1480 94),Z5241,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2536 113),Z6122,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R Z7167 u46 46),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R Z4519 u102 102),Z708,Z708⟩,⟨Z1789,(R Z5352 u86 86),Z1789,Z1789⟩,⟨Z2700,(R (R Z6364 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3564,(R (R Z7317 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z941,(R Z4774 u72 72),Z941,Z941⟩,⟨Z2029,(R Z5525 u90 90),Z2029,Z2029⟩,⟨(R Z2907 u88 88),(R Z6612 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3793,(R (R Z7538 u24 24) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,(R (R Z7759 u46 46) u108 108),(R u65 Z238 65)⟩,⟨Z1308,(R Z5139 u102 102),Z1308,Z1308⟩,⟨(R (R Z2319 u46 46) u47 47),Z5773,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u127 Z3166 127),(R Z7023 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4344,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5271,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2568 113),Z6168,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),(R Z4582 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z5381 u86 86),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2762,(R (R Z6394 u24 24) u88 88),Z2762,Z2762⟩,⟨Z3618,(R (R (R Z7404 u24 24) u40 40) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z985,(R (R Z4791 u72 72) u86 86),Z985,Z985⟩,⟨Z2113,(R Z5550 u90 90),Z2113,Z2113⟩,⟨(R u113 Z2955 113),(R Z6688 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3848,(R (R Z7554 u24 24) u88 88),Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30776 ok30776)
