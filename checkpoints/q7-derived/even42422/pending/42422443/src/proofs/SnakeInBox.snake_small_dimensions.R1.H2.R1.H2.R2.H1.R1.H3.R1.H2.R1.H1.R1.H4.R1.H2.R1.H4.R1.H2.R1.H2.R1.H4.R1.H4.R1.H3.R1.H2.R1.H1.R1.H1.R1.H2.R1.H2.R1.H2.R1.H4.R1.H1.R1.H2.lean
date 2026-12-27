import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s28349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864770297587499024) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 117660629778496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852433491) (lf 120960238477404) (lf 7852433491) (lf 7852433491)) (lf 16846119099)) (node (node (lf 15944059559947) (lf 954855485616750616) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416622097) (lf 981902372551442508) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555817045) (lf 114361826869308) (lf 53332555817045) (lf 53332555817045)) (lf 3285391)) (node (node (lf 15944596496403) (lf 105563585773596) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393243) (lf 860290892316508172) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925351) (lf 7748461254658811691028) (lf 1925351) (lf 1925351)) (lf 3260747)) (node (node (lf 121506840682637) (lf 9298023796645367906344) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175328519692063694858) (lf 108863060434986) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1657395039200723052) (lf 108863999639600) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 1008895936393117712))) (node (node (node (lf 1597587) (lf 6715398548333900709904) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 119860995244116) (lf 31339370061863) (lf 31339370061863)) (node (lf 134705007206611) (lf 909804099670196236) (lf 134705007206611) (lf 134705007206611)) (lf 141304224719085)) (node (node (lf 1140973575) (lf 622616) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 963886876006727764) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718556749) (lf 6936642381429482881036) (lf 68725718556749) (lf 68725718556749)) (lf 3375389)) (node (node (lf 1677910035) (lf 954848888547278876) (lf 1677910035) (lf 1677910035)) (node (lf 12953559227) (lf 860280997248581652) (lf 12953559227) (lf 12953559227)) (node (lf 16443613413) (lf 1062963871201722388) (lf 16443613413) (lf 16443613413)) (lf 3359067)) (node (node (lf 188431) (lf 105564793733166) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 120952655151152) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 115462680231984) (lf 16577880243) (lf 16577880243)) (lf 11275624488))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 981884780365316150) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553853078) (lf 13288669220) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1056863)) (node (node (lf 1225005488064806924) (lf 1135012667535654936) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101717107859607) (lf 12818907172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520916) (lf 990868890009862156) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3162411)) (node (node (lf 6107144219) (lf 9298167905236374257692) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 105014500835364) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 108863999639588) (lf 7315742763) (lf 7315742763)) (lf 3178861)) (node (node (lf 2214830105) (lf 927837185985052718) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125265038) (lf 909832140437930040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443547861) (lf 8117477220718175928376) (lf 16443547861) (lf 16443547861)) (lf 1335408))) (node (node (node (lf 1138699) (lf 9298113855443775946768) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 8265096213702441074752) (lf 26941189349391) (lf 26941189349391)) (node (lf 104576584825608357357895706) (lf 13959757872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958079)) (node (node (lf 936836693155217544) (lf 6420223628153316507676) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 106115288719529) (lf 120959097962588) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345474257) (lf 8707854071681992327180) (lf 141302345474257) (lf 141302345474257)) (lf 3522875)) (node (node (lf 33537050976269) (lf 119858042454056) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 129755190755364) (lf 1663171) (lf 1663171)) (node (lf 13429788191944845590604) (lf 8707664934791293583398) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3187075)) (node (node (lf 1008911880453062800) (lf 113261912113206) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118211795902611) (lf 111063962738762) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105589) (lf 8707854098070271393852) (lf 2105589) (lf 2105589)) (lf 10939662412)))) (node (node (node (node (lf 155659) (lf 85771570872336) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 138551351017536) (lf 100616656707719) (lf 100616656707719)) (node (lf 5704933397) (lf 134154378182751) (lf 5704933397) (lf 5704933397)) (lf 68727329366077)) (node (node (lf 9887797112474236461066) (lf 92366493253656) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 62126769446953) (lf 119854284357708) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398294605) (lf 13960265864) (lf 51133398294605) (lf 51133398294605)) (lf 3178765)) (node (node (lf 10182981044251920580612) (lf 119857237147676) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001260044443) (lf 114358605307916) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 891816090244972564) (lf 1925283) (lf 1925283)) (lf 3359055)) (node (node (lf 121508719730837) (lf 1134999473396219944) (lf 121508719730837) (lf 121508719730837)) (node (lf 981897982089117834) (lf 1098983323848310826) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200722992) (lf 990893079265738800) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 123156241842200))) (node (node (node (lf 2483134469) (lf 7895990169053459496976) (lf 2483134469) (lf 2483134469)) (node (lf 12416524455) (lf 14362214486) (lf 12416524455) (lf 12416524455)) (node (lf 134155184283858) (lf 81372987555860) (lf 134155184283858) (lf 134155184283858)) (lf 141304224522429)) (node (node (lf 5301985295) (lf 14630469656) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 9298167936022699835476) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 105181121531399715726983244) (lf 8117234002149041668108) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3522845)) (node (node (lf 5838921751) (lf 85769423781916) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 860290892853379092) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892551) (lf 8707854076080038838292) (lf 1892551) (lf 1892551)) (lf 3178845)) (node (node (lf 1319063) (lf 11677859886) (lf 1319063) (lf 1319063)) (node (lf 1504262754990153742) (lf 860288695843356722) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 9224480056519836713138) (lf 990907372917112880) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 92369916395560))) (node (node (node (lf 11208417415) (lf 819734304535265296) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 864793388137316410) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167513) (lf 801732002264268838) (lf 5839167513) (lf 5839167513)) (lf 909407)) (node (node (lf 79724190736521) (lf 123151745384472) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 9127583792) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135028616763703452) (lf 936849886958518284) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3359023)) (node (node (lf 10537361547) (lf 7084333443002902364200) (lf 10537361547) (lf 10537361547)) (node (lf 35738222010417) (lf 105015306240036) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906726091) (lf 1062950674377408548) (lf 15906726091) (lf 15906726091)) (lf 3375473)) (node (node (lf 2214797329) (lf 1135002771931103278) (lf 2214797329) (lf 2214797329)) (node (lf 14027440272) (lf 990896933730746424) (lf 14027440272) (lf 14027440272)) (node (lf 2023667) (lf 1098992670636671032) (lf 2023667) (lf 2023667)) (lf 927841589735833654))) (node (node (node (lf 5033517067) (lf 756690501989793816) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 1008911877164236864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003542139083) (lf 846774595607822386) (lf 138003542139083) (lf 138003542139083)) (lf 8658067521)) (node (node (lf 5570453523) (lf 7822176177757792567324) (lf 5570453523) (lf 5570453523)) (node (lf 105565532897448) (lf 134149546344543) (lf 105565532897448) (lf 105565532897448)) (node (lf 1153045214564941984) (lf 1098959680723779604) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 819747496258879528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 105014500917286) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 828755793683021866) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 417827) (lf 12214730806) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 120959567388764) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753999134904) (lf 1062963874825601098) (lf 140753999134904) (lf 140753999134904)) (lf 113260637323342)))) (node (node (node (node (lf 1204357) (lf 7084306408210998558736) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 14630469708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241820693) (lf 1062970465587028060) (lf 6241820693) (lf 6241820693)) (lf 114852675792889672658288700)) (node (node (lf 9731940491) (lf 95662612267032) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 138546787516492) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398229021) (lf 1062960571861532746) (lf 51133398229021) (lf 51133398229021)) (lf 3375377)) (node (node (lf 117108525670533) (lf 819740899189112860) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 990868890211549196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 8117414150532183326740) (lf 7852630117) (lf 7852630117)) (lf 3539279)) (node (node (lf 8117414157133615939732) (lf 8265096200508301541416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6241755211) (lf 13288333360) (lf 6241755211) (lf 6241755211)) (node (lf 7852679219) (lf 114361826246704) (lf 7852679219) (lf 7852679219)) (lf 819744752848519196))) (node (node (node (lf 303109) (lf 100065222246416) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 15033303136) (lf 1400875) (lf 1400875)) (node (lf 134155184283796) (lf 846758102933405716) (lf 134155184283796) (lf 134155184283796)) (lf 139104127525053)) (node (node (lf 13892722831) (lf 100060658843672) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 1008926170815397978) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 828739301008506892) (lf 123709890977949) (lf 123709890977949)) (lf 3178789)) (node (node (lf 14429642887) (lf 8043735265026314502172) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 909808494965243924) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 93461709930532) (lf 16577781959) (lf 16577781959)) (lf 3375457)) (node (node (lf 1269903) (lf 819750797209681966) (lf 1269903) (lf 1269903)) (node (lf 131405666967751) (lf 909832140035276850) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407238955417684) (lf 1099008059235991600) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 8265006115321614434320) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349197) (lf 954868679756578880) (lf 15906349197) (lf 15906349197)) (node (lf 794709) (lf 990883186614173734) (lf 794709) (lf 794709)) (lf 2105583)) (node (node (lf 114908697043081) (lf 1008919572671741976) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 105015978033212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 8707709956493916209164) (lf 778327) (lf 778327)) (lf 3277107)) (node (node (lf 14698111123) (lf 783718701655769128) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268019740704) (lf 13288333348) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250187) (lf 1062960569982205988) (lf 16846250187) (lf 16846250187)) (lf 3506545)) (node (node (lf 6509830161) (lf 954858786031042606) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 909832140706365500) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 1098987173346967612) (lf 16577880279) (lf 16577880279)) (lf 102265520750650))) (node (node (node (lf 13624254603) (lf 954848888546885656) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 963883575726948428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410684874907) (lf 909828288926007352) (lf 120410684874907) (lf 120410684874907)) (lf 2105597)) (node (node (lf 14161191059) (lf 95667980976156) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 76972189581324) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 846758097833033748) (lf 876647) (lf 876647)) (lf 3522881)) (node (node (lf 86322065875085) (lf 7084387486198430908456) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 108862791999526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943823) (lf 6936777505910978658346) (lf 16040943823) (lf 16040943823)) (lf 3383707)) (node (node (lf 1315073083908046852) (lf 116560715481146) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8929206034056162730178) (lf 114362766057546) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599027) (lf 990907380701823058) (lf 16980599027) (lf 16980599027)) (lf 1008923975214694486)))) (node (node (node (node (lf 1335431) (lf 8264898028930557345808) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 116562057658446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852499029) (lf 666609719791747084) (lf 7852499029) (lf 7852499029)) (lf 139105067245757)) (node (node (lf 10537279629) (lf 95665028186136) (lf 10537279629) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 8265105228598277226574) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555767837) (lf 134154378346612) (lf 53332555767837) (lf 53332555767837)) (lf 3277077)) (node (node (lf 116558232961156) (lf 7822284264148849655836) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723839311931) (lf 1098955282677751820) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 1098987170662613012) (lf 7852564517) (lf 7852564517)) (lf 3293523)) (node (node (lf 270363) (lf 1008898683024703528) (lf 270363) (lf 270363)) (node (lf 59928551710733) (lf 13959422000) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 13960265776) (lf 16846332147) (lf 16846332147)) (lf 927831143905607708))) (node (node (node (lf 81373256810629) (lf 113259361976336) (lf 81373256810629) (lf 81373256810629)) (node (lf 10994736874783047434250) (lf 7822284278442500816950) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116066455) (lf 91268592222244) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513899808129212)) (node (node (lf 13892706439) (lf 105558217064472) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 134153237332063) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218709) (lf 828739301008605196) (lf 139103322218709) (lf 139103322218709)) (lf 3309861)) (node (node (lf 3825410069) (lf 8265105201110486532124) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 990896931314827284) (lf 516155) (lf 516155)) (node (lf 1876137) (lf 111055640854564) (lf 1876137) (lf 1876137)) (lf 3514795)) (node (node (lf 1564823) (lf 7896071250339426730030) (lf 1564823) (lf 1564823)) (node (lf 131405532684431) (lf 1062954527366152242) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549875) (lf 8707709980683172020280) (lf 16980549875) (lf 16980549875)) (lf 14228414548))) (node (node (node (lf 756683911430455428) (lf 981863889644388368) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129754989936780) (lf 105560633081920) (lf 129754989936780) (lf 129754989936780)) (node (lf 1549291054145634328) (lf 101164197019696) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2056383)) (node (node (lf 7674566190327676371080) (lf 117655261069336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558553) (lf 111059801989194) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 9002920912068589207564) (lf 1827031) (lf 1827031)) (lf 3211577)) (node (node (lf 8043618171440365453450) (lf 105564391079976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 13959421988) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 828753594659766310) (lf 1941613) (lf 1941613)) (lf 3309941)) (node (node (lf 15100813469) (lf 1135002771931398190) (lf 15100813469) (lf 15100813469)) (node (lf 12470512451469814947858) (lf 990895278490615868) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577650871) (lf 945870283574231100) (lf 16577650871) (lf 16577650871)) (lf 105564055633984))) (node (node (node (lf 13624369291) (lf 783718697226534936) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 981901273039798348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 1062950676256882744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105537)) (node (node (lf 14161240211) (lf 783712104586002460) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 105012756086796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 1062930883168043028) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 121508719730843) (lf 7822284270745919422504) (lf 121508719730843) (lf 121508719730843)) (node (lf 12175328519692063703115) (lf 860285396771553322) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040714415) (lf 9002857878166480322602) (lf 16040714415) (lf 16040714415)) (lf 756694357259911184)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 1062960569982378058) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 9003002015344788996178) (lf 16846315739) (lf 16846315739)) (lf 138549404860528))))) (node (node (node (node (node (lf 155653) (lf 79169937670160) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 119859653066816) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704933397) (lf 129756332286060) (lf 5704933397) (lf 5704933397)) (lf 9298289549712696230074)) (node (node (lf 42333143965709) (lf 963862685005709336) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446959) (lf 1008923970718318668) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555817037) (lf 990895281242079292) (lf 53332555817037) (lf 53332555817037)) (lf 3293443)) (node (node (lf 15944596496389) (lf 10469605404) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816351084699) (lf 108861047169036) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 8117396136133673811988) (lf 1990887) (lf 1990887)) (lf 3293515)) (node (node (lf 121508719763613) (lf 981877083783921704) (lf 121508719763613) (lf 121508719763613)) (node (lf 129207314800843) (lf 114360618573866) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242032) (lf 909828284765110320) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 1335320))) (node (node (node (lf 7158066364012550996100) (lf 7084333429808762830864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510330785941) (lf 114358605643788) (lf 121510330785941) (lf 121510330785941)) (lf 141304224719037)) (node (node (lf 3154255887) (lf 13825064984) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 8265123246295321624660) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995575837) (lf 7453151215494289850380) (lf 51132995575837) (lf 51132995575837)) (lf 3391773)) (node (node (lf 1677910023) (lf 963856087936237596) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472891) (lf 105013292957716) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 1098992668220751892) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 778255) (lf 11677564974) (lf 778255) (lf 778255)) (node (lf 12249124504285601153036) (lf 129755190755376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315731) (lf 120960238452784) (lf 16846315731) (lf 16846315731)) (lf 864783498371137576))) (node (node (node (lf 13355786375) (lf 9664593936) (lf 13355786375) (lf 13355786375)) (node (lf 12550758539) (lf 100063074943030) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 13959757860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007735)) (node (node (lf 10035244966473436872716) (lf 116553870311448) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 135802102669479) (lf 9127583780) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008927827197329564) (lf 1062926485121531916) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3260715)) (node (node (lf 3959644171) (lf 1134992876326748188) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 105014769303588) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 909828284765110308) (lf 7181262891) (lf 7181262891)) (lf 3244397)) (node (node (lf 2214830097) (lf 954858784151928878) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 114362028589112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980628) (lf 8707773031077955321912) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 16912769148))) (node (node (node (lf 2885787659) (lf 963849492611383312) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 954868681635692608) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 120955406614576) (lf 121510733439179) (lf 121510733439179)) (lf 9445859000902036996286)) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 120955406639196) (lf 12953526455) (lf 12953526455)) (node (lf 123709890896033) (lf 9003074034455920082956) (lf 123709890896033) (lf 123709890896033)) (lf 3277117)) (node (node (lf 51129237020685) (lf 123156577386536) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 129749620613156) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 936849888703348774) (lf 16980484331) (lf 16980484331)) (lf 3219847)) (node (node (lf 303139) (lf 116560447045686) (lf 303139) (lf 303139)) (node (lf 133605361361107) (lf 13960265919) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248985273) (lf 120960239321180) (lf 17248985273) (lf 17248985273)) (lf 138549404860492)))) (node (node (node (node (lf 9518673074317735018500) (lf 7084252365015470014480) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 127005875314855) (lf 13825065036) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135158293) (lf 990907373118521426) (lf 64327135158293) (lf 64327135158293)) (lf 68727329235005)) (node (node (lf 9887797112474035109892) (lf 1134999473395925016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62125695639569) (lf 1135026961187029068) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718605909) (lf 129755660746860) (lf 68725718605909) (lf 68725718605909)) (lf 3244301)) (node (node (lf 10182981046450943836164) (lf 123155772080156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 945860934504169484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 7453331363877431509012) (lf 1990851) (lf 1990851)) (lf 3408207)) (node (node (lf 121508719730829) (lf 8043708250025619996712) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053955576127045770) (lf 105015306240048) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200706608) (lf 1062950674377408560) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 10939662360))) (node (node (node (lf 106501) (lf 8264925050528321617936) (lf 106501) (lf 106501)) (node (lf 11342766217) (lf 123159932829786) (lf 11342766217) (lf 11342766217)) (node (lf 120960574963860) (lf 747678911131074580) (lf 120960574963860) (lf 120960574963860)) (lf 139104664527069)) (node (node (lf 9731956875) (lf 15033171992) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 8265123247394833252438) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 105180088500219139439820828) (lf 8707529812508821061644) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3359007)) (node (node (lf 12282159251) (lf 1134992876326453276) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 108864470155284) (lf 12953559197) (lf 12953559197)) (node (lf 1892519) (lf 9003001981259928535060) (lf 1892519) (lf 1892519)) (lf 3244381)) (node (node (lf 1319055) (lf 138550143057966) (lf 1319055) (lf 1319055)) (node (lf 114912858300615) (lf 860290894866645042) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 1098993765584617520) (lf 2007157) (lf 2007157)) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 864770298393133072) (lf 13355901063) (lf 13355901063)) (node (lf 12684976269) (lf 954865381221695546) (lf 12684976269) (lf 12684976269)) (node (lf 794711) (lf 828753600028540966) (lf 794711) (lf 794711)) (lf 115457138689183988937637950)) (node (node (lf 114908697059469) (lf 7516815384) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 105015306944562) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232471708) (lf 8117396131735627300876) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3506479)) (node (node (lf 12550643867) (lf 783718699239850024) (lf 12550643867) (lf 12550643867)) (node (lf 96716463925156082222497824) (lf 105015708942372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726059) (lf 114361826246692) (lf 15906726059) (lf 15906726059)) (lf 3408241)) (node (node (lf 4362346521) (lf 7822347324439237607470) (lf 4362346521) (lf 4362346521)) (node (lf 123159329751184) (lf 1062950674377728056) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023655) (lf 9002956965054864048184) (lf 2023655) (lf 2023655)) (lf 1008906383028650038))) (node (node (node (lf 9597722763) (lf 10469212184) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 9298167925027583557696) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 108863597641778) (lf 121510733373595) (lf 121510733373595)) (lf 8657969249)) (node (node (lf 10134659219) (lf 7895963154052764991516) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 860268902083624972) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005126304) (lf 9002758786880050085908) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 7822239234749645635624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442498) (lf 860285396503117862) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 846770192460939306) (lf 7584211023) (lf 7584211023)) (lf 3506557)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 129755660517471) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 9002956974950468698186) (lf 8389615707) (lf 8389615707)) (lf 1135020366734786638)))) (node (node (node (node (lf 1335429) (lf 756683907336044560) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 15033172044) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 958549) (lf 1098999268176199772) (lf 958549) (lf 958549)) (lf 114852675792889672121417788)) (node (node (lf 10537246859) (lf 954858784151683096) (lf 10537246859) (lf 10537246859)) (node (lf 11216124835161333628944) (lf 7896161339924160348238) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 68725718605853) (lf 115462680674386) (lf 68725718605853) (lf 68725718605853)) (lf 3457297)) (node (node (lf 85771907383428) (lf 9297978754052024352796) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 1062954524816015372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 893029) (lf 8707709960891962720276) (lf 893029) (lf 893029)) (lf 3162451)) (node (node (lf 8117414157133615939724) (lf 954855487496159272) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7315497035) (lf 111063492804656) (lf 7315497035) (lf 7315497035)) (node (lf 7986896947) (lf 990895278289027120) (lf 7986896947) (lf 7986896947)) (lf 837759151358033948))) (node (node (node (lf 9463472261) (lf 102264245534736) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488267) (lf 138553498501216) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 108861584375828) (lf 1761367) (lf 1761367)) (lf 9445872513900345131228)) (node (node (lf 11745222795) (lf 954863182198259736) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 9298167939321234718810) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766869) (lf 909804095509135372) (lf 139103053766869) (lf 139103053766869)) (lf 3195173)) (node (node (lf 14429905047) (lf 8265096193911231774748) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 114362028294164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781927) (lf 97859890708516) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 1564827) (lf 837765195719196718) (lf 1564827) (lf 1564827)) (node (lf 114912858267791) (lf 114362028539954) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675403390463279188) (lf 945870282903142450) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 12483584058))) (node (node (node (lf 92918464454789) (lf 864770300809052176) (lf 92918464454789) (lf 92918464454789)) (node (lf 12617859212) (lf 963875879145537600) (lf 12617859212) (lf 12617859212)) (node (lf 6510256153) (lf 1098969577671262246) (lf 6510256153) (lf 6510256153)) (lf 2105535)) (node (node (lf 114909770817677) (lf 1008922871206674456) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653868811560468630) (lf 13289119880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 936859782563315724) (lf 778319) (lf 778319)) (lf 3326259)) (node (node (lf 12550627467) (lf 9297942731852075089960) (lf 12550627467) (lf 12550627467)) (node (lf 106115557171361) (lf 111063492804644) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250155) (lf 1062970465587003428) (lf 16846250155) (lf 16846250155)) (lf 3539313)) (node (node (lf 6510092321) (lf 963865985285799982) (lf 6510092321) (lf 6510092321)) (node (lf 50033618231379) (lf 114362028621884) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 936859785784541244) (lf 16577880247) (lf 16577880247)) (lf 927843788759089210))) (node (node (node (lf 11476787339) (lf 963856087935844376) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 981897974504865868) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855771) (lf 114361558433848) (lf 138003407855771) (lf 138003407855771)) (lf 17249050849)) (node (node (lf 12013723795) (lf 7084333436405832597532) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 747674510333100044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 909808493555744788) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 103914386186389) (lf 8264979106917989695528) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 1062940778773078054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 891813892698079274) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 1315106069458231330) (lf 117660227125306) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8043744303020015894674) (lf 990902981514461258) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599019) (lf 1098993771758911570) (lf 16980599019) (lf 16980599019)) (lf 1008926174237950042)))) (node (node (node (node (lf 1204363) (lf 756683909751963664) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 123159127523406) (lf 1384489) (lf 1384489)) (node (lf 6241820693) (lf 76974941044748) (lf 6241820693) (lf 6241820693)) (lf 139105067180253)) (node (node (lf 10537246853) (lf 12214255640) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 8265123242996786741326) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057741) (lf 1062970467466182748) (lf 68725987057741) (lf 68725987057741)) (lf 3293461)) (node (node (lf 954848892909928580) (lf 8265006121918684200988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 105013292859412) (lf 68723570860061) (lf 68723570860061)) (node (lf 827429) (lf 8117477200926966628372) (lf 827429) (lf 827429)) (lf 3342675)) (node (node (lf 270351) (lf 1134999473396514856) (lf 270351) (lf 270351)) (node (lf 7315628109) (lf 115461539381296) (lf 7315628109) (lf 7315628109)) (node (lf 16443662547) (lf 114362765885488) (lf 16443662547) (lf 16443662547)) (lf 1008895937198424092))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 864791191529979958) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951430) (lf 9127198756) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9335178535360133824700)) (node (node (lf 13892968591) (lf 963875879145439256) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 76974941528076) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890928797) (lf 846753699786522636) (lf 123709890928797) (lf 123709890928797)) (lf 3326245)) (node (node (lf 10330428900450345598996) (lf 8265123215508996046876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 990873288258060308) (lf 516151) (lf 516151)) (node (lf 15436906664) (lf 13959036964) (lf 15436906664) (lf 15436906664)) (lf 3539297)) (node (node (lf 1564815) (lf 8265006131814288850990) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297862) (lf 1098983324385181746) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662549) (lf 114362498351160) (lf 16443662549) (lf 16443662549)) (lf 14362894422))) (node (node (node (lf 92368171745412) (lf 1008885487811264528) (lf 92368171745412) (lf 92368171745412)) (node (lf 15839232140) (lf 1135012667535753280) (lf 15839232140) (lf 15839232140)) (node (lf 1794139) (lf 103363220308016) (lf 1794139) (lf 1794139)) (lf 2023663)) (node (node (lf 936828446616682632) (lf 1135024762163740696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772715033) (lf 13959757919) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 990906276626792460) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 1286173) (lf 11274911784) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 115461539381284) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930661) (lf 846767993437683750) (lf 68727060930661) (lf 68727060930661)) (lf 3342709)) (node (node (lf 12953329809) (lf 102266795671606) (lf 12953329809) (lf 12953329809)) (node (lf 12470512453668838203410) (lf 1062954528037240892) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 2023669) (lf 990906279848017980) (lf 2023669) (lf 2023669)) (lf 1008911880586788928))) (node (node (node (lf 13624500363) (lf 11274616856) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 1008922871206674508) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029609626) (lf 1098979473275912248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248821441)) (node (node (lf 14161436819) (lf 9297942725255005323292) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 76972189679628) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 1098959680723877908) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 88521223348365) (lf 8043645199630836695080) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175256455500821782538) (lf 860288695306485802) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1076488969238724782) (lf 828760191729549360) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 9663963152)) (node (node (lf 30239724216359) (lf 12885524544) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 1098989367538212938) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 9003074072938827055186) (lf 16846315707) (lf 16846315707)) (lf 756683904919994384))))) (node (node (node (node (node (lf 90119) (lf 79172353589264) (lf 90119) (lf 90119)) (node (lf 96218610196615) (lf 123158187999296) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241820755) (lf 129756331606111) (lf 6241820755) (lf 6241820755)) (lf 2072701)) (node (node (lf 9887580933094851559428) (lf 981877083783626776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 117655261069388) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057755) (lf 1062952875280138300) (lf 68725987057755) (lf 68725987057755)) (lf 3318163)) (node (node (lf 46731190542357) (lf 113260167282716) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 909832137485139980) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 8707691946493453205524) (lf 1892515) (lf 1892515)) (lf 3342667)) (node (node (lf 103914386137229) (lf 1008898681950797864) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509461643) (lf 990896932791222314) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657386792662171696) (lf 114361557778480) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1597464))) (node (node (node (lf 1089541) (lf 783705505100316688) (lf 1089541) (lf 1089541)) (node (lf 1333096279248805926) (lf 14227996756) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 134704470319253) (lf 990868892963012620) (lf 134704470319253) (lf 134704470319253)) (lf 141304224653533)) (node (node (lf 5301739535) (lf 14227767320) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 9298140914424935563348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718556701) (lf 936830095748923404) (lf 68725718556701) (lf 68725718556701)) (lf 3473693)) (node (node (lf 3691192343) (lf 981870486714155036) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 81370236190740) (lf 12685107357) (lf 12685107357)) (node (lf 1958119) (lf 8117513229723985657876) (lf 1958119) (lf 1958119)) (lf 3473755)) (node (node (lf 86441664369572614215221262) (lf 116559910174766) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 134153237332016) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 129756331606064) (lf 16846315699) (lf 16846315699)) (lf 92369916100648))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 1135007169977614390) (lf 15772115115) (lf 15772115115)) (node (lf 6510272597) (lf 120955406614564) (lf 6510272597) (lf 6510272597)) (lf 1007727)) (node (node (lf 1225005489071464462) (lf 117653516156952) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 100617327796375) (lf 105014501638182) (lf 100617327796375) (lf 100617327796375)) (node (lf 9298167940976811344028) (lf 891813890684813324) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3309867)) (node (node (lf 6107389979) (lf 95668786282536) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 12818186276) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 114361557778468) (lf 16040960235) (lf 16040960235)) (lf 3309933)) (node (node (lf 4362346525) (lf 1008901980485681198) (lf 4362346525) (lf 4362346525)) (node (lf 123709085573265) (lf 114361558097976) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986798647) (lf 990906279579582520) (lf 7986798647) (lf 7986798647)) (lf 864791194952532022))) (node (node (node (lf 5033271307) (lf 1008885488885170192) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 8265105220901695832128) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139091) (lf 129751499767856) (lf 138003542139091) (lf 138003542139091)) (lf 8658067569)) (node (node (lf 3422724115) (lf 7084306414808068325404) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 129751499767903) (lf 12416639145) (lf 12416639145)) (node (lf 1153045214564942032) (lf 81367081975828) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3350935)) (node (node (lf 51131384569877) (lf 11275206696) (lf 51131384569877) (lf 51131384569877)) (node (lf 696397) (lf 134153237332004) (lf 696397) (lf 696397)) (node (lf 16980484325) (lf 936852087726637094) (lf 16980484325) (lf 16980484325)) (lf 3391869)) (node (node (lf 319523) (lf 117659958689846) (lf 319523) (lf 319523)) (node (lf 120410819158163) (lf 13960265823) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007225) (lf 134154378854516) (lf 2007225) (lf 2007225)) (lf 981897979403911246)))) (node (node (node (node (lf 1106053) (lf 6420223621556246741008) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 14227767372) (lf 100617059360903) (lf 100617059360903)) (node (lf 761941) (lf 1098993770618060882) (lf 761941) (lf 761941)) (lf 68726792364093)) (node (node (lf 9887797112474236461060) (lf 11677319192) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 62126769446929) (lf 123152819290188) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398294557) (lf 114362766393418) (lf 51133398294557) (lf 51133398294557)) (lf 3293453)) (node (node (lf 10182981046451145187332) (lf 10469900316) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227824150620029098) (lf 945832893937762316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 936852086518677524) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 6936696433977169445004) (lf 7896161319033439420456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173196812426) (lf 105015708942384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 1098979471933243440) (lf 1990771) (lf 1990771)) (lf 756694358065217564))) (node (node (node (lf 2483200005) (lf 783705507516235792) (lf 2483200005) (lf 2483200005)) (node (lf 12416524425) (lf 14630649946) (lf 12416524425) (lf 12416524425)) (node (lf 134154714497172) (lf 81372987654164) (lf 134154714497172) (lf 134154714497172)) (lf 139104664527037)) (node (node (lf 9731956871) (lf 917528) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 1008923971792142422) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890978005) (lf 9002677717688710758412) (lf 123709890978005) (lf 123709890978005)) (lf 3490079)) (node (node (lf 14429642899) (lf 7822347314543632957468) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 108861584039956) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047)) (lf 3277149)) (node (node (lf 1564833) (lf 7084369475098456277038) (lf 1564833) (lf 1564833)) (node (lf 131405666967755) (lf 108864470401074) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101522781798484) (lf 1062970465587003440) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 7822284257551779889168) (lf 13356032135) (lf 13356032135)) (node (lf 15906349227) (lf 981886979388571706) (lf 15906349227) (lf 15906349227)) (node (lf 6510272537) (lf 846767998538055718) (lf 6510272537) (lf 6510272537)) (lf 2105595)) (node (node (lf 114908697059465) (lf 138546787221528) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 105015709597752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 8707691942095406694412) (lf 794719) (lf 794719)) (lf 3244337)) (node (node (lf 14698127515) (lf 7822203205952626606120) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 105015977410596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 13960265764) (lf 16040943819) (lf 16040943819)) (lf 3457393)) (node (node (lf 6509830169) (lf 7896161322331974303790) (lf 6509830169) (lf 6509830169)) (node (lf 123159329751184) (lf 1098983324787834936) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023639) (lf 8707854095871248138296) (lf 2023639) (lf 2023639)) (lf 100066497790006))) (node (node (node (lf 10403029131) (lf 864776894657298456) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 1135012667536048192) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139035) (lf 846777894142705720) (lf 138003542139035) (lf 138003542139035)) (lf 8657969217)) (node (node (lf 10403094675) (lf 8264898035527627112476) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 666609717040283660) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564843680) (lf 6936741465019331723284) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3473729)) (node (node (lf 85837127663780156267462668) (lf 8043600163634562908200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963883583311200390) (lf 860288695038050342) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 114360618188842) (lf 7584210991) (lf 7584210991)) (lf 3539325)) (node (node (lf 1400995) (lf 105565599039546) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 134153707094111) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 8707854105766852788298) (lf 8389615675) (lf 8389615675)) (lf 1008922875703066708)))) (node (node (node (node (lf 1138823) (lf 7822176171160722800656) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 917580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 696341) (lf 1098999263142862940) (lf 696341) (lf 696341)) (lf 139105067245805)) (node (node (lf 86321394720901) (lf 963865983540641816) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 8265096221399022469198) (lf 1466419) (lf 1466419)) (node (lf 53332555767885) (lf 120960238813276) (lf 53332555767885) (lf 53332555767885)) (lf 3490065)) (node (node (lf 954848892909928580) (lf 7822257242551085383708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 1062926485121916940) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 9002857866071852417044) (lf 7315693605) (lf 7315693605)) (lf 3227987)) (node (node (lf 8117414155484147122316) (lf 8265105207707556298792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5167996941) (lf 111057050353712) (lf 5167996941) (lf 5167996941)) (node (lf 7718199347) (lf 1062952873400696880) (lf 7718199347) (lf 7718199347)) (lf 864780749122306076))) (node (node (node (lf 10000343173) (lf 105562780467216) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 16912449648) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164807) (lf 114359142514708) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345131196)) (node (node (lf 13892706443) (lf 1008906378532012056) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 1135030259722092640) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733455517) (lf 1062926485121433612) (lf 121510733455517) (lf 121510733455517)) (lf 3227941)) (node (node (lf 963870385950048390) (lf 954848890426392604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 114359142178836) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 101158828245028) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 1826971) (lf 864786791067549742) (lf 1826971) (lf 1826971)) (node (lf 131405666967695) (lf 945860937054306354) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724936101522781798484) (lf 7453331383668640809016) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 12886237248))) (node (node (node (lf 756683911430455428) (lf 9298023783451228373008) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15839232170) (lf 981890277923455040) (lf 15839232170) (lf 15839232170)) (node (lf 696345) (lf 114360618909738) (lf 696345) (lf 696345)) (lf 2056439)) (node (node (lf 114909770817673) (lf 116555749425176) (lf 114909770817673) (lf 114909770817673)) (node (lf 1515577) (lf 13288669279) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 8117477196528920117260) (lf 1843423) (lf 1843423)) (lf 3424567)) (node (node (lf 14698111115) (lf 100066832859176) (lf 14698111115) (lf 14698111115)) (node (lf 869299194305118368) (lf 111057050353700) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772246187) (lf 1099008059235991588) (lf 15772246187) (lf 15772246187)) (lf 3178869)) (node (node (lf 10805813393) (lf 1008901981559586862) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668972429395) (lf 945860937725395004) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577781975) (lf 8117477222917199183932) (lf 16577781975) (lf 16577781975)) (lf 1008908582051905594))) (node (node (node (lf 13624270987) (lf 1008892084880637976) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 1008919572671742028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675210) (lf 945857085945036856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050817)) (node (node (lf 14161207443) (lf 783712102170083356) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 860280996711710732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 114359141793812) (lf 942187) (lf 942187)) (lf 3178821)) (node (node (lf 121506572230805) (lf 837761897184313384) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 105014769352746) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 936852087995072554) (lf 16040911055) (lf 16040911055)) (lf 3539327)) (node (node (lf 10773348921001831055364) (lf 123157785346106) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929188018558074372242) (lf 990902975072010314) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599003) (lf 1062970472298020956) (lf 16980599003) (lf 16980599003)) (lf 119857707090010)))) (node (node (node (node (lf 1335435) (lf 9297915697060171284496) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 13825343566) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327672045589) (lf 828739306377379852) (lf 64327672045589) (lf 64327672045589)) (lf 139105067180221)) (node (node (lf 702640716170477700) (lf 12482723864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 981897975981359182) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555702301) (lf 666609713886167052) (lf 53332555702301) (lf 53332555702301)) (lf 3326229)) (node (node (lf 116558702747780) (lf 864776897878818844) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723839311901) (lf 81370236092436) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941733) (lf 8707773011286746021908) (lf 1941733) (lf 1941733)) (lf 3277145)) (node (node (lf 778273) (lf 100067235512366) (lf 778273) (lf 778273)) (node (lf 6241755149) (lf 115455096930352) (lf 6241755149) (lf 6241755149)) (node (lf 16443662515) (lf 990902974870536240) (lf 16443662515) (lf 16443662515)) (lf 89620667564060))) (node (node (node (lf 9597689991) (lf 117657408552976) (lf 9597689991) (lf 9597689991)) (node (lf 12550791339) (lf 9298023804341949300790) (lf 12550791339) (lf 12550791339)) (node (lf 999917328870719638) (lf 101164197019684) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872510601273245884)) (node (node (lf 7600842263877932630150) (lf 1008911876090232856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 105013293678612) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 909804095509233676) (lf 139103322218653) (lf 139103322218653)) (lf 3162407)) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1062954525352886292) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 129749620228132) (lf 1925227) (lf 1925227)) (lf 3162467)) (node (node (lf 8191210140627507527822) (lf 864786793483468846) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8191291231262545068174) (lf 108864470450232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 990900782021443640) (lf 16980549861) (lf 16980549861)) (lf 14631067738))) (node (node (node (lf 92368641532038) (lf 79172354015248) (lf 92368641532038) (lf 92368641532038)) (node (lf 1433647) (lf 8043708263219759530048) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 13288669232) (lf 51133398278219) (lf 51133398278219)) (lf 2023615)) (node (node (lf 936836693155233932) (lf 123152819290136) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953443865) (lf 115461539823698) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 1062963870664851468) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 33537051025429) (lf 113260972589096) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231119008) (lf 120959097602084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930637) (lf 114360349753382) (lf 68727060930637) (lf 68727060930637)) (lf 3252619)) (node (node (lf 15100813457) (lf 105565330604086) (lf 15100813457) (lf 15100813457)) (node (lf 120410953392339) (lf 1098983325056270396) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896633) (lf 1062963873886076988) (lf 16577896633) (lf 16577896633)) (lf 105564055928896))) (node (node (node (lf 7453250302387237781643) (lf 864783491727163416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 116555749425228) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956382669815962) (lf 108864268730428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 860285394758287372) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 891813891221684244) (lf 1990885) (lf 1990885)) (lf 3342661)) (node (node (lf 103914654638229) (lf 8265006128515753967656) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328513094859710474) (lf 860290894329774122) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 62129856946225) (lf 846774590507466800) (lf 62129856946225) (lf 62129856946225)) (lf 10939924496)) (node (node (lf 30239724199943) (lf 113262583201856) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241820755) (lf 115462680338514) (lf 6241820755) (lf 6241820755)) (lf 16846250203) (lf 783705503086870544))))) (node (node (node (node (node (lf 155655) (lf 6198808649475800924176) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 12885819456) (lf 127005338443943) (lf 127005338443943)) (node (lf 7852433491) (lf 134154378797172) (lf 7852433491) (lf 7852433491)) (lf 68727329366109)) (node (node (lf 9887797105876965343236) (lf 1008898681950502936) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 1008926169741606988) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332555816989) (lf 1098981672299167804) (lf 53332555816989) (lf 53332555816989)) (lf 3326211)) (node (node (lf 10182981046451145187346) (lf 116558702215196) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 138001260109979) (lf 909804096918732812) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 9002839851673342902292) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 121506572181645) (lf 92366493548584) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 1062954526829281322) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242032) (lf 945857082320945200) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 105564055535640))) (node (node (node (lf 1409392645) (lf 7822203192758487072784) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 138552693194836) (lf 101716168335497) (lf 101716168335497)) (node (lf 134705007206549) (lf 1062926487001071628) (lf 134705007206549) (lf 134705007206549)) (lf 141304224653501)) (node (node (lf 3154239499) (lf 14362001432) (lf 3154239499) (lf 3154239499)) (node (lf 1089973376620322978) (lf 1008922872280514644) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718491165) (lf 7748299120674179547148) (lf 68725718491165) (lf 68725718491165)) (lf 3490077)) (node (node (lf 5838675991) (lf 1008892084881031196) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 860285395295158292) (lf 16980091067) (lf 16980091067)) (node (lf 2023655) (lf 9002956945263654748180) (lf 2023655) (lf 2023655)) (lf 3490139)) (node (node (lf 1319067) (lf 123156980039726) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339945998) (lf 134148203995184) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 134154378182704) (lf 16309182643) (lf 16309182643)) (lf 1008898686447255592))) (node (node (node (lf 13355835527) (lf 7084369458605781860368) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 7896161326730020814902) (lf 15771984011) (lf 15771984011)) (node (lf 712789) (lf 91268592304166) (lf 712789) (lf 712789)) (lf 1007711)) (node (node (lf 1225005489071464460) (lf 119852807847960) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 135801968418983) (lf 12818907184) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 7453313345080875483148) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326251)) (node (node (lf 10537361555) (lf 6862972514117985091624) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 6375735332) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 990893079265738788) (lf 16846266603) (lf 16846266603)) (lf 3285391)) (node (node (lf 6509830173) (lf 95665028431918) (lf 6509830173) (lf 6509830173)) (node (lf 15034097870) (lf 945860937456959544) (lf 15034097870) (lf 15034097870)) (node (lf 7986667575) (lf 1062963873617641528) (lf 7986667575) (lf 7986667575)) (lf 100066497495094))) (node (node (node (lf 2885804043) (lf 1134986279256981520) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 963875880890449984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733439131) (lf 134149546344496) (lf 121510733439131) (lf 121510733439131)) (lf 8658067553)) (node (node (lf 5570207763) (lf 756690504405811228) (lf 5570207763) (lf 5570207763)) (node (lf 12953526441) (lf 134153237495924) (lf 12953526441) (lf 12953526441)) (node (lf 1013431976714698912) (lf 846758097832935444) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375425)) (node (node (lf 51131384569869) (lf 138549740404776) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221260487196676) (lf 134148203995172) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 138554371817700) (lf 909835987520667686) (lf 138554371817700) (lf 138554371817700)) (lf 3416479)) (node (node (lf 352291) (lf 123157516910646) (lf 352291) (lf 352291)) (node (lf 133604958691475) (lf 14966980806) (lf 133604958691475) (lf 133604958691475)) (node (lf 2105529) (lf 990906280787542090) (lf 2105529) (lf 2105529)) (lf 1008919577168183374)))) (node (node (node (node (lf 1138821) (lf 92368640737296) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 14362001484) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852499029) (lf 1098993765584724050) (lf 7852499029) (lf 7852499029)) (lf 114852675792889672658419804)) (node (node (lf 86321394720907) (lf 864786790262095896) (lf 86321394720907) (lf 86321394720907)) (node (lf 11215908654132681310224) (lf 1135030259721961548) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 68725718605901) (lf 990902977823473738) (lf 68725718605901) (lf 68725718605901)) (lf 3326221)) (node (node (lf 117108525670547) (lf 138548935098396) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 990896930777956364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 7748479269057321205780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127)) (node (node (lf 8117288054694580748428) (lf 8043735271623384268840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 105015977410608) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 909830483788398640) (lf 7852679251) (lf 7852679251)) (lf 10940022812))) (node (node (node (lf 172037) (lf 9297942718657935556624) (lf 172037) (lf 172037)) (node (lf 101166412513416) (lf 138553095848026) (lf 101166412513416) (lf 101166412513416)) (node (lf 1098999269653364884) (lf 828743704423890964) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664395965)) (node (node (lf 11745239183) (lf 16912449560) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 9298167937122211463254) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 76969035464716) (lf 139103322218715) (lf 139103322218715)) (lf 3522847)) (node (node (lf 12282159239) (lf 8265069172313467502620) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472861) (lf 909832138022010900) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 114360349671460) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 1269911) (lf 819750794793762862) (lf 1269911) (lf 1269911)) (node (lf 114912858300559) (lf 108863597305906) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407238955417700) (lf 1098999263142838320) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 864786796906020910))) (node (node (node (lf 7305658333200028598407) (lf 7896071233846752313360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906201741) (lf 981886980865081402) (lf 15906201741) (lf 15906201741)) (node (lf 712729) (lf 114360350474278) (lf 712729) (lf 712729)) (lf 2105591)) (node (node (lf 88520417976457) (lf 954876376337989656) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925142) (lf 101164197339192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 7453331359479384997900) (lf 778331) (lf 778331)) (lf 3162419)) (node (node (lf 12550627475) (lf 8264925063722461151272) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288176160) (lf 13289119780) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943787) (lf 990902974870536228) (lf 16040943787) (lf 16040943787)) (lf 3482023)) (node (node (lf 4362346513) (lf 8265096203806836424750) (lf 4362346513) (lf 4362346513)) (node (lf 15034097808) (lf 108864268394556) (lf 15034097808) (lf 15034097808)) (node (lf 2023607) (lf 9003002001051137835064) (lf 2023607) (lf 2023607)) (lf 864793393975787578))) (node (node (node (lf 11476770955) (lf 85767007469592) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 954876376337989708) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 108864000294968) (lf 138003407855819) (lf 138003407855819)) (lf 8657838145)) (node (node (lf 12013707411) (lf 756690506821730332) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 105012755988492) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 828743699055116308) (lf 942181) (lf 942181)) (lf 3506497)) (node (node (lf 85837127663781805736230924) (lf 9297978760649094119464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177349128326) (lf 108864470302758) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 990885382684278826) (lf 7449731119) (lf 7449731119)) (lf 3359103)) (node (node (lf 1466531) (lf 12482871354) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 114362766843978) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 9003074068540780544074) (lf 8255135803) (lf 8255135803)) (lf 116559172206676)))) (node (node (node (node (lf 1204359) (lf 8043537100045640073232) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 16912449612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852433429) (lf 1099008059235991647) (lf 7852433429) (lf 7852433429)) (lf 139105067245789)) (node (node (lf 9731940485) (lf 1008901980485435416) (lf 9731940485) (lf 9731940485)) (node (lf 63225878470707) (lf 9298113889528636407886) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057749) (lf 129756331835500) (lf 68725987057749) (lf 68725987057749)) (lf 3522833)) (node (node (lf 116558702747794) (lf 864776895462899740) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738222026781) (lf 1098983321835044876) (lf 35738222026781) (lf 35738222026781)) (node (lf 958565) (lf 114362498056212) (lf 958565) (lf 958565)) (lf 3277139)) (node (node (lf 8117414157133615890572) (lf 981877085260431400) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132458688525) (lf 13960208432) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 1098981670956531760) (lf 16577896691) (lf 16577896691)) (lf 89620667269148))) (node (node (node (lf 10000375941) (lf 9664299024) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380318601250) (lf 864791189114060854) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 118211661586583) (lf 1098959682066612244) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345000124)) (node (node (lf 11745222791) (lf 102259682131992) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 12818571300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 6567788564747913576460) (lf 139103053766813) (lf 139103053766813)) (lf 3260709)) (node (node (lf 2214797333) (lf 9298113862040845713436) (lf 2214797333) (lf 2214797333)) (node (lf 532543) (lf 945860935041040404) (lf 532543) (lf 532543)) (node (lf 1892521) (lf 103358119936036) (lf 1892521) (lf 1892521)) (lf 3490145)) (node (node (lf 1237135) (lf 7822284274044454305838) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 990896933328093234) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407238955302996) (lf 8117414170323392626744) (lf 1675407238955302996) (lf 1675407238955302996)) (lf 1335372))) (node (node (node (lf 79174032212100) (lf 954842291477512208) (lf 79174032212100) (lf 79174032212100)) (node (lf 15839084684) (lf 1008911876090331200) (lf 15839084684) (lf 15839084684)) (node (lf 794649) (lf 97865662087216) (lf 794649) (lf 794649)) (lf 2056431)) (node (node (lf 720655664502898824) (lf 1135023662652096536) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558569) (lf 14966898824) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 8707773006888699510796) (lf 1827035) (lf 1827035)) (lf 3522871)) (node (node (lf 14698373275) (lf 102265856147496) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151800) (lf 13960208420) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224444023324234301610) (lf 765703199339659302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173)) (node (node (lf 12953329821) (lf 9298167915131978907694) (lf 12953329821) (lf 12953329821)) (node (lf 12470404365078758055954) (lf 990896933999181884) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577781943) (lf 8707773033276978577468) (lf 16577781943) (lf 16577781943)) (lf 102265521045562))) (node (node (node (lf 11476885643) (lf 1134992876326060056) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 963886874261880908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 990893082218823736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105569)) (node (node (lf 12013756563) (lf 8264925057125391384604) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 765688908842614796) (lf 103916399648939) (lf 103916399648939)) (node (lf 13060808272824844976162) (lf 990873288056373268) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3227973)) (node (node (lf 121506572230797) (lf 864783492532666408) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 93464864096298) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 8117414162626811232298) (lf 16040911023) (lf 16040911023)) (lf 734172510832263184)) (node (node (lf 1315106069256880132) (lf 12483166266) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206032956583854226) (lf 1062960575552520266) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980598971) (lf 1098999269317050460) (lf 16980598971) (lf 16980598971)) (lf 123156241973344)))) (node (node (node (node (lf 1335443) (lf 95667175669776) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 117661971955796) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852433429) (lf 846753704886894604) (lf 7852433429) (lf 7852433429)) (lf 139105067049149)) (node (node (lf 1171471) (lf 12885426200) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 8265105231896812109908) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 6789068428839538032652) (lf 68725987057693) (lf 68725987057693)) (lf 3408153)) (node (node (lf 1237015) (lf 9298023790048298139676) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465914) (lf 860278798225293332) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2007269) (lf 9002920916466635718676) (lf 2007269) (lf 2007269)) (lf 3293529)) (node (node (lf 221199) (lf 102266258800686) (lf 221199) (lf 221199)) (node (lf 7315496973) (lf 120959097602096) (lf 7315496973) (lf 7315496973)) (node (lf 16577880275) (lf 1062960569982206000) (lf 16577880275) (lf 16577880275)) (lf 783718705078321192))) (node (node (node (lf 10134560903) (lf 119856431841296) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 954863182198439990) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951382) (lf 103363220308004) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056879)) (node (node (lf 1187857) (lf 105560632983576) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 81372988039188) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053717661) (lf 114358604922892) (lf 139103053717661) (lf 139103053717661)) (lf 3424553)) (node (node (lf 3959660571) (lf 1008892085954936860) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 1098983322371915796) (lf 1581247) (lf 1581247)) (node (lf 7315742795) (lf 134148203610148) (lf 7315742795) (lf 7315742795)) (lf 3342691)) (node (node (lf 1318945) (lf 9298023799943902789678) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297806) (lf 108863999959096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549845) (lf 936859785516105784) (lf 16980549845) (lf 16980549845)) (lf 15033720928))) (node (node (node (lf 92368641532036) (lf 954842293356625936) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941189349415) (lf 7896161332227578953792) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357961242) (lf 111059801817136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958111)) (node (node (lf 936836693155233928) (lf 1135030259721961496) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1405158271937216536) (lf 115457848500306) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 12987084341976450695200) (lf 9002956940865608237068) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3506491)) (node (node (lf 33537319477269) (lf 116559507521576) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 120952655151140) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144652) (lf 6936777503711955402790) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3449251)) (node (node (lf 15101075617) (lf 12214435894) (lf 15101075617) (lf 15101075617)) (node (lf 133605092925651) (lf 111063963525194) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023609) (lf 1098992670905106492) (lf 2023609) (lf 2023609)) (lf 123156241842252))) (node (node (node (lf 1155085) (lf 92364077334552) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 1135023662652096588) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 909830487949262908) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 1220629) (lf 102265050841116) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 860288693293219852) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 936849887495389204) (lf 1876131) (lf 1876131)) (lf 3162443)) (node (node (lf 121506840682645) (lf 864783494948585512) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328519691929477130) (lf 108864470335530) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 70926084186161) (lf 114361155076144) (lf 70926084186161) (lf 70926084186161)) (lf 864780748316999696)) (node (node (lf 56628540203047) (lf 116561118134336) (lf 56628540203047) (lf 56628540203047)) (node (lf 696403) (lf 120960239263836) (lf 696403) (lf 696403)) (lf 16846250171) (lf 9663873040))))))
set_option maxRecDepth 524288 in
private def p28349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f633e800a83ef078c28881f685e70ce417942f586720bd222fc4cf08bd0ea626983a89c03105470044d789ae3bda774c3411dd1045e26b811686b30cfc1ac435d83be0d7276ec1eb1db93b860f68ee09daf0d0476b4edf86c63b7a77fc1d11d3d3afe2a18ebe9d4f076c7534e8b86c23a2a747c5a71d1d39c61b08e709c9314547244e3983de38e273fc3611cfd39be26b8e6e84e70d141394279868a09e21e1c4db078511d626b8474871f0d841c7438986c20e221c3c361070d0ef626d83bc8777136c1dd43c189b60f02166c34305990b461a182d085a70d0c16943f186c60fc2189c34106250c361a0830c86170d04185421783d6085a109c1eb042508660f58218854b07bc15242a983de0aa21fcc36307f10fce1b183f2842307ac108437186be0dc2221c4d90885110626c8440887f136421f42cb86860b2a167c343059d0ab60f782ac854f07bc15342ab83de0aaa124c1ed04910dce1af837286df0d7c1b7436b86be0daa1b6c35f06d90e2e1b0838a871b0d841c643f786c60fda21dc4d9087510f626c843c86af0cfc1ab4355867e0d52274c4d509d111f626b847c88f3135c23c447789ae11da23dc4d708f5382e1b08e0a89cf135427344e589aa1392275c4d509d53a960eb8ea49c6b136471a4e5983de3962720c3431c8138a60f58e2884eb084410b852f04e93bf6078811a8ebf09c405b80af00a91afe3af86be8dab1d7c36a4efb8296063277cc1d706b53bde0aa81169deb02dc05980229de712e42744ef199ee364c0b08cc09c0f054c70343f586c60fd2777c1c5062e3bb609f81689dd7071c39d81690d531bcc35443d3828a17bc1e9845e9dd317dc1864cd987260e7c66c4ee79a5610246fc4ee58c9e195431943f58b4e0fd2771ccfb081236aa1fac0fb07e93b861b085550a1d0c3e1a0830e8d8f1b943634edf81e20fda299c5331dbb010410b45338a6614bc3314edb847a0c3214cc1e905313b661b180f107e93b5e2fb830e86b319d41ac4ed586c60fd2769c1eb0a56084a134c0a304d10c461a083109da30d042fb83109d9f12f41e74ecd83aa026406e4277868a09da765c33f03ae0d52764c27319af15dc2b9850e8477079c031823a86bb19ec1ae4cd599aa335c1c98ce099af0e4466accd707363352763c6650c213b161a085990b3a0c4a342c5430d0a3afa761c02b1d793b061a085990b3a0c3275fc1e700d208ea75ec51306cd1bee39786fa9d7738c4084469b8e5e1a6a75cc39d02c638ec72986fd0d3b1b9434e4eb787360e746134eb589f613f43014e118a6a3842759c51d0a563a1a758c33f0cf6077c1ac4eaf8cea18e2756c66b0ada1cd4755c74f0e9a1622754c67b03be0d6a133c56d067a0a1405182668e971d943b3874a9d4f02bc06e4ea5865e3a8e33a835a9d4319a41a64e9f899a19ac26f4e9d83b60d6a74dc5110c12158274cc6c10d613a5e74386710cc53a0e0ee8e8289db19ec2764e958bbe179c3314e9380d208e2367c23f04820e32070c7610d9d036e07081ab01b5208e13f8289104513b626a81df09d9036605880d89d23143c2dc85669d1f03ec1fc4e8d888a113446142a18046385415082ce9d1701c41c446c98ee21b22744c7330d471d9c3514e878be617c42874e8583b63a0e05780de9d0315342bd421583d6085273fc071071538460f58e109cfb36941c98d9a9cf70cfc33c82e306b9337673d83950726337273dcde9073e334a73ccc970726323273bc33f06b939d62fa84b70c7139ce0a08460877f136c05d83be9ce301c41c64e6f8bf20f8c23c4e6d896e0cc431d4c23992e0e7c6114e6b87360e7466e4e6999b60e7c6fa4e67815e036a730c4cd03a6398426f8e658dde1cde39c87369cc70cb431a4e6183a60d4272fc0371c42008a72ec4d7068218043314e5b8b7e18da72cc5a701f60aa272bc0af1cab076c06b41978b2e172c2874195832a069c0cb474189ee1d042b04e53883e03940854a3785ba0b6c51b4e51806e044a727c0d1013939360778e4b806e061408947418e821d8439e441d8c0e10742da4e4983c600a40fb4e4782b6042a722c1e303ed157e2a0855e9c871bdc3a1c75d0e851a0634087570b6939062ec8133059d1bfe37f87610de938fe00a800f00ad38f600a800f01a2015a71dc517005e107c1b34e398b4a18041554e378a3207da71ac5d9026610fa719c10b1c631adc34cc7470d3138be37f87610d1138b62ed85e10cc504760d581a904ee196c16841178bea11e202fc11d0022045a02ec05f001a0172715c4d509d938961b08e249c5314ac11482c10092085a713ce21022538962aa807b0715388e287857b0b32198a710c0ed01d606f21dfc579077d387e1a282748c7b136c2bc83c28c7718ec326863c9c3b136c1df4e1b8ec21bfa360c7610d811c5e34087168da31a04368468586fa1a1436247038cca1622138c34504e11a1634287028d7b1d8435e4e19818e1cd4349c74f0d25385e096813100453856097812b00450d6e19f835a9c27028c14080c49c23013410b434f866e0d3a707c05100a6008a64ac39b192938361ce83951b81382e0a4814d071938261ca839f1b8507d60f181f4853f07ac281829f0431381e329864d04860c42702c045009206f2701c037023538061ff840d1a4937fe6ff8c29005230626ffc027005a306a6fec1d30699) (ReplayFast.packedGroup 6 0x400e04181c302d5400670f82770482081c2874fff8ada0a142c44ffd84b63fee2a585669ff3055c30084789fef19c42df85e89feb19dc2f44ff3815602b40114ff189763fbe33b8f009fdb3c441a842f3827e17b41794feb8bae0b4a7f4c6771fcf0f247154fe586560d6a094c5c702520ae27f1c1db1fc30b9c7ee4fdf83821db6253876c9fbb19e473b476d86361db27edce1708813f663a686a49cbf01bc0f68e5e9faf124c2468aa88dbf071c36f4fd58bd63a826f6ccd5072a0e7c6f64fd381f203d40de4fd189361274241893c90ef21dc24d849f10dd21de466849d10ed3f3e1e183c69f9b126c24e8495126d293e2f685eb149d3d7633485eb091e3d727e5c341029606f27e4c14b06213df614f8f7c9f8f080c13c4fc58af202ec1e04fc382fa38827e0c2f50dbb1b743744f0b83a63c2a7dfc5ef1e5d3b5e0a58ed68dbf04fc2f7848705ea1b7c0b54f65838619940418f648d9f15e477180bb04ee1b3c102820706e20f0a7c1c66b03a23e0a106c0b7041a09da7dec3dd087d3ec67d8815105493e9e2bc8fa69f773b8c1e44fb984e206dc1694fb19cb23ec41534fb78cf613a27dac5eb0c253ece1908ea89f63169423c4faf806a015a7d6c12b05953eae07782a48daf04cc220464b8dae192a750c6671d413ea677a82769f4f02ec13b4fa5802e044a7cec2e11cee193c3288f9c9f471aa40b546df8d4e1b7a3b6c13f0bda1db40b54fa1847e387a7cfc6e50dbd3e6e101827304e2196c7cd4f9d840609dc7cdc1b705a13e661ee8e349ec70c847b14f97847a3b8e05d8ee28d8b1a3c37e46838d061b127cac6590c713dc61a08f709f2700d474980229f2306c406f4f8f8a620dc2784c1d31e113e3607781189f171c8c3994f89869e3e1e0b58f858d4e1bba061c0a501853e0e2b580a51d213d962ae8f689e4b19cc7924f639eca08f41ad81a703563d8a786c6571e691b46106829d004519fe3398f0c8247051c0a48e0e8243048c09082990da219fa7b0c13f1ec13e060a3814900453d8618d8f609d47076c7514f7f829a064a7bec2c505513dee391870a9ef3193c32a86389eef33041c88cbc9eeb08f41294f738ba2198a2b7c3770ade0e9a7b8c5fb061e16862d086629edf0e741ca8d9c9edb17fc1884f6b8bea12bc31c4f69814615b47484f67893e199c26f4f65847a1934328831103623cd2756c2851d593d8e79a865706213d862f682f49ebf19a47aec34f1eb7184c3a386e89e6719b47994f59833e3cf27abc6bb0df91b2636486909eab12bc2744f538bde0ddc2304f518482155a7a7c053012e036a7a6ce1505a13d2e300847c9e93094406d4f47812e02440114f4588fa11ec1ee84ca9e870a3478445c58b8a0a62783c56b1e0d3d0614080a31e793cfe01b809c9e7b0d3c78880c29e7717ec0a782a306253ce62b682831e653cde0578f35847a387a799cf150ea6161a78ec55d0cca129c0a085eb06ee184c78e84608edb184c354c6a90ed93cc60a285ef05e93cbe0a284609e5b092412b4f2b8462095a794c0af1d993a8675084de9e4f14ac10a4f2583b212f42754f23829a11ea790c53506e13c7e2f584609e3b1b943b54f1b8ea2162278cc1570c0211ea31fc10502d1162e32d84408b0b162c31f85849e2f071c26f4f15838a3c4e336834e9e231a543774f0f815e387a786c4bd1e013c2e337834e9e1319bc1a78e659cca137a783c0a5074d1d4e37887529e0b0774274469f8d461a7a781c1dd1c553c060ec84e89def137c779c7370ea13b8e2bc8e1e9db714ac76e4ec988263b8a761c0c51ce6162275cc7170df13ace2f5845e9d43184c3a3873286bb0cfc1ae4e93807a00fc0de4e199c323bfa39ec1a50e793a4606185871ce71a5c3a94055802a01523abc5eb0ead39a605280c49cc3145c69f4e5b816609c2370c6e10e75394e07d85a7055538de00680170235384e30885110c250a861a182a09bfb1484748427583d609d2411c3451d9114ce0f58532883b144420e4337866e39823bace6b1cd11dce26a8ef287a7133c1e94771873e3b0a342c0690d0909a619e82688edf0d1476d47678516208a3b2c1eb1d651d8e19b8ea08ec300bc75c475d8a863a4a367c3610d9d1d5e2678e72823b06b408e474f805a38da39cc02f1ca51cbe3388e5a83e3078c0f84351866e0d4211bc1e7046d08e60f382388e4f073c70944df899a137a15cc33b057108060f28200856f0cec15b41f383c607ca14dc1e905351bce19b8dfc869b0cdc1a6434b866e0d2a230c4cf08c10e9e26983a68d571bcc35546f18de61bc2370c6f30dc11b5e37986d68d2f1bcc34b41a58e720692353c7390d4d1c3e39c870e8dcb1ce439346958e721a52005c6e500151aee37286ba8d1f1b9434746d38dca1b4a341c72f0d051c7e397871e8d1b1cbc34647198e5e1c623a6c74f0e991c363a7870c8e8f1d9c3b247238ece1c8a383c7670e0d1b763b386dc8d5f1dc435746878ee21a1a390c7710e411c263b887088db71dc436d473f8e8e1d5a396c7470e591c763a3871c8dc71d1c371472b8eba1caa366c75d0d991a2e3ae868a8db31d8c36c44f78ec213da33ec7610cf91c4e3b087128c971dd4325473d8ee6192a357c76f0c9513de39e84f68d5b1cfc27b41a58d5a0692355c6af03491a1e35581a480171a1c00546838d06002a33fc67f0015)) (q (ReplayFast.packedGroup 6 0x50e56281e50cb2194c1a183450b56182431a89ab0e8207fc4f54067a0c6421c8468b5316c214f41c985131c8d002e2d6800a80431174510400b96922b745a5800b16b616545778fab06820cfc0108b1b00ce10741994067805e2b14577824b16862d1412f825116c2144c18a8ab70c0a050c5b280670b69050e34e86fb046d008601b8185163e196432e85a903720d0c32e833f087e0ba40898021003e005c29b8539166e143a005caef0cb20d04329833f00162c6c01b818501e20ccc08d8251084a108c319400b95de3eac0a1869d00162d9234ec74506820cfc128824b16c22d0c2898541083a0ccc302862f0ac20e6c5ae441d958a092c5a18b4504be09445b0834503162d741cd89a2828700bc5778341067e1bec0058b65046e0ccc0c58251028508de317862d02872d745b0803b87363af2005c5910a2e00bc18a8aef156e2b14128824b16c22d0c5a2854104be019c20e8b5d00161bf41b38393169e2d5c5a983ab00e2118c1c4400b81ca2b1419a869d0d8e1b4c005810b021208dc14c813f0382049401d40678a8200bc0728ac5066a1d543ac875b0d82038434d86fb001608e411b8299021604241b38143024a07041cd803b8d0e1a840b5400b83ca019c01d800a9f570ffc5ad83fb06820cfc2068b5d03160ccc3178b65083e2c6c0788e0295bb2bbc5a48add169a2b141588343067e27741a48b4495bb2d2456282b106860d14125899d17362d0a55ec34106860cfc4ed89dd062e23f22d6cabd15ba16b45774e47805e0d0419f83670dfa1bdc34e87430216158418e831b13d92cde2808371169d1c66110908e8b5b40e45ad834106860cfc1528fab054e038c00d8b1b0b1a141c2ce8b65166e1c64199818b04a216b45ae860716c11c665b28b5b163618142d6c40904a22d8438c87590b591c6620487190df60f6c71d845b072639c45a94b378682141c1a2824916862d6c58d8409158a2d3459b8b9b84be2d1259bc341068a0cfc4d2899f134210bc18c8317135612fc4784add8a2e2af41a0834320622d9255ec51b21222af459b8add21222af459b8aeb20722c2c0189097158a087457c4b37966e2b145cd8e47043a424a723c41520f200c41a0834303ea1ac435c87130d360424085815b178e0ab4826858d089e0f625cdc03120720d041a1841f173607d435c86b70d361cfc2d9858d055a038c7238bc697372b140f2821d17361d3a815d06304a92f360199046978f004400d809c966f0d041a182a720722cdc82a8b3f080e2b141a2833f0a0e4234590842d1646097c4db8827051a274255ec031212240e45628abd043e2f1c59b9055167e101c2c7902a978f2b1455e821f006207d435b873f178e2f34828507981c641e2828d0510b3a42225e6c41f20a216342d94bc7958a00c410f81f50d721a6c81c8b0b171b039c2049084957b00c48489039171a2af45858aeb212e2b7682a8b16957b00c481c8abd178e2f3484b8adc979b41545734bc7957a00c481c83410686034484a8bc7212e40c45e65095a07241540dc8653035a1974116843f085a38ac84a5097881607d284ac415131a26442268880957b2af40688b32a1270d041a1903117492e6e2058b9a971b2b1410e821b06860cfc1748b8c8817163c2059016a1230d041a18faa846b07fc11a84f6a11f097c1a4828ea11b0d041a290669d231574748508b958a07e4117508995ce0344603508786820d142a59066a10b04e4084508395ea418c5825081850a0a34447507f8b363b52569c341068a41da562cad3158941f60188ac0a0f7141c124507981ce41361a0834320720ab42ce8c0c95a70d0c1a28ed304564134569507784b6094c2a58248a0eb18c481a50738a02159a838c28d050a26da837c5491cfd41b637c859116d9405680a8954a0d7166c07884251da941a600680170231419e0378248a0cb018c043506386820d14830c55500f6092282fc54306f9417614682851369416e33e86b103e9416642588250506217282bc501071541561a083432061414e28c81f4a0a30d041a182a6a09f14ac10c504d86860d14825c535009a0862824c5491ce1411e02b9045802a0272821c06520831ae4346808aa07f0eac712503d88c639c281dc04306e116be35b873f0b5d40e61a08343206f03ec2d382aca06b15242b34f2b80fe3caa5a0c68b010d2b165628b40a067281c14089a8a0631674153502f862e27e2816c06301152da630285c28477150411d468b8d161ad258fc341067e404402f4ac5963e2da41168ac4a057405c0fa50298b3618ac2e15027920223fc18c890ea04b18c41994b6f8b22405c0f94b6d8e7e16ca5b5c52906e12c7e5b68b69043606e432e9021006214dc28d81f5158a2dbc35c804306e21a6c21f8b6b163e00d4212902381e204625b5cb6b0272105408450218ca619742f4501f9c8a405e2d9873f0d6d2da61a19017067e27744aa834516d14076302815b06652da65b4899ca02f0d0c19f82e9202d406e2c885b296d70d041a180e301ca0a945b550198b363b7a80bc33f16da405680a82d705b6227a80ac87b05b22562809c343067e0ba2808c5bf06652da613d8b68a01f0d0c1a2900d80820842357c3390bda1aba7abcf5703e94026281836f2011402e0f681eb04e540261f684428b4316942d050078bda184a7d0c0231dea3e82802c02d03e1) (ReplayFast.packedGroup 6 0x7962fb863482bf0f141b7414387320df2085c2bb055103a627d84f907560dbc053c015071500160028afc8043146c0f94009843a07d2002c009084a2c2c0748595000a2c0400381ad0ca613a41fd8b0f0a3600c472286b10d721c4c37d83db07b20d9c241844f115500260028b01000e2c3c0049083081a1d6a004cb0f0cb206cc1ba847b20322c2c2028020800f0d0419f81890d8d00162f280310a36391435886c101c21ae437d80a70286057c57a90632106386c35e8ac50cb206cc57f82b1043e001c14c84f509e616342ca82011616001476f845b08f60dfc1c9810b1625001e0f68ac50012001c0748201161613c429183630b363b7c22d851f06fe143c1c9854b1625057e1768ebf160a10341ff8b0f1616166c0aec4631dbd050e018851b1c8a1ac407086b90df6029c11a80310a360d9c57a908307260e445898b0f021714843158ffa814f0fec212842706ce2c2c587859501d20e4414d82ed2105019e00585ad00ce0fec018851b03ca029c0a18afd15d62c040728e450d621ae435a86bb01c21a6c3a1810b02ca1a74587829b08421654585414382be146c01883fb02862ca422e80e50d721a6c085815b15a22b4c5e9414382be146c01883fb158a391435c869b02ba0ac40a180e5021617941194143958a0fec1a083450285057e28d8031164e2eac72286b90d360fec0dc83410cba0cfc0af8165176e10845da843f01ce07f44f9844f021107f618d83170b7e28220afc40b0e8105761a081ad03660d0c19f815e814f146c01883fb0e72029c5dd8e450d721adc34d873f02b9057e55e89db13ba064425f831913d505760ae8bab07f6057c18d85b682bf2eac59383fb035a06cc19f810d02be24040c884bb08ae28120afc3190b6d05765d58b2707f60d040d681b3067e27b40ae815f021a23fc0c884bb08ae27d20afcb270682040444e415d82160c742db40a78a3600c41fd8ac506820cd41a2833f083a2cfc5ee8ab901ca391435886b90d761a6c085815b02ca057c0ae8abd18260acc25e89ed133e0c740fe89f9014e12e435589f50e761b4e33784de897b056c55e82ed097a2e2220ecac506820d143698b290287050c59082ed083a267a369c5910a3600c4369901708b91b4e07285910a3600c43698e448e73146c0188afd15d62c0458b80e51c8a1644369c6b10d721adc070869b0e7e0a6c39c831b0b69102e1fd8139021908ce0ad8acd15a62f0a0f2c00b0a3600c403383fb0b5a079457e8aeb01ca1d6458b82331c6239120f2c00b00ce16b4128824b0a3600c41fd8ac503ca06e432e86d308162c9c5908b3d167e15042c88e450d621ae427b86fb0a460d9c595839316662cbc03883ab07123ef41b5440b8da6146c01883fb081603943ac8e450d721a6c085815b16351d6628d803115ba3912205c51b00620fec56281e517722eec3a7840b0d722ed437d836707360e4c5db8bb31762118c74583ab17591b4e369851b00620fec72286b90d361bec1b38b37046603943ac8bb8966f2ce41cd8b3c84670fec1a0833f0216056c80841ff8a3216440fa829901c21ac2033c067001616b459b8aeb082a16b457e823315ea039428d8031158a0d041a1834513c627c44d2829703f607d435886bb03fd2d261c98b128467039420a8ac506820d0c1a289e313e208cc4d24b37966e103459b841516721b4c2098b3e968707147c44b37966e092c5bc851b006209447228b870d721adc37d873f06ce0e6c5c2901b0da62e2259bc75b17162b141a2825f13492c6e573908917992b762c89016846708cc0fec51b006207940fd81fd20b52b4e0688bcc8eb7146c018875a87b703a41ed4ab78a3600c4722475b9c8a08d435847598a3600c45db839b0eab0d9c37e87458d7639123a0c5e517511b4e1a0833f03161b1e317833287b716541ed4067801616b40338b010062146c22e86b90df61b1c5ed86d31d7a0e4c8158bd08da7105459446c78062146c5d58b2908ba1ac48438b7d046a102420d841f17aa2f5c11b8bdc8d5b18ac29085c2846b2b140f2834106860d144f189f1134a0a5c11a445d958a07d410e8b8e80cf002c2d681ad0366019c57e8aeb031a00c428d8e450d621aec22e469d85da420c57a80e506860d1419f816506360c5c587867d162618ac51e89bf052e07fa33ec3930a7e15820ffcac503ca0d041a281fe88bb039455e845d0cfa0bb425e8af48cfb2b140f28341068a267c0fe867d00c22b4a25ecac503ca0d041a2833f052e0c5c4d081ff83fe07f4356867d0a7a0184124445d882a241a033c00b0b5a019a20ec25f1645050e28d803120c6421c5978b3d1c8a0e4c35c86fb06cd019e1a08067083a2c9c4f882ed0285107628d8031068206b40d9833f13e227fc18b83191c8a241c51386b9032212f434d8a2308ae0432033c067082a2c9a033c067082a050a11bc5212051050e28d80311642418c843908d165e2cf429e84fb0a0e0e4c72286b50e863a6c2b08b69167d019e176834106ca27ba005c5ad16922bbc0058143163610545a68ac506820d140338b4305da08da033cb4d01ca019a0a1c34100162d342d68b4915de2b745a5814316860bb45628345046f2e6c4cf4143806e418c843908d16a62d8429e84fb0a0e0e4c0a186530b2216545b28b5b084a03c476f85c31cea046a0a1cb610a262d340a185e516c9))) (q (q (ReplayFast.packedGroup 6 0x159a88ec5210acd446e330865f01e6425288cc24300f9411e0a99046a22f077405883c501b94456336834ca22701dc48d51118aba268a887c5050a1215ea15bc125056d443602f80fca2170a0c4e749d78506275a74cc55d1d31440e881847ca213157475045c789a2171a883c59d05510ef605883bc93ef27dc503510585da1a12881c47b07ca132a880c0ad009d0fbe1f785a8a1ff195c125830f123521b60e981c7039a21b248dc54f049123de47b891aa1fb075404c80d6a1f73c141e350f98a5a0daa7d5c1a91f5543de056812f009d43a627c90e8a1eb006400a800d0412385402750f38a9e0952878c8dd117a0a0c44b42a1970a0a827edc3631fb542f60d490bca1df095c12d8325049143b645e81c1123543662ce90d8a1d707b412b493f8af6153c12b48f791ee24fa874c4fb0af523de14188f68a17129c2498a8687cf195c32d850b0b520f9c01149f7921a0c5c4fb50e78a9a0e2a872c0b1078d438e14189a6a1c301b403581bca1bf03dc17c82a4a1bb011c1b74f91834e3e4286dc0f1022543667ce842ca1af06c418950bb835242ea86ac49b090a2842869c03f0269434625c8b3ca19f04144af50cd85aa08ba7dcc1ed03d607bc7dc50cb8c5a170a7ebc52d1fad4326292853aa18f00641b750c583d608ba861c3e90b51430628185070af542fe16782cd025e085285ec1b701bd42ee0db80dca1730f7c21f50b783d607bc16650b585a62d367298e348aeb15d45a64cd199a2375a859c1df1fc142c61ef90af887e10ec098836e86c70d8c1af843a9f3b07bc1b185a70a1d0b861708f9d215b080c08e50ab8066016a854c3d1085d42760f681eb1ed102f605e81bc9ef7110484e843a81533dec05450a788fa06bc22146a9820a23c234fc6a902d1171e2f685c6896f12dc791413b8d3e04ea852c13305a53bae48681051449192e77584de8b8f0cec2e3864b0251428e0d38478a14307545b2509f897210c284ec12d07ed39963378e650de52a862268aa0a13700c41b350999c4204d284bc3c51e05425607b81bca12738246668393198d423e1c98ebca11b055c0a783f6a11304cc1685087802e015a80bc0f7202d42160e2831d0ec5404606b901101b5420e39186e8a0f33f4c1fb4fa38052419434581f4833305047d18fb482df0f142bd416d82da06640b7505b883e1d52828c36f016e09c2826d019009a15e45c45047829e383a7d0c0af1f4140e60248216a053147c2f4501f844230e26a8ce5305a532d665a83951aa1354e0ab8312811302246a883911aa5406602682149f6f02cc7db4f898cae19447c4501785f20aaa808c1dd078d4026007801500b54006020803f05a53f963a7805e9faf0ec4026836e9fab062402f4fb780de09c272dc3ad1c4a396a7d5c1b701ad3e86058857a9f1312e43194f7d83b639da7bbcfd307f1353e10182d0811b0eb4712408987260e6c6a74001811a00040444f6f80860dfa35ec02b0d7a1dc27b4c0af04e13d9e39a8f598e9a16027abc26d0af5333e1c98cce99670e7c1c98cb299a30e546684def834e06c406b4ce39bde0e546714e5b8af6396c1c54f5383aa06327a1c3ad1cfd3d06021836e9e73075406b4f21a0163e8275fccd720011b460f786d09d570a147b44e9b8a9a0e32150c50b054100162d680049d3312147ea4e8f80923df273ac66d1e71393e0e78f408a67403c2994b9b8a4a2e6a3aac51b0ea92cbe2438b2e9c8f00a40fa4e33805a07d24fcc02b13f11d0601587408cfb144c33e456f890e3f5a054c0a90add38c60a28f529c3307447a14237884208da5c2c12f17090bce18d82f28ebb071c7b3474f8ce61dca0f3c1e70eb9078e0f1874e8de719bc3794dd5884a4062609c1a70362037211cc0630a8208e25eec46307191b5e2ec86d697b71494293866297ab075c7f24bd3847a12f25e8c06f00d6387a5ddc139082a22925dcc01b0022034c0c0809c976b053423c44e783b2139a5d6c04b06d92eae0d781a9031d2ea600b812d20112e6e2a2851d0a1d2e26296836e970f011c0de4b8584120b425bec96308a2257a5bccac5043a2b1a5b4c5a105552d9626d80b103792d861cd83931ba92d7648089ff020a227a5adc31712152d5e2b5869c96a70cb47514b4d8ae2143a19bc66f066d2cf60ef8fb6967301e4235838c8eab00c43aa4b378ca2195c3194b3389063bfa597c1411653071c0b54b2785160312590c02d1c6607d2278c4f112652c6e0f1874f1d321d7258bc03300de393a589ca23089a287a585c1d11c31046e00d811a9603006c089468f8d1e419257ec0ef0225089e01a822715eb010402d4aeb8b3a2b7607782aa840316741004ad38c56131a27ac4d909b613d255ec6810df12ae65098903090e28424fcc39506cd27ce2ce82aa91ff112c455475b851a1ce23acc0311eae0d9a3a0c39d06cd1ce6336856b039e1b1634e83508d7b1b14043469d9d561bb22cac3631d1d148e2a4838689eb010c1b644f3894e020c0e18665063a0a347ac8f8889e324dc2428930897b18040ab831088bb3dbc7bb445b993a0e54679441d809a3c82205c52b03f90f6e28c901e87b3159c2a385451d290dfe294836e866b15241c542bb8aaa0e3214dc33104b5021e0328399010d0a66260814d099508d626084cb0467053423e420185ee0aaa0a1c0650a7e050a0fec2bb042d) (ReplayFast.packedGroup 6 0x3d2e0db84428bfb055c7a545f98bf217f428751d381620f028e8c013003e045208dc00f0235473e29385d10a1d150e39684aa89cb19dc27243818a92143a034c4d3099e01a42a1838086f7134c267837aa39b107c00151cb88463b7a0aec42302b912a626784cd09510f5626784d10b1e0f528e4c0710045471e03780229d73133c26884070b1e3ae475e44a98c0e12a275cceb907a9471603580711c39470e26984cf0a7e0de21bdc06506f50f5e0b184aa81cf133c26880e707ad47061bd8e1b0e5146fe0788022a37b19d41ab40098a3600228ddc49f063a3862732c1d31cc946e62dc85bd0ae946de1a185cf0cc5206e143866d10350aee03d82baa36b10dc5b24535809a14d2702ce05043114d629a836ea367175422051b18b420a9a7cfcf9f1ec146be69483911a3946b66d68d9d073233028d5c5a30b3e198a8d4c5d10cc6168c22151a7866a3894059c0b31c3d46962958216900707040e188028b2f16642cb8662a3470cb475451a18b96172428747278cda1c9c7398ffe9363158c4d845878ad6161a7f6c1cf1fd904362ec810ca16b173c09990b4a33f12e42724087810e38bc0a1519d839e0a1c7f6cfed0189466e146914aa33319e47be51978ce218ca894c1d51ea618c40c7401d803a0e324bfc43700960dc24a8c5cd0881206e2b680a31d852036406895110360a044bf5071881a36ba4e9d071225126e62a4838e929314c4331481193a626e2406c811051a0a0c406481192920a1440850f9883a09dc2bc90f8a32b19dc274427983d609e28c9c1cf228d46460e7834e96af073c3368b57069d3cf60e78f3ca18f1414863518f8a0643728c6d1611b5e107c67b518b86e2011c70e4059808601628c4c32b1d39461e2a883869c570a242b585889aa312fc31d4b4d969a3902086c1330dae38d47a18d50820f19dc7154003821a000c083475b944a27fc41d875b14314616294853aa307151c74a475186ee15ac332855d091e17ac2c087510dca1c3c2309181833e0e9a470c8e111de0a0c472515182c6059c6784a6d8cd6199c536497d937625f2747c0f31d1d3d961428f6492d3153c4b450b9830e4542405c1c9101542262e890b8975317445d444b78bea12da80cc5d921113d0e29a90189daf15347a1432986523b5a1ecc51d07b104860928120a09b14bc826517f87622e228bec2890506252a8bdcd8b073e32e28bccdc7073e33228bbc39d199145d6008801700b545ce2338158a2e3104c20a8cfa8d7f034412d4225844a1afc375516f8a9a0e1a00cc0130032016a8b6c5250af545ae22988b8a2d3104c20a83ff1a4d27564ea8aa6938f09ec4e35155808245528b3c1af08f11bde39586f699a70e44669516589221274551516380f211c40ac51618836106467d508184f60a244e840d983ba0f1406c4aa1815e035a109c52f042527564ea88d511b3111446c49d588a62a824ddc9bb04f60a244ea4ef78cd63bdc2c3497da10225f28afc88910fa0a0c43c47538ea6452a7b3c44913293d5e3358f6709bd25d64ba897e92d314bc7ab487f90fe25dc16c8968a29314b41d8857a8ea71d4c8a4505f80d2417a26bc4d7066945760f68254a2b725344bc828313251ebe13f82890f5d456668384071a01455e39f86c2a2ab14bc10a4e618a3639828a9c41f0812372a2dac5910b69454601b84231df9453e2928a698a3a14ea447c27f111d26ee534827f137525d64ba831711dd42064cc8283129d2d0e18b8b42877b15c473883bc9d030edc7404dfb87fe104c6fd4a3b83de42022d3c5a714751a2e34581f0a29b146c7d151438a9e15ea436d14310d91a76336869d1e2943b62438a78968704fc5a1486d90da43b21f9cfd307e541e632d852d215e43e23c4c1d303961e2232fc6610cbe41e2692c4071a49452e3368350a29319b42c34ef39de616128a3c66d0b06190e3a98f1285eb190c17a5145847e024412b514390da072c0e28874a28303ec216469f80fe094a22fc5eb0282124c22f46138d3e184a370c75d0dc23d8289fcfbd098d440e0a89102a27b0fb421f513b87c6132a89cc3951b7d44b62a683ad070d444e330865f0a9e0924889807303792126896828d109137b6259863299ab33541ce8deca26f12c4780513588aa27fa899c1ed04a544c683082568c7f129431f4f238aba401a4d6c1a909d120864d688209b7312c47914db59b720e4c6da512f80660272895c06f04a941c6838912b14c5202e0e581c1101544b6424828113b144ae14089d0a253213442f8283104d21562a2856690a3214442a49b18aca143a4d6c9ad051a26c2840d11b004540ce58b82549d5f2f1c7284a3b81f60fda4dfc4af0c6526b64d68a3a909329b414289be908f00cc02b4821908e208442449ad850a26b258dc32d1d5d299e422831d101126c614089b090430a0c41049b99372207a4e9d033051a0a144d049b990860a0c41a48658cae19447314863938e0a0452c4851905e0a0c433484f84be2c6a414c863109e20a2415c8511055218e43182850502299a428c851051a44a2431c9b9051a274a415c82b10c9213e427828310c52146534828113a91ff6428908110020a0c3fe5129850a26ea428c8bf100a0a0444c482b90560a0c428512781e210a2892c013003a0272822c00d2089448e5e382aaa14f195c32d90a6a24318c4782511f96a6)) (q (ReplayFast.packedGroup 6 0x3782949c1d501322a828c0c28b1d853c7e38786e506ee460478f4eed86363bb2392c6750e494a461448336833715ac0cd528f9b060e4c6c5528d885a13226e5c41307fe372a945c3c7079e4a2605883c2a50f096c12b83210491162633682830b114a162fe84c69def15b41418ef68eaf0ddc3ab52838b9e17a23ddc51b13f11e162e78ff486c70d8c3dd844f0f0906d60da8662a503173c1664edb8dfe050a3acc51b0eb13a7633c8e9c9d6b3b6c75a43578cf20d5a93fc42d0c5e10aa93ec6550c9a17a293dc6550c6949e60c4842ca4ef092c7874b2783922c9a1acc1d71fc10cbe0eb832f06b149d61c98de6a4e71a54062527183563f82937c32d04b549b617391bca4d708c4370414589060512803c31b200d2c2e0418b0a86c717341b1463d817618f2934c2e306ad496e17185cf059e06a473d52258b9e44fe166852b217d40ee2d183f0a05f157477b4cb59c223e9a659ccb319693b6e18e90269d6b40bc81344f5894a249a17ec2fd068a13d402185291ede4614931903b1f4e02ec2bc84fb09fa147476d813320123cd4855917504b60aac1678e95087e298c9128e1d08de0e32531c47302b20cc475a498794c6261a88cc96308ae21ea5c4cfa7171209da77dc66308de21e24dac6250c36198a425d13f09950bf617e805c904b20944da827d109521e68d583f6902721e44094999864a3bea40cc8191331176629885d9207540960a99118892b120c24e849512610bf692d80d124c614a47b7918523ea40ec1e284fb0a3a147c8129199138e1afc12b8cd50bd2193433882fd2012092217ec32505fa3d142635267a4c2095a812d1850a3a13ec92d80d1008645fc27a86bf04ae016c804902524c20d0474a4bf7873e0e545fb4ea1893e071c750526588ae25f2931c5310b9a40ea930c55305fe09225f9c39d072a2fca92fc46f085d496e021925b067e076c8558c1321762d947b7525ba3aa253e4a7897c92ef115c456494f88ae1d2c43d828911591ea64a789588f3f1ea43cf82830f45253e4b282831289206640c8285129d252e2a285470cc521e64bb828112951de63d1877905021e7a05ed0e101791fee43c82850ff526f64de835aa0e713e48394a63a47a0a34409487da4b6298a400c87d05160a244004a63940e298c421525d92be0a2c41d525ba4b620d41458958a4b70a24146880e909b0a2442652598666094a775ceeb115920164028888a4af173c7fb44e7830e139a92acfa721ce495242ec289050e217291ec84b247a25da6dfc3931b7d49567128272a4a727a445682d9140d2ab62298aac900b201414388be90fb1fec43e828d111149461f0924f825a475a926c59b07ed0e1605a8384a49716e42de850e9d970cac765524983ba0372531c28712c9264e42f8a631325345620a84131a29491e7d38e2494c70a1c531524585160a344bc51c787c210b20f2c67503c9218e431885c86bf07b4021835f0066471a921c5cf05a5420684089b704fe298a413c82704fa09ec4264827936e0a1c41352418996131c91fc4630859489e88184c690a7109c7ea482d8a0e489a3b3c76710a620b291ec28b14b12096143827b104926f60d5827690a709f413d8852905b20b414389bca47702c4055838aa473166c1b052378126046a895d12b04b50e161c28e1ca46b18ac88e52338826369a918c0af04ed48be24e8ef6a45b44d444f474b88ae227a2c1c60f0e96160a852c5d9214948ae12292298bfe0c4a913c2411045483e210920ea44b06f406a805ca4471544234838ca4430eac29a521f85763b8c1c4521d80ea0ebc1c4521b8962017a90cc3ad078d461e2349186a42f155412b5215842e3b4c0228e1ea42700d457a521187560dba907c59b08c60fda788cf110181483618b8f14a4170b641418752a3c304fc18d816a8333124c0cc51bf89f64782812c00f00663cb27c5c28d10753dce28e85668e8310643a04e9183124092718c4631ba91c96196835a89b313647b9470d87f6017c8c645ef8cca3a421d3c4fd0acd066e1469146828b0ddc2f781451c621184392819b0e1a0e9a1f2c43117ba10b20a8c15107ca11da063c035237d0306060819b018d118626f8f8b08c13f0618b8f15027e3f028dec32d23793c8e3328f22a413076c73d52078cf20d6a902c67917a9480e0578f691c3e06f42bb90389de713e428185c28d933bcc77f4269851607ec051856d04d21b240625201843e31628acd15322b1455632d915505a145f62a4838c9ab309ec6ac4aef8a6e14e42874005800a2bba84cd099037944e61ca8bee999344e466449c7938e25dc4da827f14b1271e8be89c7130d47fe8fd90eaa3fb0ffc2098cdea3f7142427f856684f307b413c51f983b2041a84ac343025642548fbc5cf059d47d61d58f6ea3e714642d781f4a3e326c431a4d5985ae07ec6ac51518a8215820b2d151193a059465d51ef924229fc24f8a7aa3db136426d91d8a3d73d0c05d8534a3d305340ec84b10321479e0d48e76a3cb173421d51e38b8216ec28751d98a520daa0aac15523b1472601991c8a3c3141c2e1435583b60d5275dd005005a039475d51df89a2248a8eec33309963fe28edc1570c020c3a1c0c52920750d861b08521070147660a880229603003c5804f5b9eb60d327c2cf850699007600e850ea3af173421f519f8ce6467a8eac6771e05) (ReplayFast.packedGroup 6 0x3d1a3d6c36310451d961b187648f4f0d8c74b47a586c637f20cbc363032d1e8e1b18e868f430d8c711479f86c638523cec3631c2d1e661b18e0e80470d8c011450f86c6143a3cac4b1167902ce712921f22de02ca3c9c5a308ca0fe23c8c3631c5a154c8f1478b84da095a3c4c02d0f0f16441ed4781a36a0dfa0dac1b3036907a627e81e88eff19a48c84757891e1d5a2c4c56d0b111de61a38eb484c7098c3cf4777843a48023b9c5f51bd9002601880088e83073c40d473d80de43fa150c50d05410cee2e8833a8de719e493446df96f22b02337c5170e81192e0e7919a8c7f19bc53643858ae20e12282c36304ba051477a44ff838e192a1f3c50d07cd07a628190d8824307a409043bd877a474a1d4c1c10c7d0a862e982a08677140c858432989464592159c6d91875069615992b103490bbe0588e1c85db07ec62342b3834a0ca475281a5065219fc176814503da1efc3be87c10de60aca176c1a503da0ca40a2877f0fba44cc12a807f0ab219fc3ed866b25350ace0e9913304aa01fc19d41a5901a0ca40d2867303da44cc12a8f0304ca01fc0ee867309aa051412e801f03d6004c1e280d1221e08bc2ef87731e0a045403389b484cb13fc282853a84c7051413d83a884c319cc7b541a5a55e1ed43c781ef03da0ca477481a5062e1eca0d2c1a504c2098c3c892af0f8a05143e6828325661f1a131c26103de07b41948ee904c61e4c13292af0f9d09960f781ed06523ba40a287d705064acc3e8426383de07ac1318d5f05da0bbc13082650eee203489992ab00fe1e5436f87dd02d63a2474f426584c64ab40a282830f81098e17682610eee1cf40a2826304ca133419e82ef0de60aca3bbc1d303a2071c3ca92ab0eed1bce33587c084c307b40a2879b101a095495585590fb639d43fb41a583da05148f381a50fb61e6c3fb82830cda1a7c3ef81ef03da0ca477487d5168611fc25184910fda4adc3f941a5a3ce0694176826105de1cf2130c1ef03da0ca477486f2834b0bb40a281eb034a09841318d5a8de71e043c941a58ef2069236fc795093a1f620d2d1e70dbe13348f381ef03d6051419e915d0ab21bcc13d81d31e161bbc0d2811f24851bce0a287950fba1f640e3856d04fe48ba36fc14504ba1e8c3cf86de85db0ca41768ea310191b7e3c692b30f490bb6176814504ba07b412a85590dbe1e543d187db0fba1f640e387af0ada48ba36fc1ed04aa1564899807f05da1e1c0a281eb0f121b7c0e983170f3a1bcc3c6856d1a62355c10f87528f130bb43c3814504ba07b43cd897d062e35aa176c787028a07b417687db0f360c5c6b582830fed0bb63c3880d03da44cc12a87b50ab201fc0a281eb03a61b7c18b879d0ada0a0c176875301a2433236fc329028a07b46b582830f3a1f8436f849d0fea35dc31584b31af2104c3f7478783de07b41948ee90f261f540f781ed06523ba43c0c7cf038e07bc0f683291dd2051412a85590fa21f5c24e8ef68ef307bc0f582e525011cf60a281ef03d607b46b88d7d04be357a347c68f0e091c3e3c487db039a1e1a379c14504ba09ec3bc913301321e3225bc02b20590ea613f87dc86771564755432983da4aa2178c2e706ad09e60eb8f7e828b1eb40f581ed1ed205143d692b91fce0f2a0a2c7ad028a42743be4145a5821e843d682f1028a09e415ac4570f0d09e60f681eb24e209c20a2c2f1099a1eb495c81eb03da09e40a283290676402c138865b0ad2027c7dc82b50f910ca63d682f104f2051414682ed83de07b46bf82ed1ad9051633792b903da0ca41d4831506320c5c3fc879d22660954805906f0fc215a425b81450fe90ea6052900b0cb615a47dc87cd07520b643c543a98de61bbc38783a884f31eb4178827903de07ac0f6900b04e2195c86b87d686534ae43f44279a57207bc14682791e120cec3e98cbd0fca121c242879906521faa19dc28d16ad09e695c81ed062a09e43e9913304aa01fc2ac8f8285e33f9c3d692b90fce4b043d387f70ad6134c0f781eb03da427480582710f02196c32b809f036206ac7dc83130f961f5415a8fe10fb50ad619d81ef03d607b4146866d039e35fc6b68d5d05de0ace17882b3056a1cf2960c7ad03da07ac84e821b00261d7c63087c105161df295fc0a51fd94af624f8f0884f307bc0f6830b061a06c432b8278a57719347804f2f8bda123c1bb8f2e8337073c0cd5191863246428cec2dd23394ae605d857904f13f9e3d6909d201607ac7d381ed04e206ac3288fe6a56f17d439752b58bea18da959c49d1e114ac604c9132a55f07b4955912504a54ab60f58d5aa3cf0b8c0f781eb059a0b2c32791e6a55707b45a992a9a3f60952953c67923114a960e0813b1dd932f60ab8cbca54707743a74d0187fe105468052a1820a240a76ec52b04563b7294fc56b0d8949160c387e380e23cfa3cbc7e30fbe1e5c3ec849f066d3bc624684a509322aca0b2c1651de148f618d8a08997b07bc0f686010625203689291328ecf1d9c406499388fa11dc2fa84ca930f289c18e890690bb32f41cf8d9e909b264c922884d1029201691e885d130d1b1633686c490032004402529d86c616ec2e08ebea537074475546d9a402311a359c6d90d654a662c7840707b54a5e2e782d0a52b38346654dd79b5a0e4c6ce4ce38caa18da66cccd919c52d865b08dd70722)))) (q (q (q (ReplayFast.packedGroup 6 0x4b3691892cb8cb619442f452c9818e019c7b352c78bf617fc3f552c5966e1e9a961c52923654b0632e81b908814ae62fd83129aa71e740de46018c02354a95bc14f037a03cc189515d802a4572958cf811da94abe0d681bb01ad4ab626a8370a5573f4410852a9a4e23e0c0ac529b83aa063a68ec61f1a3949c606980cb037949a61398e1f008a469292fc045042d492e7438a7aa48719c47bb496f85b225ba917c2c30cc52bbe72c8aee9a4b106c6924ee79a4a107c77345d58a8e17ec28744d989b217542875203893e240a418c8350ffe0b644185201888a47c652f8a61089a2292222c44508a611245324dfd93fe289c5118dfd14190f7e2d48f6707be04d28f6cf3b0626479e2ff850e983304e460c50c38bf2430a66fc409083e337a8f1cf671da9329e6568407194d3476314866299570e5468e4ca399560e4c6514dcf8836107c6e751cf8832340a2ebc7f506dd174e2eb85d30a1d47262fc815508f546e62a886628bbb17742f18662a36f152c287515d803604d27b8cf7102fa05cc8ae51b58c3a189c33151b1a1ba09da21cc04b087146ae0d681bb01bd46a63cc87cb00f946863ce8bac9ea737bc7a9519b9c4a33728c9c1391861290e16c8a42a32307e456281bd0f3e38128c1c6710c69136e11584da82ef06040bb81bca2df010c29a8b8899af055c7378cd6a2cb195c0d28033019e01443e987d5061d457609a81bca2670d14136852b221d4496151850ea21f1f743d349bd8cea26f287fc6710bd143d63108596a1db076c06e50e181de008a306c6070c1a365a86cc83b0ffe041440448ff91fe279286bc7a30c6543560aa8478a19b06b40dd80dca19709142ab50418bf211d2719d04103e1280628c8e3293cb280445382d913c942be3ce843c9ac717348574d458fd23d1a697cd451b0a08746b142218442088c69750b18b420aa2557c44f155d11ce23981b4a13708941a84d598bf211ea45ac3090491225e45e88b5110e356444b4b4180ca2d0284cc6630c660d04199509582a6053c0114f8f8896280221cc4391f1d411e28e90349a2f36ec09c8d16a05f0b947cd502d816a02ac1e64ff38a3a46127aac6731ea93f9e21a846508ce198c26a917e9fa7146c84d4fd1809201140de4fcb82e206f2693c0351c4d349669284050832349a692cd251a553f0e3b28f729f73033c0648f2103791fe619f925b1eee16843fc4b878cb614c4177836e89ab13545c3480d89aa20323fac4d50fe92d5e26a8b568f2313543c84fb589aa46c205ec4d50179252e26a894a9df7135477d487989aa21e24dac4d513693ea626a90989f4b13549014f9389aa42521f9c4d507e53e1626a91a896d313545b44f8389aa43827c0c4d52355165e26a85969c0b13547024f7f89aa460a7bbc4d5236d2f6e26a8bda87b313541ec45a189aa16827b8c4d51f853dae26a8fca8f8f13543e34f6789aa3f4a3d9c4d50f653d3626a8f709d271354749453389aa14ca74ac4d51d291e9e26a87a69c5b135471647a189aa1e82713c4d51c4d388626a8e208cc7135433141bd89aa06f2777c1c5062e3e147774c8f991e0e74610499189aa46ac7bb4445917a111445d498d9e9a3d9c4c8844d13193d9e2298f669e9b22044418445110d3d1e3ee85e89e4313540b88e269cbf13545c3836e97cf13542a7879095af3f4472f44db80662bd226acad709b63dbc5f384db09aa0f1a78fc04104563c9a78bc31d1cc92d06724802916813c2e2258457114d3c0e28184fd0a752b5e8f68ad6881708a42054ef7801a3e923bec77d093e12144844ef584b6095c75fc24506653af601a81129d6b14ac29d4eab80520f6a2dac5190b693a7e14191469d2f0a0c5464e8d83962322743ce8d118a114c53b4e5f9c9e24ac24289249c9f121c24f8a8a9c47357c50b4e179c2e12648764e17924a12044904e1588d2497a707c45108aa232202ac00f00a937f624d8e649afb3d0c36b4abd8a2e10641cd8607157a3af2577caef025a10f26afd0d51426123c515477d8a16242a3abc77d0eae1f0c3e081a5065a1ed4198878f1afa1eda3abc77d0f8218143ab81a50656357a6f6c49b1e1135f633681a5062a05140418e4e9af317342f44d7783d635c62f2822e9adb15743a94b7989262de26b5c2831e161bb43a685889abf0514142856d034a0c543e187b50f6e15748c94757a24a47fa054c0a90ead356e29090ca9aaf147c2e14b8780962e1a698c66b1e2d335e0ab86011ff20fd41874c478ce24a0a5cdc0b900452d5e5ab8ff696f30504759908321092d5e2df8e950f9e2cda5a1cf43077e14d2230c141038e1182577c43b0dae17441544a6d86020cca51dc5f50c6926c6247856b1e3d2526332855d1f6920b62118ed8904712b427481a91f79206e24d902e901b14ac0f5851f0bc238b42cb87f98aa6143a3fbc52b045614ea3fac52d12910d8e1b1924a8fe70d8c4d847ef86c63ea23f6c3631059031e1b180c68fd70d8c57747e986c6478a3f3c36323911f961b191f0803b0d8c00e45f986c617e23f0c363239d05561b181548fbf0d8c7c047dd86c646823ecc3631e991f5e1b191b88fab0d8c51d47d386c6411a091c36302451f461b190f48aeb0d8c2ba47cf86c62e6a3e6c3631e411f2e1b18ff28f930d8c75f47c786c6397a3e2c36319ad1b461b186d08f670d8c7c947af86c6) (ReplayFast.packedGroup 6 0x22ee2ef82570642246c8ad489591063374875805d21762e1c17e8951182643344e38f2904ae096c11e8333088a451412d85bf112a2aa42e7925705a622ec30f822708612aa676e82e9259922ee2e792430f160b4a44ad1411b0e49fa441c05d219a1474554924b00ba42ec5c382fd12a2453c918897d0896115c44188951175492e28e8eb4970f2e1c6cc4aa9a3322aa488f520b8f4e46d40d24b87a416017485d8043230a3dbc5c390091aba147428f80b1077e0bbc96590ed20ae0ba26c3c0351b0e2bf2905cb431b3147c60788ebca28303bc8a0510184fa25944078285128909f6880827d051626a2880c84304fe207a83dd13b0859415e98282d29f0b4bfc1554f5fa5fe27ca699c3430b9e252a4b8ce611a65162e2c58f84928f25c414189469ac317347af4cb78062104c3c38cb7073e35827f5cd5d1ee53d7e81b8ed522d241b26c5c6451ebd360e1d590571e8132d6338863691e71d9c12b88e19f8a466a460c393072a330a458ccb51f8909d6479827505122382445ced522d10e6687392230cc50c0e44588c0855b0c0c83d82ac800332e40158d8b0a26017405f9175260234d41fd8e4507321ae46c1868d0002056c7f58cef1162107c0b18d8d241e3622840d19900b9357628084fb0a75221e4438880888b11148404aad9aba440446448dd80ba02fc65c802b1b0232e46c58f6f23ea0e940438d8291b3383c6f3444587f611144c682890893112446c88dc88931124556515b8cc648c493048bd820a4a92443c45108aa23744438289117942064ea91f105122632836d08122b534fe12483410cc60c246284d338eaa0d9c69f906d1a6546861e383c3218f0aec8ed9060923b072c94f48f391e6247284ec65b20e3195c2d48574947318f41e348b3893e21c2440c881116628e416d88a4912f114422a8896a01f10b421883f909663dca6c3c1d50f6522c667784091b0d21fe458887e84c73dfc1314a8d882641c251fca8d0512295a44ac27b112927662a58f72831b06b40c64867938629f45288a3f1b92230a417c86704fe0a2c417486790ce09f44ec43c18aea0f02806c7c504ed23e62fb907691e7238413d88f884eb238413f88f28083403c020900d015e09d21d3c507074d40de218842d095a0fe2743d24b1d0e2a0c22488c8a017360c1ca8cb888c3121c2304a639efe4a72180c30114c537260e58dc89f87431c8d04fa58a8e3f0a727c49d1c9d252624789488fdf402c3f747ed89f61fb2715c66d1c5507a628381e88f933dfc3e447ad9efe1eb2110c5a504413dfe84e87568b0719942c14a6381f2298a6efc3451f4937262b6920a9b8f0fec7754aa98a8a3dfa412c499155224ca409c825102536fe6df8dc69a5701bc1259067004625e60a78dde904f1034413494da06e09147ce4827882634aa140c827050120562168431096a0fe2140c979102a0a044a64a3799fe107c6e440fd8b3a03f2458ca37116128f68008a3ca61328cc502831d12154c1e50288ab05ba258a6f3ca7b08ae230a2e9c2cf216e1e7a165c5d303d60b2a66dcde7072a336a982c25725fe0922981ccbf073e3692980c7551a694bfe12b82f704b54bf67128256a5f745d4129830516d14be626584c708ce10b2416c47d105a35623ecd0b70fb149fe1938e5324fd4bde7c0843ea5eb1f4c19952f384860c4a978ca0511560b644f352ef955225042508932a55b443c1b19020a4f30c9c1244dc1872637026efc1a51bbe0c424b5c0f7037922064b58880916322e416b88b0a47b2e8c1cf8af891670b7416b88b29303053c938496f873e31e2460c9811181222e4b7888a96b728145ad89f49553128c2538aa8a24b053c3d7511b85ce0cca647c397191d3d6e3348f5a947718ec51d84c294cb22f42278a64927321d42278938a203113c5414fcd8bf216a26fece0f14f5377e1229125061d364691e89ec9aeb37f44c3c98713fd32463ce843e9683025c048879d24e2440421e80f90f5d110e02987990f3a3d9c221439987322d02622c1cd1171309e51d8158984331146108393184d31161cf8395192113766228c62893313747e684989acb3d9c3d74bf389961194216492b9ece21e224cd1ef092e12644954b0f97e62c3a6aec44b08ae2312697c45710ed314606a80cd0379136626c86629897446c15247778db230f207ec59b01f91b6636c87770446312a110c2fb054d01e603c8388812b34bc1108d5c811f023c04a8022988b314410e8c449a6f1d5469b484f9b2235d46e98d651a96377c4278d0ca367195c31c4feb806a45d408a4bad975a3faa3fac7f525593fae7a18feb06d535f66be90a49c2f0c440a790b1061900160028066947b0d0c3cf8023037a03dc169498193020b6c51e496b92f20b644b5448d892a2a1c53d848d124d125624a8e169f0b3e148d9850ea2ef131c93c84c09b8b45dc6e24d5d9a76357410f8d84a5db0d040de52eb834a0d8c31a493d890224f2974ce211ece10b2973c38b19b9333e1cf8ccea5cb173409a4ce5805e3392971c1391859174e2e982ce9833306460e52e1836e38a413b52df910e112c44152dd901a17a296dc5d305a510d621a8662a5b34b5411752d78f3e0ba289dd13b098d1aa6354888c9aab145c28d85131aa9479e18985fb23cd34ae20a8d2aa5ab14ac70252d38b2e3e0421652d18cee3c12967c26d045d)) (q (ReplayFast.packedGroup 6 0x273659e85df0bca0d1c19f8f03017e47947bd84651eaa3a547f590c921d209744828a0c931b1ea433b805d1e0635740208f05131a355c91a862f04b526364c682e900ba1ea4781917500023fd45548d60931b017402a87a900820354066898d0001271e6928ee6931b173c1a186771e063c144c68ff50a3e355c29d861717b526361a18f0305fa1b5c8f185e522d21772460c44f14ed225e4d2827f1449223e144888e8f53010402a805d019a000446087a91dba178478185e50a3e00647be900d112d230602e88c116a61ea48048edd1aba271c7b9928691831ea476e804100ba00041748aa9112f225c836444d931a112413f88a5139e11344e647a98082017400082fd24121b5c22245dd93fe257c1448a248083015402e80d5019a000417e85dd0cee1d3c00c900922ea3c143d48d5d1dba3fac78180410b8210842ed90c9201a47948698d3f04ad01063d4805d00aa17748ba8f0301aa1d3c7f58d5d201219dc81b85cd0bd20ba494387a90bba19dc02e805522ea3c0c81b85cd0bd20ba41a3842d07a20aa406a874f1fd63b741e290091e0a12b41c4847f1fe202fc000825d008208c47d9890511821d42482ccd9196624740f18cb7043a1ad4366828e9183284450b88c113dd1d46484890f120a24343a889028f53017402a85dd22ea402406a874f0cee000417e83430b9e1b5c7f58f03206e17043fb90c904ae456c35f45dd80ba17748cc800106061ea476e89c780aa3e9c1e347a980ba177402a80d5019a0d0c7c987a90b8217843fb853b21924a045ed89f305f64bea3d4c05500020bf402e80cd0bba03547c990090dae4b2c3d483c6918305047cf8eb28bbb177402e920900aa033400082fd20120f1c6ae8edd0bca0f947d383c3229e4a1a3d4c8c107851776000805505fa017406682e906861b5c80491750bba0c0e18187a88bbb0f1c2bc83c7138e0f0c2ee88c093ab383494a8391198d2476651839f1955112622489d4912b28c4456844d1451089e12b889504b500068048055000200d457a91750232016c1138ebd1fe200fc6ae805d019a03547b58881878e3e9c12488812616095a440c043259640841e18e0b1d25089e00091751d7a015402e80d5006a016c113833f1d2614ce0b99206844f00048ba8ebd00aa017406680d5006a016c01f8f6b0232006417485cf2002089c5758e5302ea10a2000c5330002220246ec2a9054a42c486f90c105ee377a440c91d0a66327402e805522e229ec8cc888111b929ee8b8891d0a66327402e805505d20cfc33c88a514f60f147828ea710ba488c8738e949d4f45c42278a771ede2bbc43f4a7b878e29ec42e88e124460eb474a491d8b9e32748b8891d1fea38e65118457114924768b8805d241214cc64e805505aa35742f3891d078a379c42e88e124460eb47bb4a7b88ae29ea48ec38b10ba29f453788c3123a294247cc1cb0d8914ce47c8c9d0a660172020c0411ed114ce8ba801900aa035406691450ce216e4315862d0c2a38e415484e90a660f1c7d387d71fe646841294e398c2a16e43e7924288e711cc49548f9803223e493e90211aba3fac71c867117b523e602e88f905d214746ae911e91f301741a185cf0a3a453c7f587f71d2a46d491888f89cd7228416e89fa993b39ac64e80018a3e43243fb805d0bca4664000885d11c2488c91e8e2c800345d40008f5f250132766ae8e6b22ea0fec1f2885d1d4e21fe64e8970800321fc0004ea783d23e12735d175003214746ae914f0a761f749858503201e10c496181b9136a41ca6c3d251141d33de883859d198703dc07992ed054d119e23383f8938f18f490f9223254926e68dc838c91c323841cd839d198523866d6839f198123061f2842d0a0e0e0c1fc488989623fba42ec8c110b9220e206841519ed0156470805500ba3a9c441888921d915462a685511d2923ce86c828b1dd5238602e805521da02ac94f93108607361c144827f1341015691982fd110626e416a8055138e39ac47990bb242e095c12d923b2336238492480dd23a63c7c4be906122aa06fc2b48095064e494c181855d1ead271e91982fd00aa271c4414e398a3a4c4c7b949b980aa48cc17e8883137245e44e349b980aa48cc17e888305d2179c2ef8343237226e485d89c704ae01ec4709056938f271c7e292fc9373015491982fd11e6201202ac8830a92147491982630fba0bf47b98055217647544dc89511fee11124dcc883246601542a490bb0a3a098c3ee89b905d1015602a930d066926e61a1851d201245d48a793170a763a544dc852b1c7148ce98d93031a7648cc28f930ea46748cc3aa531b8a3a4c3e8c28d98911302ac98747fb8ff6222298cc9ff114a0b744af50298cb6194481490c8a62f14748a7918523a54c5620a8ceea6271f743d290fea6230cd4441530f84ae1554943523fa47e10c2986c2fd1f8a1d9a985c5bf22394c061909060a59b43042cb51b98a9a46e2952c46f08554a7e05890ec9d933b248c6529d87d6475a82bcf1f20ad38e671c82d2844f0d0c1134ec988c63b2264ec02f0056327293fc95b134609fc50a525da4ba2892925c62d223926660ea89989b0f281c13d89a8844f089c6c382d2a28b46fc88e488380ba47544414f29a4860ba25c3cf772349225611e8332910701748668883112a3a9c0ed867921da466478f835b0156) (ReplayFast.packedGroup 6 0x1fc274910d1b21403e8ec833b0eb52146214912707f11b3e1e78ea90ab20b5436785e5223e19fc25c805f102245c48074849909221421b6cee320a102de87c80b701760db2367c3450eae15942b1867307923e9c2bc80bb040e1f243d190f50c6e136425786ce897b114425e5051a04e14d427c9050a2c7177c7f588bf0682446a8afc6731eaa17d40d68bda9acb06ac274404f812e02443ce8fdb087a013c32e8d649dcf05ec7734a8f951e12445595155843a310a8a5cfd522e10ede1db857a9f9f032c7e75127a24e10c288fc5e50bce14dc804510d830e019a039cfa704a641dc0399107a48e4182039c073078514162828270a1f715b44d350ed906e285414289a2a1a7389412943f187e245a2855d2e9102910d67c08434a11b06247f750838b3616742dd910ca103077455050579dc63c3c70f83c90356041a7c5cfa724620f2274bcee3057618f255ac1ed040e09b488749b3940a0a345184975944a3e2c4ff494782ea38da1b0c3a720e614841b0885507851256049809b004512267288eaf01d603b49384329883a38d4825427b892a1224194427584ea0c5c4a3897504f626ca4a3c289128d271674b89c493af275c55a503b8cda3bba81cc3a715b9409e77185350f5a463c138430d930e1de418689c6a04b1fcc3d185a89b47469c0bc4cbf9b460e7465f49c18ada15ac4e0501fa04a0cca6f5c2bd057e24f40da81bc9b230cfc1a0877892733fcc64448739272115c225887297373d0c1088213008a0f0a3bcc7791b22409a05ac0b51735338e4a591490cc5229e3278ce28a4743ec1e444d789ae148a223c44708aa229a6e9cb391ba5367e6cf843e8b4747f41ff8413072a37aa0bfc98708a24c220bac17f02ea06f221ad1cb08ca10d42d1501580fa1e72722c5190b5e3912606c41307fe3032807c83b13fe269451281cf0ea540260d285650f4618da800ca0513ce269c4558dc9146124f60de830712793f163cf82d29f73241c5068491144137e62fa903a91bb0a947da82a700820ed486041fd802e07f22d1cf811db1123620685a2890b289c2428a208903120424b8a2e86531254194848c8b4f22744578319113d12f646e8a04861b12f42d3830c8b47104c1ff8df8861b0c3418585a321191d4e2b687528913123424484a312753ece6af8a329f5b2504245893a904b20948f74f9f81f2458a060c083018117be2b585ee9edb32841ca8d0a9e9b0a9c8608fb49b3f195432d865d09b1330e66182a8860b01ec182824899bf255c471831712b1204e1b2881288fb17e423e4ca799be329a3fac1b103761fd227ac49909ea2a3a64ecf4d1b3e32727b5c7a30c693d7e26a81bd1cbe02d40114f5da1063efa64ecf4d193903be0778b689bbb073c7ae40a786d60db428080a69ba70ebc0de40b99c3a24cc05c83709b2f296c52282d91199364e6cb8d950c0e364a6e7d1b91ce1370e6e983931bb9341e0c38f3e94cf299c41a4ccd9b9e473c683438d92de307203ac0750719332e665839d073e3732665cccd0736332a6e0cdc307363702773c10f02e213540114dc39b9a0e446e14a659f1e2992753cf830139383694082d69c174a5c16b47e1a586143c3f092f69bbf3e041f84d9f848a143a6b0c96312ce238c37089569a7f0acc4ca4d258446310a66dc601098d0b5e16b9014948f462c8ec46b3802e291a16fc2df0d6607d2669d2e318b1331e1c88d9e996f40dc860899099570104154479183da1e444b54ca3a4fa465a3bbd1a505651b663318bdb0af50ace15987770db2407a64ecf6d0a1d2bd62959214932b4b7c22b844f13292aa600a801722e61352523c01502b23f4251ed0bf1da516de2a785531c5916c67108e0289df16dc27785b085b7072c8a542d785b6227c16b889a85b70b7416d89dc939b3f44793498d9c2240e44a8496b8bc2176c3d385971aad24f602082aa91ff279422788fe926715d41dd49059de2125c49e48dd93ea0c64519417982f2336a45fc94b1ee504960928a4686530ca449948bd93ee3d5c5ad489993f6240c18e8a168dbb1b747984887921628ac5028b7914651d7e15e82f90379113620a8d2282f30e746694019830605e40de4001800242ac021805d01a22f8c00090ab007e01740198fb90031111622b80548033000402e80d123aa017445e8f03000242ac021803f12a2033c74980c901a200cc57a9175003211148cc92971b76221c233851f1131111602e88bd1e0600048558043007e25440678e93019200cc57a91750bca119c8f19169088a3a74125875f0899119e2188467085922f600090ab008601740688d9891334034181488f92e21d54672488182aa11f23d4c1a5030a47423cac14f23d914ce2fc847887170d0c0208fac823f3b2c04e4055a2be223c44c827b117d0106079896a8003000419f804100aa017400c900922ea03543d985331d79016e71081188003010401a805515ea016c01f800104c6017406680d520123c0c8ba8ebd1ed62b7408f81191aba00fc7b58ff11101047e17485df1479010600082fd00aa017405f80d500821ea41e2900922ea357478186770716263419f834721023aa459e920905aa179446e847f1dba27348b48ed507ee25443ca8f5508ca047c7f58e95219243a47d9825d120a240c4508a17117a27ba4e6cedd201235741c582fd114a273453dc44f143d))) (q (q (ReplayFast.packedGroup 6 0x22d615d8b9a836b17dc8c1407780ee06d42a988b493270fac4c9495393fe254c5124f95a21629826a5c7591a953cce0f5804d0045390e87490c8996b15ac7994c27834a1e8c65a41e583ca309a235c04108d502de05b8e969c77194c7ca45618a2215847218e3a9f1f2dac6444cd196d63172515ccd1217a28aa668ca172406284a560d07d158132ae8a28f091f1d11ae65590c1109d01e6235807895cf1de46674acb809e095a560cacb15ce1e1c5604ccf999e334265bccb70859439687280daa2c726ac51a8283141128ae487849d146525ce777897292132424515515f867e37bc72b92aaa28b269c5028a31228a242a872d0e501ad45263d78faa855b06f402082aca28b15b434e4a2b921628ac2488a12a27b1ebc06b5133848a095288fcaa906e5346e1cd83931a350f8600d83e119212bbe36b8aee96272c4c45250b184063e9a427c84f216136ae20c84051b5543d60b98112a1c3105467a4fb39cca45aa66dccdb0665120e2418fb29533133426884d31531388e6308d259a4a31ca6afcec506652b5e79d8950949b19fc02f4a2f803625e4124493b8bda17ac52644839c46357c2418a2e8a17142c56b89271282123c49d50d39cfe434a83dd07b099542f624d84a71215421e4fd8e6514253f36263913b1f9941466d484071b5d403666988a49e43158c8874ce38a924ab481a487792ae259c18c895890eb18ac8a2448b90ee21d2242c29d19c5045e08d8efd022e45f2240c485090228cc2458a2a9c9f06cc7904be78a022f9a137d04504dd142e727850a855b01dc15649999efe40323cac01f0f290c162aa8304864702644cc41e586460792813c12d25391fb67bf87eca04b11fc66a501583de4382807c1ed236d0f7e0db83de9a5707b46954bf38bea2fca804c01f259120b62fc882c9f93034c9544fc783d644ca7ddc05323511fe633c87f88f031e045b54fad83d646427d0c0c922c93c860d38f2097cf07b45f347e5834a1f92482c67125d513c627889051f5912162428a228bab17547e44f3b835e06dc80a4e33805238ca6a7cd4f036e3f1a088c111021e008a768c13918690a9e15482a701ee3b42792c673095e4ad2749c203203139163e28e1e9617127458549ad8c9e26b221ac423086935be50a8837051a27ea547c0410549142e2858a8e957322844ef89fb1346372450a47f583561fd20a4c14900f9242655c8483093a2422342cd6f0d0a3672703d28506652e6e708863d17353766404849d1081100e68684031bb1338e7038022975b3cec19949c595fa27125d4c2050f992b463e68218938b044c19980ed2451013e027899b845a00023d6c7ad04e206c495c498182fa05cc74949399dee3eba45ec011210d213e1a082a48c4f055423e45af847e14121dbc04322fd0cee2c885af03e509be3ab8bc70fcd01ce0218846809f01cc0278ac707b101ce0278c5d009e3184039826e82df0d044c0404f8676156402780db1f2242f48d5824f04a202640d2851d12721d6c7b485e50bce177c74e8537191247544a588bf0fe6482c8048ed10ad20edc23f816f16d644f43d7416f90da3bdc0b7461d934627ec1418a1482df22f4427404f8676013c12892af07b201ce19d851d0eb609347b482511f564abc2ac8563065a18c430e862717b63a5429d91491e0a0b944a889c4809f0cec0278e9d00e602641ec83410ef22b42039c04f06764abc1ec404f867614743ad8073049e3da40698b53009e0154932874f08aa41b2027c33b0a3a1d6c1278f6904de069406980cb009e02642ef85e516a6158c2ac82e50a6e266c887816f1389266e03f899a80e709bc2ef85e7067614743ad92af1752453c4da8e950a4617dc0394ba984de0cec7d589510a3a4abc2b181a50ab20b9429b910f1f422d4c06b901103ba15e44e2cf0b200109be2ef85e70bca069428e875b067614a43d1826f00fe093c04c8f6919c6266e03385ad1ca203c4812426f8bbe179c95782531d2a338c2bc826f2021254e14189a4928f19cc782491185062d7247ac9c514ad21be488891710de24a46e488f4905f3b8c808468186da412a19dc68118c21a0449c833b049a0b9c644836d0ffa20bc2f3916323f243d2417c24d19120db431884e521e91a0619d85e70bbe1a0419f832d117d1a062ef85e7105e1a0456388be8d030cec2f28e610bbe179c1268fbb0a3a1d5c30286310c3a0f3c54684e9035a46d45ed853b19c61f3c10d8c410b1a00c40fa8c670d021ada417c33b049a3eec408481d915a1ffc142888c8eb708a475a46cf905e254c4cd8285103912f627184e1003206f45368662889b42945d6433b85aa14743678939045211342f285e70bbe0b9c6308c89067641442b3433b8a3a43e43ab8fa70fda02dc813837f0fd62ea419d823d001a04643ad84bd1a291136367893904521d5c16a86050ac6251c7548f250bca1fac6308c43233e32242c6805f10223e9c80780311c8a11324a3c6cf128e0b9c63090f98ffa43d622b882a928f08a42b186050d9e14743ab83451f4e17942ef82e70a6e447c3f58c6118863224905858d016e0dfc86e9079067610dc4a380311c8a11344ba46cf8d9e3fac36785df079e19dc28e853b1d6a453c7f98ea922be0f247c58767158e2f6c4da85f709d206ac1e1904900e51b3e1e786cf0cee177c7b990518a96252c12981ad15a2) (ReplayFast.packedGroup 6 0x14dc29c814902d207b4002854b0fba1e947fa40058cee0f142918e25019a03441ae86bf0646091c8108005000e2fdc32284151655091e000805300a207741ae83231c4a07b433b83d30f32091c11f87dd0f423fd21e9c31508fe0e2c71080411ece189c30984c9064a116c2d584470c8a34046cb925313f6199449d86110ed61b9434588b7118a0f4c463468b85b2277a322c8c11185111e849891d088e1912309c62f08b74b2c8b4923108b6254c42e445b938621fa191c1ed0cee3fc46a284b91d7d05a60f68d630b9a25447fa81b90b3616dc28741498cee47541e28523000214e47b780d1045a014c10d80bf04ae094c318903523fe2b5c0a48169204200145bf914d169d05a60008051045a0d748ea80cd078a08ac7b480d104ae156429c86770a46094c31888550ace151c69980531ede40d48ff8ad70292116c1d3831508fe0774716861318a2006409e87d3099221bc19180ff0d1605a45228a91119a37244e4468b9172168e2278a5288b707740d781b9026a3ea47168f6725d245a443341498002475406882570a7219dc1e2852304a618c481a8f6f045a05248108005072a2f7a0a4c00123aa034412b86770a720f1429182530c62159c2a38855074e47fc81a822b1ed20334116835d03ba01440298e2d0c2626440a4900b0b46116c7f889c50645116e264818908b6191609c88a48c2712b48f18880829303340ee800101a2095c33b83c50a46094c31891ff1ed20d744c881491c4245a43e1414982921e62042c0290d1602120b4c669038a05a430986a50c8a3d6452747c3a5d2254a0a4c149203d1ef61cd92748f73159429d85270ce2198c30a85e88f0719448d94763865a26f23a8c51d221d197e2949210897b12b41ee882309d219548514281868a0cfc140444da5a640da1f4c0431f5d0a06409828087cf3e9c2bc922e864712b49748cb685ff3d0c22640d9809e0bfc06c80db1f220c8c04c80370a7214dc1148b0100be3bdc57e825507ce1d42191c0db030a392c02f8ef724a23e3a06cc2ff01b2096c04c848881b30bfc2c580d903aa06247f790e481b30bfc77b805f1602162c2f385df0452095c8ad865722fe0364191919709660c9c51c891a81b30bfc2c58fab1dee177c58085e70452095c8ad917f12a243ac2a787eb0a6e396c6f7853907d212f497f80d91f9a3354556458b830a12221f3c0af24620f9c4cc446ba2c222ac0e58a0487e70cac12d4305897218ea17fc04f05fe06942f385390a6e3dac1728fe304520b54895825b013209546aa846b060a3e441f98751129a45a42168d7487e708f43bc8c80860b179c2ef81a505aa0f1c7d3830507623a5403b865e860b0f1c06980cb013206945a083050aea246c83d8cd708620fcc3c1446b8132179c2ef82e50a7214dc7f182ff045207748ba91d509d2032c2359231047a1f242c58657189616a4554837e88d7179c2ef846b0ea2450c03b47518bce069439e8e950cbf32742a990668b17086c918823d0ef2312c68a8c6918822dbc6e845619b36369c67a8da51cfa14fc2b044bd84ae4bfc121823d245615ec8ad43e984ae3eac88d81d51e724a4c25e42ff85fe2d4c02782ff064e0cc41f480db1f5637fc18a822905aa43ac12b8323078e3e9c29b853905ca177c2f392c50f4e11fc48d854f0762006c2c582a512e2197c81d432384ae0c9c7d581dd210212f406b42ff9fc60fa41ec8fab04ae0bfc0ea8f3925260c8c25ed07d22263a5217fc3e907b2095c8ff831506664bfc17f823d048a036c1ec822905aa14dc2ef8e950fd615a472d857b0b5203641e8913b10da3c64285903b210e221c8d68f570aba458a1f4c24b01320c5416a84bd1fc60b941f483270ea21d8c72c8783a2d235d23b1c6010a1635d41b290868ea310c42168e5919b50fa62f385df05ca14e429b8fe3097a092c128809901220c5411482d522360fa47b4875118c243c44a94751886212cc23f89b91cf2421a1f4c24b1ed2094404c831501a623743a883e90f721e0c22987be87d30f1c3d192c50f4e15d423f84c3076216a481d83e90cbe31723a8c3c704963da418a843108fe34741d8903b18ba197c5a0814505061ed232fd0ab14c912f6114824b1ed202640488097062a0b540ee91751fc614dc29c82e50bbe179c8ea84e9019611fc235865f06661e5430084c9085a32dc1e88751097a1e743c787c30f7a2de43da47518c02026403f85690cae0c4c09e875111f21d8c8b18a090d3a28d247cc1c50382227a3b1c16b0d421a8c39086e91d661d8c501465f83ba1d3c7aa8d1d0ad2430432f916913fe254c51288f911493f7e3328fde87d70fac264517583ba02c41e280de9387294453e828313853a0678c852d8a5a3a028b0c1cd03a6227a5d6c24b17590c16065866323420c147e750e38cae49da44aca65112a42ae78590e2a077281c7328a309b63242c08288aa92e3095c830885d12e227ec4818a15114227bc8b08105207529ae21881770f3a42aa4ebc9d714d51836305860d1b6136be6d686091b5d1df63be9162a2d707548724f959f2a2a9a878c45508a243c28b2cd5d04ca14748a78feb0fba26d28aaca25144e157450651459e1227ea51cc9b9147137ce32886570c690ff61fe840f1be5442e8aa8c4ea1d317dc3398634a17b355c30b8e2ca0fb02ac93344bd9a3a12f248bc289122d)) (q (ReplayFast.packedGroup 6 0x2ab40288041003200740008005045608b480c80e31f4e284c04680c71ad60c5435f40c79486232a046c9af05b22242043c0871d1a295a043c1d3188901462ac8041003a00047f18005045601441e38fa715710146000822b045a406402080051559010600e80010a7214dc002822d078e01441d68041206a152404692ac8083007402080d104ad0146020801d01a2095c0208001000a00741e380d10a723f8c0288053010e031c8fd88552512094c1c08f3b18a21f7c97a40c7810e01040008005003a034429c8537045a02341298f210c5a4b2a046cfe3018d021e0008fe3000a021c04680c7834a0cc4177408d810e001400e83c70cc24a241c080cd008203440d9807d000206e47dd9251011a264c261827b161d023600e80d10002014489480c723ad021e002801d078e19849448381036601040688001045a47ec7b98fbb24a246fc81040418002007406885390a6e08b40f6804120c60214807854b074e1984956408597ee2d24582404183da00041158005003a0f1c00c85390a6e0144029822d011a010404287d7259502160f683c70aea15c43288fa701a2000442a8cb319aa1afc0428d450995021642a885d19aa40942c685691fc6086c05f815b064a062448d803100c202148b18087250216747ce8cd9194e0f6a043c46b24a615747ab9000808300040298051045614dc29c801d000a0f1c04681ed01aa034411681ff0f220e0493187a7056a335402081230f02189c8bb86be808349f426381551e89006600e80d1000214e429b822b00a2014c11680e30082006404380dd011b197c04681fe81bb021c0f69093201e17241d385b925961e9a043caff20c60e545e0401980820074068800100a208b400c8aff072a2f0432f8bbc803300740688257010e0374020801d01c6033406880010a720014029822d10aa40d48fd928913aa094c1c08f3b0032212a06ec01d01c6000429c80d10cb6498c944903504ad021e020801d01c6000411685370a7203447f18005010e196c931928904ae03746714087810e424c66583ad1a3a06943d34087a4160eb4129863113a9010600e8001045a14dc29c80d100a2086c05f8087008245fc93182470bc20a8c12b920b117d0a8e57f8b4b229a2dea123c01d008247d49318381010e038c000822b1f4e08b40688fe3000a0144029821b017e40842f48671054623d412991ff062a3cec62887df02aa131c2858fb3048d0a8e69a8cb91ad239847d14041810e0074000822d01a2086c05f804083ff07b4944879100f6155477091070576008c3ee85fb05460fba043c0870002001410d8e0f0eb1021e0f6801d01c60e94000822d0a6e14e40688051017e2d2c658802b03fe45fc93191f50f4e350c0438d49056b0e9c80741ff800208b46a040e3803a00141e340419a8235cc28d8fa319890076000822d0456010485d9297003a3dbc7f1800512a223fc6dd40dd8e1e0ad2020c0011fc6001406e82ef000201fc115800501ba01042ed80e300ce178400e8f6f0a723f8c29b805100a607fc4b583c10b720d8c3e791b90b6e095431791c904f6378a1e0c07f00ce000402880530436170c8df92cd0b363da47db824f00462eb47d0877921a6370c2018d4a83ff000403f800501ba01042ed80e300ce178406780c91fc614dc02887e90b7e2f9c4a5825506661ebc2ff92b681c7033c06480011fc601440298e5100be349c8f8801f0b7e109c1a2865907da364486a8bd70efa2e3a020c0dd003a3dbc00085390a6e0014115822d0782033c064807f0002086c0208e4d1c96349c0718ac50016301c5e18bb3006207fa020c3c1012201fc033804088b7107c3ac4041862a00047f180cf019201fc028805305de1ebc128824b201201047b48795215e0ccc33890d708fe225465543c18122069406780c900fe0004028821b0f3240245f18e21008245a46f28d4d0a3207cc35b873f0b66406c2c78db281bb0324766401d800214e47f18537045601440298fa70162037403f80cf003a176c22d801b003e402464883811d9a007c05883c10b3216e4283801f0f4a34ac5d6825488b7037400080510f5e02c476680011fc6001417743ed80fe019c0c28b1e803b0004116902100390bbe0d28315028a1ed43db87bf0f821e3c14192b2803b00041168fe30a6e03741f6861300a60144067845b0046142429c92cb24fa474c177838124c617a4338801d0f0211c4738401d834a143428481ed087e06bc18986a503162ed400e46a586660692309c1ef0f32116e96591c487db0004058805101ba033c00d807f2012014c29c801f07da474c927838087db196c3ea907081bb02c4000822d182642ec86680dd03aa116c30992cb0002116c00f91d307021a941f6924e83ff0ac40ff46a58a7214dc17787eb1dc2152412b4613803e14e42ed85e10c260bbc2cb91b90fd5184e00f90830ae9116e000822d000a3f8c29c80b101ba06fc15a8799070a433429b8613000208b400285371fc614e405880dd037e0ad43cc845b00021e6405880dd03aa3f8c322c2572256090c1994613a21e0d8c965445b870a43343d2856725963c8215ac2b521d6156422d87c0856b0ad43ed445b834a0c540a284478ada3a7a1e9c75900150c8e3ac8d34848f1d646a341699a6a36246c6814988321d62003caff073a2f22002d1d5078a3dbc000822d0456) (ReplayFast.packedGroup 6 0x30b2239c5150e8a1c6a001c6b90d36000c0ad8bcc836706cc23940dd8016037214dc1ed05350a8e0e582a28b4b0d0495b43e180220f82286c6590b4913ae28684ea8f8f002c3e348fb8ce623ea4e1c15325e526fe10b850303d613e4722821087bf05ec0058fca861b0c5418641b983720f7a05cc575017125ae28f896a937b153472d49b5806e3b9a4d7c3451569264e23f8c8e84eb0d1c13a493d8682385a239c1a708e51fe60f687f88677146419d45a58b4a24f2244c00b091113ae28184ea92e314a4523494d834a3daa3c8c51f0f21250e1b19196927716fc8cb492b83ba244e256919491f717d44df48f584b6237636c825291b3036417446d9800a1b6412780da8db3152c36c8f72919b013c96546d9849e233446c85650a9607b436c914e91b3159412788cd0a9607b446c86d98ce21f742f480050db123662b2824f0a9607b400092af0ce2443c3ee8bdb0a5226d42fa852305764a223eac7591a750a7e3ea896684170a7c287820b05512336002854b03da276430a8621049e4abc5ed8362918b02bc4cc48c18a8a15ea44ac0af0f91222e190860290c72c0480a4849909219b43348a90909329643328a5a8f1f0fec44546df8862209231bc25b24f2095a306d03d08c6141c90e83f717723d9a305c0d10b5917461d58f408a7b417c71788948287050c61b437d843600020a1cd231a3200046748cfb045633ac00486b11c3600143ab8b3f00860edc8fa8f6f0a52211c68f83a5195a01940a1839506fa34b429e851d0ea2159a2dac54908c62f74896801b07ee21e427e8625206908ce8538233078619547a545ad908e2f3401e803f02ed15860fc8ac5208a0114024817689d717448614497836e0b3c92f448b9b2618346d743d38736331a0ddc5730f1d06b67bc87830f4d045682c905d10c5002e0dd800b00fe16b408a8653035a404c27490b9045a303456041bb822a002c32e8ff4801701fc00585ad022a06e432e90b9181a10fc0dd8ac0801701fc2d6811506c2002c01883d3174a2e2c5cf841920a6164435b8abd0e7e2e8c2da82510c162e3a1e9c3d3030a045432c86610ca6197419f825121310f4e08a83d3068a0cfc408809917ae194c32c86371b210f4e32981150cb218dc03f800b06c20d1419f84eb07a6122c4eb8099094e23da245c3d307360cfc1a2836100fe002c32981150cb218dc2758343092e127404c848b122623ec48f8dc912850f4e1b0807f081a0f4a275c82b1092125e24b849b0eb10d8610d80010dbd04562f28361000a04545668343067e0b5a1b0c115068a0cfc1b08767158d0d860008115822a109432c81b3084e11e40d6865309d206e432e843f0b7e06ec2418ae0837700141c083cf17c504562f28ac503f206ec0c3822f006e045400288bc83771ea433081bb006e13ac84580d100ae22f40218e371c96064c1e483c306c240aa275c4eb0f522ffc1cd839118062fbc29085490ac240d2275c1ad0ca613ac46c48bb9f8a0b4c04b8faa87eb2bbc1fa40e3815e038a45bd1451425229e07690f483fb16840fe489580524192448d0cf11c5221e33c82e325051dbe786876e844b072c3368225054522063388a3a90ff27ec481831713dd21be175906090cf14ac159484d82661a02411c5471c59204e11580009003107472086808fb7118c15d47d591c60c744ac47c39fa246923e0c5ed06363a823dfc9b9003621e23dcc28d1e22192a3dbc9ed1f7e280a3c7c5f31ea10a6e3e2891a8327064c198829b0f1e1ed60d286710a6e14e47b54795800a43f23c7c51f0536064c19881a50ce214dc2b087a30c721e3c03f818704aa019c2db478f8ce20a6c198851f034a064c29b87a30c72158433f878f1d9e0bc412c85b7048220445cb478f83aa0cba14dc193066206942b1829b0ac316e43f5432f800a439214dc04f066215940c9829b0a6e309a14dc3310c4a158c2b281a51e8d064e33f819301320a6c2b2804f049e0cbc86483cf1d6a09cc3b38b970f710a6e198819301320a6c2b0851f034a19fc2dc878f0fae1f14879916c8f1f06941e785db0a3e1e9c294805d1911158603f910d1c7512fe327927a85370a6c19882548537064c198863b030e39b46a880990cfe0aec7528605079e1584140c84d08aa20020c9c3310326147412d419383260cc425f85bf1aa2229c0278ff6832719fc14d804f032643241e787b905022e5a0c9c331034a0a6c2b187dd009e19c40ea85e90ce2069431586150f4a064c0d98bda831b06cc0c643f19ef60fc23c0cd1b235d1df626884cf15011d8631985f30be21faa37bc6f706cd1c3e6d590508db34abc06c46bf8052410c72346a587f63b542464691867e031c713464382ae180474781bc824737bc09180008c270db457741fd9bd6330a085c4fd09f207f408545b19cb23fe47d8456ba2163182235cd8919de32e46bd87611b19100e7bb92e487e7061c2d843ef88764b0433183ed88ca24aa1edc3770d221c2478343c184563e9a1a8c1f91f4d0ad61bb8f0685470a2416e8350848f15ac6b641ff864a3cb20aac00101b5038e00080de81bb061c24440d58196393c93840cd8cfe3f92063c1db0cf20d6c01a8fe3006e0b8c8af804f067e395c00788ba811b013c1f940518846408a020d1b90db10076735895a800b001402080011fc627ea00cc2830c861622002c0050082))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70422091e114923cdc04588b9038205b40b58505028224ac52a4441800e1a84390844f14a617343ce8c9108820f447f384b68cc3256c00381c5063a17ec0578f7f0512232c16e90850dde1a9c227816b150a04f46a9401d8cba1a3400285fb015e43f432988490d1e00744fd43a98cba1a3400285fb015e43f4329884913f64b44347801d838a1d7439d86f10039021e003865d0d1a00142fd80af21fa194c424825d2102021c347866109be1cec378801d14b222e41d48f37047a196c3288271117e1e2a1d4c4df0e661d1c35187310db621fc52485ed027e1f0437082f323c2384c76383a90472455c80d401d863a00741a6468d8d1a296a330c68f0ca6198424f868c8ca7194c473468f947e2612346ca9105122622330cd2f14ad197632e866113f519f62e68fbc8cc3256c1448a148cbb2d4c4028ea50bf646f42f2865d0aee29a4432465d800e0cb437991bd1d2a1d8c3b291a5208a49ba329c917125117ee2fd90ec8c3b001c2ef8e430e8917ee30e81db1fc249fa2afc8a10a0b041450643eb87c20fac21f44b788be2952252c44f1509111633885bf000e17342f4800501b110165c283c10f5e00e401143c180220a742e943b588aa29421d7cf2b1ec10d861cd875486bf24ec2df85f50be22142053c3ab014d0d0e1a188e0868b27ec50a8a0b0e7220da1a1c00710ba374c9814341882610540a1433f83620ebc23e42b1800e147c91a862b05610c2e3de8de9072237d217ecf0313321d9a0a4c41d24a23cca08ac115102630c208accf11862045411682fd1a1104566848c3119e20c2c17e85290a720d5c6788c31067e0524689825504b644ac1af83410aaa342c1c981148683069428782490bf628ba185cfa71ede34220a4c00702920c2c6788d0d1862147400291650fee0f241788fa7022905260a48d0c867f00146184149861633c40a48d0b18620cfc7548341079220141e0811486831b640688252867f0c2c1e383cf074a02fc36c80d119da328482f802b0d1d05266188149040f00141e74149867e15247548149222e434a0a4cd11061633c40d283c9100a04541d6821b1f16081c673814924721012185cc31061634441ce83911942342c686833f81a2412413791e9079d0c2e003830b0c0a18ac30d862502862f6c8b28ce70fca086c018858d23e50c4689683ad095e0f1a185c30b1a220e448238d0a86170c2c8238f6c8617001c61880050b590526673814902850ac642a8822848702bc11e82710da2080c04b80011bdd08ee11e8e1f04e2081432b8f75224a0c420c6c32721d105be430885f0aba215a0a9c23d061606c43b7408b800e194432d88bf02dd019e32b808b0622054c0a78525034a008c0bf88c100cd05fe102850482df1de418a8066811708f4122916c810b001c0b783ad0ca2196c45f857911320c540428811011640cc42e408b82de02142bc808a810b06340b780850ae214943288315034a0f1429c8d4502fd06360b78085205105be00386510cb622fc2bc889902de20446308e7d04de4c0a0b7c16f053e15e40028c6122ea11144dd416f800e15e4328865b117e06340b785250cae1de418a912b045e318440885391e9e25e47998c88831b226418a8005102244ac897930282df001c11685790bca03644088c60810b001c2bc83b102de08b42f280d9010905be00386510cb622fc18a825b000e1de418a86510cb622fc12a82430bca0ed41d881a5162e063446c809701a612243cf8fdb1e0606f40b7878f08ce261a0c6c007062a15e4328865b117e095458b808b876202164088c5c80cf149412a9133047a15ea005c50b1132376a003c0670116002c0038341068a2be41ca80851725022e03389c8810b4184129400b80162774033c07f0949002e042800716ea0d141a090611726019c0058af9005601940c6815b01161a3435c8361096d06365c78341067e21fa033cb8f06820cfc43f818d00fe019a042c0850462001c34f8066810b08c4003800b04a5001e11d855f000e019c03f89dc800f157c11d806700fe27141ca8ac506860d1419f80850a3a197432988210562001c83a8bc08cbb01fc02780848ca7019c03f89c5010a0e541ce865d0ca644e45d890551fea0f3a329c51d0ca641d45db46538a3a19843298343109e006c8be90750b6102161a08345226202122afc23b0abe019c03f867d2479157e11d8b23168a10543aa44b780422d1211dc00b13ae2be40158b4506c2146c0fa86b90d1a08ec5d1824d16ea19f47d184b70386157a33ec39d072a2e7c5c98631208d157e4eb823b174609345ba800b15f22d1428d8361005607d435c868d096e056c8488b8b062a0d0419f83330abe2674027862d02d108ee4eb8b450a360d840058af9005607d435a874301fe0d041a2833f073e08ec5ba906117261afc80e867c8477146c01581f50d721bec3b8839f0d6a1d0c34686b10d823e8c11d84b693bb271419f83450229275e00589c9938a0d1419f8810938b0014957455f86820cfc74844a58016019a11dc1c3073e157c11c823b096e454425286651dda3f647ff499d958a0ac41a18345067e26744ee801913d118362958a3c880b344468784050eb106061d58e7e824f06040388463207a183490e850714d5049609381248f7f118c89687be8e8b198c7818d5d0c051c6e15290df1e9a03cc5b246598002) (ReplayFast.packedGroup 6 0x2a5c2538a6e848f38ac496416d839605b42af8a27048e28621d7c007068e02bc1f7800121fa261c46a88cf119a02bc00090fd05123c4c376874d075e115c49a43af91a60ebc784493585ba0a241128e2b03f23e9c54a48d587de257a467c8d508ae2a9a466c1d30396234a438c871196a233a291c523114920be483831713e10fbe4d285c707dd148e16c89e287df00144d28523015e001c1a381450a7208a43e48507119a0fbc47a882f06664b2c79a482f815e3f1c41743ef919a02bc29c87c90b9208a410287af21fe01fc5d6823b144a0fbc45248cd815e14e43e48507040a15fc1d488cd0f5e2eb488e8254919b37bc6af88f4916733540054523934a001c1a380050a460b943dfc5e511b11db63d787992101148e057923101da09c21d7c8b311ad04962ac83ae81c7179406c4007934a001c0ed88a5015e3f8c33c91991cf6038c000835b05aa035c18a807f1ec62d4c902825104963b8c7b489bf1c2201240928eeb07df241c51389f122aa3f7c506413b8cca1db2092c07f00020f1c4a88125232a11fc1f781c1027605b21f7c935126e24842ae8c8a80a7016c01a803701ad001e0a289b7114a001c22b8a60800f4754528867703ba02bc45283c5089e148c52f85cd00a6017c5ae844307de001c2b992351199110e057853506da48c45c4823d109241e2003c5cd12a247940968131000e1ebc48e40538b9a0f1433b81dd015e026489b90fd016600048b78053088608fc56b4007800e1efa305c0070c15236600388d8824f001c093471b800e1c6a2dac0070b69261600390a080b7001c02d41ad800e06b22d6c0070b590fce00383f29303001c4c043ed800e0fb206ac00701a91f0e00387c28083001c0204643800e190a06cc00701b1162e003858a8ea3001c3a841fd800e07f23afc0070ebd1136003844c87cf001c1f34979800e45924b5c0072179252e00392d89253001c5474917800e447a156c007055923e60038f2091cf001c75348cb800e26d221ac007086905d600381749183001c6e940ef800e03ba3f0c0070fc122fe0038dde912b001c6e74177800e05da43cc0071ebd219600389cc90c3001c45f485f800e25aa42bc00725611ace00386b29093001c5544791800e1e422dbc0070b6d211e00389b89047001c9744551800e1542410c00723c5203600391b88733001c1cc4805800e46d2221c0070885136600384d88fdf001c68e47d3800e3f223dec00725a91ece0038f708f4f001c93845d7800e175a3d0c0071fcd1dbe003910e8ecb001c4c84763800e397a26ac00709a91d16003880c8e87001c5ab473d800e3ed205ec00701791ce6003894a8dd7001c77d46e7800e21e236ac00716d11b460038f828d7f001c7c04597800e165a350c0071c091a7e0038bda87b3001c1ec45a1800e1682347c0071ecd1a3600387b28d17001c74a4663800e1e9a32ec0071c59194e00387a08bf7001c713456f800e3882278c0070cc506f600381bc869b3ef41ee91668297001c1a6851f03da16dc2f085370fd6165c2cc859b0b3a4b3c833916d0e7a092c4bc91db034e06bc0a5822f1fc2380c165904b0432003422290971d4d11162628e01130e31f21d4c00704da20321a6c51f1de614ea198c4f10ade3bc4552849f1545072624f81c70eba3a248f040c583920312153c2a71dd10bd61158c88856f461464442af800e19dc96e42959d2e0f1a0a7c3311aa104a600783a8823b0c9400ec23d04a9002e00585fb0b8e1a32005c11d1142194c4fd82f50d1a194c15788490bf600740e582d9069a1bac37386d50db6053c0058231120627bc7b08a1681db0014967400b8bf6007434682d90ca60abc42481cb05ea0d3437586d5029e496416c868d0ca60abc42481cb05ea0d3437586d50bf63da400e8205029e3dfc04b80910f5e03b42fd8ee31e1e15cc73f82d91092072c1a686eb0daa3da40fc81290cae02bc7bf8333052a07740699103244e002a14ac007037a1e7450740ed85b21a3432982af1092072c17a834d0dd61b542fd8f6903f204a400e814f01da0ccc08a89031b0e157a0a7cf7f047a3cdc7b4865703f2081415b829506261f4c0a787af1bdd0bd63468653003a17ec18a823b10fd0ae637586e70daa1b6c17a82b8855f047415786530bf60074346865d10fe240c50a88a113f627bc47c866d0d160d3437586d50d1e07e40948a0f0afe11142af805f141a050c2078eee8d1f194c4fd82af11421a2c47c8a150cda0d3437386db0bf6007432e89ef1ed248c411886d90ca2195c7988a11003a17ec2bf91970ee611fc2af8eee823b04744ef468d8ca635ba1d7c7330d461cc436d83af23c11986757825a8cbb0c9c11d457f8b7a16e444a438b838a22e208ec01d0bf60b94101811d071615fa329c01d1fc60074173857e847702bc7bf823a871702bc7bf8f9b04060e2c11f92310f324b3a2e3c0af0f2916be34589fa8aff22846b7835d08ae284a282c84704a512de02f84418a7235121d4c01b0b5d022e5d487ee810f127c78b401d803a256c41b828b14290076003865d0bf602bc002801d0cf246640ed8e5724120b542ef83d906b6438c5ed86630ad23d8c125827103f238444c68c8b142a27bc50b89df141e15fc2e3401d800a17ec057865d1efe43f4329868d010e01fc04b8091075211fc00e8e8303ba45d433b86611172)) (q (ReplayFast.packedGroup 6 0x2fd40388d8317d1087e0f180c900520de45728b6309b6266c5b98bcb17d6087c8fa875907222fe21bcc127019212a41ea87290062386c1bc8ac316aa47d45a841e3824e033c0f18b110832101c288c03115e10ef60678511019200a41de451183c6001455d43d58a2e0f52254c39b09510ef60688ac9077a002a203c1270a2e078c0148b1516220f561cd86f709510ef6571839b15c909be56a83ab0a5201e43b140cf819e03241378ad915aa0e5e1d5865f00f20f1c27184d484df00a4572839300162b22067c0c90c1603240f18029024e2c540678aed005e107c0fb8b0702ef05dc55d41f786f21bfc84740cf83c62bc40f18abb03c6049c20980cf161a00a458a851103ee1bd437c8e1b0e7e0de42d985b5160d07de0f181270062104c0148b150192423c5838177a3ea2c0a067c03103c600a458a8127080e0f52064c1270192105c59a81e3161203241cb8127080242e45fe40c9872e049c0148c050a22078c5848b59006203241b386fd0d7607da064c0cf17fa03242d68ada81930e4c5f8903d0a1214042318e8b077a02c44bf817701922b6a067c03107a903261c98bf100e209bc06480cf00021a3c3cc4397824e00a46028c01072e0e6c25483a18e5a1be47e98b5883c7078c0938029180a2d64209802b0a220e7c1b388cd0df9078e09387f100560e7c75c85430cde049c3f88511073e097c0f183a111aa2cc40158511073e0d9c37e86bb04be2b645f08035000a01645aa88dd8436008246ac4cf08c61c7453c83ab08462cb21d0c02b0a220e7c1b386f90e5a0e8437e86bb1c922d7a0f1c1270fe219bc0158511073e0d9c37c872d07421bf435d81e316be049c3f8866f11aa1824288839f04be23740058b9491bb1924267819d0346190426684630e3a29e454384e309760f144928a8910b246044c1800b0c921a747f083b491ab00ac288839f06ce1bf435d81e30df21cb41d084cf099a23545af846314f22a2c25c8a8691ab00ac288839f06ce1bf435d81e304be2d52469c4d309a229dc53783ab23c911ce26984cd15320f7454a43d588e60f52466c6bb1c91150e0058b9c881f13442668a82872f103c093406580ca134c26783972382150a3f8c029024e145c209825f17f21d465f591f515c90e861d084a88e3b134c26784d114e229cc1ee8a6e8e0b002c5cc4543899e13341cb83d686ab04e438e845880d31be40b1854280530d54093866f009e00a4584851704be2fc42a4851d00d1097e1ca837b0dfe27e2014c0290a3a013c034c56709a213343388d790bd21f740d2875722421fc2014c02900161524034839515b214fc5f0406986aa097c2a4854b1aba2c1c57b821b00d1097e1aa80290a3a097c02787050a524b2c3a885668e0b0d54581406980d21c1435d802115e1097e0f681eb028a2bdc12f8af291732c241ce8c008cdf104c093453d8446391a014c53d06aa00a409345b58b1a0572014cb4715f600a41ca8b9517320f241d58b9080531464014866f17422adc5cc86b10d72386c37d837b06ce2e541fd84070b6a2e72337c4190ea914f61aa81270db202fc57d8b7711ba2d1c29e8b950a922adc35c86fb0cde2e843188f728a7b134c1ca853c86ab0d545cc88b901a22b2245cc355168e09445cc824f16ee0f3c55b851d0d62386c0348b9520923c9481a435584a2093c26884cd06aa013c45c8b8316b22f1455b82230d62386c0348bf10a9241bc8248ee3119a20ac1788818919b09447928f729173013c12883cf07923aa477188290e7319dc6bc43558e72094412784d3099e133402783551172233452e8a9d051203dc4c548cd899a093c39c88b904a20f1c79280f71fd522e6128804f06aa0344771917501ee25f239cc00515b51c4e1e3918709c2175a093cae91812049c60b8bed0a7f00141e78ff3045a498c7fa4127824e2d9a1bcc3932385049e574812716320e7c29f412780663024068875706f22fec038826f0a7e0e6c60a8d07024e050c6078ab708121ac438980e68a7f002c5d343798066302406884d3099e14fc1c983790e0a1aec010821b00b22fb2286c6550a1a0b3a1dac4cd14ae134452984cf14aa22e433b84bd076912168fb82d685433b8c1208fc71f4d0a56259829481ef0014027822f04a2024404c809706aa3e9407b86d90d0214ac0d2851d119e3c3c47c8219206a01241508f911f9e233433b893d0ef10a863d38c8881ef14ac0d2804f0db2001428e902f05421e7c10485cf0f9e143c3f991f700461ce432e854915fa121472980f7228219dc194847d0889233e965854506c62152466c00518f91f467c987d10f5d224e4ff8a0d144e288441d91551bb921c6610855f801631721e8c3d108bd0fbe027825a875f0b54765416d89aa0dfa003c16d1126115c00342db825a1eba003c9cf000e0d1c1f7816d20da235444982dd13a20b6c376874d0cee425c71589ca82db05b41f7800111aa001c0a283af0af245d47d38ee303f2229416e855f154e089614482248abf02bc00090fd114a0b7412086d91e6a157c23f827b0bea14ac4a1455f868e0cdc732828913ed0ebe46a8007144a229433682a30dda1d347158a18848f11fc4a3416d815e0fbc00090fd11aa001c1d79175210201fc5128347130e0a240b688d711861574438416d851219b41a3898705ba0a8c37786ed0d4e1d34123816d1c56) (ReplayFast.packedGroup 6 0xe7c0738b3d076a002c03484d10efa2a140ae81231245058e59e83b50016133c0d186410dae0de44638a4110b20b647f6416180ca039c01d80290ea215247b983bd128e1d5a082c06902090196034816100ca041620a840d16750196067816102ea04141bd8e1b0dea01a47e98065163904160b0817500d2033c26784cd17ea2cc4082816309561cb437c8fd316a905860738167095e12b423f8069019e05841ca800b02de1054592416f819e0e54005802b005216ac324864703ee29fc2c18a7c82c3039c0b384af095a01a40ae803b08fe033c01485ab0c8e134c0ce81a30c822cc4082819717f20e7c005892114de29fc0b083c50c2205bc939876a832f039c0b384af024e00a20b3c0cf02ce045e073803b0c92134c267819d034619040058a73078a2a247618858820b01a420a8b3081cf133c2668105022e133c26681051546133c2668105019e2a1c1ce823301ce065a119c03b099e1334269810515360eac2688aab00522fa421091e481cf04140738029099e13345438ad302e9065e26784cd09a604140cb8a9a820b1334509803b078e033c1cf8105007600a41198383075648d45f54233819e059e1cf839500520ac45fc410581ce00a42668105124e1e6c0ba83bd04bd04160828069019e059c119800b1742058c5924233819e00a41ce817504be2f641c1924a820b039c03480cf09a613344978a7511a208cc1ce81051675059e03480cf02c2059c59d423380d2134c266847308562a52091c0cf0c92058434e40e787be01a4267819d0346190426680e7032a2eac18a812304be2a1c005814d130a063c464885b03ae0ed41a786ef0d2a0312091c03b00d2039c01481950c5a47ec1e781232535039e01480e70c56156423f85ab0c92191c2678641099a08cc559860f0ed21d342c08ab0846700a407384b510e9039e1ef84cd032e12d46fe803b01ce033a0cbc03b019e133c2668a8701cf0e541cf8bf907562faa034c03b01ce0f1c1aa80e700d20f540ba8029019e0e541cf8bf90c560a642658197074206240d28521046e11f41b4823287ab039c2668dfd06ab065c0738069005213442668427084a05d423a84770caa06bc7de8a82832f039c0348029099e13340cb842702ea2a1a0cbc4cf099a039c551811786ca2a1a073c0690052133c0738427084a2cf40ba83b50016045c463877d151238d41eb82d91481045e2688f1908ea0de43268117150905d60678395073a2fd2073c069019e00a40738395073e0e745fc82b117e9039e073921b00d2017c95d8db881cf133c0ba406980d2065c07386771e02017a034c0e700d2097c26984cd14ea00ec1d6802906aa3754237865c86ab00ec1d580e700d2097c8f2840e832f039c034825f007600a426784cd084a065c1ea8355075610ec21e8655035e11e454343558076039c034825f005210940cb83d506a90f5e324819d0d890f5626984cf03c60eac5398379897a193c1bc41e3887626b421e419789a2103c542877d1ff219dc08bcb3d09a2294c00586491e02477c43f869c80d301a40148549261501a6014803b0a92078c29080e7032e166c76c8dd500d211bc23881a509b20eb48738855001e064c08b4197805215240cb81e38a4218842b34197807600a407383d5075a065c1d085490a42078c3168615034a13620f1c1e300510f562a4852109ae159a0cbc549007600a429083c5223a1d5c3398615032e13c2073c02900760f541d683d709c2165c21380e687af00a421383a100760f541d580291c6247921eac029084e38c41eb91e507a90f5e1eb83df878e00ea1ebc03b00f2461c27184e109aa175a1eac4d309a22a4c1b28a70874313442668a8306ca2a7a1aac4d3099a29d212fc0cf073e0e7460840e79aae0c444b5403b80762cd456d8be5000a0fa2034c4250b36356a01dc0cf0056133c2668355180a0e7c0738c01083601a401d40e7882a00a40738bfd0842033c1aa8c05073e144c267825f17e2118c53c43558052039c5fe80cf09a213341d083d517e217941ca837b178a1c0420a83548743033c26784cd1172300420d8163074212aa1eac54917ba006c90740e7819e00a420480e70e2e1be43b88c050a420f543158705072a40d45f843d58812039c38a872b019e133c26688b907ae3002032cb5f00ca2d521dec51f0a9240d42f087a50c2a1a7a1bcc64d0699087e31581e38a4240d20bbc3ab00861c4a0baca7908aa231a0aec4b1029a07640c740cf9606033c10f8b10819f2bc40678aed0052109c0ae8b030062078c55d415d9606033c5768b090052134c26683fb081a0ffc5888b0d20d6166c6ea843702ba2c1c356805f162a05d42588176843f103455d851106f105de1c983b314e9033e0678b0702ee2c22067c02f043e0fec01481f7162a033c1588b10819f0e44067421f805e087c588841115762c0c1bccb0923ea2c1c578839103ee3f4c58a86fd1fe61aec46e421f882a00bc55d81e31605049e2908855024d078e58483b709a613340f18b1503ee2c1c2e883ab0a622a548c384e109e1078e014862b024f3dcc087c5470cb9033e0058afa819342e45f44029824e104c014403f807e00f41ef402983c60ef43ab80cf0052049c10f8c1115c6032459d8b5f006207dc5fa80710fc606140b8817b0c762f643468609021e289a064c029019e3044064802f03ee))) (q (q (ReplayFast.packedGroup 6 0x66476b80730ca2196c00280d91efa14e43f587d10432005c0fb909d010a080459b832722e508060058fcd22c628ac6e08c9b0aba494a042c5250cb637cc0428fcd16c107de0d790df055a0952054c0730ca2196c00280a900ce023c0bf83c70762002c29281990122025c76b800504ca196c7ed8995191631041c9821d1acd05fe03383c70762001462e40ed96ba148c14186a8811f001403980670a4a4b2c06c8a69078e0eb41d8887080e7019c0398571078d01ce00286570ca203246bb851f00ce149432d87e906c6143c2cd808f00a601cc90c823480a7017c0ea8052811f02c4057865280e7149400286570ca203246bb851f0bca019c03980cb21fa149400286570ca203246bb851f0a1e166c03385e500e63b5c82083630fd2052c7be8331011e3b043bc8115177636da047c0050cae19440648d770a4a0d8c28f850f0b36019c2f280731dae41043f483310b3a3df432d822f0666270c7eb8405186636f45ae92f108a2148a039c50f0b3616741b187e90ca23df432b8def1f564a6c23c8d9f011e111419989c31d8a093474d807280cf07741e2865100ce03b404c817f0a6a07bc721844309d107be00281e381b208ba0ccc0f714d105fe03392cb01da032c1e2809900ce077400280d904ca3c0c721819704ba05fc2b78e5083031e1c629417f83ba05c40038823206d05c61fd882122d103b603381dd078a194432d80051542390c054c0d90bd1019e0ee83c50a4a195c328865b000a147c2f280c91efa431427488cf0302019c1fd8ff70976351449584270ae63bd4862821b017e032c3e88cf718ba30cc6458c6b0016039462081710a2a07d459086b522c61b342ae8291143a02a451640678a4a0f140ee865109d206042f2851f000a195c06490c5119e06640658067012e005c0f180ed02fd078e00285e50cae194406490c50a4a0f140ee84e90302147c467819901961f441f980991efa15ec860854f237e18bc15381e280cf179400286570ca2032486285250a3e233c0cc83f301323df432d819d0022006c1cc868f0c4e13242bf862f00ce078e62e8c3318fa2d744fb828303471aa44d241998a4a00140cc419d8f5e0666550893e832f25447d5813105b50606328836f06d641e400b84210f4249320bdc85d137a4c0a0bbd1e50b363dea0bac5ad1fde2f320b8cc41005a30ca0b7c4290d7e214202cc03300b1059e4068180807b00f41e1416384b6095c192818920c222ca0b0d2ff066505762278eba8137026c01c41458b423e12093c2bb1165048e69a8d8d08b633ba08bd315064502f6101809b01261d5c104879f0fbe02f2087cccb00160c8a082c67b231221ec0878b3d095a0412087c10f1d520c544b289670aba199443d88e3038225840cc8f1d00fe445c4ae410f90f6077c3a7810588aa257a07dc23d102103ce00d829d0491039e15f82c7045d03462ce90170c5e188c316861903de24ec2de80e71eee15d43e2810501f638d483c8327065a2bac15580f31c02095c06887a71e0a001c22492010506366207dc0fb1ca60fd474083f6820b167417b820100360a6a073c32720610346193859d0326448a064c51f0d3e14ea047c3b106d501ce66a8e8680df09740a287c48007000c357406d80061a1a034c0030d55015e311861909e1012e0188ce4808f33cc1c98cf8807f40542e9403b8ce21d82014cee30165002628f85970a1d000e0048003158500260018ac90052000c0398acf0272105426884cd0446401435c871f08b1000e0018043007600cc0028056800700a420a803b17ca2b5406884db16e200fc5c88b510006002201fcad5005204e44cd8bbe805300ec014803f0b36012c01b84251db2011c03680690da201bc21b8bcf030a3bf2034c03b006e00a4212859b1db201a43ab80f120d2008a037c03b005210942cd8ed9006e134c038806f1f1a1b4421b90b9175e2fa45c08be107224412036c1d91df9011e01d8029084a03c4023806d02f6380a023c03b005210942cd8ed900d21d5c0788dd5006e01ac05a802308e6011c20680c880db00ec01484250b363b640348037011e01b40b8809c811f00ec01484250b363b640348757006e06f491b879c80d303c401b8efd0f5205c40bd808f0f9604c40de404b80762cd40258069157d01ce2f2802880d32cb4039803a807f00ec01f8b2d00d201cc01f8abe80d300fc59a803b0097034455f403f81ce012c082803e8097001401d803700522b6c56a851f01a6032c294856f0a7617941178fd706522f44799403f806200ec0148757007e2b6c56a85290096197c8bf8ad903ee2b9403483a700c9012e00a804a807f3ebc021803f17c9012e3ab8f3f0096005c01b817102f621e201fc03b1c7a44bc01f8fae820b00ec1ff840d17fa2b7c60580051c7a341a073cb59158600ec06883e916a1033e067862d00d206943e740cfa3f641cc03240698c2a1972032c7cf0a3e043c287403b80ca00ec08280e709c601a4067802904de05dc5968415022e12b42578463024e234c1cf8bea822f019401d810501ce138c1378177019e00a408b839f05622faa082c06500d200ec0828b2d23ea2afa082c0cf02c20e7c073803b020a0f140914105820a01a42698a6f0e3a10aa091c0cf02c20e7c073810500ca00ec26783c9075a0eac09181e302c629e433b85cd204e1baa091c0cf02c2) (ReplayFast.packedGroup 6 0x6e61118c5a833b310c8f98de482e3017c5ae81fa828f189430d869f0a3a18c40d2862b02574b2c47c411b8332036a07ec073079d03e63a58a04819f115c45740bda3ee173c1e087991f55018606785b9074d012602480171dba006c00881eb0bb60b6c7ed811a809314ac00b8edd0092086412e8c6f18e610748e3800700b71ce41e74049802e469429c805b0a56005c10c8061234a3b740fd804922a603e405e81ab0f9102f60de80bb21ba31ba02dc06100b617247fa83cf146d018600b852b0432018429581eb0752340412b859b00c9018600b851f07f614ac10c804903d601843e282db1a02178432e89510bf222fa030c05b0092004407e81a7028e239a02dc017234a14ac10c805b0a3e02bc680859b0f91016e00b852b04323b7405785c700b6420447a8e55062a0fec0fd8ccd08fe2d747328db080b7016c0698a3680b702bc34791588093067402d88a5009204cc53d4049833a016c0248e29035206bc8d28edd0f7a3f8412e80bc80b7018402d80491c5206dc0d481eb037204cc095888702e23c0c1158203262a44f440841b980c238a402d81fb22a606a402491a51fc206bc3de8edd033a0184714805b03f614ac0f580f5077a4b2c62c8ad101360ed20cece2900920674295821702560b140f581a9036e204c89e925b10fa31620cec813009238a40db81a9035e14ac0f58fe103721a840ce812b227906e629c806100b6012471481b70352080c3e485c903d249f40dc419d90223162030c049035206bc0308133025a46941d887bc80c3147c02481b7035206bc03091a50f7a1f242cc865d009201848d2851f036e06bc0d487bd0f9216ec71481a9009201843288e77035e1ef409a80f504ba3b7402d8d01017b3164003897480c3147c0d7852b03d604ac03081f11c5206a402d8d01017a229432888131cee334c2ee8203054d02f628f86511c5214ac0f58d450ca20b14095805b009238a40d481af0a5607ac2b985450ae2153c91582151e3e39dc0ce825704aa02f4363842a83e3166c83f842107f2143c2a68d5880c3178403082c909e214ac0f580090aa6151c0958049092a095a030c2c909e214ac0f580090aa606bc162922b0a3e1e8c2a38e290352095473b833280b738a402480610a56085c099805b006e29a49098cd12426056e12b80eb8016424c8bc903f18dd016e0f580eb0092008c71480611e4e06dc0d4823f00b614740ad825680b73c9c3e685730ca207ac2958d4500b5056e0f5803700461254580406180c208ac7148c6f045638a41db8c7a82372dac6374061809203ac714822b03d601840118037183a16ac295811b12fe372c63a858f1d5630f208dce290775018611580491c5206dc0d480610f8e31bc426841c80c316ac115821b009238a40db81a901ae018460e839518e231cc03d832880c330740308c3d0062146471981f102b61ae408d86fb07f60d9a1dec7af15410eee1158c6e876f01242958b6b12fe38d416d43b5a1b22d741468eea8763147c02481b704061f2409a82db0b3647921d0c51f075216ec1cec06f1c3d0e660b9817d03790e466c783931b290de6256837886f722b4749844f1451031642089a7146628c445580a30e0639cc062436f8ce21dca1b4c8db0896237a1adcc3b18ce1e1c62b43558a4e1fca198d163115222b474c88aa86530f3c1e48ff51dc6173c82742dba0960ea43404105820a256a15fc4f105f61b52158d0f7055b04ac8a442a792a6403214ec4351b950a6e1fe8df1080237da05ac3bb1c3a25c492880b48533107411742918016316213fc6b3042d09f6456855d115d09be21f843b02620dfa12fc31d25790806652839f1a4107ee0fd82011a0907ee61781fb193e33fc305825e83f70e7c0fd425f84be08061008c2e84bf340c682839b03f508d60949254840333fc67e853f076e19742cc80ce83f7002c67741f7a5ce002a06fd17f18b902a606f81f703be0f3c10d80011a4a02a410d800105c607ea0fbc0a90436000473d81f703f722c4769856a83ef19e473b835b065a0c845ea8e7b01be02a41e784e903ee1a2c2bc827c83ef086c7818d5d0002180c256846d11e6017c3e1823481bf02a410d80010cf202c4904919903b645d406f80d70bca0d6c0398d5d1e061a2c2c590e31da60d045ea8321065a180c5f986df09b900ae01580311835060666e800a815307dc10d80010cf22f5405482e31aba060477b8b01234a07ec9438f3f03b61a44065923b1cf2002a0fdc2e30436000412f82010ad5060610d8001030207ec11a425f800208dc74e42359852087461541fb8a6a30ca0c0c2350cf22f546e380a904360b8c456890d020606040fd822188ae28c20fdc00103be3aa411b8fe8830302a417189e90bca086c0008e431da609f44d4868b1d3a07ec1108c390302312211ac0a904360b8c33c8bd5000209fc11a8e9d16a60c8411b861d111a115c35488971256269a11bc1db1d0a2a84039824b24d108d6054821b000208042b582338a6a3222100c67904020f341a98fe88427466c00540a98436000433c80a91a490806754835b03b60f320fbc1f7043600040278d2483ef0f1c0bfc35d23460f62054cf7d06ba0f32042c6d91e1d01ce033817f078e15e40548073042648244a74073811e034c0bf809700ce0f1c2bc8091019614940548fad03d60ec42b880990016)) (q (ReplayFast.packedGroup 6 0xb8c02a408d806a00dc0328055001e003412d81db03120b8c12b825b011a4bfc11e808f1f1e08a4852408f9afa3e3a046c08d03b60ccc12482130c3e18a41f34065811e019402a8037001a39ec0d480ef0cb6453c168878b1e4d023e047805b00be01542e7803704b6019492b822702c244fa047c06500aa00d4009851d1d6a3fcc94b8109036e0bf2046c5550301019601a822f0a560154009805b00ca023433b805f1a661102046c037001a003c008801300aa00d411780650a3a14ac047825300b6023428385450ac615240778333017a131c26581571f3220b205ec065011a158c01b800d001e00440098055006a08bc28e808f04a6016c2a280ef0666080c0058549062a156478c886d066202f422b88f7140a39d44d340bd84420cc2046c037001a003c008801300aa00d411780650a3a023c129805b004a1fac2c6808d017a27cc06b80ef237a215206bc22f0a56080c10d83330c0a0bb4318800b01fa05e4296819c817b015401a822f00ca1474295800d001e00440098037011e1fac046858d04a6016c10d80251c82496c02f841d06661fa430282ed01fa0672046c20300260044006820b011a4ae2047c203049a152c83b92c704160c3c046c1af23ed019602d803704ae096c01a822f0a560154009853900ca153c12287f905da0cca032c03500aa00dc1178203001e095c009928704924c1405e881080ab019404680550026179429c85370bbe013c02d805f011e3e24331408f80be019401b805515960fbc02785df0bca023485980132236058477a92c70fd616a421183e3024d0196046867700aa42cc01a803700260044007800d045e14ac29c821900b61db402f82a1044e3514283824100ca1a041948c88811b02340478055006e003c1738229009e43e43f68fa7079a07da047c055006a038a046c055006a0034117852b043200dc0468f97047a14d412b808f079a3222046c055006a0034117852b0432097410d8037001e023411882571dc6023c1e68c4300421ac436081e7066a3232046c03500aa0034117852b043200dc04682571dc6023c1e68c54811f036c0478084811b015401a8539001a08bc295821906ce00dc7fe80350a72004c12087dd045e0d9c967805b0a560ccc33c812480ab00d401b800d00aa0234765835d0eee46f406b825b04ae0c841188d6081af003402a808d006a1ddc1ae835723323f7412681ab137e09c43fd8457103102360278055006e096c1908257001e0234930891b0d15023600691a500aa00dc12d825706a6031c7d380d7001a46947d38fe880ab0ba416b8055006e095c01a80ea80ab00348d280550ece02348a78272811b01543b38035009e0acc02d823d049a337c7f98c7c80ab015417482d7006a02347088c6e811b02bc01a800d171231ba02ac2e905ae00d401b815b006a016c637805500be00d401b80db001a115c4be815f03ba13e4280874f0acd016e01a80370026003c0068111011a04d402d8def252607540b1804f1296177422a8054826b00dc046828106fa04d2046c08d1d950df61728035045e080c2e78ecb0026003c006811113a6064c01b81630ffa114c415867710c10a060c98035006e23d47d59293064a058c027903923ed04d601a8037026a3eac6f7929303aa058c0278865252d04d6009800f001a0444140405b8026003c00681110502004c007800d022200dc02d837d031204d40ed437d832600dc1be405b832600dc02d837d84b62764129405b8026003c0068111006e062409a81631166016c92a4135809e09341be405b82fa05cc009800f001a04443de8229026a09ac02d81bc826b00dc1be825680b708a40be81730f7a004400681350762016a1bec53905420df442a8677006e094c0068035045e14ac10c85390542004c0088e1f109e06c48f3908d06650df60068035045e14ac10c8ee3006e094c29c82a1079a21547ea8da300150a860c982a100bd0d9e12089ae85f70f2410942a1801a00d4117852b043214e42df8671054235e41e48f8e85db173c29c866281df19e4379925b1eee0bec07742df8cee14e432e8f4685b7280c504845f12010b1616287551a790b163aa8caf1a723b6c3b842b18a6e217a11bcdf31e6d01d659c884700ea45740de41db8eea002a092c7910bd104261589296820b16ec2ba865c81af0f2c10940958ade1f1c3cc80d6805b3a741718fe300020254016896313ce02a411b8ed305da269a016c2e30cf2076c74e8321058a3f8c0848105000202a40928c3b005a17948b8835a858b1c6c0578928824b02a461641099fc63a7495381db018e2c0434888a7036e02bc8ea87a7167a35744bc9286812b3a74190920516a6115c457886b113a1d7424f87c1038e049202cc39b18c9010e005802e807b010c01e402f854e33d4630802f027200041168d84805f34ec02c8da70a3e31841538cf5005e43841628d85012a1a640848b8d01ca36846bf8e591b3217641c084370fee0b4204ac6b70042086c75a809480b331841be82db054e33d420b87d518c23664002822d00b24c0c4bc8cbe85b734ec28c82a719ea00b420b8d850272318416d87d514020b7c35c86b71b321a6c38f873f070247342778433063a4acc22c42db86fa3182164c04d08150b164cd8c60854f31840028c6107d2366211fced118e508561fd918d1dbe1c3a0f8c0312531) (ReplayFast.packedGroup 6 0x3d1a01ec0c700ca0184157822d06ba08ac28e80051ee641cc81a87ed1fea1ce4931803d03560f0c1e4802f1052113c3fe403d9fea498c39c8677232a041c1e4803d07861d5c45e8faf089a132442b833e818f019403082af045a0d7411580c70a3a001433f81d91ee60e9c7fd9035117a151c3f682531b7246547f88739062a06243c789d31125031e0638065000a07642d69194818f093c00280c680cb0014032811f049e05e4063d045018d05e61038179005e08b4115811f000a064c7b987ed1d9620420bcc2af023f01940bc8001000a00cc116811f000a38fa0bcc813000a0194103802f02f20a0411a881082f300142d64065857e081c0028757000208ac11685390a6e019466e877502f2095c8cd807b220e155477082bb0fb63e9c91192ff21de096c31b82a50fd247720bcccdd000a0d5c71f92552602095a032c0010a6e14e4103802f045a08ac15f80050eae0184032867906ae0d647f082c10c62093426381a7035640d41d388611af220b413892631a2e2072032c065000208b411581790fda051c7b94179800a081c87c802e80cb00040308539040e08b415f80050eae01940bc86710a923d1a160d1bd00c90abe02782ae857f002c103802e855f35747b98a6900c219c42e585e8854f15cc96585770fd1044674482a6815b07540d880ab015a04440c742a7838a121c36942a58b9216a2151c4fb0a0e152449942a1a336095a14dc7a30cea398a140c02f0616002a13cc8bd1f5e260475e4273895a45d41c44247a32631b20cac89110f506461cc8ef6826f28844838a23144e17ac333846081fb126497780fc81af3bac7548321234604d486c8415114a04dc48389f101ae289a0a6c1c301af020c06b403783ae053413c8037032103a61408963048e03a4251895f01d211fc2518491032a1d5c2fa85bf042a1cbc139829b07c60d520cac98f102e020c40b8997032a43444bd4195910a1ee416a82d924ae25b2074c0e910d2115447440e9850223b423f91950352434447292a3100e13942df88690f1a017422788eb0e7217344a8908905aa4b0c3a187a301d223bc0ca87b885031274140429ba29e2012140c45710d1061e30b84c4830b0f1c4c284ca8233129c842831d1f0d024e75b8280806f026401b81871fde0f3a01bc99b006e06140d28c890126232a01bc5e5006e408c08c924f09ce061c14d8b12850330941cf8c9a84e712e421442258bfe432a0edc64d03b5088616e8224836706c40d9402d805a466210ac5bf06dd07060e0838a842719b415141bb8ac606ea00fc01f07c1082e00588b683ff0fec1f841e58cea07920fbc00b0f2d079e20184f083b7195c1f641b785aa38320d7c1a50ba906762b288f8832b01fc4c940d5806e03520c0c84f058e0afa0becee3116a3e9a0b9cd8b228d058e5cd8fa682bf126c884415b9dee003c431414580e60f2209dc1b9187d04d633d802d1ef904ae7718fa7024f14e41b34125879e00ba07ec4f51049037e0058165032a240a06bc55d0275031e1288504817b00145e6408f881a0ffc6d4408d908e3352032c775206a05e201ac2d913d500962d788a080230f34017400f811a013c008803704ae08f405e808d04b60154006800f044e446c17180c7234a3e9c009c3c9005d003e01b825b011e0154009800f001a04440c48fef11c22a346f34011806e003c032801101fa023c02a8035004a017c1fd835a80cb023401b825b05aa0154009800f001a04440b9818900c902f6046808f006e096c006803500aa19c42ef80250022318406f81450fde2a341ad408f8bca023605e8035011e08bc01b808d0022003c97f82a51f0a080c06b40bd806a023c117852b006e023412b825b0026003c05e86510a9e4b3c0ff84b6817b00d4047822f006e023412b80bd04d6090411e8203024a096c02a8013001e00343a285390fd63f1c3ee8333022206243d982af09d6120463140bd806a023c117852b00aa003405e8218824b00d4047822f0a56003409280ef0431049601b808d006a023c1178257002609043a286790a723d1a047c037011a00440478f031f09023e01a808f024a0aca047d029006e023412d831504ae015401a8011001a3c0c7c28125024e1784047412792ca334462e808f0e720dfc33c89631f4e25646b58944824b003401a8055234a02f67208cd0811f334462e8d790a521e42046c08d006a01547f98c5c811b00d4117852b0a3a004c030812b006a08bc28e8055006e3fec129808d0d023172046c0350a3a215481a8ffb074e018402a8037001a173c7fa808d01b63eac872928b078e47dc0d5817d16d60e9456e80531f32212c175850b08ba1a12046c0350a3a08bc7fd806100aa003419482a680cb095c11888e1064a0cac0c9831503fe49848308507237e11ec10a8a511496230c53c81cb0dba0d2a02dc277058206f202ac06500aa0b9405e805b1f4e00dc032804f1596015401a80130022003c78185cf1f0a22ec17d405b806e016c0478065009e02f41138acb07de023402a801300220b0c101878b00ae1fbc4599221024a13f436b86a506be1772092c20f04821dba05ec065006e013c0478055006a004c008800f001a03f405e8f2700ca01540078013006e00d4047804f002203f411480bd817a173c45d40fd9f0a035e2839304817b0b943b3408d80ca013c046408f80ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc301923100563f1a024c2651aba05b48ec85351f8609bc3f08f8b0602012204ac09500120f1400280ed18b9025600483c501da025410b40eda3b203b439c40958012019c04b8091026a098c33b80cb03ba02543cf850d1eed0256004813505ad002600280e30011012603b82548013093407b852b078a14d40338005218a026406581dd026a06340248255001213ec0a1877918f90026295809701220024833825d011608144118095000d0126295809903ba0ccc1258f55128e187c745862f0aae01243b7418d8132032c0ee824d01ee14ac1e28067000a431404b8091026a3cdc7d681571d160894004818d04a229b416f4251a18a095418482de849b001411741438cee25340a18362846b3e4c3d7406380c61a0c11c422d801e40520f1c0051ae2078a0b2c1650916243a115c42d22d228345128007123a244442e41ed801645c204ac1ed00460254347916881bf335406f421f912a32a210cc00f2045085e0098c6e828b0eb40a24065983a085c03291791c1205ee1cb8c6e80cb085c0a39073208e3324637806521ba40441e44065842e051c8ff83a71ee6151c6379047199241cc030851d0766086433c8677079e1e546f784c71e8a20b40bd887314ca019418e8c6c843331bc4bc80611af2031a10bcdc513aa004c10b820d0791085e4ea8ccb0a9248ec0098dc5202208361d58c6e840f08f430041eb80e61fba062ca3121f603120f2c35703c30b8c0f081e503d63964101d169085a066a0f5cea913360b9c0f081e503d60fec10180a92231080e6168c6718ae1e2461d41eb85ce3aa45be80a922e2066a0f2c5e506ad07861ab8e9d009e19e477c866083b309f4450415d805e08fc3fe41598692227a083c5e50eae041c13241558a6e17842f281ed0b6e11020a1c5f30cb904ce0478a0c822f003c2fd410b9cfe0c2a078cc95192d01c6148806100e103b628f918481d71154450407198f231cc1cd839318ee31c410f8c59001625bc60e8ed700e2488c32e40d581da017c619400d80561474006405b8d4a12340788826805700ac28e8ee300b60f1c093405b8092016c06a802b0a3a19c477182c3024e051470f87ef1ac900ae02480d50586016c125826d0fde016c024822902160cb428e8193000200ac075805f001e044c928835e81d708a408b84310bba0d6a06ac05b009208a419682e88093016c28e84fb02b20124099820301aa092c1b68d8100163b8c73f8dc11b7e050c0398f0e81ab016c02481330436056428e825704da03548bd8d8102d2048c191862905390356024851d04ae08ac0ac80ea8093016c196851d0ce204cc024824b01aa187c9658f7715e903567718b371e1e07641e680d4809319c428e8049015f3b942f4404982ba016c099825d0ce2056427e861f03ca07840aa8073015e0a543f78f77000e014c2e680490f1d0796708904d1eed07860ae851d079e049a0aec05b065a0564099800121021ce420e887d1b010566623805b065a14e416b41438ac20f24771904e80b714e402d820681ab21f4017405b82ba147412d863b04aa064c58b84fb0286419c135825d225637cc29581eb1c52078410b80d5041a2f1c02d84e3079d016e6f9805b03ca05642fa8f28841b147412d80d30f5e1a3c4119169000d035606a8eae840f147409341e1841a158475188d882bb147425f90fe82871474193852b0bee13ec482413389fa14ac33885391e4e3b4c9128017055617dc19387e4801b3c7c00682291e863b4c62e888706050036338800d0a7217a42e78ed2801b3c7c0f5852b0326181429d875b0536086c33887b5064e4b2c2f48d7905da1cf42e4841d043231bc6208c6b001a005c19d81130f1e27940ae8142824f04cc0f08207024e0db2103c1e1083a04cc114904b0f6a0c9c5a641e185ea04ce00986710326322420e8e111e8647ac026904d168617340998b870bee081c19687ef09ca08b409981e1037a3e7c8eb422da1c6399a103cd5d0c76081c8eb903d07dd081e3388d7883b33b947fa41af8fae015a0d3cf970021066e71c80d7a40a066c06b8a0c83370d74173805f12be026c32c4189a00628320c1c1c306961bbc34a80c08237017c77581fa8233020c08c40b58106283204dc0a90bb90196128809b009e41cc1d391fb049a147429d80650f9e411c05a83cf251637bc7d580c70cfa061205ac04f00ca41cc08d823f005e1ff41b68c888137062432884c70982060c0d29073074e14740329047201e06bc04d80b5079e02647a940b5809e156405a811b047e22b42d387ff113e066c4514183898210b4263818304a2013c839824d064a394c28e853b00ca439411783cf100232220c4c4c1098e0e9c0278d79259620540329047002e2dac9458c8882f70da422b8aae82f310c4413800682eb017c86c81fa823f0cb475840098bc2002208bc5e5104d041e00290c4818f0e0414c405d89aa0ee41b9403d87a6375a009c065002600140ba4013807a0194002875700ba266c4098e3f0026095c12d83a51f4e49840638279020e0b7c2db855522e221741624107800a266c1ae8810818f00f4002805d04b6204c0098fa704ae01944cd835d043638fc32d85250a9e4c1413c82cd102205ec012811680270f2400982a1001500f60028757055e08b401e851d0a4a233a01ec06500c20abc116851d000a1d5c01e85630ce6) (ReplayFast.packedGroup 6 0x476c3d38e8f045e0acc14f40f591324c2443684c70a1639c426f8dc1007a1cc41a4872116ba42a416d40dd834a02640488097008e00b40118009000a036446c879f0f4e037444c877902ae131c738803d0606090c0a940dd8132011c0048a2b019602640698117012e0694048802d000a23643cf87a7027a036416a800910da01fc023802301ba281c502863f09be1ccc3518b291206247c2ae92f91bc1037604c802d001221b403f8047004639945098a31222a1bbc353816b128223b42ae82891b29014e07e8052816f032c04c80d3022e011c0168009016e132c07e80dd09f6141c2e1830d048a1de206ec005190502de01180b70b6e095205bc3fb0a0e13ec06580b71332037404c8047005a008c12a8555048a1de418183911a6d03760f780b78a02032c04c80d3022e024404b8047005a008c00480b704aa44cc12085550ef23eb4515820b25f22d82068c209046902de280802304aa153c3c8407d8046220c01e8a0c808f011c2f2807c80a7014c7328b5c815f008c947408d805a017c08d817103f60a240ca407d80fa00b4004819310da011c2de85bf0b7202342b4806f015e046c0b883030d8902be02385b90b7a0234037865b00fa00b4011800505ae02bc85b80d10fae02c412a89691c1502be16b865b217e14bc0db408d808e176c0c980470b7e017c33880230012015c27882550be617d42fb8187011a1d14918408da0ce418406f407d808e001486285bf00cb01cc1584047808e0b5403e925700c901f6023802d05aa19c46bc8079801223fa032c02300ca064c03e406580ca187c023802d001201cc92187ef0b9a23fa032c671008e0b5401180ae808f00b40118009000a011c03c819300be02dc18a808d11b2173c33881eb232e17d413d8e6500ca2d746948781073e087a05bc19300f2008c03ec009110101e6011814f00f200b43a5804680f3011c03c80dd00460c5431d847f00fa0cdc18a863b096619c407487b51af202dc13a407d80460c5431d847f008e00b400280d901d201f206ec0471cca11fc2189127001e044a046c1711cca11fc651407d99be4a444fb4065805a0024105405999a62282023c0470012284a023c193005a008c0048059008e03fc032807d01d22d6c039808c816304bc156408d805a001406c8f290ce22364046861f0861023600483c701624a2c2e78023034a333c0698097012207f40a48fc480fb019402c8193005a008c0048dc1212601cc945807d1b6a03a45ad407d81a6032c25983270fde10e441187d280cb011c07f8059247e011c07f8059005a008c00282bb225a019406c8f290862187c12a406580ca3a2c1d5821680cb0014032404780b2064c0118005008e07ec58084892126332c259820d0711011e02c8193005a008c004800511b2173c338821500fa03a45ad80f5011a465c7bb912d008e037442e40478046011a046c2150ce2187c218858b1602023207ac0230c76460c08a80dd1602488c66740e9864e06d203ec023000a00b406c8193001225f403e8327046d01f6016800901d101660c9802d00460024002805900a603643388a3b064e01f4074ca05146219b414488ed01d225ca03ec0230326002402f807d144502168b88a0c80fb064c386805309863b24023405980be07ec029cdb1144500e602c8c62804702147f18085009e001486280610a3a01cc02986d9001203dc0f188f50a6e37bc06a819d066640d4963831300fa45040ad8181007207a43278023170a0aa2042c51d009e00141328ff31d6a00b4042810905ad02167f98005009e31ba029c0f50a6e01840398085009e0014862851d233215640048199033a3eac6f79035078e43940c280b1130a06fc02980fd02f2209c5068a2508ba15b47ab8f9481eb013c8cc86d90ab2002400283c701623b8c02990fd10da03d40fd811b02e2068c181875281eb00249838451263103ce95088a081db157448140eb83aa002487240d583aa00241974095a18e333a03ed02d00f901e600483c680ef0a9c78740679f56005c12d816123ed01267d58257118a4b6c015c0f31f09006e04880ab1caa191200bc1d521fa02640d8818e802b17340bb4009802e00ac00481dd026a0f1400290111bde02ac033816d0cee157c032919518ba006c00a8273230e12c47bb80d524a5006e0ee80090092005c00283c51bde05b433b802b003621c4699894a803721c400d8f728093012409a82d7000a0f140ee8009002e03b433b80671eee46544bc918710e1012600b8009000a019400b80050521006e0a38946802f0014071802b03ba04d41e2801700ce1a2c174810d0dae0bfc183816c802f07748ca802b026a001402480670bca1a2c2ef84650f26165400b80f51e4e0b4c46c4015a30e01e41c4912d243a06f400a801b03cd0126024892b078a35741c38ff1009e0b540158009026a0f140028c211142240c0e084a51382002c36285a2809307748ca804f00120f140028049141a019c34591871841012602780090bca03ac8fe839f1bf500ae00481dd000a2a82004c00900ee025c0488099026a098c04a804f019607741e2800500ce17942f38d5d1e0613a434585df0092065c0a187a708da1d9401582550b161fbc9464143826a002404a80770122025c13192d680ef001400483c503ba025402780670bce1a2c2ef8091012e012462e402b8612)) (q (ReplayFast.packedGroup 6 0x64640824b10a630d42f28c73020e147c7688415114a176c03b810500350066003802f1886008435a86cd0d6e1b8c00b8e79192e003c05f831504aa00642f28c7280330d24149828f0aba0974437831e802f0184007c00701b6001c621851b017e003c02786d91e9231cc7118c55190200bc0f986b50d9a1c64627852b0331003e0038c991886003c0f88c92801f001c04c8091005e002c0788e7921722f7423184fb071245d415b9241024e078a004c0db000f011c0168009001e005c2ed801f01321224436842d22d228940038987003227fa00fc00f0bb6173429380170caa193c0168023000a007c3fa837106d643f41d58ef70455007e00785df000a31bc00785cf0b9a00b403c4017801e177c007865b002e025c06580d30d1e007c04585cd0b3e208404c8117000a17342e7894b0bb6119a00fc00f0b3e005c06980cb0b9a20841fd865b0c9e1d942e78e590132045c32a802d05d20b5c00f83030bb60124057888e803f005c04c800f0cb6011c01680051e6e0ccc3bc8c6c802f011c0168023000a005c9498226802f003c00480050b9e17342ef80171da634fa00bc00f0b9e39642ef802321d600146f7859f008e00b43f5922b01aa0ccc3bc8259012a0094636400f800a00f40758017008e0024007801f0996486426384690093197491f404186661de408a401f803e001401e80231842002a00fc009008e001401e8fab002e008c42e884b1559006e2f08040801f005c007805102b6017c2138b010036488c2d48009008e131c011803d21d600147d5802d078e0e0c00f82d50fd6121200fc00f00be044c00f801b014e00146378b01002e006c004921924461a2a00dc017001e01440168009004600f4023801b098e381c00585fd15cd006e007801700be0fec028803d008e00b40118009017e217444c8e071b2a32ec35e8d8e802f00f40238023001202fc00d8cd51166012400b800f00be044c1fd81510a1636746d686bd1981005e0118cd5008e00b444c8009002e3c640324049804643ac0028def03aa43f40c780ad043204ca00dc053004600f4002801b21fa4a4c05590ee803701240338539000a00f47d58047005a008c00488f504ae089c00d926102c20aec039868b090a18341c682b302d226541a6808c80cf147c024c053007a011c016807d0a06022405885c3016e012403382d707f600140118867021d019e0238053000a00f47d5802d00460b2c0ad80668093140c15d807b004600f48758005005a178c17480490a5e083c72e8248816f140c02381550b8502c603e853700fa14ac0118005005a01f4044807b016223642818053007a43ac02440b18a06001401e802d004602c416b8ccb016e2314433830302d102de011802d05ae332c0238005044e0b5c1088ef710ce0c0c09140b180a6001401e8fab008e00b401182cb05a2056c107824905ee0c0c0b24089807a008c12b407d80a6008c01e90eb000a37bc023802d0a1e01f42cd85330576357c12c407d80a6008c01e90eb0a1e00146f78047005a01f473782bb04b20ccc8f38f9d02b610ba03ec005007a011c016802300be23d40b0822700fa036441385dd11c2223a03ec03d000a3eac1678827005a254c4ff88a513c60b642354017808e00b40118005002e0ccc06f40658a16082a02cc8e11419014e01e8047005a008c004800522d63bd201ec03d0a0e034c06580470132002401680530666092c27d839d0a1217fc2d287af00ca022408b802300b201f4039822480fb0dd42188827026d016603e802d008e026402983330496032c069803d0a0e13ec1ce85090bfe16943d78065011201642f0880c80fb02dc0238099005a014c199824b0196034c01e850709f60e7428485ff0b4a1ebc0328091012e1e7c3d382f90ba6154403e4065805a011c1998009000a131c66d81570c86330c26a90f6807b014c125802d008e026419980cb01a6045c0048005007a131c2658cdb02ae32f43d380b103d2330a01ec053049600b402380990666008c0048005011239c403282d5016e01f40fb803d01c6098a05bc02d000a1efa03ec047013200b402983330196034c08b8091012e1e7c3af87a71f8a425410485e5005a10c441385dd00f902260028157197a18043d380b10b61019602980cb0132034c08b8047005a008c004850b1ce2016403287811b8204e421888271149019618a820a80b30264029824b062a032c069811700460014032803d00b10196016800910da011c011800b0f0202246e0822302720bbc43d833100ee0192029c0cb0132034c08b8047005a008c00480b700a6034444c80dd098e39c401e87810bca370409c815881bb026401680470ef2034c06580f702ae476c3d382bd19ed034600280fd00a6179405b8023000a037409d80d101ea2d82068c0cb0132034c08b805301ba002402381a50122025c00284cb0842091c648887b0122025c06980cb005a002447f80d10fb103d673f83ab18f903760028c6c80a702dc065809901a6045c0488047005a008c004800501ba03d408a80fd01fe042402983e51b690426002813b048e0264023802d001221ec455889f115e076443588ad05061f04446823b113903fe0028c5a81fb002c62d40f581ba032c04c80d3022e011c016802300124c2444c863f01ee131c73880f50f0103de04c802d008e1de4002815717a6) (ReplayFast.packedGroup 6 0x64c00a88fb120602ac00b83150026308484f83411d6e0dd402b89151eba24c2037c0170b9a004c6108039028a1fba030c055005d015e5128f1312310156053845700aa0234022801511f600f40058013016639e202ac12b007d009610a8a0c802f005c00a80450f69005e01f8015008a005c1828004802f005402291830bee49f40f282d5032600fc02f819322e2241c04489ff13e20c5c0c18d36802b19c42df85bd002e015403080250f0618e407b81070bea14a401f80151bf2023a012c0250b7216f42ed805700de015400b85bf0326017c04c40258bb600942f2835d012e0042026c5f50099026644184550131025e936803e80ab005c22a85bd0b72026c02a806f08fe019c45688ab111a3ab477f40558c5e3aa42dc85bd013601bc04b80a700a9026e30b865c802f005c2df819b0b7216f40c98671120e02244ff809b062a0c5c4f880af012e011450c8a2501d618e423f80a904c2283451083db003102be7bb84f1127a091405740a99446022403789a5144a3ab4698409b8b7e066c07585bf0326241c0cd8a0d13fe289478a86ef0d2a030404440178b7e066c0c985f70bea241c04489f113fe2894075866d002e1bbc3538fb9062e04fc0c44017920e005c4f8408d936601ca00cc1c3003101c62f28070801b147c006404d809a2c6a035c00b01f9017609680fe808b002402780610e723fd42e58a69018e004c117851d015e15242e4900f0b9e4b2c0bf9057014e413c02283c300ab00f4017404d82fe002600f804f00aa004c1178013000a015429b804f00c24b2c07a851d1ee640d41d38ffb00ba044c1c283bf0172013434085cd110e002408b405d802608ca02ac005007f036405f803f240a17942ef81e106a6026c292857900d6080c02a8b01114e17ec06a805d011901ae04d85790a4a00fc0f083530bca3d8c90280bb00d602a4064819b104e21241bf40c987ba245c21840bb80aa436a035c09b0af215cc01f81e106a6149490282e31ec609fc094838f065a0004027800b00d63082054c09b0af2023204dc03f03c20d4c2ef85e505c619e47b192050d164b8405480c91f4e02ec31e852b01361f0c13f82031c2a06ca064c03f05c602a4046c001011902a670885291f4e46c201fc03f017e19e473b81ab04ee195c06492ca807f02fc01f823106ba02a47b191bd1d96358204dc0ef0322469201fc0bf0cf239dc0d581a906ba02a4765800101d23b8c43d809b00aa0644580803e813700c411f403f8a5600fc8d2822d013503a60f280be8137173c24b403f84e2387c4df865b007d01a619e80a300d1001e2f2804b0cfe02f425c80951c0612bc33980e91be61b9c1019169000e20bc4ff404b81e2026c05f85e701e2026c025818b0496042c0538ee31e0200c2085c0f10136029c025818b0496026c0058ee3009e08a43f6810a81e30cac025409b8096062c7f780048097038c07880bd0136027402785e518ba086c6aa804b187607d435c86fb22e2318432f8c65211e317a078c06b065a092c05e80a71dc60db4046c03d191101ae01982e7013500ce0358033049602740468f8f007a3b8c053408d8136092c1148333014e14e430987ac80d7026c125808d00d603c4190822904e2029a078d11b0137026c091812501360004125811b1912002c0278c8b007a02a44b28ee30aba03c208dc24b01360494000811b1911049604d824b06da0362091c32d017d026e04d80011875026e071800101361794027917118ca1d546308c5d07260e5c62f409b8002038c04d8c3b18c6220c027836118c9026e2f280e30862209c04d8431104e257a08dc03d1dc60c0a002c0050249009601281ae801f001400740c5800a031208bc00502b9045601282a682270094151410f800a24e2086c005034d04260028174802300140084107804a0ac2082c005076903ee00280fa8077009401d40ff804a0faa07ec005068903de01281ac81eb00940ce40f3800a3762078c0050d9d03ae002897481c7001475740df804a1f8205cc025017103760028a6681b7001492e40d9800a440206ac0251921034e002883081a300943b740cb800a4362061c005248902fe002887c816f00943f540b1804a1f9a057c0250fb902b600288028157001440540a7800a204204ec0052089026600287fc812f00942ba4095800a2f1a048c0051fd10236002809c811700143bd4089800a20ea03ec005106501ee002884480f3001441a4077800a20f2039c0051081019e00287fe80cb00144074053800a207a028c005107101260028842808f001441b4043800a202201ec005079100c600283ca805b001441f4025800a1d5a010c0f31419001e62d8c81004a001c12a8025034a008464385e50a3e17842db8c7d0a520d8c6a2814a804332040128007190a30fc018802118da179c2ef8c7d02ce104c63f8787072631a43ac82c9043a3132010c031190206e401086b90df631f4209903f211e31fa003c1e5000e013c12783c9079e018477187390ece031c63e4025987e146c6408007183e096c1f78c6d0a7a1ae437d8c1f0eae31f42948a6900c214e49658c87033a104c81a87bb18fd008e171835c803f001c1e7401b8a4627fa00cc0830185005e0e28317069d003e7d380108013015401f4005800a001c021800f000e00242f28e228013001c00480171cf202440789223001e))) (q (q (ReplayFast.packedGroup 6 0x13c3d887330d4607448dd80191ec60bc44ed83151dda040401c404f8e761bc439a86930002074401089550516226c59382131cd2027c00c89e11ec648142bc89db1c3e49ac47e403b8aba277a018c00100423bfc39d86f1006200641468e19066e0b6401d877f062a0084004806304aa157411e89ee80770c5400b88ae806300c401d8033009700844b3828b240a243c0008b0b142d00ee01892050042002401d88e3051603b4031403b80623d8c000802104ba008c004803b12ae0a2c031855d13dd00ee77f87330e8e1a8c39886db03a219ac2f691e1200e1b84179831b1c263b1c11c829716da1b0a018c02303360b9c7f081ab0cf2298c6bc803080733bfc39986a303a200e40818eec80633c2c000402b9036011a011c451000100864bb8000803f0bc401f400f864e003a008c0831429003e07d82548003000416a8011001e46f4519400f8022003c4858a13146201cc7b2814d134e3d8c4fa4011811a0012007c3af0003003c00f8000801f015c00f8a3112c601cc145800918ca00bc00885e51aba003c00c803305c607940628a3302c60d4c2bc92e1118201a2007ca31003e258c039828b0cda073c3a0909b001e269a00fc057003e0b9c046401f80ae28c4039801f003219b432587b9257e3fb403f8a1b033e068405189a7021a3e9c03890b113ea07e41f7823113ce0c5415c401f85ce015a00dc315002d0056033807b039615742234013850a00140058727003100360028007008a0764031400b83be19ec73b82e7007e002c00680d71d52013c02588e10bca452a006c4ed03be244c04891951fe2002c0278023007e19ec0038f031aba177c0f2804b10ba0d0c03a805d075a04c444581e68017008c0ef800b1fe20244489817d120602b44ad8a15008e277c13489a2801701b40108030800f002c00f84e3019a005400680070ce617a2006c0070026007c257800d0ce6195432d865d22d21ce445f40078bbe007c257800d0016004c2f29169000e011427186730056006c0f6402b8c6a37cc2f881db036607fc1d9816c8027002c00f8045000e00345068013002e177c00dc04b0fde0c4448e4013800e00340fd811f003600543c24007801a19fc065801f008a004c003811f00a9004e006867f003e0204009800b008a138c61083970e4a041462e401f802e0114015801f0cfe003402f804b0bca00fc02c402b803e08a400f8673002a465c7728b370be617c459e84e9035206ac05b827705d2012c01582d2803f023c00f800d0ce6005439c803b010a066c98c401f801a19fc084832d003d023e526800d802a011425c86730c6617c42f9863b065a2cdc772877309d206a40068ff4810b18cc6fc89c68017467c33f8013008a00540058085013a005c02587391f1d021602f83410109002e00a919f0cfe017c00540858336017c00f80cb040100d60ec855d0069020625c8020805700ac12b40798bd216ec2e083a1133101c67718010801f07e4007406fa1620042036d20505d1016e02d84551fe2064c513405b83263fc402d88d680530aec014406998ce181c631406380263192030c07b00e6010c370807c8017002c0424059904e016202bc01300ae011463c405780ae31dc61e836100ae103463b405780ae01840618c7107260a42030cc3d00e231ec0fd841f20b60d841c98c7718e205ec63940578ab20e341484033865a005a018c00b00be196200cd22d00ae0e9401880f9095a0062018c079006224040e18057074a011450389fb0032020c0308a09094e3d942ae814d00c626846fa8ce113da02fc04e809517a6081c78c8ff9047a02c40198e5901ce3b5c6a7403180ae0e940228a0700d227fc0c98a0900da3fc450289fb0062157424d8df480db01a44ff8057074a12d400c4069913e01a42298a0480d3015c1d288890031015e4fe889f01f244d403c801f1412281c7f8890113f63d940a68056803327ec03c8a07140601144fe82b50e161c2439187470e9201a400c8a090cca157479789490b0e27b418a80fb04b1006603c8a03140e27ec4fe82b50e121cc45998a050e221a5c38587230d460ddc022867f1202070c041801880d301e45018a0713f627f415a87090e622ccc50287110d2e1c2c39187070d460ddc022807f00d2282433f8901038600662488141003205ac3db80a7062a0072034c55d091e0e8a031c0a50bdd018600f807880af27b47cb89a08073127c77f87330e8e1a8c39886db0e76199c19c900705e604fc8f085ed0dc202043088591024201a402b806c803f018402a804f0072005c450804b003d018602a804f0072005433888fb00c21d3c7c484b9035218cc2f885f3001b02dc174800d02dd0186452805b86ca228200fc013003e308a02bc0a100c5015600a80390326015402f83411149015600a86710bd2173c022927d0c6635e425c801f002623fc63940398326005c00a867108ae015402b8045011e00e493e85e90c66004c2e7805b0972007c9788c7280b7017c60c8341016900e602a8045002a19c4002806109d22cdc8cb81a90be217cc00980b700720ba4006805b06be2832006c017064e19c406f800d2169018600b819300aa01140478005097201842278455141a01bc50f405780aa064c00b806100ae023e02580bd01c6334a02bc01f0326240c022805700be043c25c809280af005c1938045003e) (ReplayFast.packedGroup 5 0x1618a831904aa08f403e400380ee0004003807b06f238d41e8802c8003001400d800900f6000c0538019003a010c01880008013000c05380bf001e0b54011801b0112002410a8115005214dc29c81bb01a1003e0078003806648140008321003d000600d807b00420004021875d0e621b6c24f81c7002e022c335807d0bda018409f831b0f82150427f815f0ab615f4001802705e6164c83280e50d1203842e284f6801f006c0008019014e003c03d8087003a010a007c019003600040048193001e010c03e83171cca03cc02340178002006c0128043002e01ec0e4807d0062006419081e48063006c000834704be021c05f80a7005703ec16a8f9b01a5005e00d80250086008c0448001001200cc00b821500320c540168111165d0096010801b003a014c2b6819300f6000403381cd004a00c4053802a80630c94010801b003a014c2b6819300f600c400040258002006c03381cd00420074029856d032601ec03e802500320cac018c01f0055009600d801d00a6064c03d802100020a0c18c8ded008d007600d8025003a01f2012c0090239007600d8001240a00640e9819300f6008418c85ed02be011a00dc01b003a00c400c80210002002400b8193042a0c544848e188037006c01880a70002008401b856d135600944d1855d0d91009600d8025000100de00d8031014e00040e88021006e26ac40d89a2806f004c010401d803600c4053800103a2008c01089a50ada0074513881b14190076018801900460084000801703260c54483801d1c3100c601b800100620cb4067403180620bc401b804a806300e4010800100121c940eb82550462099c01886ca807300dc00d8033135500de9028021007615b401c803f000219ac01b8f1a80770084004801b007200fc88880628073006c00080210cd648141788315064200ec3d5888d11e2267c24f813f0072040427f403ba40a0004010866b006e0a142b68f1a806f008400080318e6e00c477f40258936268a00dc01b004a11fc0188ecb0656064c01b8482806311fc515804d1211009600c8021051a001200ec0230042000400491bb093a121c51380251441006e0048001004200c400c8e19062a3bfc39d86f10076006c00e8019004221dc10985a6806300c402a86790b9e39ec17181ab00f1015600d803b0046002406d804fa2aa018a00dc0330042000400c801b1c3100ee018802105c20064146806e806300c401d89eb006600c400080211dfe1cec378803b13d6064c47e800900320a3470c920d062a00744ed403b8062226c00080211dfe00c4027805511fa0d6400c828d0042002401d806280ab00040108eff0062)) (q (ReplayFast.packedGroup 4 0x494c84286ef089e1a9c5148379145a124c0a0900314290046172837a801f00040038a35001a243418e80030cd20d1c4d480a70146004479e400d800222b47f8800988aa2892002c003039e00040038005146a285433488ad05ba46740cf8455023228947f8890c800b000c00080070012192c376874d0f720034041800f000a243a007c001000e3fc400781d908aa4552007c0090006192c376874d050e1612006c0030012192c376874d0b120d1c4d188a100d60d44110400580060a1c002400985ba000c143800c80070004005801900ce0124001806504261bb43a6803f000e01ec02380058aba1612001c0030002002c00c806703960124003807b008a011c2ae8005008603742538e7502e6003c0298009005a244c25690ad01a63732002c0490002001c03d80470aba011403180470002001c03d8ff101121284022800b0032029c444802d000a003e000800b014e0124003807b008e157400c8067039617ac4a48f5b0ed6034c4d890b100a10026000800b014e000c003810500be0424015804080070b54000800b0032019c003807b00123fc402190850dde1b9400782e9089e000a007c2d50002002c00c800700f600247f88043210a1ba43a380dd00920b9402384a7002a25247918053005a01f425685b1040d002603384550111) (q (ReplayFast.packedGroup 2 0x24001800d0026004400189a309e623c2008c045001a000c004828d00c600bc2ae803d12063e5c77189ef046217b47e0400d800600241468001000e01147f8800d009d003e0098002801b000c004828d0002001c022806308aa0762004c001000e28d40028965068e000c456800d121a0c7400780090022) (ReplayFast.packedGroup 1 0x2000c005801880070004006805b001a00040038009001e26ac0018a17000a259c1468045121e020c3dc8063005e00d4858803c801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28349 : (runProg 6 (evenMask 217) (s28349,get4 s28349 0) p28349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h26 h34 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h120 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u34 Z1712 34)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4740 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R (R Z5536 u26 26) u90 90),Z941,Z941⟩,⟨(R u44 Z2139 44),(R Z6639 u40 40),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3166 127)⟩,⟨⟨Z249,(R Z4930 u76 76),Z249,Z249⟩,⟨Z1190,(R Z5802 u102 102),Z1190,Z1190⟩,⟨Z2349,(R (R Z6832 u4 4) u40 40),Z2349,Z2349⟩,Z3324⟩,⟨⟨Z460,(R (R Z5104 u26 26) u90 90),Z460,Z460⟩,⟨Z1483,Z6058,Z1483,Z1483⟩,⟨(R u113 Z2530 113),Z7112,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3666⟩,⟨⟨Z712,Z5267,Z712,Z712⟩,⟨(R Z1897 u33 33),(R Z6315 u35 35),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7503 u35 35) u88 88),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,(R (R Z5567 u26 26) u90 90),Z975,Z975⟩,⟨Z2168,(R Z6723 u4 4),Z2168,Z2168⟩,Z3214⟩,⟨⟨(R u15 Z305 15),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1277,(R Z5840 u120 120),Z1277,Z1277⟩,⟨Z2365,Z6890,Z2365,Z2365⟩,Z3451⟩,⟨⟨(R u15 Z513 15),(R Z5158 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u86 Z1528 86),Z6110,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2572 113),(R Z7156 u40 40),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3733⟩,⟨⟨(R u15 Z735 15),(R (R Z5420 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,(R Z6387 u88 88),Z1944,Z1944⟩,⟨(R u113 Z2953 113),(R (R Z7546 u40 40) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4822 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),(R Z5620 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2240 u108 108),(R (R (R Z6755 u4 4) u35 35) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R Z5011 u76 76),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1375,(R (R Z5962 u4 4) u82 82),Z1375,Z1375⟩,⟨(R Z2395 u102 102),(R Z6955 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3517⟩,⟨⟨(R u15 Z622 15),Z5189,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z7229 u35 35) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3810⟩,⟨⟨(R u15 Z759 15),(R Z5473 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2028,Z6462,Z2028,Z2028⟩,⟨(R u124 Z3005 124),Z7663,(R u124 Z3005 124),(R u124 Z3005 124)⟩,(R (R (R Z4410 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨Z194,Z4888,Z194,Z194⟩,⟨Z1132,Z5734,Z1132,Z1132⟩,⟨Z2319,(R (R (R Z6799 u4 4) u40 40) u88 88),Z2319,Z2319⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z405 u88 88),Z5058,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1425,(R Z6014 u4 4),Z1425,Z1425⟩,⟨Z2494,Z7032,Z2494,Z2494⟩,Z3596⟩,⟨⟨Z688,(R (R Z5230 u26 26) u90 90),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6226 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2778 u22 22),Z7330,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3866⟩,⟨⟨(R Z810 u76 76),(R (R Z5513 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2113,(R Z6571 u35 35),Z2113,Z2113⟩,⟨(R u124 (R u116 Z3108 116) 124),Z7728,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,(R (R Z4610 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4754 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z951,(R (R Z5541 u26 26) u90 90),Z951,Z951⟩,⟨(R u34 Z2145 34),(R Z6651 u40 40),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3195⟩,⟨⟨(R Z271 u22 22),(R (R Z4934 u76 76) u120 120),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1200,(R (R Z5808 u102 102) u120 120),Z1200,Z1200⟩,⟨Z2353,(R (R (R Z6849 u4 4) u35 35) u40 40),Z2353,Z2353⟩,Z3372⟩,⟨⟨(R Z483 u26 26),(R (R Z5110 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1493,(R Z6075 u40 40),Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R Z7119 u35 35),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3680⟩,⟨⟨Z716,(R Z5284 u102 102),Z716,Z716⟩,⟨(R Z1919 u102 102),Z6346,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7508 u88 88),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4807,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1005 116),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z6731 u4 4) u82 82),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3219⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),Z5849,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2369,Z6897,Z2369,Z2369⟩,Z3458⟩,⟨⟨(R u15 Z531 15),(R (R Z5162 u102 102) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,Z6126,Z1536,Z1536⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7168,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3742⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2002 u35 35) u40 40),Z6402,(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨Z2961,(R Z7553 u88 88),Z2961,Z2961⟩,(R Z4242 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4835 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R Z5654 u102 102),Z1075,Z1075⟩,⟨(R u44 Z2246 44),(R Z6766 u4 4),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3244 63)⟩,⟨⟨Z380,(R (R Z5025 u76 76) u102 102),Z380,Z380⟩,⟨Z1387,(R (R Z5975 u4 4) u88 88),Z1387,Z1387⟩,⟨(R Z2399 u102 102),(R Z6975 u40 40),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3536⟩,⟨⟨(R u79 Z646 79),Z5211,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1617,(R Z6182 u82 82),Z1617,Z1617⟩,⟨(R u113 Z2732 113),(R Z7236 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3826⟩,⟨⟨(R u15 Z763 15),(R Z5480 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6478,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7672 u40 40),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4438⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4904 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,(R Z5747 u120 120),Z1154,Z1154⟩,⟨Z2329,(R Z6807 u4 4),Z2329,Z2329⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z426 1),Z5066,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6027 u4 4),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2503 u108 108),(R Z7052 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3615⟩,⟨⟨Z694,(R Z5238 u102 102),Z694,Z694⟩,⟨Z1808,(R Z6238 u88 88),Z1808,Z1808⟩,⟨Z2806,(R Z7399 u88 88),Z2806,Z2806⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z6587 u35 35),Z2121,Z2121⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7801 u40 40),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩,(R Z4638 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R (R (R Z5554 u26 26) u90 90) u102 102),Z964,Z964⟩,⟨(R u44 Z2149 44),Z6695,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3200⟩,⟨⟨(R u86 Z276 86),(R (R Z4957 u76 76) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1205 u22 22),(R (R Z5815 u102 102) u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2357,(R Z6861 u4 4),Z2357,Z2357⟩,Z3392⟩,⟨⟨Z503,(R Z5118 u102 102),Z503,Z503⟩,⟨Z1497,Z6087,Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z7124,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3688⟩,⟨⟨Z720,Z5294,Z720,Z720⟩,⟨(R u34 Z1929 34),(R (R Z6367 u35 35) u88 88),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u49 Z2921 49),(R (R Z7515 u40 40) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4138⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4813 u26 26) u90 90),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1023,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1023,Z1023⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6737 u4 4),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3223⟩,⟨⟨(R u79 Z335 79),(R (R Z4982 u76 76) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R Z5863 u120 120),Z1343,Z1343⟩,⟨Z2378,(R Z6905 u82 82),Z2378,Z2378⟩,Z3488⟩,⟨⟨(R u79 Z556 79),Z5173,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1546 86),Z6139,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2634 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3758⟩,⟨⟨(R u79 Z748 79),(R Z5440 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2009,Z6418,Z2009,Z2009⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z7566 u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,(R (R Z4369 u26 26) u90 90)⟩⟩,⟨⟨⟨Z173,Z4855,Z173,Z173⟩,⟨(R u86 Z1122 86),(R Z5718 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6775 u4 4),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u127 Z3250 127)⟩,⟨⟨Z392,(R Z5032 u76 76),Z392,Z392⟩,⟨Z1392,(R Z5986 u4 4),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6990,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3559⟩,⟨⟨(R u79 Z657 79),(R Z5219 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1631,(R (R Z6199 u35 35) u82 82),Z1631,Z1631⟩,⟨(R u113 Z2743 113),(R Z7270 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3831⟩,⟨⟨(R u15 Z767 15),(R Z5491 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z6502,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z7704 u35 35),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4914 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z5790 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2339,(R Z6821 u4 4),Z2339,Z2339⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5088 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,(R Z6035 u82 82),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R Z7084 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3619⟩,⟨⟨Z702,Z5247,Z702,Z702⟩,⟨(R Z1815 u100 100),(R Z6259 u35 35),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2846 127),Z7412,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5525 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2130,(R Z6603 u40 40),Z2130,Z2130⟩,⟨(R u127 Z3151 127),(R Z7819 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5559 u26 26) u90 90),Z969,Z969⟩,⟨(R u34 Z2153 34),(R Z6713 u4 4),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3210⟩,⟨⟨(R u86 Z287 86),(R (R Z4963 u76 76) u120 120),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1259 u26 26),Z5824,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2361,(R (R Z6868 u4 4) u40 40),Z2361,Z2361⟩,Z3417⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5141,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1504,Z6099,Z1504,Z1504⟩,⟨(R u49 Z2550 49),(R Z7144 u35 35),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3704⟩,⟨⟨(R u15 Z726 15),(R Z5307 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1934,(R (R Z6375 u40 40) u88 88),Z1934,Z1934⟩,⟨(R u113 Z2943 113),(R (R (R Z7532 u35 35) u40 40) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4158⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z4818 u26 26) u90 90),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z1046 u22 22),Z5601,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2235,(R (R Z6748 u4 4) u82 82),Z2235,Z2235⟩,Z3227⟩,⟨⟨(R u79 Z344 79),(R (R Z5003 u76 76) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z5951,Z1366,Z1366⟩,⟨Z2386,(R Z6947 u88 88),Z2386,Z2386⟩,Z3495⟩,⟨⟨(R u44 Z581 44),Z5179,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6154,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u124 (R u116 Z2688 116) 124),(R (R Z7207 u82 82) u88 88),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,Z3763⟩,⟨⟨(R u79 Z752 79),Z5458,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2022,Z6442,Z2022,Z2022⟩,⟨(R u124 Z2992 124),Z7641,(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R (R Z4394 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4871 u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5722 u102 102) u120 120),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z6794 u4 4) u88 88),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,(R u127 Z3256 127)⟩,⟨⟨Z401,(R (R Z5044 u76 76) u120 120),Z401,Z401⟩,⟨Z1400,(R Z5999 u4 4),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7015,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3582⟩,⟨⟨Z669,(R (R Z5224 u26 26) u90 90),Z669,Z669⟩,⟨Z1655,(R (R Z6207 u40 40) u82 82),Z1655,Z1655⟩,⟨Z2753,(R Z7308 u88 88),Z2753,Z2753⟩,Z3848⟩,⟨⟨(R u79 Z788 79),(R Z5507 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2107 u33 33),Z6519,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3063 127),(R Z7712 u40 40),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4922 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z5797 u102 102),Z1181,Z1181⟩,⟨Z2344,(R Z6827 u4 4),Z2344,Z2344⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u65 Z450 65),(R Z5099 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R Z6046 u88 88),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z7093 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3637⟩,⟨⟨Z707,Z5261,Z707,Z707⟩,⟨(R Z1892 u33 33),Z6298,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u127 Z2852 127),Z7443,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3982⟩,⟨⟨Z917,(R (R Z5531 u26 26) u90 90),Z917,Z917⟩,⟨Z2135,Z6623,Z2135,Z2135⟩,⟨(R u127 Z3162 127),Z7839,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4726 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4742 u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,(R (R Z5537 u26 26) u90 90),Z948,Z948⟩,⟨(R u44 Z2140 44),(R Z6646 u40 40),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3175⟩,⟨⟨Z262,(R Z4931 u76 76),Z262,Z262⟩,⟨Z1191,(R Z5803 u102 102),Z1191,Z1191⟩,⟨Z2350,(R Z6835 u4 4),Z2350,Z2350⟩,Z3325⟩,⟨⟨Z470,(R (R (R Z5106 u26 26) u90 90) u102 102),Z470,Z470⟩,⟨Z1490,(R Z6067 u35 35),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z7114,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3668⟩,⟨⟨Z713,(R Z5280 u102 102),Z713,Z713⟩,⟨Z1911,(R Z6323 u40 40),Z1911,Z1911⟩,⟨(R Z2881 u52 52),(R Z7504 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4802,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z981,(R (R Z5568 u26 26) u90 90),Z981,Z981⟩,⟨Z2169,(R (R Z6724 u4 4) u40 40),Z2169,Z2169⟩,Z3216⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5843,Z1280,Z1280⟩,⟨Z2366,Z6893,Z2366,Z2366⟩,Z3452⟩,⟨⟨(R u15 Z517 15),(R Z5159 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1530,(R Z6114 u88 88),Z1530,Z1530⟩,⟨Z2594,(R Z7157 u40 40),Z2594,Z2594⟩,Z3735⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1948 u40 40),(R Z6394 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z7548 u40 40) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R (R Z5622 u102 102) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,(R (R (R Z6757 u4 4) u40 40) u82 82),Z2241,Z2241⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z377 u40 40),(R (R Z5022 u76 76) u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1376,(R (R Z5963 u4 4) u82 82),Z1376,Z1376⟩,⟨(R Z2396 u102 102),(R Z6957 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3522⟩,⟨⟨(R u15 Z632 15),(R Z5191 u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7230 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3813⟩,⟨⟨(R u15 Z760 15),(R Z5474 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R Z6466 u40 40),Z2029,Z2029⟩,⟨(R Z3016 u90 90),Z7665,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4891 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R Z5735 u120 120),Z1141,Z1141⟩,⟨Z2326,(R (R Z6802 u4 4) u88 88),Z2326,Z2326⟩,(R u127 Z3263 127)⟩,⟨⟨Z406,(R (R Z5059 u26 26) u90 90),Z406,Z406⟩,⟨(R u124 Z1427 124),(R Z6015 u4 4),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2495,Z7036,Z2495,Z2495⟩,Z3602⟩,⟨⟨Z689,(R (R Z5231 u26 26) u90 90),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6227 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2788 86),(R Z7336 u40 40),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5514 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2115,(R (R Z6574 u35 35) u40 40),Z2115,Z2115⟩,⟨(R u124 Z3110 124),(R (R Z7778 u35 35) u40 40),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4618 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4757,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z952,(R (R (R Z5551 u26 26) u90 90) u102 102),Z952,Z952⟩,⟨Z2146,Z6659,Z2146,Z2146⟩,Z3196⟩,⟨⟨(R Z272 u22 22),(R Z4936 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1201,(R Z5810 u102 102),Z1201,Z1201⟩,⟨Z2354,(R (R Z6854 u4 4) u35 35),Z2354,Z2354⟩,Z3375⟩,⟨⟨(R Z484 u26 26),(R (R Z5111 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1494,Z6078,Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z7120,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3682⟩,⟨⟨Z717,Z5287,Z717,Z717⟩,⟨(R Z1920 u102 102),(R Z6350 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u40 40) u52 52),(R Z7510 u88 88),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4809,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u116 Z1006 116),(R (R Z5577 u26 26) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6732 u4 4),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3220⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),Z5853,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2370,Z6899,Z2370,Z2370⟩,Z3460⟩,⟨⟨(R u79 Z550 79),(R Z5164 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1540 86),(R Z6134 u35 35),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7169,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3745⟩,⟨⟨(R u79 Z744 79),(R (R Z5430 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2004,Z6406,Z2004,Z2004⟩,⟨Z2965,(R Z7556 u88 88),Z2965,Z2965⟩,(R (R Z4313 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4850 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1110 86),(R Z5673 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6767 u4 4),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u63 Z3247 63)⟩,⟨⟨Z383,(R (R (R Z5026 u76 76) u102 102) u120 120),Z383,Z383⟩,⟨Z1388,(R Z5978 u4 4),Z1388,Z1388⟩,⟨(R Z2400 u102 102),Z6978,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3542⟩,⟨⟨(R u79 Z647 79),(R Z5213 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1627,(R Z6186 u82 82),Z1627,Z1627⟩,⟨(R u113 Z2733 113),(R (R Z7241 u40 40) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3827⟩,⟨⟨(R u15 Z764 15),Z5481,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6487,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7677,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5749,Z1167,Z1167⟩,⟨Z2330,(R (R Z6809 u4 4) u35 35),Z2330,Z2330⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z434 65),Z5067,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨Z2504,Z7067,Z2504,Z2504⟩,Z3616⟩,⟨⟨Z695,Z5240,Z695,Z695⟩,⟨(R Z1812 u100 100),Z6242,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7400 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5520 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,(R Z6595 u35 35),Z2122,Z2122⟩,⟨(R u63 Z3127 63),Z7807,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4775 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z965,(R (R (R Z5555 u26 26) u90 90) u102 102),Z965,Z965⟩,⟨(R u44 (R u34 Z2150 34) 44),Z6698,(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,Z3201⟩,⟨⟨(R u86 Z281 86),(R Z4959 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1208 u22 22),Z5817,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2358,(R (R Z6863 u4 4) u40 40),Z2358,Z2358⟩,Z3395⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5126,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,Z6094,Z1499,Z1499⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7126,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3697⟩,⟨⟨Z721,(R Z5295 u120 120),Z721,Z721⟩,⟨(R u34 Z1930 34),(R Z6370 u88 88),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u49 Z2927 49),(R Z7518 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4814 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,(R (R Z5583 u26 26) u90 90),Z1037,Z1037⟩,⟨Z2189,(R (R Z6739 u4 4) u35 35),Z2189,Z2189⟩,Z3224⟩,⟨⟨(R u79 Z340 79),(R Z4984 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,Z5865,Z1355,Z1355⟩,⟨Z2380,(R Z6909 u82 82),Z2380,Z2380⟩,Z3489⟩,⟨⟨(R u79 Z557 79),Z5174,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1549 u90 90),(R Z6142 u40 40),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3759⟩,⟨⟨(R u79 Z749 79),(R Z5451 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2010,(R Z6422 u40 40),Z2010,Z2010⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7612 u40 40),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩,(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨Z179,(R Z4856 u120 120),Z179,Z179⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5719 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2255 44),(R Z6778 u4 4),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3252 127)⟩,⟨⟨Z394,(R Z5038 u76 76),Z394,Z394⟩,⟨Z1393,(R (R Z5994 u4 4) u35 35),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7009 u40 40),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3561⟩,⟨⟨(R u79 Z658 79),Z5221,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1644,(R Z6202 u82 82),Z1644,Z1644⟩,⟨(R u113 Z2744 113),(R Z7288 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3832⟩,⟨⟨(R u15 Z768 15),(R Z5496 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2084,(R Z6506 u40 40),Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R Z7705 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4915 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z5791 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2340,(R (R Z6822 u4 4) u40 40),Z2340,Z2340⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z446 65),Z5091,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,Z6039,Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z7087 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3620⟩,⟨⟨Z703,Z5254,Z703,Z703⟩,⟨Z1817,Z6287,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R Z7425 u35 35),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3885⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5526 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2131,Z6614,Z2131,Z2131⟩,⟨(R u127 Z3152 127),(R Z7822 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4781 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R Z5562 u26 26) u90 90),Z970,Z970⟩,⟨(R u34 Z2154 34),(R (R Z6714 u4 4) u82 82),(R u34 Z2154 34),(R u34 Z2154 34)⟩,Z3211⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1260 u26 26),Z5828,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2362,(R Z6879 u4 4),Z2362,Z2362⟩,Z3418⟩,⟨⟨(R Z510 u90 90),Z5144,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1510,(R Z6102 u82 82),Z1510,Z1510⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7148,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3706⟩,⟨⟨(R u15 Z728 15),(R Z5311 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u34 Z1941 34),(R Z6378 u88 88),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2946 113),(R (R Z7539 u40 40) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4819 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1048 u22 22),(R Z5605 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2236 u108 108),(R (R (R Z6750 u4 4) u82 82) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3228⟩,⟨⟨(R u79 Z346 79),(R Z5006 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R Z5955 u4 4),Z1369,Z1369⟩,⟨Z2387,(R Z6948 u88 88),Z2387,Z2387⟩,Z3496⟩,⟨⟨(R Z586 u4 4),Z5183,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6155,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R (R Z7208 u40 40) u82 82) u88 88),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3764⟩,⟨⟨(R u79 Z754 79),Z5460,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2024,Z6446,Z2024,Z2024⟩,⟨(R u124 Z2994 124),(R (R Z7653 u35 35) u40 40),(R u124 Z2994 124),(R u124 Z2994 124)⟩,(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4872 u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5724 u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2295,(R (R Z6795 u4 4) u88 88),Z2295,Z2295⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z402 u88 88),(R Z5046 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1402,(R (R Z6003 u4 4) u40 40),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7018 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3589⟩,⟨⟨Z671,(R (R (R Z5226 u26 26) u90 90) u102 102),Z671,Z671⟩,⟨(R Z1656 u88 88),(R Z6210 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2764,(R Z7309 u88 88),Z2764,Z2764⟩,Z3849⟩,⟨⟨(R u79 Z792 79),(R (R Z5509 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2108 u33 33),Z6526,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7714 u40 40),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,Z4538⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,(R Z5798 u102 102),Z1187,Z1187⟩,⟨Z2345,(R Z6828 u4 4),Z2345,Z2345⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z452 65),Z5101,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R Z6047 u88 88),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R Z7094 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3639⟩,⟨⟨Z708,Z5263,Z708,Z708⟩,⟨(R Z1893 u33 33),Z6302,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2855 u120 120),(R Z7489 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R (R Z3993 u26 26) u90 90)⟩,⟨⟨Z922,(R (R (R Z5533 u26 26) u90 90) u102 102),Z922,Z922⟩,⟨Z2136,Z6627,Z2136,Z2136⟩,⟨(R u127 Z3163 127),Z7842,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4748 u76 76) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z949,(R (R Z5538 u26 26) u90 90),Z949,Z949⟩,⟨(R u34 Z2141 34),(R Z6647 u40 40),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3177⟩,⟨⟨(R Z268 u22 22),(R Z4932 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1192,(R (R Z5804 u102 102) u120 120),Z1192,Z1192⟩,⟨Z2351,(R Z6837 u4 4),Z2351,Z2351⟩,Z3326⟩,⟨⟨Z472,(R (R Z5107 u26 26) u90 90),Z472,Z472⟩,⟨Z1491,Z6070,Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z7116,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3670⟩,⟨⟨Z714,(R Z5281 u102 102),Z714,Z714⟩,⟨Z1913,Z6334,Z1913,Z1913⟩,⟨(R (R Z2882 u40 40) u52 52),(R (R Z7505 u40 40) u88 88),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4804 u102 102),Z35,Z35⟩,⟨(R (R Z995 u4 4) u52 52),(R (R (R Z5569 u26 26) u90 90) u120 120),(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨Z2172,(R Z6727 u4 4),Z2172,Z2172⟩,Z3217⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),Z5846,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2367,(R Z6894 u40 40),Z2367,Z2367⟩,Z3455⟩,⟨⟨(R u15 Z518 15),(R Z5160 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1534 86),(R Z6115 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7159,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3738⟩,⟨⟨(R u15 Z741 15),(R (R Z5424 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R Z6398 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z7550 u40 40) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4825 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R Z5624 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2243 44),(R (R Z6760 u4 4) u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R (R Z5023 u76 76) u102 102),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1381,(R Z5966 u4 4),Z1381,Z1381⟩,⟨Z2397,(R Z6973 u35 35),Z2397,Z2397⟩,Z3524⟩,⟨⟨(R u15 Z634 15),(R (R Z5208 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z7231 u40 40) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3816⟩,⟨⟨(R u15 Z761 15),(R Z5477 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2065,(R Z6467 u40 40),Z2065,Z2065⟩,⟨(R u63 Z3036 63),(R Z7669 u40 40),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4898 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,Z5739,Z1142,Z1142⟩,⟨Z2327,(R (R Z6804 u4 4) u88 88),Z2327,Z2327⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z414 1),Z5062,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1429 124),(R Z6023 u4 4),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2501 u108 108),(R (R Z7039 u82 82) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3613⟩,⟨⟨Z690,(R (R (R Z5232 u26 26) u90 90) u120 120),Z690,Z690⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z6230 u82 82),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u86 Z2797 86),(R Z7346 u40 40),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5515 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2116,(R (R Z6575 u35 35) u40 40),Z2116,Z2116⟩,⟨(R u124 (R u116 Z3112 116) 124),(R (R Z7781 u35 35) u40 40),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R (R Z5552 u26 26) u90 90) u102 102),Z960,Z960⟩,⟨(R u44 (R u34 Z2147 34) 44),Z6670,(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,Z3197⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1202,(R (R Z5811 u102 102) u120 120),Z1202,Z1202⟩,⟨Z2355,(R (R Z6856 u4 4) u40 40),Z2355,Z2355⟩,Z3378⟩,⟨⟨(R Z485 u26 26),(R (R (R Z5112 u26 26) u90 90) u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1495,Z6079,Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z7121 u40 40),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3684⟩,⟨⟨Z718,Z5292,Z718,Z718⟩,⟨(R Z1922 u102 102),(R Z6354 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,(R Z7511 u88 88),Z2912,Z2912⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4810 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1016 116),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z6734 u4 4) u88 88),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3221⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R Z5857 u120 120),Z1287,Z1287⟩,⟨Z2375,Z6900,Z2375,Z2375⟩,Z3465⟩,⟨⟨(R u79 Z551 79),Z5165,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1541 86),(R Z6135 u35 35),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2632 113),Z7172,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3746⟩,⟨⟨(R u79 Z745 79),Z5432,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2006,(R Z6414 u35 35),Z2006,Z2006⟩,⟨(R Z2986 u60 60),(R Z7562 u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4852,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1111 86),(R Z5675 u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2249 44),(R Z6768 u4 4),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3248 127)⟩,⟨⟨Z386,(R (R Z5028 u76 76) u102 102),Z386,Z386⟩,⟨Z1389,(R Z5982 u4 4),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6980,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3547⟩,⟨⟨(R u79 Z648 79),Z5215,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R Z6190 u82 82),Z1629,Z1629⟩,⟨(R u113 Z2738 113),(R (R (R Z7258 u35 35) u40 40) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3829⟩,⟨⟨(R u15 Z765 15),Z5488,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6490,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7683,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4910 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,(R Z5751 u120 120),Z1168,Z1168⟩,⟨Z2331,(R Z6818 u4 4),Z2331,Z2331⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z437 65),Z5069,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,Z6031,Z1452,Z1452⟩,⟨(R Z2505 u108 108),Z7071,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3617⟩,⟨⟨Z696,Z5242,Z696,Z696⟩,⟨(R Z1813 u100 100),Z6246,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R (R Z7404 u40 40) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5521 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,(R Z6599 u35 35),Z2125,Z2125⟩,⟨(R u63 Z3128 63),Z7813,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4777,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),Z966,Z966⟩,⟨(R u44 (R u34 Z2151 34) 44),Z6699,(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,Z3208⟩,⟨⟨Z284,(R Z4960 u76 76),Z284,Z284⟩,⟨Z1235,Z5819,Z1235,Z1235⟩,⟨Z2359,(R (R Z6865 u4 4) u40 40),Z2359,Z2359⟩,Z3397⟩,⟨⟨(R Z507 u76 76),Z5131,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,Z6095,Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z7127,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3701⟩,⟨⟨Z722,Z5299,Z722,Z722⟩,⟨(R u34 Z1931 34),(R Z6371 u88 88),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2932 49),(R Z7520 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4815 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1038,Z1038⟩,⟨Z2229,(R (R Z6741 u4 4) u40 40),Z2229,Z2229⟩,Z3225⟩,⟨⟨(R u79 Z341 79),(R Z4987 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R Z5870 u120 120),Z1356,Z1356⟩,⟨Z2381,(R Z6915 u82 82),Z2381,Z2381⟩,Z3491⟩,⟨⟨(R Z562 u76 76),(R Z5175 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,(R Z6143 u40 40),Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩,⟨⟨(R u79 Z750 79),(R Z5455 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2013,Z6426,Z2013,Z2013⟩,⟨(R Z2990 u26 26),Z7635,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4858,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5720 u102 102),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z6786 u4 4) u40 40),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R u127 Z3253 127)⟩,⟨⟨Z397,(R (R Z5039 u76 76) u120 120),Z397,Z397⟩,⟨Z1394,(R (R Z5995 u4 4) u35 35),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7012,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3575⟩,⟨⟨(R u79 Z659 79),(R (R Z5222 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),(R Z6203 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2745 113),(R Z7292 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3842⟩,⟨⟨(R u79 Z786 79),(R Z5503 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2104 u33 33),Z6510,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3061 127),Z7708,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4917 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z5792 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2342,(R Z6823 u4 4),Z2342,Z2342⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z447 65),(R Z5093 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,Z6042,Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z7088 u40 40) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3632⟩,⟨⟨Z704,(R Z5255 u120 120),Z704,Z704⟩,⟨Z1871,(R Z6294 u88 88),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z7437 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3886⟩,⟨⟨(R Z887 u22 22),(R (R Z5528 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2133,Z6615,Z2133,Z2133⟩,⟨(R u127 Z3153 127),(R Z7828 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4783,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R (R Z5563 u26 26) u90 90) u120 120),Z971,Z971⟩,⟨Z2155,(R Z6719 u4 4),Z2155,Z2155⟩,Z3212⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1273,(R Z5829 u120 120),Z1273,Z1273⟩,⟨Z2363,(R Z6887 u88 88),Z2363,Z2363⟩,Z3420⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5145 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1516,(R Z6103 u82 82),Z1516,Z1516⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7150,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3729⟩,⟨⟨(R u15 Z730 15),(R (R Z5418 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u34 Z1942 34),(R Z6379 u88 88),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2947 113),(R Z7542 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4820 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),Z5607,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2237 u108 108),(R (R Z6752 u4 4) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3229⟩,⟨⟨Z349,(R Z5008 u76 76),Z349,Z349⟩,⟨Z1370,(R Z5958 u4 4),Z1370,Z1370⟩,⟨Z2390,(R Z6951 u88 88),Z2390,Z2390⟩,Z3498⟩,⟨⟨Z618,Z5186,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6162,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R (R Z7213 u82 82) u88 88),Z2700,Z2700⟩,Z3765⟩,⟨⟨(R u79 Z757 79),(R Z5461 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2025,(R Z6458 u35 35),Z2025,Z2025⟩,⟨(R u124 Z3002 124),(R Z7656 u35 35),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4873 u102 102) u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1129,Z5727,Z1129,Z1129⟩,⟨Z2300,(R (R (R Z6797 u4 4) u35 35) u88 88),Z2300,Z2300⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5051 u76 76) u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1411,(R Z6006 u4 4),Z1411,Z1411⟩,⟨Z2454,(R Z7020 u40 40),Z2454,Z2454⟩,Z3591⟩,⟨⟨Z677,(R (R Z5227 u26 26) u90 90),Z677,Z677⟩,⟨(R Z1657 u88 88),(R Z6218 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2767,(R (R Z7313 u40 40) u88 88),Z2767,Z2767⟩,Z3854⟩,⟨⟨(R u79 Z793 79),(R (R Z5510 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2110,Z6530,Z2110,Z2110⟩,⟨(R u124 Z3101 124),(R Z7716 u40 40),(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R Z4542 u120 120)⟩⟩,⟨⟨⟨Z244,(R Z4926 u76 76),Z244,Z244⟩,⟨Z1188,(R (R Z5799 u102 102) u120 120),Z1188,Z1188⟩,⟨Z2347,(R (R Z6830 u4 4) u35 35),Z2347,Z2347⟩,Z3317⟩,⟨⟨Z455,(R (R Z5102 u26 26) u90 90),Z455,Z455⟩,⟨Z1481,Z6050,Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R Z7109 u35 35),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3641⟩,⟨⟨Z709,Z5264,Z709,Z709⟩,⟨(R Z1894 u33 33),Z6306,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2863,(R Z7490 u88 88),Z2863,Z2863⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨Z934,(R (R Z5534 u26 26) u90 90),Z934,Z934⟩,⟨(R u44 Z2137 44),(R Z6631 u40 40),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3164 127),(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4751,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,(R (R (R Z5539 u26 26) u90 90) u120 120),Z950,Z950⟩,⟨(R u34 Z2144 34),(R Z6650 u40 40),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3194⟩,⟨⟨(R Z270 u22 22),(R Z4933 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1199,(R Z5807 u102 102),Z1199,Z1199⟩,⟨Z2352,(R Z6838 u4 4),Z2352,Z2352⟩,Z3327⟩,⟨⟨(R Z482 u26 26),(R (R Z5108 u26 26) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1492,Z6071,Z1492,Z1492⟩,⟨(R u113 Z2534 113),Z7117,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3672⟩,⟨⟨Z715,(R (R Z5282 u102 102) u120 120),Z715,Z715⟩,⟨(R Z1918 u102 102),Z6342,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2883 u40 40),(R Z7506 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z5571 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2181,(R Z6729 u4 4),Z2181,Z2181⟩,Z3218⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1283 u90 90),(R Z5847 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2368,Z6895,Z2368,Z2368⟩,Z3456⟩,⟨⟨(R u15 Z519 15),(R Z5161 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1535 86),Z6118,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7162,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3739⟩,⟨⟨(R u79 Z742 79),(R (R Z5427 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2001 u40 40),(R Z6399 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z7551 u40 40) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1059 86),Z5632,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6765 u4 4) u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z379 u4 4) u40 40),(R (R Z5024 u76 76) u102 102),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1382,(R (R Z5974 u4 4) u88 88),Z1382,Z1382⟩,⟨(R Z2398 u102 102),Z6974,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3525⟩,⟨⟨(R u79 Z645 79),Z5210,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R (R Z6179 u82 82) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2731 113),(R Z7234 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3823⟩,⟨⟨(R u15 Z762 15),(R (R Z5478 u102 102) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6470,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z3037 63),(R Z7671 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4434 u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4902 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1153,(R Z5740 u120 120),Z1153,Z1153⟩,⟨Z2328,(R (R Z6805 u4 4) u88 88),Z2328,Z2328⟩,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z415 1),(R Z5064 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u124 Z1438 124),(R Z6026 u4 4),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R Z2502 u108 108),(R Z7042 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3614⟩,⟨⟨Z691,(R (R Z5234 u26 26) u90 90),Z691,Z691⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6231 u82 82),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7362 u35 35),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5517 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2119,(R (R Z6576 u35 35) u40 40),Z2119,Z2119⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z7799 u40 40),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4770 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z5553 u26 26) u90 90) u102 102),Z961,Z961⟩,⟨(R u44 Z2148 44),Z6671,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3198⟩,⟨⟨Z275,(R Z4955 u76 76),Z275,Z275⟩,⟨(R Z1203 u22 22),(R Z5813 u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2356,(R Z6859 u4 4),Z2356,Z2356⟩,Z3380⟩,⟨⟨Z492,(R (R Z5114 u26 26) u90 90),Z492,Z492⟩,⟨Z1496,Z6086,Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z7122,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3686⟩,⟨⟨Z719,Z5293,Z719,Z719⟩,⟨Z1923,(R Z6358 u88 88),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7514 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4134 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4812,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5580 u26 26) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2187 u98 98),(R Z6736 u4 4),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3222⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,⟨Z2377,(R (R Z6903 u82 82) u88 88),Z2377,Z2377⟩,Z3467⟩,⟨⟨(R u79 Z555 79),Z5168,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1542,Z6138,Z1542,Z1542⟩,⟨(R u113 Z2633 113),(R (R Z7181 u40 40) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3756⟩,⟨⟨(R u79 Z747 79),(R Z5434 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2007,(R Z6415 u35 35),Z2007,Z2007⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7563 u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,Z4326⟩⟩,⟨⟨⟨Z139,Z4853,Z139,Z139⟩,⟨(R u86 Z1112 86),(R Z5699 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z6772 u4 4) u40 40),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R u127 Z3249 127)⟩,⟨⟨Z390,(R Z5029 u76 76),Z390,Z390⟩,⟨Z1390,(R Z5983 u4 4),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6984,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3553⟩,⟨⟨(R u79 Z656 79),Z5218,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1630,(R (R Z6198 u35 35) u82 82),Z1630,Z1630⟩,⟨(R u113 Z2739 113),(R Z7268 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3830⟩,⟨⟨(R u15 Z766 15),Z5490,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6499 u35 35),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7684,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4912 u76 76) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R Z5789 u102 102),Z1171,Z1171⟩,⟨Z2338,(R (R Z6820 u4 4) u35 35),Z2338,Z2338⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z440 65),(R Z5070 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,(R Z6034 u82 82),Z1464,Z1464⟩,⟨(R u49 Z2511 49),(R Z7083 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3618⟩,⟨⟨Z697,Z5246,Z697,Z697⟩,⟨(R Z1814 u100 100),(R Z6258 u35 35),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7407 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,(R Z6602 u40 40),Z2128,Z2128⟩,⟨(R u63 Z3140 63),Z7817,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4662 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4779,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R (R (R Z5558 u26 26) u90 90) u102 102),Z967,Z967⟩,⟨(R u44 Z2152 44),Z6711,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3209⟩,⟨⟨(R u86 Z285 86),(R Z4962 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1248,Z5822,Z1248,Z1248⟩,⟨Z2360,(R (R Z6867 u4 4) u40 40),Z2360,Z2360⟩,Z3399⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5139 u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1503,Z6098,Z1503,Z1503⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z7138 u35 35) u40 40),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3703⟩,⟨⟨Z723,(R Z5304 u120 120),Z723,Z723⟩,⟨Z1933,(R (R Z6374 u40 40) u88 88),Z1933,Z1933⟩,⟨(R u113 Z2940 113),(R Z7521 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1045 u22 22),(R Z5599 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2230,(R Z6747 u4 4),Z2230,Z2230⟩,Z3226⟩,⟨⟨(R u79 Z343 79),(R (R Z4993 u76 76) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1362,(R Z5887 u82 82),Z1362,Z1362⟩,⟨Z2384,Z6919,Z2384,Z2384⟩,Z3493⟩,⟨⟨(R u44 Z578 44),Z5177,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6146,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u124 (R u116 Z2682 116) 124),(R (R Z7204 u82 82) u88 88),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,Z3762⟩,⟨⟨(R u79 Z751 79),Z5457,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,Z6434,Z2015,Z2015⟩,⟨(R (R Z2991 u26 26) u60 60),Z7639,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩,(R (R (R Z4386 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4869 u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5721 u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R Z6793 u4 4) u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z400 u88 88),(R Z5041 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1399,(R (R Z5996 u4 4) u35 35),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7014,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3579⟩,⟨⟨(R u79 Z660 79),(R (R Z5223 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),(R (R Z6206 u40 40) u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2750,(R Z7293 u88 88),Z2750,Z2750⟩,Z3847⟩,⟨⟨(R u79 Z787 79),Z5505,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2105 u33 33),Z6518,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3062 127),Z7710,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4920 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z5796 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2343,(R Z6825 u4 4),Z2343,Z2343⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u65 Z449 65),Z5098,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,Z6043,Z1478,Z1478⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z7091 u88 88),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3635⟩,⟨⟨Z706,(R Z5259 u102 102),Z706,Z706⟩,⟨Z1873,(R Z6295 u88 88),Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z7440,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3978⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5529 u26 26) u90 90) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2134,Z6622,Z2134,Z2134⟩,⟨(R u127 Z3154 127),(R Z7829 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4710 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4799 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R (R Z5566 u26 26) u90 90),Z972,Z972⟩,⟨(R u34 Z2156 34),(R Z6720 u4 4),(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z3213⟩,⟨⟨Z300,(R (R (R Z4968 u26 26) u76 76) u90 90),Z300,Z300⟩,⟨Z1274,Z5839,Z1274,Z1274⟩,⟨Z2364,Z6889,Z2364,Z2364⟩,Z3433⟩,⟨⟨Z512,Z5147,Z512,Z512⟩,⟨(R (R Z1522 u22 22) u26 26),Z6106,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7151,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3730⟩,⟨⟨(R u15 Z732 15),(R (R Z5419 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 Z1943 34),(R Z6386 u88 88),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2952 113),(R Z7544 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4821 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),(R Z5618 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2238 u108 108),(R (R Z6753 u4 4) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3234 63)⟩,⟨⟨Z353,(R (R Z5009 u76 76) u120 120),Z353,Z353⟩,⟨Z1371,(R Z5959 u4 4),Z1371,Z1371⟩,⟨Z2393,(R (R Z6952 u40 40) u88 88),Z2393,Z2393⟩,Z3510⟩,⟨⟨(R u15 Z621 15),(R Z5187 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6166,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3774⟩,⟨⟨Z758,Z5463,Z758,Z758⟩,⟨Z2027,(R Z6459 u35 35),Z2027,Z2027⟩,⟨(R u124 Z3003 124),(R Z7660 u40 40),(R u124 Z3003 124),(R u124 Z3003 124)⟩,(R (R Z4406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4886 u120 120),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1130,Z5732,Z1130,Z1130⟩,⟨Z2318,(R (R Z6798 u4 4) u88 88),Z2318,Z2318⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z404 u88 88),(R Z5053 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z6007 u4 4),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R Z2478 u40 40),Z7026,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3595⟩,⟨⟨Z683,(R (R Z5228 u26 26) u90 90),Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6219 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2776 u22 22),Z7321,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3861⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2112,(R Z6570 u35 35),Z2112,Z2112⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7717 u40 40),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4606 u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z4928 u76 76) u102 102),Z247,Z247⟩,⟨Z1189,(R Z5801 u102 102),Z1189,Z1189⟩,⟨Z2348,(R Z6831 u4 4),Z2348,Z2348⟩,Z3323⟩,⟨⟨Z459,(R (R Z5103 u26 26) u90 90),Z459,Z459⟩,⟨Z1482,Z6054,Z1482,Z1482⟩,⟨(R u113 Z2529 113),(R Z7111 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3661⟩,⟨⟨Z710,(R Z5265 u120 120),Z710,Z710⟩,⟨(R Z1896 u33 33),(R Z6314 u35 35),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2874,(R (R Z7494 u40 40) u88 88),Z2874,Z2874⟩,Z4006⟩,⟨⟨Z935,(R (R Z5535 u26 26) u90 90),Z935,Z935⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z6638 u40 40),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,(R u127 Z3165 127),(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28349 ok28349)
