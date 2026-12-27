import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s15427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981396) (lf 57349) (lf 57349)) (node (lf 12175256455500754599946) (lf 127550597431391) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1135043461982863588) (lf 12885450816)) (node (node (lf 12282159239) (lf 936853734980976648) (lf 12282159239) (lf 12282159239)) (node (lf 64327403610181) (lf 1044926379994726438) (lf 64327403610181) (lf 64327403610181)) (lf 1007727) (lf 11677319184)) (node (node (lf 127005338443943) (lf 115455096930346) (lf 127005338443943) (lf 127005338443943)) (lf 16980386013) (lf 3408193) (lf 16643981336)) (node (node (lf 106115288719529) (lf 107764958199876) (lf 106115288719529) (lf 106115288719529)) (lf 13282196222757368004648) (lf 3424633) (lf 131952670539816))) (node (node (node (lf 2617319431) (lf 1008919572671791182) (lf 2617319431) (lf 2617319431)) (node (lf 44535523139655) (lf 1044909887320309768) (lf 44535523139655) (lf 44535523139655)) (lf 66528306077785) (lf 1080977173353726030)) (node (node (lf 10478020867438799962132) (lf 122607492284436) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1777753) (lf 12348915772) (lf 1777753) (lf 1777753)) (lf 8658067553) (lf 1116998268757737488)) (node (node (lf 128105521160359) (lf 1004423675128807474) (lf 128105521160359) (lf 128105521160359)) (lf 123709890961617) (lf 3162443) (lf 1117024657037197336)) (node (node (lf 8389107771) (lf 936859779543466058) (lf 8389107771) (lf 8389107771)) (lf 13429788193594314408036) (lf 13086457872) (lf 123156980039726))) (node (node (node (lf 11275411590) (lf 1135030259721961556) (lf 11275411590) (lf 11275411590)) (node (lf 53331750412305) (lf 936846584397053972) (lf 53331750412305) (lf 53331750412305)) (lf 1121531562716496056) (lf 1135030264486920288)) (node (node (lf 1564833) (lf 122610311200788) (lf 1564833) (lf 1564833)) (node (lf 136354476007638) (lf 120953527566396) (lf 136354476007638) (lf 136354476007638)) (lf 3326217) (lf 1117024657037197328)) (node (node (lf 3154452497) (lf 134155385372788) (lf 3154452497) (lf 3154452497)) (lf 1925315) (lf 3277139) (lf 1080969471201902620)) (node (node (lf 12953567416) (lf 972891875097378896) (lf 12953567416) (lf 12953567416)) (lf 16040714415) (lf 1597468) (lf 8855446061760190873654))) (node (node (node (lf 5570453523) (lf 74773166374920) (lf 5570453523) (lf 5570453523)) (node (lf 1089990970954113218) (lf 120952453562388) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9298289549712696230074) (lf 105557411463184)) (node (node (lf 2214797329) (lf 945847187588923430) (lf 2214797329) (lf 2214797329)) (lf 9224371956382669815962) (lf 3522847) (lf 1116988373152940056)) (node (node (lf 133053122240658) (lf 891820491177246788) (lf 133053122240658) (lf 133053122240658)) (lf 1892455) (lf 3539297) (lf 1135026961187029020)) (node (node (lf 11953940565910645915652) (lf 122609640243282) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7718199347) (lf 107214598209590) (lf 7896134310629814681664)))) (node (node (node (node (lf 548869) (lf 123159932829786) (lf 548869) (lf 548869)) (node (lf 15772278987) (lf 134155384815724) (lf 15772278987) (lf 15772278987)) (lf 138554908754148) (lf 14362001443)) (node (node (lf 10330320810210796666888) (lf 1004421473286946824) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 51132995510293) (lf 1044926379994873894) (lf 51132995510293) (lf 51132995510293)) (lf 2056439) (lf 1135002771930857488)) (node (node (lf 1035923583082487942) (lf 12818677802) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 778327) (lf 3547567) (lf 1117005965339246616)) (node (node (lf 136351858475176) (lf 909835982755938374) (lf 136351858475176) (lf 136351858475176)) (lf 132506789388457) (lf 3187075) (lf 1008898681950863400))) (node (node (node (lf 11208302727) (lf 8855401038958056620110) (lf 11208302727) (lf 11208302727)) (node (lf 114912858300615) (lf 1044909887320457224) (lf 114912858300615) (lf 114912858300615)) (lf 13872528070710259515480) (lf 123158389325908)) (node (node (lf 10478164998020038606868) (lf 107758515421204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66526963769431) (lf 972891881070067792) (lf 66526963769431) (lf 66526963769431)) (lf 8658034753) (lf 14362001424)) (node (node (lf 15637749897) (lf 107764488331332) (lf 15637749897) (lf 15637749897)) (lf 1013431976714698912) (lf 3359055) (lf 819750793317302300)) (node (node (lf 68723839311901) (lf 972888576562495562) (lf 68723839311901) (lf 68723839311901)) (lf 1639378441600868452) (lf 107214866432024) (lf 1008901980485746734))) (node (node (node (lf 3154255887) (lf 9298167937122211463254) (lf 3154255887) (lf 3154255887)) (node (lf 1513262256791076880) (lf 111063023042580) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 8389615675) (lf 100059182202896)) (node (node (lf 1826971) (lf 14966161428) (lf 1826971) (lf 1826971)) (node (lf 136354476007638) (lf 9002920942854914785348) (lf 136354476007638) (lf 136354476007638)) (lf 3408153) (lf 229400)) (node (node (lf 7583686673) (lf 108858027065404) (lf 7583686673) (lf 7583686673)) (lf 7315726437) (lf 3342681) (lf 16107044892)) (node (node (lf 581699) (lf 1004423677142073424) (lf 581699) (lf 581699)) (lf 7584194641) (lf 123158389325852) (lf 123157785346106))) (node (node (node (lf 945853788618670227) (lf 122607895642120) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 51133264076883) (lf 945863679390810132) (lf 51133264076883) (lf 51133264076883)) (lf 68727329235005) (lf 123151744991248)) (node (node (lf 6509830161) (lf 1044926379995160614) (lf 6509830161) (lf 6509830161)) (lf 53332555816989) (lf 3309867) (lf 102260219002904)) (node (node (lf 7852236851) (lf 909834883244310596) (lf 7852236851) (lf 7852236851)) (lf 16040927463) (lf 3309923) (lf 783718699776720936)) (node (node (lf 12027664488512300269574) (lf 1004423677678944344) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16443662515) (lf 1080971125167358006) (lf 9298239982621621616704)))) (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (node (lf 14832722117) (lf 1044909887320129544) (lf 14832722117) (lf 14832722117)) (lf 8121147447) (lf 16107724912)) (node (node (lf 10330573015638421438472) (lf 74774039224328) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48934106587207) (lf 114361557975082) (lf 48934106587207) (lf 48934106587207)) (lf 2023663) (lf 1080963973643681808)) (node (node (lf 2751782921) (lf 105015709941810) (lf 2751782921) (lf 2751782921)) (lf 1827031) (lf 3260741) (lf 1008923970718318616)) (node (node (lf 94905178124558541550665754) (lf 990900776048754758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1117020816129425576) (lf 3441021) (lf 8264961095818015064110))) (node (node (node (lf 13355901063) (lf 9298167932724164952142) (lf 13355901063) (lf 13355901063)) (node (lf 131405532684431) (lf 9003001974662858768392) (lf 131405532684431) (lf 131405532684431)) (lf 136905775554745) (lf 981902379597906006)) (node (node (lf 778273) (lf 111057050353684) (lf 778273) (lf 778273)) (node (lf 53332287332377) (lf 972891874627551292) (lf 53332287332377) (lf 53332287332377)) (lf 3162371) (lf 16643981328)) (node (node (lf 10994736881380117200906) (lf 114361558098000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 942181) (lf 3211601) (lf 1080959575597105180)) (node (node (lf 516151) (lf 1044946177043005514) (lf 516151) (lf 516151)) (lf 16175194347) (lf 117660831105048) (lf 9298239972726016966702))) (node (node (node (lf 5301985295) (lf 9150666047623862812768) (lf 5301985295) (lf 5301985295)) (node (lf 131956429430990) (lf 127555697704980) (lf 131956429430990) (lf 131956429430990)) (lf 16980599019) (lf 5637341200)) (node (node (lf 1564815) (lf 1004400584578973734) (lf 1564815) (lf 1564815)) (node (lf 104576584825608357357961242) (lf 9002956971651933814852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773) (lf 123151744991256)) (node (node (lf 7583834129) (lf 122609640030268) (lf 7583834129) (lf 7583834129)) (lf 7315693637) (lf 3277149) (lf 981897974504865820)) (node (node (lf 1630403) (lf 114362027966544) (lf 1630403) (lf 1630403)) (lf 16175186152) (lf 13087604776) (lf 9298239979323086733370))) (node (node (node (lf 5704491029) (lf 882810539452432392) (lf 5704491029) (lf 5704491029)) (node (lf 51132995625029) (lf 1098987168514752532) (lf 51132995625029) (lf 51132995625029)) (lf 139105000128732) (lf 783718697226534928)) (node (node (lf 352291) (lf 1098969576328912934) (lf 352291) (lf 352291)) (lf 68725987057749) (lf 3408183) (lf 105558753935384)) (node (node (lf 1499191) (lf 1004418178778546244) (lf 1499191) (lf 1499191)) (lf 16040911015) (lf 3309929) (lf 8855274917277769089064)) (node (node (lf 127008023109831) (lf 1098997064119607384) (lf 127008023109831) (lf 127008023109831)) (lf 16309182643) (lf 927848738104918074) (lf 123159127523406)))) (node (node (node (node (lf 1409359877) (lf 138554572243056) (lf 1409359877) (lf 1409359877)) (node (lf 1712325) (lf 7231871349203642138632) (lf 1712325) (lf 1712325)) (lf 16577880279) (lf 963883583041880142)) (node (node (lf 6107389979) (lf 91265840758804) (lf 6107389979) (lf 6107389979)) (node (lf 8191327264458147414166) (lf 7969876243231931924530) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1958079) (lf 1080966172666970128)) (node (node (lf 12416524455) (lf 1004410480989077554) (lf 12416524455) (lf 12416524455)) (lf 106389051217826615441096736) (lf 3211591) (lf 1135026961187029016)) (node (node (lf 1126004372998078618) (lf 108858899685446) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315742763) (lf 3383707) (lf 9150449847353957941294))) (node (node (node (lf 9740061023700435124228) (lf 1008926169741606996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781650092566125265038) (lf 91263491948564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905641107641) (lf 1117012567442522202)) (node (node (lf 86441664369572614215221262) (lf 115455096930324) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12691792317210438565912) (lf 990907372917112892) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3318163) (lf 131948912214032)) (node (node (lf 130854635823270) (lf 122610043519064) (lf 130854635823270) (lf 130854635823270)) (lf 1990885) (lf 3342673) (lf 12482723868)) (node (node (lf 1564855) (lf 1098989367538212938) (lf 1564855) (lf 1564855)) (lf 16040943823) (lf 136352529055768) (lf 131953610063926))) (node (node (node (lf 5435957257) (lf 74773166194696) (lf 5435957257) (lf 5435957257)) (node (lf 102158438002440724053245970) (lf 108856349261844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315707) (lf 138546786795536)) (node (node (lf 2214830105) (lf 1004410480183771174) (lf 2214830105) (lf 2214830105)) (node (lf 9224371956933029675210) (lf 9002956974950468698186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359007) (lf 864786790262095896)) (node (node (lf 133602945163411) (lf 127558314950716) (lf 133602945163411) (lf 133602945163411)) (lf 1908965) (lf 3440993) (lf 131948912214044)) (node (node (lf 1459221260487139394) (lf 1004423677276291154) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1990771) (lf 107214061338670) (lf 123158187999296))) (node (node (node (lf 5838675991) (lf 891787499385962504) (lf 5838675991) (lf 5838675991)) (node (lf 46734814781461) (lf 990907372917112852) (lf 46734814781461) (lf 46734814781461)) (lf 1056891) (lf 1080956277062172688)) (node (node (lf 88859811084653856798556166) (lf 107758515421226) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12839492374438441861204) (lf 3440955) (lf 688152)) (node (node (lf 135802102669479) (lf 1004423676336767044) (lf 135802102669479) (lf 135802102669479)) (lf 1908841) (lf 3309933) (lf 11274977320)) (node (node (lf 1035945575395639430) (lf 120953527591004) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121131093) (lf 1080971125435793466) (lf 14362001492))))) (node (node (node (node (node (lf 90117) (lf 119861129461846) (lf 90117) (lf 90117)) (node (lf 12175328513094792527882) (lf 1099005860212703327) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1135043461982863588) (lf 13087801408)) (node (node (lf 14429642887) (lf 936823495659749384) (lf 14429642887) (lf 14429642887)) (node (lf 48933972254741) (lf 936849888703545382) (lf 48933972254741) (lf 48933972254741)) (lf 1007711) (lf 95663149137936)) (node (node (lf 100616656707719) (lf 118753631862826) (lf 100616656707719) (lf 100616656707719)) (lf 1826911) (lf 3440961) (lf 113255335444504)) (node (node (lf 136902151184567) (lf 107759388057668) (lf 136902151184567) (lf 136902151184567)) (lf 136905372803303) (lf 3449251) (lf 136350717116456))) (node (node (node (lf 4764803079) (lf 1117005965339295822) (lf 4764803079) (lf 4764803079)) (node (lf 61028331806791) (lf 101164197052424) (lf 61028331806791) (lf 61028331806791)) (lf 70926621024345) (lf 1135020368882270286)) (node (node (lf 10478164982626875818004) (lf 12348809236) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 53332287348821) (lf 134152767569980) (lf 53332287348821) (lf 53332287348821)) (lf 8658067521) (lf 1135012667535654928)) (node (node (lf 128104447402121) (lf 122607492759602) (lf 128104447402121) (lf 128104447402121)) (lf 123709890961569) (lf 3195211) (lf 1135043453861691416)) (node (node (lf 68723570860061) (lf 1004417079669555274) (lf 68723570860061) (lf 68723570860061)) (lf 1639371844329750628) (lf 1597456) (lf 131953073193006))) (node (node (node (lf 1376393) (lf 1135039055815114836) (lf 1376393) (lf 1376393)) (node (lf 62127843434513) (lf 12348522516) (lf 62127843434513) (lf 62127843434513)) (lf 8389615731) (lf 1135043458626453624)) (node (node (lf 1826977) (lf 127550328922132) (lf 1826977) (lf 1826977)) (node (lf 15034163414) (lf 1098999263142838332) (lf 15034163414) (lf 15034163414)) (lf 3178773) (lf 1135039055815114768)) (node (node (lf 7583686697) (lf 107764957872188) (lf 7583686697) (lf 7583686697)) (lf 1990851) (lf 3178841) (lf 14362001436)) (node (node (lf 12953567392) (lf 1004421478118785104) (lf 12953567392) (lf 12953567392)) (lf 1974385) (lf 113262784528412) (lf 9298239977124063477814))) (node (node (node (lf 12013723795) (lf 860285394489851912) (lf 12013723795) (lf 12013723795)) (node (lf 1089988771729391762) (lf 127550328635412) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2072701) (lf 229392)) (node (node (lf 4362346521) (lf 1004418176765280294) (lf 4362346521) (lf 4362346521)) (lf 1810525) (lf 3162407) (lf 12214255640)) (node (node (lf 133053390676114) (lf 891820484734795844) (lf 133053390676114) (lf 133053390676114)) (lf 7047274567) (lf 3162467) (lf 1080987063388209180)) (node (node (lf 15302435010) (lf 1098993765584617535) (lf 15302435010) (lf 15302435010)) (lf 16577896691) (lf 963877534855512118) (lf 1080969471202066496)))) (node (node (node (node (lf 90119) (lf 131956025983066) (lf 90119) (lf 90119)) (node (lf 129207314800843) (lf 747672307484491784) (lf 129207314800843) (lf 129207314800843)) (lf 138555110105316) (lf 14362894422)) (node (node (lf 10330573015638421454868) (lf 1044940126038065160) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 64327672045589) (lf 8560172046994641551398) (lf 64327672045589) (lf 64327672045589)) (lf 2056431) (lf 864791188308672528)) (node (node (lf 1035927981128999046) (lf 7248535594) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 778319) (lf 3178821) (lf 119852807913496)) (node (node (lf 136352328261800) (lf 936857580520210502) (lf 136352328261800) (lf 136352328261800)) (lf 136905372803241) (lf 3219847) (lf 1080956277062533160))) (node (node (node (lf 13355786375) (lf 9298122896727891165262) (lf 13355786375) (lf 13355786375)) (node (lf 131405666967751) (lf 8117450172732132589576) (lf 131405666967751) (lf 131405666967751)) (lf 13872496543863466164312) (lf 131954482479188)) (node (node (lf 10478164998020239958036) (lf 122608700391444) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 53332287348761) (lf 118759604715608) (lf 53332287348761) (lf 53332287348761)) (lf 8657969249) (lf 14630469648)) (node (node (lf 128105521160329) (lf 108864470450246) (lf 128105521160329) (lf 128105521160329)) (lf 1013431976446263456) (lf 3457359) (lf 864786790262095900)) (node (node (lf 8389107741) (lf 1004421477716131914) (lf 8389107741) (lf 8389107741)) (lf 1957999) (lf 1597464) (lf 9150593962542034059310))) (node (node (node (lf 5301739535) (lf 8855446081551400173658) (lf 5301739535) (lf 5301739535)) (node (lf 15101206735) (lf 114361557975060) (lf 15101206735) (lf 15101206735)) (lf 8255332443) (lf 102258473893904)) (node (node (lf 1237135) (lf 134148203995156) (lf 1237135) (lf 1237135)) (node (lf 16644833497) (lf 9002947964452679057476) (lf 16644833497) (lf 16644833497)) (lf 3424537) (lf 113254932381720)) (node (node (lf 4362412049) (lf 122608834625596) (lf 4362412049) (lf 4362412049)) (lf 7852597349) (lf 3391835) (lf 16643981340)) (node (node (lf 614467) (lf 1044949475577888848) (lf 614467) (lf 614467)) (lf 7584161873) (lf 136352529055772) (lf 131953878499386))) (node (node (node (lf 1946361877) (lf 105012487749640) (lf 1946361877) (lf 1946361877)) (node (lf 48933972369477) (lf 972885277557686292) (lf 48933972369477) (lf 48933972369477)) (lf 68726792364093) (lf 131948911755280)) (node (node (lf 6510092321) (lf 1044957720237375526) (lf 6510092321) (lf 6510092321)) (lf 68725718605909) (lf 3178801) (lf 1116994970222805016)) (node (node (lf 7852154901) (lf 936856487451033668) (lf 7852154901) (lf 7852154901)) (lf 15638257863) (lf 3342691) (lf 100066832859176)) (node (node (lf 12027736546106338197510) (lf 1044953867785855064) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577880275) (lf 1116999922186387510) (lf 13825114190)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (node (lf 1663173) (lf 747672307753074696) (lf 1663173) (lf 1663173)) (lf 7986667575) (lf 16644595832)) (node (node (lf 1269787) (lf 1098953083654496264) (lf 1269787) (lf 1269787)) (node (lf 119311441748167) (lf 118759604551722) (lf 119311441748167) (lf 119311441748167)) (lf 2023647) (lf 1116992771199516688)) (node (node (lf 7046766631) (lf 122607895986226) (lf 7046766631) (lf 7046766631)) (lf 1827023) (lf 3293509) (lf 1117010363385823256)) (node (node (lf 138001260109979) (lf 1004423676470984774) (lf 138001260109979) (lf 138001260109979)) (lf 1117024664621465768) (lf 3506557) (lf 102266258800686))) (node (node (node (lf 13356032135) (lf 9298239990318203011150) (lf 13356032135) (lf 13356032135)) (node (lf 8781650092566125297862) (lf 1044909887589253128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775456441) (lf 1008923977362178134)) (node (node (lf 221207) (lf 122609103093780) (lf 221207) (lf 221207)) (node (lf 66526426865689) (lf 1044949469739221052) (lf 66526426865689) (lf 66526426865689)) (lf 3187075) (lf 16912449552)) (node (node (lf 1433647) (lf 122609640865874) (lf 1433647) (lf 1433647)) (lf 876647) (lf 3244369) (lf 1135002771930857500)) (node (node (lf 516143) (lf 1044946171204460618) (lf 516143) (lf 516143)) (lf 16175194343) (lf 119859854393368) (lf 102266795671606))) (node (node (node (lf 11745222791) (lf 9298240000213807661152) (lf 11745222791) (lf 11745222791)) (node (lf 50033618231379) (lf 12348915732) (lf 50033618231379) (lf 50033618231379)) (lf 16980599003) (lf 123151744958480)) (node (node (lf 1826959) (lf 122607895887910) (lf 1826959) (lf 1826959)) (node (lf 121510733439179) (lf 9002983993249698086980) (lf 121510733439179) (lf 121510733439179)) (lf 3440925) (lf 136347495137304)) (node (node (lf 1369155863667130408) (lf 118753631862844) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 7852564549) (lf 3318163) (lf 117653516222492)) (node (node (lf 1663171) (lf 114356457824336) (lf 1663171) (lf 1663171)) (lf 16175186128) (lf 1008913530189774888) (lf 113262583201856))) (node (node (node (lf 83418980732527781374738436) (lf 882780300131205128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64327672045651) (lf 1098989367538040852) (lf 64327672045651) (lf 64327672045651)) (lf 16980590836) (lf 864783491727163408)) (node (node (lf 1876137) (lf 1099000915765919782) (lf 1876137) (lf 1876137)) (lf 53332555767837) (lf 3424567) (lf 1008911876090232856)) (node (node (lf 11437260579116744491030) (lf 972885278027612228) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16577781959) (lf 3178861) (lf 105564391079976)) (node (node (lf 1035945575865442498) (lf 1099000919121363032) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2007157) (lf 107214866645050) (lf 131955220676686)))) (node (node (node (node (lf 4630585349) (lf 138555109113976) (lf 4630585349) (lf 4630585349)) (node (lf 1810641) (lf 747672312182259720) (lf 1810641) (lf 1810641)) (lf 16577781975) (lf 981897981551394894)) (node (node (lf 12550627475) (lf 122606686879764) (lf 12550627475) (lf 12550627475)) (node (lf 9076798002144061571222) (lf 9002947954557074407474) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1126035162746568894) (lf 12885426192)) (node (node (lf 11342766217) (lf 1004411580500721714) (lf 11342766217) (lf 11342766217)) (lf 106390194929471084095537184) (lf 3227975) (lf 1080987063388209176)) (node (node (lf 137451705688218) (lf 1098987168514957382) (lf 137451705688218) (lf 137451705688218)) (lf 7181262891) (lf 3408255) (lf 9298023799943902789678))) (node (node (node (lf 9740061028098481635332) (lf 1135026961187029076) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781650092016033906830) (lf 1044926379994693652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136904835801273) (lf 1135026965952036954)) (node (node (lf 1319067) (lf 122609640030228) (lf 1319067) (lf 1319067)) (node (lf 12691900403601495457816) (lf 990910671452045372) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3326211) (lf 1080987063388209168)) (node (node (lf 130854635823246) (lf 122610311954524) (lf 130854635823246) (lf 130854635823246)) (lf 1876163) (lf 3162451) (lf 1080966172666970140)) (node (node (lf 1564847) (lf 1099000918181838922) (lf 1564847) (lf 1564847)) (lf 16040943791) (lf 138551552344088) (lf 136351656640566))) (node (node (node (lf 1204243) (lf 747672311309844488) (lf 1204243) (lf 1204243)) (node (lf 102158438020456222074355730) (lf 111055640952852) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846250203) (lf 95660598853648)) (node (node (lf 2214830097) (lf 1004411579695415334) (lf 2214830097) (lf 2214830097)) (node (lf 8191345281055680184474) (lf 9002956978249003581520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408159) (lf 11677319192)) (node (node (lf 133603213598867) (lf 7248535612) (lf 133603213598867) (lf 133603213598867)) (lf 16443547845) (lf 3473761) (lf 138546787287068)) (node (node (lf 1459212463387459588) (lf 1044950569250971730) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7852679251) (lf 878304194132918326) (lf 131954281152576))) (node (node (node (lf 5838921751) (lf 1004411577682149384) (lf 5838921751) (lf 5838921751)) (node (lf 64327135158293) (lf 1098993765584617492) (lf 64327135158293) (lf 64327135158293)) (lf 1056887) (lf 819750793317302288)) (node (node (lf 88859811120682653817520134) (lf 111057050353706) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15101305051) (lf 3506491) (lf 14630469656)) (node (node (lf 9076653869361651925142) (lf 1044942878508122180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13282196226605860044900) (lf 3285391) (lf 117659019165736)) (node (node (lf 8486466157489704943750) (lf 122610311331932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389566549) (lf 1116999922454822970) (lf 14630469716))))) (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (node (lf 12175328519691862294538) (lf 1099005867393450088) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 138555110105330) (lf 13826023502)) (node (node (lf 14429905047) (lf 945830694914506760) (lf 14429905047) (lf 14429905047)) (node (lf 64327403610133) (lf 972878685722574886) (lf 64327403610133) (lf 64327403610133)) (lf 974943) (lf 1080959575597105168)) (node (node (lf 819750800968704134) (lf 122610311200810) (lf 819750800968704134) (lf 819750800968704134)) (lf 794719) (lf 3506497) (lf 963883575726948376)) (node (node (lf 136901614297257) (lf 1098986069003329604) (lf 136901614297257) (lf 136901614297257)) (lf 132506789404841) (lf 3506553) (lf 138549740404776))) (node (node (node (lf 4764917767) (lf 8043744299713359953998) (lf 4764917767) (lf 4764917767)) (node (lf 100949364644900102929465358) (lf 972878683709308936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 113643749955258445950943320) (lf 117660831105108)) (node (node (lf 85837127663781805736280084) (lf 14966784020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66526426882133) (lf 972885284000301124) (lf 66526426882133) (lf 66526426882133)) (lf 8658034801) (lf 13825064976)) (node (node (lf 12416524425) (lf 1099000916571226162) (lf 12416524425) (lf 12416524425)) (lf 123709890896033) (lf 3244363) (lf 11274616860)) (node (node (lf 4362575901) (lf 945866978798223434) (lf 4362575901) (lf 4362575901)) (lf 1639378441600868458) (lf 13086916624) (lf 136351119769646))) (node (node (node (lf 5033517067) (lf 8265123247394833252438) (lf 5033517067) (lf 5033517067)) (node (lf 62128917192721) (lf 107764488110100) (lf 62128917192721) (lf 62128917192721)) (lf 8389615723) (lf 1879244816)) (node (node (lf 1269911) (lf 127558314950676) (lf 1269911) (lf 1269911)) (node (lf 136354476007638) (lf 127550597431356) (lf 136354476007638) (lf 136354476007638)) (lf 3326229) (lf 1135043453861691408)) (node (node (lf 4362461201) (lf 107758515421244) (lf 4362461201) (lf 4362461201)) (lf 1089999768121016514) (lf 3211609) (lf 14630469660)) (node (node (lf 106115624272032) (lf 990906280049344592) (lf 106115624272032) (lf 106115624272032)) (lf 62129722695761) (lf 13086916636) (lf 105565599039546))) (node (node (node (lf 12013756563) (lf 1004400582565707784) (lf 12013756563) (lf 12013756563)) (node (lf 1089990970752647314) (lf 7248248852) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 68727329366109) (lf 113254932381712)) (node (node (lf 6509830169) (lf 972868785353195558) (lf 6509830169) (lf 6509830169)) (lf 53332555817045) (lf 3309863) (lf 1135007169977434136)) (node (node (lf 1089973376620322962) (lf 1004411581708681284) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7047274535) (lf 3195235) (lf 1135030259721961500)) (node (node (lf 1630279) (lf 1099000918718709842) (lf 1630279) (lf 1630279)) (lf 16846332147) (lf 981891933365026870) (lf 9150593972437638709312)))) (node (node (node (node (lf 155655) (lf 136354072559706) (lf 155655) (lf 155655)) (node (lf 1053962173398212802) (lf 101164196724744) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2023543) (lf 14631329882)) (node (node (lf 10330573011789929414664) (lf 1044909887320743944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64327135043605) (lf 1044926380263669798) (lf 64327135043605) (lf 64327135043605)) (lf 2056415) (lf 12214255632)) (node (node (lf 1035927981531652230) (lf 134148203995178) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1843423) (lf 3195205) (lf 123151745450008)) (node (node (lf 1531963) (lf 1004418178912763974) (lf 1531963) (lf 1531963)) (lf 1117024664621465828) (lf 3391869) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 8265123242996786741326) (lf 13355835527) (lf 13355835527)) (node (lf 131405532717255) (lf 8560172030501967134728) (lf 131405532717255) (lf 131405532717255)) (lf 13872528070710259417176) (lf 136352529055828)) (node (node (lf 270363) (lf 108858027065364) (lf 270363) (lf 270363)) (node (lf 66526426882073) (lf 972888576092618812) (lf 66526426882073) (lf 66526426882073)) (lf 8657969217) (lf 15033171984)) (node (node (lf 1044936279962468488) (lf 108863999959110) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 843877) (lf 3490127) (lf 11677319196)) (node (node (lf 532543) (lf 990902975072010314) (lf 532543) (lf 532543)) (lf 7584211023) (lf 113262784528408) (lf 9298167915131978907694))) (node (node (node (lf 5301723147) (lf 9298167939321234718810) (lf 5301723147) (lf 5301723147)) (node (lf 16174948559) (lf 115461069619220) (lf 16174948559) (lf 16174948559)) (lf 8255135803) (lf 105557411430416)) (node (node (lf 1564823) (lf 134155384815636) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 7969939303522319876164) (lf 1794139) (lf 1794139)) (lf 3490073) (lf 5637373976)) (node (node (lf 7583834153) (lf 122609103093820) (lf 7583834153) (lf 7583834153)) (lf 7047258181) (lf 3178845) (lf 16912449564)) (node (node (lf 680003) (lf 1044949469739343952) (lf 680003) (lf 680003)) (lf 132507192074449) (lf 138551552344092) (lf 136351925076026))) (node (node (node (lf 46731190542357) (lf 74773166522376) (lf 46731190542357) (lf 46731190542357)) (node (lf 64327403610195) (lf 990899676335603732) (lf 64327403610195) (lf 64327403610195)) (lf 114852675792889672658288700) (lf 136347495137296)) (node (node (lf 15101075617) (lf 91266713640998) (lf 15101075617) (lf 15101075617)) (lf 51133398294557) (lf 3375413) (lf 1135009369000722456)) (node (node (lf 7852236821) (lf 936856481008582724) (lf 7852236821) (lf 7852236821)) (lf 15638257831) (lf 3178857) (lf 819747496795750440)) (node (node (lf 12027736550504384708614) (lf 1044957723592818776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880243) (lf 1135014320695902262) (lf 117661569302606)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (node (lf 1810635) (lf 828753600028393480) (lf 1810635) (lf 1810635)) (lf 16712130775) (lf 16913031292)) (node (node (lf 3959660571) (lf 1099000913752653832) (lf 3959660571) (lf 3959660571)) (node (lf 135804116164807) (lf 118753161871402) (lf 135804116164807) (lf 135804116164807)) (lf 2023615) (lf 1135007169977434128)) (node (node (lf 57727112241161) (lf 122607492366386) (lf 57727112241161) (lf 57727112241161)) (lf 1843297) (lf 3342661) (lf 1008926169741606936)) (node (node (lf 104466155454618) (lf 1044943978019749958) (lf 104466155454618) (lf 104466155454618)) (lf 1117024664621449384) (lf 3539325) (lf 105564793733166))) (node (node (node (lf 1122313) (lf 9298276019115222040654) (lf 1122313) (lf 1122313)) (node (lf 8191291231262545068174) (lf 9003056017858387312648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641238745) (lf 1135024766928781398)) (node (node (lf 778267) (lf 114355585286164) (lf 778267) (lf 778267)) (node (lf 66526963769369) (lf 114356457701436) (lf 66526963769369) (lf 66526963769369)) (lf 3219847) (lf 1080977167783411728)) (node (node (lf 3154468903) (lf 118760075100248) (lf 3154468903) (lf 3154468903)) (lf 106994141370981130044981282) (lf 3260753) (lf 12214255644)) (node (node (lf 1581247) (lf 111063493083210) (lf 1581247) (lf 1581247)) (lf 16175194319) (lf 123158389325848) (lf 105565330604086))) (node (node (node (lf 13892968591) (lf 12818571284) (lf 13892968591) (lf 13892968591)) (node (lf 102158438020456222141603906) (lf 134152767569940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980598971) (lf 131948911722512)) (node (node (lf 8191210140627507527822) (lf 105014501015590) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138003542139091) (lf 9003002007648207601732) (lf 138003542139091) (lf 138003542139091)) (lf 3490077) (lf 138546786828312)) (node (node (lf 1466419) (lf 122610042732604) (lf 1466419) (lf 1466419)) (lf 16443580645) (lf 3375457) (lf 119852807913500)) (node (node (lf 1728707) (lf 1098992666073096272) (lf 1728707) (lf 1728707)) (lf 132507124957392) (lf 1135014319756378152) (lf 12885590080))) (node (node (node (lf 1237015) (lf 1004410478170505224) (lf 1237015) (lf 1237015)) (node (lf 51132995624981) (lf 1098992666072973332) (lf 51132995624981) (lf 51132995624981)) (lf 16980590812) (lf 11274616848)) (node (node (lf 1867944) (lf 14965768234) (lf 1867944) (lf 1867944)) (lf 68725987057693) (lf 3359035) (lf 1080969471201902616)) (node (node (lf 11437512784544503578646) (lf 1004421477313478724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16577781927) (lf 3195245) (lf 864783493069537320)) (node (node (lf 963883583311200390) (lf 1044956066809110620) (lf 963883583311200390) (lf 963883583311200390)) (lf 68727597867093) (lf 981891933633462330) (lf 136353267253326)))) (node (node (node (node (lf 4630683653) (lf 963883575726997582) (lf 4630683653) (lf 4630683653)) (node (lf 1810629) (lf 9002758780282980319240) (lf 1810629) (lf 1810629)) (lf 16577650871) (lf 1008919579315667022)) (node (node (lf 14698111123) (lf 6375686164) (lf 14698111123) (lf 14698111123)) (node (lf 9076798002144061472918) (lf 108863999754300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658067577) (lf 105558753935376)) (node (node (lf 15637749927) (lf 936853737799548978) (lf 15637749927) (lf 15637749927)) (lf 106390194929471084095471648) (lf 3260743) (lf 1117015860944044056)) (node (node (lf 4362575931) (lf 1099000917913403462) (lf 4362575931) (lf 4362575931)) (lf 16040943819) (lf 3441023) (lf 113261375242286))) (node (node (node (lf 11275411590) (lf 1080987063388209236) (lf 11275411590) (lf 11275411590)) (node (lf 1712209) (lf 12348375060) (lf 1712209) (lf 1712209)) (lf 1121531563521933528) (lf 1080987068958376032)) (node (node (lf 1319063) (lf 122610042732564) (lf 1319063) (lf 1319063)) (node (lf 12691900407449987498008) (lf 118754504278076) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3178761) (lf 1117015860944044048)) (node (node (lf 1071961176664227982) (lf 127555697705055) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990887) (lf 3195219) (lf 12885426204)) (node (node (lf 1581121) (lf 945870277333106768) (lf 1581121) (lf 1581121)) (lf 16040911055) (lf 107214597963804) (lf 138550679928886))) (node (node (node (lf 3422724115) (lf 1004393985495842824) (lf 3422724115) (lf 3422724115)) (node (lf 133605361377491) (lf 114354578489364) (lf 133605361377491) (lf 133605361377491)) (lf 16846250171) (lf 100059182235664)) (node (node (lf 4362346525) (lf 909818390569893926) (lf 4362346525) (lf 4362346525)) (node (lf 9224371956933029675162) (lf 9002984000946279481426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440927) (lf 1008901980485435416)) (node (node (lf 102266796662930) (lf 14966161468) (lf 102266796662930) (lf 102266796662930)) (lf 2007269) (lf 3490145) (lf 1008923970718318620)) (node (node (lf 1459221259480481796) (lf 1044957723190165586) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7852679219) (lf 13087719478) (lf 136352327729216))) (node (node (node (lf 12282159251) (lf 909832137216704520) (lf 12282159251) (lf 12282159251)) (node (lf 51133264076869) (lf 1098997064119549972) (lf 51133264076869) (lf 51133264076869)) (lf 1056863) (lf 837765192095219728)) (node (node (lf 100617059377319) (lf 114362027737130) (lf 100617059377319) (lf 100617059377319)) (lf 139103322218715) (lf 3350935) (lf 15033171992)) (node (node (lf 9076653869361651826838) (lf 1044942872669577284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 108807751488355205487820840) (lf 3482023) (lf 119858042454056)) (node (node (lf 1663051) (lf 1099000919389798492) (lf 1663051) (lf 1663051)) (lf 139104933028083) (lf 1135014320964337722) (lf 15033172052))))) (node (node (node (node (node (lf 286725) (lf 131955757547606) (lf 286725) (lf 286725)) (node (lf 14698537163) (lf 134148204101727) (lf 14698537163) (lf 14698537163)) (lf 136355885498596) (lf 1597524)) (node (node (lf 48929945329673) (lf 972852292678778888) (lf 48929945329673) (lf 48929945329673)) (node (lf 64327672045637) (lf 990883183661121574) (lf 64327672045637) (lf 64327672045637)) (lf 115457138689183988937637950) (lf 1116988373152940048)) (node (node (lf 1035927981531660455) (lf 127556167467050) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 778331) (lf 3522881) (lf 981897974504865816)) (node (node (lf 136902151184553) (lf 1099000917779185732) (lf 136902151184553) (lf 136902151184553)) (lf 136905372803301) (lf 3539321) (lf 981877083783987240))) (node (node (node (lf 4765048839) (lf 8265105228598277226574) (lf 4765048839) (lf 4765048839)) (node (lf 100949364644900102929432590) (lf 972852292208787464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13872528070710259515496) (lf 119859854393428)) (node (node (lf 10478164998020239958042) (lf 14965768212) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 48934106603545) (lf 972888582535184458) (lf 48934106603545) (lf 48934106603545)) (lf 8658034785) (lf 688144)) (node (node (lf 15637881001) (lf 14966784060) (lf 15637881001) (lf 15637881001)) (lf 1013431976714764496) (lf 3293515) (lf 92364614205468)) (node (node (lf 8389140541) (lf 1004418179181199434) (lf 8389140541) (lf 8389140541)) (lf 1639378441399517284) (lf 107214597963800) (lf 138550143057966))) (node (node (node (lf 1171471) (lf 9150593984532266614870) (lf 1171471) (lf 1171471)) (node (lf 1513271053890756686) (lf 108863999754260) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615707) (lf 95660598820880)) (node (node (lf 1269903) (lf 7248535572) (lf 1269903) (lf 1269903)) (node (lf 16644776150) (lf 9002902928456405270596) (lf 16644776150) (lf 16644776150)) (lf 3375385) (lf 105557411463192)) (node (node (lf 7583834159) (lf 122608700391484) (lf 7583834159) (lf 7583834159)) (lf 1876069) (lf 3277145) (lf 15033171996)) (node (node (lf 565315) (lf 990906273606893648) (lf 565315) (lf 565315)) (lf 7584194665) (lf 119859854393372) (lf 8855301948771138011194))) (node (node (node (lf 14161436819) (lf 101164197339144) (lf 14161436819) (lf 14161436819)) (node (lf 8929206034056095482002) (lf 891820483057057812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727329366077) (lf 119852807454736)) (node (node (lf 4362346513) (lf 1004421475300212774) (lf 4362346513) (lf 4362346513)) (lf 68725987057755) (lf 3162411) (lf 12482723864)) (node (node (lf 4094058517) (lf 909834889686761540) (lf 4094058517) (lf 4094058517)) (lf 6912794663) (lf 3228003) (lf 95668786282536)) (node (node (lf 12027736550504854511682) (lf 990910671653404760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16443662547) (lf 1008913531129298998) (lf 9150666030031676768320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138553095848026) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1712331) (lf 74770817384456) (lf 1712331) (lf 1712331)) (lf 8121147479) (lf 15033983072)) (node (node (lf 10330573015638421454856) (lf 105012488142856) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1761367) (lf 9003056034351061729318) (lf 1761367) (lf 1761367)) (lf 2056383) (lf 1008906378532012048)) (node (node (lf 1384489) (lf 134155384815658) (lf 1384489) (lf 1384489)) (lf 1827035) (lf 3227973) (lf 131948912214040)) (node (node (lf 33539064487979) (lf 1004421477447696454) (lf 33539064487979) (lf 33539064487979)) (lf 1080992019110461608) (lf 3416479) (lf 819750795330633774))) (node (node (node (lf 11208417415) (lf 9150566958536455831630) (lf 11208417415) (lf 11208417415)) (node (lf 113813078204559) (lf 8117513223126915891208) (lf 113813078204559) (lf 113813078204559)) (lf 13872528070710125199448) (lf 138551552344148)) (node (node (lf 270359) (lf 122608834625556) (lf 270359) (lf 270359)) (node (lf 66526963769429) (lf 990902974870536252) (lf 66526963769429) (lf 66526963769429)) (lf 8657838145) (lf 16107044880)) (node (node (lf 10994736874783047434250) (lf 122608835559494) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 876645) (lf 3178833) (lf 1008901980485435420)) (node (node (lf 516155) (lf 1004423676739420234) (lf 516155) (lf 516155)) (lf 7449731119) (lf 13086916632) (lf 9150666020136072118318))) (node (node (node (lf 5301723143) (lf 9298239996915272777818) (lf 5301723143) (lf 5301723143)) (node (lf 16175079633) (lf 120958627840020) (lf 16175079633) (lf 16175079633)) (lf 16980599027) (lf 196624)) (node (node (lf 1826967) (lf 860285396503117862) (lf 1826967) (lf 1826967)) (node (lf 51133398278219) (lf 8117513256112264724548) (lf 51133398278219) (lf 51133398278219)) (lf 3375389) (lf 119852807454744)) (node (node (lf 7583637521) (lf 114362027737148) (lf 7583637521) (lf 7583637521)) (lf 7852630117) (lf 3244381) (lf 963883575726948380)) (node (node (lf 1614019) (lf 1044957723055947856) (lf 1614019) (lf 1614019)) (lf 132507124957392) (lf 878304193193394216) (lf 8855446063959214129210))) (node (node (node (lf 5704458261) (lf 122604673794056) (lf 5704458261) (lf 5704458261)) (node (lf 48933972369429) (lf 1098986069003108372) (lf 48933972369429) (lf 48933972369429)) (lf 114852675792886373586534460) (lf 138546786828304)) (node (node (lf 319523) (lf 1098983323579875366) (lf 319523) (lf 319523)) (lf 68725718605853) (lf 3359031) (lf 12885426200)) (node (node (lf 169332575797298) (lf 945863680263340100) (lf 169332575797298) (lf 169332575797298)) (lf 16040911047) (lf 3211625) (lf 102265856147496)) (node (node (lf 98531217821735768159698950) (lf 118754504335448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846315731) (lf 13087752250) (lf 119860592590926)))) (node (node (node (node (lf 13020315782) (lf 136355548954736) (lf 13020315782) (lf 13020315782)) (node (lf 14832771269) (lf 747672308961034248) (lf 14832771269) (lf 14832771269)) (lf 16712130743) (lf 113262784577614)) (node (node (lf 6107144219) (lf 105014500835348) (lf 6107144219) (lf 6107144219)) (node (lf 9076798002144061571270) (lf 936846584397135922) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1958111) (lf 12482723856)) (node (node (lf 7046766601) (lf 882810542271004722) (lf 7046766601) (lf 7046766601)) (lf 53332555800657) (lf 3162439) (lf 1117012562409111576)) (node (node (lf 137451705688242) (lf 108864469827654) (lf 137451705688242) (lf 137451705688242)) (lf 7315742795) (lf 3359103) (lf 864786791604420654))) (node (node (node (lf 22541666230281) (lf 1008923970718318676) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781650092566125297806) (lf 101166210138132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905641238713) (lf 1008926176385433690)) (node (node (lf 778263) (lf 122609505796116) (lf 778263) (lf 778263)) (node (lf 12691900407449987498068) (lf 1098992666072973372) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3285391) (lf 123151745450000)) (node (node (lf 104465350049934) (lf 118759604609112) (lf 104465350049934) (lf 104465350049934)) (lf 1892581) (lf 3293521) (lf 1080963973643681820)) (node (node (lf 1564859) (lf 111057922941002) (lf 1564859) (lf 1564859)) (lf 16175194287) (lf 131954482479128) (lf 123157516910646))) (node (node (node (lf 1140973577) (lf 122606687084582) (lf 1140973577) (lf 1140973577)) (node (lf 102157552558725185994768402) (lf 107756703416340) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846315739) (lf 136347495104528)) (node (node (lf 1318945) (lf 882796792805621798) (lf 1318945) (lf 1318945)) (node (lf 121510733439131) (lf 9002956972751445442630) (lf 121510733439131) (lf 121510733439131)) (lf 3522845) (lf 11274616856)) (node (node (lf 3959873587) (lf 122610311200828) (lf 3959873587) (lf 3959873587)) (lf 15638241477) (lf 3408225) (lf 123151745450012)) (node (node (lf 1613893) (lf 1004421478253002834) (lf 1613893) (lf 1613893)) (lf 16175136976) (lf 13087653934) (lf 117660629778496))) (node (node (node (lf 3691192343) (lf 891817738707189768) (lf 3691192343) (lf 3691192343)) (node (lf 64327135158341) (lf 972892974139195412) (lf 64327135158341) (lf 64327135158341)) (lf 16980541660) (lf 92364614205456)) (node (node (lf 1368103) (lf 107764957872170) (lf 1368103) (lf 1368103)) (lf 68725718556701) (lf 3391803) (lf 1116998268757737496)) (node (node (lf 101717107957927) (lf 990899676537126980) (lf 101717107957927) (lf 101717107957927)) (lf 15503777959) (lf 3244397) (lf 113260972589096)) (node (node (lf 1035941177349128326) (lf 1044957723861254236) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8389599349) (lf 1008913531397734458) (lf 138552290541646)))) (node (node (node (node (lf 1105927) (lf 981897974504915022) (lf 1105927) (lf 1105927)) (node (lf 120960239354052) (lf 101164196904968) (lf 120960239354052) (lf 120960239354052)) (lf 2039929) (lf 1080977167783411747)) (node (node (lf 14698373275) (lf 97862910623764) (lf 14698373275) (lf 14698373275)) (node (lf 9076798001593970114710) (lf 127555697705020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067569) (lf 1080969471201902608)) (node (node (lf 101716168335497) (lf 1004418177570586674) (lf 101716168335497) (lf 101716168335497)) (lf 106390194929471083827036192) (lf 3293511) (lf 1135030259721961496)) (node (node (lf 4094124061) (lf 936859785985917002) (lf 4094124061) (lf 4094124061)) (lf 13429788193594314408036) (lf 3506559) (lf 11677630510))) (node (node (node (lf 1122438) (lf 1117015860944044116) (lf 1122438) (lf 1122438)) (node (lf 62128917192783) (lf 4026875924) (lf 62128917192783) (lf 62128917192783)) (lf 1121531563521933496) (lf 1117015865977405536)) (node (node (lf 1319055) (lf 120952655151124) (lf 1319055) (lf 1319055)) (node (lf 136904298930391) (lf 1044956066809086012) (lf 136904298930391) (lf 136904298930391)) (lf 3211529) (lf 1135030259721961488)) (node (node (lf 4362461225) (lf 134152767570015) (lf 4362461225) (lf 4362461225)) (lf 1892547) (lf 3227987) (lf 105558753935388)) (node (node (lf 11806492703664705601568) (lf 1004418179583852624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040911023) (lf 107214866432028) (lf 1080963973643927606))) (node (node (node (lf 5570207763) (lf 105012487602184) (lf 5570207763) (lf 5570207763)) (node (lf 133605092909203) (lf 115454224334868) (lf 133605092909203) (lf 133605092909203)) (lf 16846119099) (lf 102258473926672)) (node (node (lf 6509830173) (lf 936839988334166054) (lf 6509830173) (lf 6509830173)) (node (lf 9224371956933029609626) (lf 9003002015344788996178) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490079) (lf 1080959575597105176)) (node (node (lf 133053390700723) (lf 134155384815676) (lf 133053390700723) (lf 133053390700723)) (lf 1876165) (lf 3514795) (lf 1008926169741606940)) (node (node (lf 11953940565910645915652) (lf 115455969452114) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7986896979) (lf 927848737836482614) (lf 138551351017536))) (node (node (node (lf 14429642899) (lf 909801897895477256) (lf 14429642899) (lf 14429642899)) (node (lf 51133264076821) (lf 1098999263142838292) (lf 51133264076821) (lf 51133264076821)) (lf 1007735) (lf 864786790262095888)) (node (node (lf 96218610196615) (lf 114355585286186) (lf 96218610196615) (lf 96218610196615)) (lf 16980353243) (lf 3375425) (lf 16107044888)) (node (node (lf 9076653868811560468630) (lf 1044957722250641476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13282160193960349040680) (lf 3252619) (lf 123156577386536)) (node (node (lf 12175328519692063694914) (lf 127556167499880) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 139104933028069) (lf 12885426211) (lf 16107044948))))))
set_option maxRecDepth 524288 in
private def p15427 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x56c0cc44db9642136a26bc4d70b292d460148108966b0db40844b3386020ca2597c20705bd2c6606f8b18964f081c04f845f05bd2c9603680a496332cb459180a6962b2c7418e4aff86aa0e4257ac4cd0a090b4604b844704a60b42574c3b702752b861e0813a95bf12dc288459f8af6155a2cec1b51629166e28984de8b330d6407a43f1817215aa0b1c4a105ea0c6a033c06707e2058a03ec1b900f9165e1828af48b1f071c57f43bb83760eea2c6c0df1649162e1368ade8b13129c599457f860e2d422bec01b166911462288b188263011409841978376065a2afc1ad165d07860e381e082b3071c0ac455387362c9a296c0c115d104be078812e863b0c1418e41e78392079a0f6c1c903d903ee07780fa81f303bc07c42038396080a0b9c1b102e514260d68ae0837f06b40df41dd838e07720ecc1c703b109660e6825883d307240f441eb839207aa0f7c1c903dd09560e6825484b7073412d4257839a095a112c30b0449137628484dc8a0f142428340b98abe02e226ac55f09a913f62af852c899b157c266400f89fa003a260c4fd098114de2a985368a5715f4295457b8b1e16322a5c58f0a9513de2c784f68acf16642b344bb8b3212ea294c5990a5113d62cc84f489df166427745518af615422a3c57b0a8d153e2bf854e8a6715fc29945258afe14922a2c58b0a8914c62c585308ac716242b144b18b1212c229dc5890a75121e2cd84868ad7167c24345698b3a121a2b3c597090d0cd62b383348acb159419a45638ac60cd2270c56b0669137e2b483348173137c05c44dd89c202e226cc4dd017112ee26c80b8801f12ec00744b18962003a268c0df060a0c742ab858f09a20254052858d089211b42aa859909ea05ac0c8c1af03210b4618382d0844f0c2c113420183960802102c1cb040907fe0e581fe86370c1418d4319860a0c62535c0eb14d50b7618782dc96c7046c01e4b3d836e2cf2596c0e91659099e1f8826695ef071c57b4b1b835e2c6a588c1c91621149e0dd852696c30d5c0f14139837604e211dc31304750b6618782d8841b074c1064235862608d2119c313046508e6189823882fb06e40be417f837205fa130c1d504c12d7e0db8196832b06dc0ca41f983a207e214fc311053d0a76188829c85370c4414d417b837205ea0fbc1d103ed07ce0e881f283eb07440fa426583aa099214bc311052d0a661888298838306d40e042e1861e0b8216dc30f05b50b7e18782de864f0c341934329861a0ca20fdc1d103f52cfe0ea8b3e95f706e457d4b5d8116160e2ac84cb8b06132a26dc4db01712d6e00e81de89e7160c2794b59876e0f425abc10716ab0cdc07a41fb80660ddc0fd4a7780a6005a0efc1c703bd29ae18284af063509b6535826d050a0a045344a6b94ee09ec13b8a6a94ef29dc1468acc959f09ec5674b53894e0abc1798b4901be158405284d78a12135a5a8c099089a094c168431f860a0c7a5a7c36d07210a9615982af054a1c425a6c3b307620d125a5c5590b03160c2c04b49860a037c179831a95bf29bc569826f15a12b5653f8ad504f22b7a5a3c8cd13ca09e44c34b45867e004c0854199836e066201ec02900792d0e009803c96830c4418682c4967f0c3c188826086eb0dd41b8849a8f3305243cc4b3d88aa0662131c1d504c52cee0e8836b03ed2b1e5638ac904422b2a59cc36d020d066e0db819a8cf306dc22a819a8ce712741fb846c827b06ec09e4671869a0e021dfc6710ce6051c33c43bb82720efc1dd834485770a4415d41db838e076a59bc2ad0556204a59ac34d03bd286e3d287dd028a1ac2274ca1b022628ca098c1cb073613a40788045026107861a881e08a27154c2894a3186be03d2517c35d0805131627e84c4945728bc518827714552cce157831a966303b40e14b2f894606fa596c3050956091418e4b2b83a20c4c18881fa965310cc24d4b27808a04ba195c30d01da0caa133c06704cd05d60d88174897f12fc28641598036077203ec01700fa05640bd4b25860a0c740518b238aae2c862c784d0889f11442278344838b06d40c181c4963f06d40e24b1d8a0a15762af855c9637113404c819096330ec424d4b17861e06dc22f849a962b03b40e24b1387e2019c0b04b1186ce009c0f644bf8b1612fa587c3b707a52c362298470961712cc2854b09866a15cc2c48562960f0f14582c39707452c0e1cc83a29603119c1d24aff83ba0e9c57ec50f0aef15fc2bb4afb883a02140bd45218a4216242854af9878e0e8a57bc353003a0a340f04af581be02e418d84d90b321552579c08f085a2bc6266855f0b092bbe12683b507a52ba605f80bd027a12440be4527876e04f216ec45305b90ea6186832a874b0ea419783a489c72bbc271413b837604ea004c00900062ba211bc313046d147e2a9851e89cf149c27345178b121482259c4b30a2d001e003800106ca03e2577c5890ad92bb62c484e695d714642914541800e000c1cc812e896f12dc2a0456f801200041b181ea896b12d42b74519896a1462574c397040513a610184b9897213a2573c5210a4f16242b94137837604da25cc4b90a4d2b962c484e283c7073c0f1440b80fe020c00b407d810201f400b41c3836a070a202c40b06721012389c2b1055e0a8c3894ae387d20582562c3c907962b12343c14702a21a1a570c0eb037d) (q (ReplayFast.packedGroup 6 0xc44402823f100d013e445804f16d625fa027c04f11ee2312027c04f061a0c4416187f90ffa0aac4f649118386062a445ca05118a05b44ac484196ba0c6a41dc52103c11c7e0158b2a8e1b0e5c16781fe8e1710e45a0470386220c4c44546cf861a0c3c3ad883b05d22102365c30d06220b0a027c49706262314027823d079e1b3c38180710d951c0e18686fd047e1bfa367c30d06261c34381823f0e1d013e367821b139d0136026804f09611b3e4fb870b061a0c3c36746cd861a0c3c366471586220c3c447470b891a11d2367c6cf0e161c5417a87188e170ba4177871e8d9b1c2c38682e90d9924261f48408920f10fc16448fd857215162a2850c91ef0a3413c8a0513ba225e1f38b3e911f075413341b986fe06e401c488b805607d23aac4a108dd1b4617387548b130c1417883f50b122d2c21446cf8d9e2e8c3684881869a09441e181d910fb2dfc1bf4877822e2f22438c02701f113de27b819090d7114c16c48638596105416141eb86c6008c0f5485f82ee042a3b8c45508e51ad61b28b988d3310745d2456f895206fc0a9842884870d541f38435080d080e5e1856a8373052407c418f8872101a0a9c5070b0d04c60988579074d04c62898af6820b04d40a940c186c6008c1bf8039048607aa004c20302622ce444b86990012006c1a8888b1796217c5ef83c7073206e2004c69904062ce444b8bc10932034406086b500120854109820f065225ac11c83cf1771002634c82031672225c5e08499031e00244b0810510ed063e59c849912ce21f4082c219079e04143b8818e8013080c1cb83630d3204c40048105043221c41a48117078e06e2082c771020a23f2004c22100122bac2b7469997a2225a101c13100062ce444b8bc10d32086410989d1136a27fc4cb82210ade146c29282030736242234cc89717a2260400d888e8263241c09888631302225c5e88b39093208641e789d113fe223c1e580590d31218e09889070ee3126459c83d1112e2f4435a83c70ee21a641cc839711ee0864109899f00b221f235acb3912f61ad410989b08ee3225c59c8349078e0e8c2ba84b5119e2f5235ac499112e2f0406881fd04762ce41e8897b132a222c10c89cb0792088402c86b48d3304645e786991221123e1b1837e877f2f342ba41b986fe2d9c1d1418f80b20efa098c897037606e45ab4105912e04145dd8b39178212641e8848f10ee21c4431886b0432084c0c7888110fa0884098448f891e245c10c83bf00b22472247c1b7091e26044a18117078e063c3b8448f891e06dc10c821d08ea0efc02c89d1129e27141e3818f08d61f421dfc1bb036a045c1df4907912e2f440eb8b39112e2f4c483888b1796077428684b517be0dfc1e3888e920f225c0dc81bb17ba241c0eb8b3917a6056428684b517c6225c5e081b903762f941bf8361020e04644954be5912e2f041e3899697c7241c0eb8b3917a6056428684b50a2a13040dd81b500460d8c01c837f17c305240a88794920f225c0eb8b3917a6056428785770a2a13042858aed17822654483802301e22f8401c80591396083c4ff89b10732154c0a483a297c3225c5efc1b903762f760878b568db305240a886d89673225c0dc81bb023a2ce25edc35503c52f6600d81df097e00e25ebc4c100751a660db81b90d32055c3484bd5978225841b1810f17a60dfc1e3898097a72f4c4bd835113fd2f4e1a4834d13012f4608d8bba978b2bc404542d385a60982082c1b7037206ec082810700222f125e7c1b7037206ec0af815d067a00440864bcd896a0dfa5e5cbc1037206ec1b08363021a00a443b4bc9878e0dfa5e3c3990ac52f1619e816497870c2c02880b8978306e40dd83770066043246ac36303cd07e601581f8840b01141cd8204919f0d7c0f14897912e233c46a48ef86922be2467c1b7037205b40b388ef119e0fa40af4bbf86ba03d25dec33901e92eee0dc81bb005204125dccbb917761fc412186ac9777091411f86a497731abc3f982411021097e19e81f704be0a7a5dbc38b07a12ed618d8b4b085d2ece06282e0844b01441124bb189220f422cfc4a10b3d2ebe04a8bad889206425d5c30108e92ea60768328974f061c58f4b9d8dfa2cdc4024701973a1c025d2c085053d2e8e17386d49743103c2144b9f856220025cec2af0df12e6e0d3855e882701ec20943958d6209043fa439387d2101a044c393066e0e5202bc095035e036c05084d3099e132c25d805701112e6601080fa971b0f045c64b8780d60364052455b970e0292295c52b0ab52e5e0ab8b1a972b055c0c84b93810a0a722cfc31b0b3e11b25c8ca7702792e3e0ea81d305b52e3602a813c8827104c0ba4b8b818e08da5c4c181163d2e1e26a84fa89b3132c26c44d789ae11b2268c2f509a12e1606382de970703f409c81370922032c0be4b8186ee00cc0fc4ae180aa2b825bfc4b50a190fb60db83ec9693167c18d4b2f88a62cba22cc0df056201b422c8b4896fb01b40514b7b8a96155a5bcc4d50a092dbe0e180bb017e2dba5bbc48b0275160e1ac839088b3160c0484225875e08921f6c45903320fb424d4b758a0a157418f4b73805600fa22ec45d03352dc617a84a106392dbe09d848b03352db61708b1303312dae1ad81e296d303f40be80cb0a4d2d9e25a857496cb0144113459588be0b820adc4590136) (ReplayFast.packedGroup 6 0x2461718474811b0244057808c80e301c45a9488b81660292440c2f50afe2c8c0554427878e109a43ec4a10625014e0fb8053026d21ee00081dc81f30d9c01384e501f121de035872490eb1e843d286db107b217c3c6470f813e0662084c0330211138e1b2894309c60dfa0a9c1bf02a610b2157c83d0e360abc387483d856a0acc41e484387ee210a380c44b0e01217e07282b5082201dc253831f0ab220fe26584f30b020e74045816b08510a46148883e90bb12741fb842890af104403b83f08a3f129c07282b5063d1396272851f1621212e07587428ff3038c3fc484796ba0c7a414c08b100f02cc05047f9856a1d0a3f9ca6b163a14223a1c4af16ea1422274c11709d11cfe208842c897f006c25f471d80562cea389cb0b02b112fe01c84bf02b11bc65a5831e8d8f2a3c0888a348d6b0fdc551400786ca0dfc2b6857115ca144c00381dc8ce321f40ee422b84560ee228ac1771136217a0dcc0210a1614542868ae5098212d40dc416586720cdc0bb885f0022059203ec34300f9163e1a8858e83cb0b940f24423893a108a268c34910ed0c4e0d084d0854b037c1894259854a09620e4c2e90391187e1a68b5a88970ad45cf42d185da0b42081c1230895020604081028c13045435a45b183462eba2c4c455175515fe06f8b708afb0bfc597456b838e15f22a9c0f10aa51426257850883f7092c0fd4025804a23aa295c34d02b1137e1a981de898b10745c9444b86aa10d45a74423855e16221cec41102e9097e18e852b044d01fe008807f04bd08361ce820c87bf04ac02143b986de07da1cfc02d01a9040e081817c86f70d9407c431782521662189c2e906350aee2d883448547037407380e30c890a4620f8b9c81830aa40604285860a0c24423427f84fe01c403586f084ff1b1c037873e84cf094c1768a7884b31c4c38e8713054e211a111c3b9068907ee17d8207065202ec05f82df03db122c11b41c9812e07220f2c2a30afe2dec18c41c981be029a060c4a7174101360268897007a08740608213092e0c44189837904320f3c0e489c913b226bc4fd83c504420a4441441c98392125c1bc83cf03ca0c4418987f305220b3c3f6880713450726188830f03920a4440141c9892e0de41e7830d061e27844df83c5062e212a060c6cb009a08744f482131356225c4eb82cf007a079410989ab04320dea026c379066a01340e4827f069a00740ef850d096a1454260850b061a0c440f680c10ff20aac3fe40c18966007413f834d0d9600f44448117110203044e141ed84fe1be20e4c6cb12ea187c13f804d03f621d2026c87b004b009436588e6804b0de401288d9050a0cd2012c379066a0de4338834d007a215c0e483bf061a0c44181831304fe077c28585150a2212cc29d84c50a8e0e7c42e826711c60a4412c82570c121fb440281ed07be112c02680250e8601cc15d8423012e037c05c84bb0ad61554111831c84cf0c4418781d504ce225c26f485d86220c3c02f805d11c6223c4684743807a0c441bc87f905420c342498291166e238c44b843c873f0c34188830f073e200c40282e90e850e7e01e8291073e238a381c125008119c600e83348acb00040ef439f86220c3c1bc81d504ce225c468839f0669137e468839f82d623ca142c27f0542124c1bc8b6b087a2004479842111cd09fe467837904fe0e7c1428565051a2d1c26f88f28acb23644b884df82322ef459f42858aca261c14284df12e91596146828309be27ca1cfc27f112e238c49982c586ba046407a427f919e09e4137888a831f0d740c7411f84fe09d44eb403d86f20cd401e88cf10ba047a01ec8cf06f20cd401e8565023e0e7c0e3803d0aca15f428684b5077e0c3418882c5083e045c338439f91ee07ee04386f8823f0c441898916807b1c0c46d803d066e046c07a403d807a07ec08f839e807b1c7c46d8029019e124c0aa803d02f6046c085403d8e3e00f21dfc37906c20d941b183bf0aca1c7c19a836506c60efc2b288db10f623140b6894a90f7046c5df43bf822e0d841b28363077e0d941b1839f10f60de419a8119010e1b5a44dc01102c107ee188831303f521ee1b183650d9623da42ec28d04f22174462403d91b6049401e411f8e06236c08f802910bd217644b885c877f0efc46d41fb923607ec468485d86220c4c47181fb1319187e1bc83348acb0c44189887b03f6217226fc30d0622124c48343bf86220c4c0f9439f86220c4c49781fb11a50dee4e1891d131d0cd602788c112560cd41ae821d11560d344648215043622cc45b83c501ea043c1df8b06866b23344b3804f069624ac4608497042a087410d88b3115623241e788b703960e5c1e2839f0aca0cd41bd439f86220c4c077861f113608844574335866a137c2bb8513073e0fd40ec496786220c3c1ed83dd1176223c45047f3862627844df89a7131a0f1411087f292cb03c41a48bc692c3022c57a81be91832304464804f092e123406980c3114e11d409d83d1038611ac1e387e90f620514361495996fe19c2421c3f91085253e1cc8af892870d94010811501f124ae188831306ca0d8c44d88af83f622ba48ec30f062608843f7491791b207ec4b2488186c60c34189888091ef0c4418988e703f6263a462c311062623cc0fd899c83eb007c188831303e9222e365897486f712d41bd4807861a))) (q (q (ReplayFast.packedGroup 6 0x1974243817f01221a520a3c1fd0c8e0ad42538291028e0b24395831300b2091422c87e286270394245809102fd0b260a881450fca1cc20a3c1fd0c8e039415a84a70cfe1a6c0a3869f0cd6141403588e7034a135440342918c8e039415a84a705220b240a881450e62121c3d842c9894e1cac24386488523191c07282b5094e19fc36182258cc2121c35141fd805e122c16486570caa1b8437a83b506561c240fe82910e4507f6369848b094206ac189857f0dd615542ab8529164207040e182250392060405d81fd16da1c5a164c2dd05920c62148c29107ad0c6601782dd06320cae11e83d686331d2c072888110350b7646c86b08147039418c80a3115d0b2601783d70547122c148c21b08e908364558843080a2952017c02f024e0702040c6590626192a03ec2b50c9d00be1488491024e00bc0408389041a1244344807c85231b64106c127092200bc04086c1071212442d1807d80fa2d320a9c2fd08e100be34283cd005e054c2c6820d05221bbc15987d485230a84195420d828a1c6c16486da82a71ac44bf864e805f1a141da83cd0712122c148802f06020ca423880bb17b6087c106842f05b900be0a982910d0a0ed41bc802f072a122c0a2847308ea0fcc171842b0b0a157453587a082a70a44342837902a6122c5d542918d0a0f340938291054604a408e858700b2287c2838a148b0f2a0c5488507826a1e52151c2910e420de428342918b0e19342c3837913860a8c42882908b0f1a8432b86930d8a01dc25188e70cd90e563da85870fb100be34283b5079a049c37b8395155200bc5418a91026a21d2326c6610d1619344bd86a28e571d040a4872a8c931fa40a4879a85930acc3cf42918c9a26c432441ef804e07ba017c3b5052200bc164458d88961e6212fc4a104bd161e253873f0fa616142ae855e8a0f051439989a682a70ed44da869b091612a40a9847308ea0fcc171842b0b0a161c2ae850714d624ac334415393861acc33180dd0b1a054c208868e9387069c35949b58d4219b435e839508dd269e073814502a610443c6485190a2038c0a984110d19214634586a30d3a259c330482981760ca2344c5d7028a180a33ec4a7060a039433d865f0cdd19ee06c806b1051196e32d867d0cf61a242d8c1570b611eb6397879112f61eb23d5c7ab0292214246cc81702921e92361c6c3028e163433546c38d12051c36147e7828a1bba195c32b0e411a1636c86c08cff19fc342865b095a1f9603588e701660282360c69b0d821aba3d7c6850cb6133433d47998c9e1b7638086f3028a1b72390c7dd0e3705143d246f78f5605143f246f58dee051437046d997c2269a360c1470d011a1e36086870fce05143d746878d0e1e62360c9b50d81195639086e10292195a323c6550db219340a386468d3f1a7c495866a8dbf03ac46c46558dea19540a286de8ca71b7438d81490ca526fe32786ff02921b6a4dac6870d41112e3808971089526c6208815293571e840a286ac934f1e8c0a287da934719ac361897b0d21156e0ab855a91a7067c3e2483391a620ca4cfc8150e8e25ec3db40af81ca02ba4cec4a9037d05ce03b81728f8f2ad41e38ab28e771cec3e3819f0e81054e254815286eb0d8c268402f805e0dd248bc35507791c661b781f28dcb1b943768b970e310a4601983b884b30964380829085930b242488916932f12a42568816932b1cf43ef88d30fb112fe1a884be8d6b069c35a40a181ba06944958b7901411cee0d2819d0e751cce0d281a70e650dd624c848b092e0dd24c7c603034a17024c6c3e9145d00b601681f686eb0dd40864981856a234a225c44b1025222e03682f709420ac4445497f85661a9a4bdc06b01b212741fb891c92e30acc3fe465f8cbe19742248411107e15a2051c55701662c84051496b978a10b24b3c49d12cd23ae15988ea92cf0364159806d07ea2472497c48b08e520fe03b8411107d21062508840925703740d281be8abf03a4120831e8a9701b407181a905ee157c2818505099613542a5491d80ee1044462491b894201ac17a888a922f0b2c14e4907833e015a469c49d01be121a420c0e5056201bc17888408847039421144cd856a039403b84a510be01ac1e584cd0115121e0d584869117036418d85590aae132c590854b9116022a243c2f507ee234c18d42d186120b44223854b090d156e2d881a3012a156a1dec3690719088e1de822291ef03b45d348e781c6239a475c06f07f22312473c06b034a2582041c29b052e020c0fb48e383aa074414b452d83022e2407e852c91b70bec194442f87ce101a215c42f08f610aa46cc0df0cc1234e2ac85570b0215ec214847f0ce51ef642f87bc91a3039403b88ae919313cc0ba48c5978a10a2460c18108521044324488180d6220245bc4a7063d22ce12783d6915f2d7418c450985e603840bfc06b056a129c2848846810b02140bf4881835622023aacb490ea922ae035806f0eb1226e0c1843e899b13342c2873e90e30bec19347f382aa2cf22c6c2f503521fca284c0b30b19136603b839c84c70b7c16c809d04c5134e2578b150a11127e17e82de88df0694425442789b2022a0f7c36703dd02be15a84a7011f023c5788428815b15b4572836710e102ae06e81a90abd02a605780a9015a02aa057c3f7093e134c26a85810b2619cc237847f084d) (ReplayFast.packedGroup 6 0x143457b88b103b20a1c57b8215117d092601c81e31306092414688c684930d2c4c1842f13de0c24182823d03b2142c259853b09ee09244cc89df05261304243838880070c2c183800283c709840f1435f8082131c095435786160c1402082470a62148a15ec41508790a0627b851b0a660c2c182824684c30d7c130898300720c2c182835912fa0f1412385310aea2c044a2426180720d1c1ab82610502007445f8287085e076428584210a760922140c347057a0a040ee8421847a142c28684b30a6213dc1ef89df133227bc14984c10713087c103838887bf0c2c182849e85030c24182828108420f7c0ef44c1860e0c24401438986160c243f6426180720d1c1308277049212dc154c51103b1000e28d84b30a4a142c100800303b9098601c835705c60ce41a3830b06120c1415484f7085e0e241468af70a1a14c412383c513be27bc4cc829304c2121e17d8836885f0c241828281084207641efc545056d0aa61a3830b060e0c1428d84b30a661494285824703ba0f14001820105510e2618583050712091c1e288c687130d1c18583070a5e14c428b850d03ba000c100821511610d5e01c834706ae0d641c4828d11850e26185830503b2143429883c9048d0d8618387fa82570c1c182812a857b09dc15e435786b2280215ec1df15be0922154c9f9042a26da124c30706120f6c12a412b88ca0be201cc93f0552261401c852f0a2e281c0208213137101061858307072e07fa01cc039090e280a01cc8cb0082224c00c830b060a04ac087812111e2016401082490072130429c412b8082224c18583050256146c2998059049104ae154898506ae010444988cb06160c24182812b0786091c29a8547057a0e241c888f106d62c444cd42bd86120c1420f843b13e2021c15e412b86c20e3c1b5899a80830f7c29784b3085e1424501812b008114261ef852f096610bc29b85710a6215d450383c5069214241bf810f0081142650383490a0f0ccc1d144f786160c2446a43df890e0f7c50144f18a8e0ae21b0c30b0612079c0f48b1106c2008c478838f0246224a26ccadf09a70c1c184805f04ad131e28b854c893f0f14123448786160c141e5824688b30c2c18287f08897008c0f4442f86160c2400f802b03d2266a154c30b060a2434503839907920d441d182a9048d106e07a833716a103ae07584d288330ff41ff822283ef00cc1bb81f687df106c14e4179821605e424d43eb87d618bc1fc864287d70fec1fb862c87cb0fbc1f5849a873b093c1e9439587ca0f8c24d438982422d3a1c2c35d08110dc649c893501a90dbe1db8bb68657105414e431f83e61c641b9849a805b0cf4016431b8d4e1ffc0a887d48633122c1e84313870a0e24227404d809a013a164c453093d0abe1d78b6480ff106403f410986ee0422154c5310ae90a960ef82f90547153c287429186e2041a112c29305850836248836f01061c620feca7904ee29b20a3c70108961bf207dc44b0e021bca06bc2070469030625382a90de20302059c39d01660642054c02701f5023617b8b24810301ac03b8157012a241c26c848309ee13c203ec1490f4100be040802f116601f437e8081005e0f5c127807d102601f4046802f01020f5c127848b043611d40e0818112e2267a046c08100fa00bc1eb824f0fb201f40468081005e0f5c12781450f410236040807d005e0f5c12786ac810301f4040808d0d0a070459881c30302194c06b80bb015207f40a387630f8201ac03b82c9011611f4263890709de1f3c3f984d8828f12940a4872f05921e42054c1c301ae2cc432986bb0d1e1294208807711d61ada046c07d015202345988652811b02a40468b3100fa02040a381fd83fa052415741fd85661ea20a3c07d0102051c3b1885312f61f040c0820c828f05243d68181038102a636c808d80fa02043608b3101190246035855a811b194c35d86690d7e01ac04682f70d6d02360d580a881031a1c0408b310f55020659886bc80fb00bc046832b00fa0704380848b00fa070c05d819b011a00bc1eb82a3041e060404080e903fa129c18f85590aaa160427a821b05be0244243885d08221cd2048c7bd0dda1b540cf86e481030234017832b00fa070403e808d03fa129c017848b07ae070c15180d70176066c04882b501021912048c181094e0eac148831f0ab215542ab84cb09ea2c8432d81b310be19f432e81ab0d2901f6017808d065601f40fe831501220ad436e409180fa02340fe8315005e122c1eb821b08ea265407481450e661d0a03ec08d005e0cac0fe807d011a07f4017848b07ae086c23a86df094e08944e18742811b051c0e08147012206044df80e903fa129c245831300b20914120808d0e6e104403b88eb0eb1023615a80e9094e01ac04684cb0ab20a9418d82e308ea03a425382b5090e01ac18288330f86213c03b8b27120e1f42189c85f0626052439b85090f7d0c4e42f87290a121e3a048c14703fa024432742918c8a037c253831f0ab2160446083f90ca102460c084a7056a03943d781b301220a444d1866b0d220b26497806b07e62472148c0e5056a129c24583ab079608fc148892f08ea0fcc1718bb48523039415a84a7060a0a44332865d0cde104441f865f0ab215a418d844705c62c9c333429181ca0ad42538487099a1a52048c0e5056a0604253848b10be)) (q (ReplayFast.packedGroup 6 0x13720c8c47f0321078e0d080b2838f0e2c1eb40ed8716061422040cd969a0f4202ec43515fd009e01380cd009e0f2c24b823d07aa123406180c912ae066c0e1873a804f27244678979019a013c1a68335003a0774285820f135e241402288cf12f2033419a801d00ba013c1df834d038e03c41cd84b10ac607d4076899313fa009c026416f886a0b02066c35901ea049c49d405d80be017406640ed87ba0f6c066c9210e2a2762062c4a10ea902ce0ab844907ee02cc276816e816713bc27a80b2816b0bd406f859e80730c2423e80b701620c1c185848500720fcc05a80c501da078c4128249057e1c1c41780cd0ea1078e0f881f3018a03b415f81e283e7031417d845308e907c611e80c505f62ea407682a1016a0c2c05b847d06121f8438288e70e9d07b61b581f281db02d418583070fde08f4062832705f60312066c06d05662312062c459016b031405a8280818b02d418381fb0ff502d605a823d018a033420f80ed058e0c9a076c0ed06020332076c039016a107c20240cd816a107c01c8405060e0c1418480c5108a00e411e82ff060e0c14184884508a6081c13183e705b502d606680c506120c1405a871081a3277c13c8982816b03140668285060a0c2401c875d00da0c241828633060e21142418303016a02c423e80d11092114c20c8855114610c424d40d187e603b2066c1fb09820316183823d018a02fc06880cd08420ea415f880c819b034418383051012031405f823d07520a8420f80d10199078e202803881af15cc58140d181ae0314063857d01a20c0c01c8395145e035c06280c70afa00e424180b5016211f41828415162e07ec1f981ec81af031406580c700720fcc24180b5016211f4182849104620a7406b82bf0dfa15f43a3881501db06ac0f140d7892203140658231053a07ec16540c581da08f411a80ed018a07c406b8293045a027c11e82db00720fcc24180b5016211f418282ff03db205437e874703da1f2206bc23d01ad07c60fd80ec83c70bdc0f141ed85ee068c0f1c4d70119033618380cc81db03141508307085e033637d8307101a00e41f98485016202dc23e88c500da1d12062c039060e0c1411e80c5019a124407683e7053602f41d4880881db1244471803906ba088a066c0c500720c0c11e8237047203340f881ed01da078c1aa83cf060e1bec3a2880b00da0f1446141e383a6078a0f6c1d306b6078a076c98313de0a0c46340c5847a031411a40cd872a0f9c1f180cd053503160768039047a03141f3849111c6088a076c35d007103162488225053608b40624039847a03b410488710071027604e801680730c2c18287f1041203b41308303047a00e40ea81ed04ba088c117829503e20f7c1a2820b046e034424d422f844608cc11c820b01960fbc1a241ed86120c1440240398412081c1848305045e082401c835707f620da062c0c5019607b4170422f841203b411e8225045e1244245822d17660a6a117c23d041208bc0658234845f08f4076822504120a6c244822f046b081c11b422f818e08bc170422585320a5c06584910471082621080ed047a0c9c210830100720c1c3fd830707f6203a0f1c209068903b60768307060a078c4044211846608d424880cb053d078e10880ed048e0984184830505920d840ea83bd044a078c42442258422091c11e822505fe0c8a112c0ed044a0d821dec309060a08f411b8233018e0a4c2be88488713114c17043618422091c07682c9047a0b6c18282ff10290d5e11e82db06120c1417f884885930b241fd8038864708cc11a848b17090b6e16c82db09162e2a108c30b060a03b401c82c90646084204fc09f0b290c8e17f8b0c85bf0bfc16c42c981da0a0618287fc83c7097411140ed848e0c2c18481e305020b2407681fb10390b2611e82c906160c240fd882a81db08f414081e3048e0a84185830906ae02ec05f832301da0b7c24582370e0a1d3c2a587e086af0a0411e88da850313040f1c039057e0d8411e826103c6091c140838906ae0ef418583f8877b08dc05f832886af08f401c826103c6091c15f836105020c1c1ab4389847a00e413081e3048e0afc1b08281060e0ef41c4835785f60d5a1dec3bd06d20edc22bc02f07210a061808b33071202fc5868457050208da22bc30b060e1fba164c2fd10520b221fcc3f90fe90f7e22b845b06890d860f182a1057e200437c83df00b21a9a123c30906160d8410387ed06c2081c12380390616119424382bf161a208c1fd8834890f0c2c1828361040e1fc2232c361040e091c18587eb161a00e418583f987ea1fda1b0c2a100720c1c2328361090e0fe438b448783c60c1c406874500da121405880b708fa25aa232c4c1085f0c1c18282bf10110e264fa828b1185091e1838309048e200c1858309060a0bec1038826848f091c01c83070712091c210c307060a20221efc485016202dc23e8af287130afc18083578ff6203c1fa880c85030ed41de424986160c1c40f424780720c2c18282fb05fe081c410821187f620c20f1c1e3042200e41248389078a0d2c1858305048e14c429b85750ae20a04439850709a10a0601587031251084612483c5042200e41858305048e14bc29884b30aea13dc4c884650749084601c824907120f141ab821104920f14140421192c608444c44389878a0d2c1ef83570a62) (ReplayFast.packedGroup 6 0x94c31a821103e2188a025c343067610040e781d300960fac564407b8822108a025c613009601561fa861480970d0c19d840103a6075456c827914e500de30582530145005630980370b8a0d0c19d8015080206340ac81d103aa02cc03d8699058d00de00a8615006e0bdc3034037809616bc02581f30c2612742248095035e036414e80370bb2015430b80990092169204cc15903a2074c0ea85970c52092c0fd8211046606b41d583f080ab0c2c0d84037853a036402a80370c2e02ac185850502c202e2025c1a30c260fd424e844908da164c26a85910b0202540ac8b87036610a200ac23b0096056400982c70029012e12d8203035e1834226826d049e0264183861303a2075434c85ab0c22168c2ee84a5075a012c053426d8c0a096c125820284b7087c10141f38c2607440ea81f2843f073c0e98301043d080e16581a083e7103c208829883e308840e781d114e209dc53341e581ca211a0f1c34d0c3e0d8c2cd4091812218420edc22507a1005601f801481c3036407085a083670d0c19d8341067e07440ea840f08220aec34c85a6835b0c241838630824306b40d98120839307440ea85df0d3218620d8c3af040506860ac802e82ff232427c41798a8a076a0acc1590b560a9c30341598c1605643034161809616920acc2a1064616ac1598612827b0c24183825a805f0c0c00ac01503aa073c01783430676181c203858a802b0e440ea81cf005e2b341a180150646182c552818502c2177454c81570146094c3034121806e175a017c33b01ea04842d1898f037a00dc2eb81490c2207040938187005e0f42090c5a3144e006c0e98aad00b22ac455e8a9506a20e5c0ac858f0a16086c28b85c115760bbc10240ed882e03b2085c35102b1036e58581de81530d9c05440b3839e07541368ad314fa09e456e40a583a607541c44091849a07440e982c880f716fc2e681e30b7901d617e836080db0b0c431829e806f170430180370b460b8c02a81d103aa036c0368b6f00f6024408580b30bbe176c185804b034201ac0d780950892029426784d50976164c03a80790ce6178c2f58415053d042e19d85ed0a5a03d2048c07b16de168c02a80910c460d6c2fe409181b60b8c04885f10616012c0d5810b012e17d417d85f7111617ca085c0770362136c5c3409181b60b8c048407b8b46015403d804b0b5901ee2d1807b0b4e02ce296839080f701540598b6f00f602542d440b3861616b203dcb6f0362036c2dd85a9034601ec05c84fb0b6101ee1a1833b06820cfc0e881d500ea01ec15d829f082a02cc2dc40a383a607542f7809f0c1901b630181c1038602fc036852716b204845a28183039101b630181c3017a2dbc01b83010b46036c171805506860cec1a0833f03a2075417f8179060a0e6c085804b00da16cc2db86f90b52079422684ab075a2cb40d7813c80db01b4313862b0be60a7414d8097095606bc2cb406d80da0ac4051417981b618742fb85b50c520c2c02581af012a05e426d8b7c82f307440ea807700f2179c34c8632827b0aec2aa829f081a159a085c1d103aa17c430e861b0b5a185c0f2806d0562186446886990bbd00de01b85a2814f038442b40378c062dbc2e0817f16620ea41bd810b006e0cf40bc80a6806f042c16d81f10c5e17540e781d5168616ec01b8a2a82170d0c009833b067e11d40e081c3091611dc05f813d0216060c20341f186e619020e4c33b067e07ca053c0db0392029c2e7814f0bf1072659085570afe174c0a7863c82ff2cc429680db16de01541d48297039217c42ed804b03e217f41b0817f05d217d20f8c3050afe15841bd85a90bea025c0f8417f838216a40c3817f0bf507261d4852d01b6025443e819f064e0ba40e48b19099e2c8427a8557172e0c742f484a7076e2edc2f54327860a0c9c1ab85ec864f0d840e085e50b66061c42f8638852f14b406d8b6f0bee179c14b8641064e029c26784f50b610a5e0e981d506c218dc2da806b033e0a5a1d4c1cf03a608f410f439b848209143104391867603d21bdcb8f0176070a1b9c2e90c750d860e981d510d505e61db8b6f03760d0c0098341067e070c0e080bb017e030c5c7852708c205e21adc30b06af17342dd807700d6241a193cb6f064d0cf619e82ef05ea18da19ec5c905ce171a193c52d064e17242df85bd05ce078c2e385cb171e02ec5d3432785de0bd431b85f70bce2e3c0f180bb174e18fa191c41511c50b7e20a82bf11c508ee0e981d508a60b7a02ac3c103a2074c02a823a8607004c01f42db86860cec20442cf83a2074c1da823a85930ed4119429b856a0aac14d862d082a189214ec1d103aa01dc03c829885370a8415588e30c490a662f086990c490a5e52d8a61059e297a0e2c183038105ee0c1841702f602f40e24285866e0cf41c180cc8287050c340426587ca0992140c773028a1d9a131c72510fa1dba0fcc373082a07e2130c14d0d39097658184e70aa509261fe83ff0689091e35c878b02961f8a11cc14f02a21dd211bcac50f8d04be09a839906f6002c0974235824a2efa118c231028204fc34e42318f2e052c341422f803a0772116ca85026a2a4a003c34d000d08961db802e844703a445b4085883a0212105c9590a55082611481f6840f13c428e41f5867a0ce41c640a7812a068c05341f387222d620f8c1b100ee)))) (q (q (ReplayFast.packedGroup 6 0xa40918b348047044c022400f8076003c01188970e2a2492011c00f018200ec01b8027091a030c0648023124a247c48a8199046a0d7443280cf009e01340698919042e0f5c49181c3078e1cea069c115077e00ec450801901a5008e0608023004b049c2cc4023809e1234064819b001e030401b80270046049411a80f502ca0d1c5048025042a047a011c48d0192066c0078037004e087402783bf0182008c4f2890f112a261c5a381cd0ad60594504850b11e62b944b2811517320f640b8815e804703041f4835d0045034e1a68279008b06e42b5402382be03d40c28392801f034c19a816d11ea03c4187831101ca223c069833502da25744a8827b00be0f6c0e6804f06960efc0be896509c2142c0e9886f0032008c2b5800f128e0114109894c83a70c3c18880c101ca223c069833502da254413d83db039a013c0928a3101ea251c19b81e30e3e252a0bec39912b9039601d891502da2282069c359019f030409380f4818303044a0892702da2292060c03b12260fa424980cf0182013407b817d02be1234064819a81830c3c188803b1226223c49988a50192034c06780c301820dc4137831703ca1be201dc03b02d2059c46688a503a60cd201dc155091a0324453816b124e06644af8897046a2544437801903a6013c02683bf022a0084385895501ca09bc01d84bd15ca2e640ab86e883a710dc09380c3122105be1b6838e823f26ec48783c7026a0972072c86f010e255201bc6cb03aa039401b80cf01a6030c108403783aa00dc0b7804d009e0efc0e9811f03e207cc1018975111215ac1a680210a1614345ec8ae5096a250c0a4837e8407075407241f3809e0c34188811504b222220f8c235006d075601b816f0926110411a816f006e01340278113023e05bc20f804f077e074c186831103aa0cd403587570ea60aac4ba820b111105be01b80c103e605bc01b820303aa04a40f842038186080c06980cf042303241b8420383e6049c0b741f3821e00dc1aa80f483e30c341888259086e22940f2c08710d1075608f86cc83a72dac01b416f823e0c3418787270f120ba43c3411f806e0c34188811f04ea09a40e9816f1179074e08f82750669047e01b8897117600dc44b86cb023d00de24682e308e200dc0e986ce806f0c34187803703aa0b94175876483ab0c3c18680370ec20bc43af41d3861a0c3c0e986d10ead074e186830f05ea0bbc41c40e5861a0c4412c40c1886a2d0204bc0e3012d00f607280c080470084011803c83a312445db41098212131204bc07912c1024604b8090811b093c046839c806300c41cf41cf892210fa0b2c11902ca03d2054c4e50151004e00982488393004c14241b380262e420d8c01307bd033600980cc813b004c04e41af80260c4a0d6c0130775068e009844e8343004c20540178026005a0c8c0130689022e28184ff09e613d4045411b8236106a01cc0391169063601c896c82eb00e44414161807227320acc039138d048601c88de81c300e449840d9807223fa05cc03913a502ce01c89a0815700e44de40a780722752052c0391315028e01c89c0813f004c53b4081833e0202049c0d9110102461778b86811b071c112408b832205d203ac2931701015640a874705de2022028c491087900de17682f705e62132017c1a7034a1d6a00ac2470472098433b401382b200bc0098051002a0bec1614015802600dc0ac802f002a075402a860b0c1a181c2d5806f04a6293421c8a7b07f6087c30a405580260564161802e80a3004c03a8050802700dc0ac8013002a07440e981d50d320b7c10885dd0c0e181430785ab00ee12ac11f805480eb00dc0ac82cd171e0d8405d83290146170430a860f0b56067c48d405182b201d4017403782b200bc01b805080eb00540e781d50c1616ac303860d00de094c5268a6914f210e41438a7a806f0c8400a85c105be05640ea860b0b56181c03c80e100d6099c045860d0146132403a8037033e2c84046861480a30144307405580de0792028c391047a0054028804b0c0501460098159109605440d285a08097061c0e040138b56184404f805500260cfc086801507220e2c0258603030e0262025c0550bba01dc0ac80e300a2012c30a405181c60244302830b00aa177403b8611013e175c02880930b81012e0d384a300962582028c04700a20b3c30240938242056403584270126025c052860c813f184400a836f0721026601f812c80ab005402a81850721015604c80550ba2052c2d140998c22005420b8b6900aa175c0a285a280ab0704301404b80de181a01bc0950b8100561018037002a16242f740378c2a00dc30382eb002a028a01bc04b0c1e181c30983f503420d0c19d8401006e181c0e781d500aa0c845658adb04f229d202ac60706860cec20081cf03aa2b52025c1a1062a0b2a01bc607047a0d0c19d8401002a184c025809900aa027c0538221006d029e13c81d114e1027e3098615093a074402a8343067610040ea8ad7009608844f1823d002a074c04f80a30c0a17043058233081e0eac168405580aa184a04cc3430676100430981cf03aa026402a8ad08133073c1a1833b080202640e9823d03a22b1c00a8613006f00dc04fc1d103a6075414782110392188c2e189670b590266025823d06860cec20080150c2607440e981d507ea09ec2fe809f0c76) (q (ReplayFast.packedGroup 6 0xc5c449413f80822b9c054413186160c24225412f8432261208fc521008103a610780a6815b01ac056400f81d2003a061c0e90185030607480c0807703a401d4053823203cc0294117833e19ea089c10f040a053c0a14111821e010c03fc111021e04bc089811702620a345df807e822f044c088812f021e2efc03f828d1421044e08f8111821e044c08b811114622a2a089c10f027e044c5188a18827f043c5188a2c825f047c09f812f142204c60898a0a825f047c087812f02da2efc03f846703a62882097c11f069a044c30f850f0aee05b44a78a12823f043c08b811115122a345df807f1502119c1cc8131147503ee1f3818e815b02b44678a56815b03ec5078b63015904265768ae5025d02b607d8a0f1472042453180ad16e62962056ca65078e044c0568135147d042607d8317141d03ee53280fb013a298a07dc025148502b6056809281db0bbc22385010af619ca04dc195018e05f200bc19b0136005c07f809e81d710dc48b40e9837606d400440df8732037a00ac01502ca072a073c1270b05037e1e4814a818b08fc28f40b5834611d2054c3511609024e1a6848e811b06f40044049802611c201bc45302a5002607380eb0542023450d8685023e08943ca869b021e0e743ec820b00921f7c1e983d115de08f41bc81af0fa6088c2ac85550b0214a4157842d081a103c208803701520022024c685023e02341128a1b01d60a8434d839d0fb203a43ca820b00921cf41fb86010bfe0bd406f81ab016a03142ac847f090211142218581084a0de4477834907ae15cc11e824d0ac61f4c1b1825e811b1a1408f808d01da1a1408f873d038e08f43ef809303a903b63428211023d03ae08f868501d603b40cc87de81d7047c34280eb011b02343ec40eb94360c540a28685023e08940ea80fb01d6147c3ef85590b0204241e841458d0a047c112823d07a503ae07380ed143603ac3ec81d513021cf2076c0e701d61f6408f868501da1ed40ea807710821f52075c11f011a1a12073c11f0d0a087c08f868501ce089450d81450d0a0f4c11e80eb0cc50516342814507a608f439680eb834a1fe40ea40e781d6039c0ea40eb823e1a1407586b30332071c1508663047a11ba075c685023e069c0e3823d01d60bc435340e7823e1a145db80e7028a1a1408f82110f4e2e6c282855d09460ed43ce8217043f02344d542178abe0ac43cf421187162edc18c81c90762073a105c20b094e12a43ec420b902612bc3ee42058d5e1e8c0a0878082df0d640b74203857e0caa0fec8cf0251065e1e383490229034e069867882fb2ddc0cb416f823a05ba091c1230085027600d809c82970d440be409d878e0d2404e833302f901fe0a586c680cf019c34c807e8253049c09441f38546077a0f8c339066e14520f2c3c502f901160c38044824b10540924129823a04a40a341e388d60e9a0eac6db0fce193a0dcc7490cc6054439e416d89d205b209fc13f022e044c50b40e5957e2b0c5438ac1155e2ae41e380e4836706e40d281b283a70e6409841b991a61cf20b6ca3302222a32098c34f0261056e07e8b8c80470d34011413f9452044454440238036008a097c113025d008e1b28022813b006c09f4065813a0192016cae10059014e0d6815b013d00b601681f7066e014a0b3c78504c61dfa04fc09f026d05360b38a5d156e05ac54b414b8226045c50e40f181e2052c357814d0d3505a60a887b88297053c0a587da805b2b840fb81ad005a04da0b3c167148205b454d416782ce05a453a41b3833a1ce20bec1b3074501960d882e0809b0134032415d8e320f420a3c15d1166051a0aec15d071616620aec147049e0f4c1b48b0f06b2115a0a3c147025a05f20a3c147071605f208ac1350229051e0ae814705960f0c5528aab152608b40e9820f154d05760a382cb02b903961b280e483672bf40ee414782fa04b41c5814682fb16645ac81c1023f047c0d9415d82ba28945428021154a2aac0be8aa883670a0433a419186b22d3a0b2c3b7036503c633a877302a21e02064c0f10efd019622e8190805f00bc3ea406382ca032414581b880532b8c1f4806500c600a40af40af882201dc05741638aa612e410240df81be058a0e9c35104b9045608a84e2839708c43ba8677028a1da208fc11f0282052c3ca406987d201a20dcc27503962b42022c38b008905765428111144901fe0ae807f02bd06661c581c907a20ec4009805082cb2b540dc8acf019101160cc8bb103920594022801282130de40d78109085501a61f3806882130fcc23940d58212021202ac05501aa1d34174880e836f1e143bf82f50e4900a60db8028839f004c239404f887a125421e82bd0912013a0d0c1a10d59073622f870e83970a2406441b981920a3456a41a18cc61acc32789810d6104fe08b813e833312641e8417d80b212fa0b2c1cf176d001e09a8006827f0d34338412583420a7a077c1b105b1039607780e4823f1a0434d813f0ce903c633a82410eed03961cb81cb069e0f6c5848b0481ab0bd4173874481a7026c00b40cf830a2e0a007c29505aa0b5c01b800f0455032606480cf14f60a1c53440cf84e209cc53740c983fa29fa018c4171135003e00780308187003c13240c1801e0e52027c00f063d013600783ec808b003c228403b801e2ca201bc00f093500a600780d4804f) (ReplayFast.packedGroup 6 0x2efc162810f000a221c446886d00c2216c430889101f6233c1b284c309d615b42b9834907320f1c442885910e604141be83a104f2017c00e808f035201ca002c0a7058a000c007800513d62394481802113dd0016007801f014e0b1407d800511d2016c47040058032008c50089db04f2134c25b80048047016c011890080b709e426c856a80470d340eb8023022a0f1c068400f814e0b14007805b119e23e40cb898280b7235c10c8120807f000c0a2401f814e0b1401c801f1186226444e88c700430d341e38114801f25f410c81608007029c18483050006003c00e8283007e016c06d80e7111a021c1628111057223a42a4802117ad039e06d80a7024e2efa06dc03f10ce000c0078283003a0c24182812a80b700fc001800f050600740b6805b0a16021c4338061814e0b1442d88610212224202dc003001e0a0c00e8309060a23f40b6403f96e6000401f8879014e08d4496403f8002000c0078283003a0c2418280870572151c28881df06a22662007c001001e047401f8b7310e500fe01f802d001100fe0018087060a003659886fc8007000c006401f843222a2007c96304320292005c21b1321000e01c83050006002c3fe4003803e216401f8001115a00e4001830b060e016c3f787eb03460c94007405b800222b401c82291162231c08f810a807f00e41858309060a066a00fc00116e622b2005c21b0345000e00088ad16e622e41358001115a0c24182818f0016230c001836b056e228c20f80e68017216445c826b1146029c18383090ad6142c572853b04ae018402d889f15c605c40bb80da800b14440f04003860e0c242a185470a7614440e382548003001400080a3001600e2000c001003e000c0bc400b803e002c000828301d204bc446401f8002007c461801f007213dc001c00b000a086c1078002803f002c0008005003e028c4f5812f051204f200fc00b0002029c141812f046a24f2005c001023a06344be816509ed000608e801f0002040c29185190329000600f820f0436001400080038966142c001800b1351000e28d852506160c1c001832f03fd002e4db89ad06a209f40ec4001803e083c1858307061204c40a981e903ce002c000832d03ba142c28b820110fe048c46e401f81720c5c08e818d02ea0d443898130800b001400f8159007e083c4d2403f800a007c08e896f13be0c2c18483510082000c28b81e90a1621ea00fc11d02b2007c01f88730262059628d85250207083c0b28982807f007c0ac811d014e083c4c189690082148c28c815309ee235c081897c803f06d405383e7003e0d341b184f7096615b4053840701ea107c0878380803f056400f851b09661494285803f035e230a01fc30b060e08bc197835103fe083c4db401f86160c1c184813103d2079c0058001003e0cb40ee850b0a2e080401f819902b106d61ae80a682b304740c6815902ea006c0da4159837612cc28581588377029c0a984f70375056608e818d007200740ac41b5826212cc285815983ba0d4405c4005800a04765b580a6800b001445481b502b200144b984d30a7a14640a988d70396029c1aa8435023a2d3a0e5c15311ae0c2c4be81eb16c621ca0dac005031a003413a81b482b300140ac826f001906d610d897682b306d429f85250a7a1464002830b032a086410e80b902b2084c38680b2832b13dc0ca897c836b0014269800c81b7182444c400d9152086401c400586160c1c18480db04d606d412b8255000a00320dac30b061214f425b85190a22079c0f4832d0ac904f610d89e681b7036c13882790072086c45f40db81b6142c259853b09a606d206dc3070612036c09e41c78662077a06dc53d0a32036c0dac4f7036a0c5c46141b58262216206dc53d0a32054c09881d7014e04bc06d81b5111a216c1aa843506da2d3c094838c837704840818160836b0074097853d0a32054c0da8b6311d106d60a9812303c223b206dc88711ca048c4f5400d801a0cc406d81e8835f090c05341a3850609f445f419b900a092c3f6419582a604c446b812310e505e627b8131111904f612a8257066200140ef406187c2018409e416d869a077a0a1c307060a0a2400e8351054904be097861e8257021c0bc82b8814f233c05340e986120c1404382070261029e053816d025603a40a1897682cb01044b440e9825605b407480a6825705b40cd812b00360594107819513f205f44d64195814e0d4c0ef85110aa20c1c182819505f211a44ad419b82da05940538983034625da095c16d02ca029c095898312ee066c0d1c35f041e25a20cdc12b02da25dc0538143851622a2095c16d014e03a40b6812b117e05b44fc8165003a05f40d1412b814e04ac00e81951122029c00e81950286280409188ed16e626640cd81528287029c00e819502862dcc4cc412b918e029c1a9812b0aa20aa20d1c20f135906561a9819483372c2c57b4199841e21fa0cac1f30255063e00d801d10b105f641d804082db086c0b2c16502da08740c6416d82ca029c05c803915ee142c28b8041042a02ca0b2c0a7017205640b2816d031a04ac2a8851115ee00e20b6c15902ca02e4053821306be02ca0b2c0a7051600e20a9c30b061207ba0a2c8cf12e5050e26f812f961613da074c287051a22fa053ca07014e03a44dc40a7814e04bc020813f0a2e0f1c2858a030216))) (q (q (ReplayFast.packedGroup 6 0x7635786a5075a00b4099841302e61aa407b80f9026e011c065822704062ee200dc017003900660de80e3005d005e0de801702a20054078808d019e00643a44015802e06f400a801b132e06e4017809500d6028200ac1bd002a265c046801f003a00a435981a7006207340dc86ab01da24aa018c1bd011a03c400e8053037a005400f808d003a00a4359898d0d6900a633c84550176031c04d802908e500760de801d003f06f4078808d00262e0a00bc08d013606f404680f1002e122c0c98139020203cc0264013803e0024078869b0026014c34b401f800619d40898b6f0d2e007c0cf8662803f193c056866280271abc0de808d095a067407880fd02b606143528015005e007c28284ff0aba13d406286ad0062004c04a86628063038c0aa80850d520ab4207809702d615ba009cb1b175a1aac3598139002603ac01b402b800600340048053003b06e400cc02f0032006c01d807702d21ed200dc7c502a21f2a00cc68d0d36006434b4013800600240798013013e04dc09c81ad018e032c034892e80270024016846301fe2d8c08c80d303662a7c5508a23153a0f1c1d28b6706e900360018009076e07f41e84003801a004c5d380bd030e23dc0fe804507ae093400d81f70005006e0fe81d1088210fc01583848027006c006c01300622cc400e8035001a004c019401d806a003400988f70d5a1edc00e874700ee00ec3e44035802614b40c0859d006900c6598801d96de00d2006c00d002700c418a82511772012c00e852d16de00e437f86e30dce055c364819f046e004c54b4039803a2dbc296804b00620c545dc8039007a1eec15a851f0ab2155c2658b21022e1cd201ec031062a2ee4025801d0a5a2dbc01c807710be1ac43a5803b80d6067c00040398f9a217c3d940338d5a1edc3e4881301021d1a018cae1003b26fc01d801d03822cc40258033030200d401e88170d5e1ee401c808107e61dc4018403d807a1a3426686b0807b0524122883d0f4900ee01d8b31006900ee4df81c10302061c16e83f7007200ec3c681490d1900ee42f807b048a1a9a01cc6af0f72217c02c80ae806b204403e86ac8067198c3a481490e5900c63e5869702921e4a017c6ef0dfe0544327402b87ce01b200cc09501ba069403b8157011606fc23c847b02fe0062013c1ab0159008e3c1877b0efe1b5c064803c8033067c00c40218356024200fc0e31339007640c86b302921e9a00dc1fd03b5006604a8b94802b1ac440b81510fb9004e0fa815e800b001458740078026001c10d8a4a802700545228a4f14a6001c525820f1492004c00c8397148a0d440f18a42803315e4289831702162832009ca51078e02740098a0d0aea2d8c25a811101262dcc5234013800e292c1e38012802b001c10c8a4a800f001c4678a44800f294c1e48a3d002a2834529835107320e8c2b98aed000e29440a58541026604d40138a36800f294c1cc835103ae001c0f285410266046a00ac01b01be294a003ca45146e0f141bc8111000e28f2009c0a9041e2922007c1c5021e2d5408780130222003c57081068027003c577811302de2e32007c10f001e072400a811107a22d6408383b1006205ec1ae801312110056087859880232c7c05f8ae8801f0704007800b8222043c07a8b3100160d740f88bb90299003e01281c080172cc41284005800a07f42cc4005849e086c002823d001e0f44028800b03920c641d8804916b20044004803105222c4c0888b5f02cd004609282c280172d64005400f96b22efc005c04b001100160078005087210ec10c821b049a002c00c801116e607dc00e829300c6007c0c281830029007e10d84770432018c127820f047a01fc18c82d9003e11dc017805501c9007e0c386f90eda1e240db887711a100760078005087609340ae4005800a003a00cc3b916760f42007c24d03ee08645b98146801709340fb82190542002c0a3871d0039002e1508005849a07dc10c800f000a0064005400f849a003a00ec44103f2051a00cc4370e3a051a007c04f07060e1c1e68b3b03da00ec219808303620044061400b86ba0332002c0c107ce0ed4106400383fa000c04c40018002015a001c02b02590006053800506aa00041b58003007e2d8421a818d071a003c10d80188007000c00580a3027a000c00589ef0006002c0518351041e26a402083970a2e15cc0f1895280330014000836b014e0d541858307060a083c1278aef01de20b2005c1d7000a0004053835506d610d41c6812900b9000600080a50432258c4cc8949115a007c005400f86160c2414987ed04960b02002c005001e233c494400f800a000c49b800f0002029c00e80210436029401c805b01560f9c14982d30166006405c4021800a03840028001125a003c01a800506160c1c182802d00420444096877d0efe07ec3bb4021814e0d74183830500ea0ddc5c08033041204340328afb10120fa415f80b50805007e2358142801f003c00ec161041e230c4d9801d043628044fa828902f9003e001800f0146083c4d4801913dd003e000800f003e21e40ba885b00ea2214104818f10b209e443f817d1121007e0078b63024223b410788dd00330f1c09f400f801e0364485820f078e04fc47d400f860e04d400780b9041e058c4db400f869a04241e380d6800b029c00183f3090a02c405b847d046a) (ReplayFast.packedGroup 3 0xc6a000c003001203c407e815b002a1a6c0dc800b0f8a00bc0d9827f000201e43eb8085005a019a005c003001203c40298b828007002c00180130cea005c0e28783166205243b38b6f0efe1dbc3928095033e01c43bc40178006004c005867502921d9c5b7876f0ed61c9436b80770075004e001800f038206240e0800b029e004a005c0150fb6000c3c0800f022602245b781110f962b8400b8819001616744088bb910fa1d22005c7810112002a00bc1c1038602fc09d82c5125d00560de802f037a005c00c80f1002a023400d80cf00521acc5cd850509fa135428184f30d1a2b84087801d02aa07340dc80210d55)) (q (ReplayFast.packedGroup 2 0x1c0018b31004a00241e88bbf125d0026001800f000a06840a087a50db61e8439689810f4d001e0e08002800b00040018011004a2d62001c001001a002400180050315000e0008003001a010c518814680070004004800d00060024002800080070edc0c883d08003000c07880010056000c017800700de) (ReplayFast.packedGroup 1 0x800d0006001400380090dae1c9400580270f09002e598802507a20ed41d883b3063224bc0e783f306ba0b2c0c4802307260352004c001001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15427 : (runProg 6 (evenMask 217) (s15427,get4 s15427 0) p15427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h36 h70 h76 h82 h86 h88 h90 h100 h102 h106 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u74 := (R (R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90) u106 106)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u86 (R u82 (R u70 Z1108 70) 82) 86)
  have u94 := (R u86 (R u82 (R u70 Z1119 70) 82) 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s15427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1893 u38 38),(R Z6703 u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3012 u106 106),(R (R Z4515 u36 36) u100 100)⟩,⟨⟨(R u79 Z555 79),Z6002,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2150,(R Z7304 u85 85),Z2150,Z2150⟩,(R u63 Z3238 63),(R (R (R Z4803 u36 36) u72 72) u100 100)⟩,⟨⟨Z950,(R Z6327 u85 85),Z950,Z950⟩,(R u102 Z2388 102),Z3615,(R (R (R Z5019 u36 36) u76 76) u100 100)⟩,⟨⟨Z1425,(R Z6562 u118 118),Z1425,Z1425⟩,(R Z2671 u36 36),Z3860,(R (R Z5274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5819 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1978,(R Z6790 u85 85),Z1978,Z1978⟩,Z3085,Z4640⟩,⟨⟨(R Z692 u6 6),(R Z6120 u74 74),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z2242,(R (R (R Z7641 u28 28) u94 94) u118 118),Z2242,Z2242⟩,(R u63 Z3267 63),(R Z4857 u72 72)⟩,⟨⟨Z1005,Z6436,Z1005,Z1005⟩,Z2491,Z3661,(R Z5054 u76 76)⟩,⟨⟨(R u26 Z1507 26),Z6603,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R Z2775 u22 22),(R (R Z3980 u72 72) u78 78),(R (R Z5469 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R Z5849 u106 106),(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z2039,(R Z7100 u74 74),Z2039,Z2039⟩,(R Z3122 u128 128),Z4720⟩,⟨⟨(R u79 Z745 79),(R Z6156 u74 74),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z7728 u94 94) u118 118),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3359,(R Z4901 u72 72)⟩,⟨⟨(R u24 Z1188 24),(R Z6492 u28 28),(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u113 Z2535 113),Z3703,(R Z5145 u78 78)⟩,⟨⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z6635,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,(R u127 Z2852 127),(R (R (R Z4152 u36 36) u78 78) u100 100),Z5647⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5971 u85 85),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z2130 u106 106),(R (R Z7124 u74 74) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3175,(R (R Z4757 u72 72) u78 78)⟩,⟨⟨(R u15 Z763 15),Z6271,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2347,Z3467,(R Z4964 u76 76)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z6534,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2594,Z3764,(R Z5186 u78 78)⟩,⟨⟨(R Z1737 u38 38),(R Z6668 u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2932 49),(R Z4444 u106 106),Z5726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5779 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u102 Z1900 102),(R Z6712 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z3016 u90 90) u106 106),(R (R Z4565 u36 36) u100 100)⟩,⟨⟨(R Z586 u28 28),Z6012,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2154,(R Z7350 u94 94),Z2154,Z2154⟩,(R u127 Z3253 127),(R Z4812 u72 72)⟩,⟨⟨(R Z966 u81 81),(R (R Z6342 u85 85) u118 118),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u63 (R u15 Z2420 15) 63),Z3620,(R Z5034 u76 76)⟩,⟨⟨(R (R Z1444 u76 76) u90 90),Z6571,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,Z2686,Z3866,(R Z5294 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z2004,(R Z6836 u94 94),Z2004,Z2004⟩,(R Z3094 u28 28),(R Z4660 u106 106)⟩,⟨⟨(R Z696 u6 6),(R Z6131 u74 74),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z2248,(R Z7668 u28 28),Z2248,Z2248⟩,(R u63 Z3271 63),(R (R (R Z4862 u36 36) u72 72) u100 100)⟩,⟨⟨(R u82 Z1012 82),(R Z6455 u28 28),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R Z2504 u128 128),Z3680,(R Z5089 u78 78)⟩,⟨⟨Z1516,Z6611,Z1516,Z1516⟩,(R (R Z2779 u22 22) u38 38),(R Z4076 u76 76),(R Z5490 u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5859,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7110 u28 28) u74 74),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u63 Z3128 63),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R Z6164 u74 74) u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7747,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3433,(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100)⟩,⟨⟨(R u24 Z1192 24),(R Z6499 u94 94),(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u49 Z2542 49),Z3732,(R (R (R Z5154 u36 36) u78 78) u100 100)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z6640,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u24 Z2875 24),(R Z4176 u78 78),(R (R Z5668 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z455 u74 74),(R Z5984 u28 28),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z2137,(R Z7131 u74 74),Z2137,Z2137⟩,Z3196,(R (R Z4764 u72 72) u78 78)⟩,⟨⟨(R u15 Z767 15),Z6283,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2352,Z3524,(R (R Z4995 u76 76) u106 106)⟩,⟨⟨(R u26 Z1295 26),Z6539,(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u113 Z2621 113),Z3773,(R Z5215 u106 106)⟩,⟨⟨(R Z1787 u36 36),Z6676,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2947 113),Z4460,Z5751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5783 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u102 Z1955 102),(R Z6745 u74 74),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z3025 63),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R Z591 u28 28),(R Z6023 u118 118),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2191,(R (R Z7427 u28 28) u85 85),Z2191,Z2191⟩,(R u127 Z3257 127),(R Z4835 u72 72)⟩,⟨⟨(R u24 Z976 24),(R Z6402 u28 28),(R u24 Z976 24),(R u24 Z976 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3637,(R Z5043 u76 76)⟩,⟨⟨Z1470,Z6587,Z1470,Z1470⟩,(R Z2697 u100 100),Z3876,Z5439⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5834,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z2022,Z6880,Z2022,Z2022⟩,Z3101,Z4676⟩,⟨⟨(R u15 Z730 15),(R Z6139 u74 74),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2255,(R Z7713 u94 94),Z2255,Z2255⟩,Z3317,(R (R (R Z4866 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1048 u22 22),(R Z6467 u28 28),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2511 49),Z3690,(R Z5099 u78 78)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),Z6618,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2834 127),(R Z4100 u76 76),Z5507⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5869,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z7115 u28 28) u74 74),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u127 Z3152 127),(R (R (R Z4744 u72 72) u76 76) u106 106)⟩,⟨⟨(R u79 Z754 79),Z6244,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2318,Z7758,Z2318,Z2318⟩,Z3452,(R (R Z4917 u76 76) u78 78)⟩,⟨⟨(R u24 Z1202 24),(R Z6512 u94 94),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u49 Z2547 49),Z3746,(R Z5167 u78 78)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z6646 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R Z4216 u36 36) u100 100),Z5706⟩⟩,⟨⟨⟨(R u26 Z478 26),Z5990,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z2141,(R Z7144 u74 74),Z2141,Z2141⟩,(R (R Z3224 u118 118) u128 128),(R Z4769 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6291,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2360,Z3574,(R (R Z5005 u76 76) u106 106)⟩,⟨⟨Z1341,Z6548,Z1341,Z1341⟩,(R u113 Z2633 113),Z3799,Z5255⟩,⟨⟨Z1808,Z6687,Z1808,Z1808⟩,(R u113 Z2958 113),Z4484,(R (R Z5764 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5787 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6769,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,(R u127 Z3056 127),Z4628⟩,⟨⟨(R u15 Z634 15),(R Z6107 u74 74),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2237,Z7592,Z2237,Z2237⟩,(R u127 Z3261 127),(R Z4846 u72 72)⟩,⟨⟨(R u82 Z998 82),Z6412,(R u82 Z998 82),(R u82 Z998 82)⟩,Z2476,Z3644,(R Z5050 u76 76)⟩,⟨⟨(R Z1496 u94 94),(R Z6595 u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2707 49),Z3881,Z5462⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5843 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z2028,(R (R Z7057 u74 74) u94 94),Z2028,Z2028⟩,Z3113,Z4704⟩,⟨⟨(R u15 Z741 15),(R Z6147 u74 74),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2264 u36 36),(R Z7719 u94 94),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3326,(R (R Z4886 u72 72) u106 106)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z6476 u28 28),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,(R u113 Z2527 113),Z3696,(R (R (R Z5128 u36 36) u78 78) u100 100)⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),Z6627,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2846 127),(R Z4116 u76 76),(R (R Z5614 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u24 Z372 24),(R Z5959 u74 74),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z2107,(R (R Z7119 u74 74) u94 94),Z2107,Z2107⟩,(R u127 Z3163 127),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u15 Z759 15),Z6256,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2342,Z7807,Z2342,Z2342⟩,Z3460,(R Z4955 u76 76)⟩,⟨⟨Z1277,(R Z6524 u94 94),Z1277,Z1277⟩,(R u113 (R u82 Z2571 82) 113),Z3760,(R (R Z5175 u78 78) u106 106)⟩,⟨⟨(R (R Z1733 u36 36) u38 38),Z6660,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2912,(R Z4344 u106 106),(R (R Z5713 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z519 15),Z5995,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2145,(R Z7159 u74 74),Z2145,Z2145⟩,(R u63 Z3232 63),(R Z4781 u72 72)⟩,⟨⟨Z940,(R Z6311 u85 85),Z940,Z940⟩,(R Z2369 u38 38),Z3593,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106)⟩,⟨⟨Z1376,Z6556,Z1376,Z1376⟩,Z2647,Z3816,(R (R (R Z5270 u36 36) u100 100) u106 106)⟩,⟨⟨(R Z1815 u100 100),(R Z6695 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u26 Z2981 26),Z4504,(R (R (R Z5768 u36 36) u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5774 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1894 u38 38),Z6707,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3013 u90 90),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u79 Z556 79),Z6003,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2151,(R Z7336 u28 28),Z2151,Z2151⟩,(R u63 Z3239 63),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨Z951,(R Z6331 u85 85),Z951,Z951⟩,Z2401,Z3616,(R (R Z5029 u76 76) u106 106)⟩,⟨⟨Z1427,(R Z6563 u118 118),Z1427,Z1427⟩,Z2678,Z3861,(R (R Z5275 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5821 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1983,(R (R Z6818 u28 28) u94 94),Z1983,Z1983⟩,Z3088,Z4648⟩,⟨⟨(R Z693 u6 6),(R (R Z6123 u28 28) u74 74),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z2243,(R (R Z7642 u28 28) u94 94),Z2243,Z2243⟩,(R u63 Z3268 63),(R Z4858 u72 72)⟩,⟨⟨Z1006,(R Z6444 u118 118),Z1006,Z1006⟩,Z2493,Z3663,(R Z5056 u76 76)⟩,⟨⟨Z1510,Z6604,Z1510,Z1510⟩,(R (R Z2776 u22 22) u38 38),(R (R (R Z4012 u36 36) u72 72) u100 100),(R (R Z5470 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R Z5851 u106 106),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100)⟩,⟨Z2040,(R (R (R Z7107 u28 28) u74 74) u94 94),Z2040,Z2040⟩,(R u63 Z3125 63),Z4732⟩,⟨⟨(R u79 Z746 79),(R Z6159 u74 74),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z7729 u94 94),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3412,(R Z4902 u72 72)⟩,⟨⟨(R u24 Z1189 24),(R Z6494 u94 94),(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u113 Z2537 113),Z3725,(R (R (R Z5151 u36 36) u78 78) u100 100)⟩,⟨⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6636,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2859,(R Z4160 u78 78),Z5651⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z2133 u106 106),(R (R Z7125 u74 74) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3177,(R (R (R (R Z4758 u36 36) u72 72) u78 78) u100 100)⟩,⟨⟨(R u15 Z764 15),Z6272,(R u15 Z764 15),(R u15 Z764 15)⟩,Z2348,Z3498,(R (R (R Z4981 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z6535,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u49 Z2597 49),Z3765,(R Z5187 u78 78)⟩,⟨⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z6669,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,(R u113 Z2940 113),Z4448,(R Z5735 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5780 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1911,(R Z6732 u74 74),Z1911,Z1911⟩,(R (R Z3017 u90 90) u106 106),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R Z588 u28 28),Z6018,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2155,Z7359,Z2155,Z2155⟩,(R u127 Z3254 127),(R Z4827 u72 72)⟩,⟨⟨(R Z967 u81 81),(R (R Z6343 u85 85) u118 118),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u63 (R u15 Z2421 15) 63),Z3632,(R (R Z5037 u76 76) u106 106)⟩,⟨⟨(R (R Z1446 u76 76) u90 90),Z6575,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,Z2691,Z3868,(R Z5295 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z2009,Z6844,Z2009,Z2009⟩,(R Z3095 u28 28),(R Z4664 u106 106)⟩,⟨⟨(R Z697 u6 6),(R Z6132 u74 74),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z2249,(R (R Z7680 u28 28) u118 118),Z2249,Z2249⟩,(R u63 Z3272 63),(R (R (R Z4863 u36 36) u72 72) u100 100)⟩,⟨⟨Z1016,(R Z6458 u28 28),Z1016,Z1016⟩,(R Z2505 u128 128),Z3684,(R Z5091 u78 78)⟩,⟨⟨(R u26 Z1519 26),Z6612,(R u26 Z1519 26),(R u26 Z1519 26)⟩,Z2806,(R (R (R Z4084 u36 36) u76 76) u100 100),Z5504⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5863,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u102 Z2058 102),(R (R Z7111 u28 28) u74 74),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u63 Z3136 63),(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z6167 u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z7753,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,Z3434,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨(R u24 Z1199 24),(R Z6500 u94 94),(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u49 Z2543 49),Z3735,(R (R (R Z5155 u36 36) u78 78) u100 100)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),Z6642,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u24 Z2878 24),(R Z4184 u78 78),(R (R Z5669 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u26 Z471 26),(R Z5986 u94 94),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z2138,(R Z7132 u74 74),Z2138,Z2138⟩,Z3197,(R (R Z4765 u72 72) u78 78)⟩,⟨⟨(R u15 Z768 15),Z6284,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2354,Z3545,(R Z5000 u76 76)⟩,⟨⟨(R u26 Z1298 26),Z6542,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2623 113),Z3774,(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R Z1788 u36 36),Z6679,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2952 113),Z4464,(R (R (R Z5761 u36 36) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5784 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z6764 u85 85),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,(R u63 Z3037 63),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨Z618,Z6027,Z618,Z618⟩,⟨Z2217,(R (R Z7429 u28 28) u85 85),Z2217,Z2217⟩,(R u127 Z3258 127),(R Z4836 u72 72)⟩,⟨⟨(R u24 Z977 24),(R Z6404 u28 28),(R u24 Z977 24),(R u24 Z977 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3639,(R Z5045 u76 76)⟩,⟨⟨Z1492,Z6588,Z1492,Z1492⟩,(R Z2698 u100 100),Z3878,(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5836,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z2024,(R Z6881 u118 118),Z2024,Z2024⟩,Z3106,Z4680⟩,⟨⟨(R u15 Z731 15),(R Z6140 u74 74),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2258,(R Z7715 u94 94),Z2258,Z2258⟩,Z3318,(R (R (R Z4867 u36 36) u72 72) u100 100)⟩,⟨⟨Z1129,(R Z6472 u28 28),Z1129,Z1129⟩,(R u49 Z2514 49),Z3691,(R Z5101 u78 78)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),Z6619,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2837 127),(R Z4104 u76 76),(R (R Z5588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5870,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z2084,(R (R (R Z7116 u28 28) u74 74) u118 118),Z2084,Z2084⟩,(R u127 Z3153 127),(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z6248 u28 28),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2326,Z7762,Z2326,Z2326⟩,Z3454,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨(R u24 (R Z1204 u22 22) 24),(R Z6515 u94 94),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,(R u49 Z2549 49),Z3756,(R (R Z5172 u78 78) u106 106)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R Z6647 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2909 u88 88) u118 118) u128 128),Z4240,(R (R Z5709 u36 36) u100 100)⟩⟩,⟨⟨⟨Z481,Z5991,Z481,Z481⟩,⟨Z2142,(R Z7151 u74 74),Z2142,Z2142⟩,(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z4773 u72 72)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z6292,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,Z2361,Z3575,(R Z5008 u76 76)⟩,⟨⟨(R Z1362 u28 28),Z6551,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u113 Z2634 113),Z3810,(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R Z1812 u100 100),Z6688,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2965,(R Z4488 u106 106),(R (R Z5765 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5788 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z6777 u118 118),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,(R u127 Z3061 127),Z4632⟩,⟨⟨(R u79 Z656 79),(R Z6108 u74 74),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2238,Z7617,Z2238,Z2238⟩,(R (R u127 Z3263 127) u128 128),(R (R (R Z4849 u36 36) u72 72) u100 100)⟩,⟨⟨(R u82 Z999 82),Z6416,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2477,Z3645,(R Z5051 u76 76)⟩,⟨⟨(R (R Z1497 u85 85) u94 94),Z6599,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u49 Z2719 49),Z3882,Z5463⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5846 u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z2029,(R Z7065 u74 74),Z2029,Z2029⟩,Z3117,Z4708⟩,⟨⟨(R u79 Z742 79),(R Z6148 u74 74),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2266 u36 36),(R Z7723 u94 94),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3327,(R Z4898 u72 72)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z6480 u28 28),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,(R u113 Z2528 113),Z3697,(R Z5135 u78 78)⟩,⟨⟨(R u127 (R u79 Z1599 79) 127),Z6628,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2847 127),(R Z4120 u76 76),(R (R Z5615 u36 36) u100 100)⟩⟩,⟨⟨⟨Z406,Z5967,Z406,Z406⟩,⟨Z2109,(R (R Z7120 u74 74) u94 94),Z2109,Z2109⟩,(R u127 Z3164 127),(R (R Z4753 u72 72) u78 78)⟩,⟨⟨(R u15 Z760 15),Z6260,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2343,Z7822,Z2343,Z2343⟩,Z3462,(R (R (R Z4956 u36 36) u76 76) u100 100)⟩,⟨⟨Z1280,(R (R Z6527 u94 94) u118 118),Z1280,Z1280⟩,(R u113 Z2575 113),Z3761,(R (R Z5177 u78 78) u106 106)⟩,⟨⟨(R (R Z1734 u36 36) u38 38),Z6663,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u49 Z2920 49),Z4424,(R (R Z5714 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z531 15),Z5996,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2146,(R Z7162 u74 74),Z2146,Z2146⟩,(R u63 Z3233 63),(R Z4800 u72 72)⟩,⟨⟨Z941,(R Z6319 u85 85),Z941,Z941⟩,(R u102 Z2376 102),Z3595,(R (R (R Z5016 u36 36) u76 76) u100 100)⟩,⟨⟨Z1390,Z6558,Z1390,Z1390⟩,(R Z2668 u36 36),Z3823,(R (R Z5271 u36 36) u100 100)⟩,⟨⟨Z1817,(R Z6696 u118 118),Z1817,Z1817⟩,(R u26 Z2984 26),Z4508,(R (R (R Z5769 u36 36) u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5775 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1896 u38 38),Z6708,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R Z3014 u90 90) u106 106),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u79 Z557 79),Z6007,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2152,(R Z7338 u28 28),Z2152,Z2152⟩,(R u63 Z3242 63),(R Z4810 u72 72)⟩,⟨⟨(R Z964 u81 81),(R Z6336 u85 85),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u63 (R u15 Z2411 15) 63),Z3618,(R Z5030 u76 76)⟩,⟨⟨Z1429,Z6567,Z1429,Z1429⟩,Z2680,Z3863,(R (R Z5276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z2001,(R Z6824 u28 28),Z2001,Z2001⟩,Z3092,(R Z4652 u106 106)⟩,⟨⟨Z694,(R (R Z6124 u28 28) u74 74),Z694,Z694⟩,⟨Z2245,(R Z7647 u28 28),Z2245,Z2245⟩,(R u63 Z3269 63),(R (R (R Z4860 u36 36) u72 72) u100 100)⟩,⟨⟨(R u82 Z1010 82),Z6448,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2495,Z3665,(R (R (R Z5063 u36 36) u78 78) u100 100)⟩,⟨⟨(R u26 Z1512 26),Z6607,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R (R Z2777 u22 22) u38 38),(R (R Z4024 u72 72) u106 106),(R (R Z5471 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5853,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z2050,(R (R Z7108 u28 28) u74 74),Z2050,Z2050⟩,(R u63 Z3126 63),(R (R (R Z4733 u72 72) u76 76) u78 78)⟩,⟨⟨(R u79 Z747 79),(R Z6160 u74 74),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7730 u94 94) u118 118),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3420,(R Z4903 u72 72)⟩,⟨⟨(R u24 Z1190 24),(R Z6495 u94 94),(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u113 (R Z2540 u81 81) 113),Z3726,(R (R (R Z5152 u36 36) u78 78) u100 100)⟩,⟨⟨(R (R Z1657 u88 88) u128 128),Z6638,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,Z2871,(R (R Z4164 u78 78) u106 106),(R (R Z5653 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5980,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z2134 u106 106),(R (R (R Z7126 u74 74) u94 94) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3194,(R (R Z4760 u72 72) u78 78)⟩,⟨⟨(R u15 Z765 15),Z6275,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2349,Z3505,(R Z4990 u76 76)⟩,⟨⟨(R Z1287 u81 81),Z6536,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2598 49),Z3767,(R Z5189 u78 78)⟩,⟨⟨Z1765,Z6672,Z1765,Z1765⟩,(R u113 Z2943 113),Z4452,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5781 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1923 u69 69),(R (R Z6736 u28 28) u74 74),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3018,(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R Z589 u28 28),Z6019,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2156,(R Z7395 u118 118),Z2156,Z2156⟩,(R u127 Z3255 127),(R (R (R Z4828 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z969 u81 81),(R Z6347 u85 85),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u127 (R u79 Z2437 79) 127),Z3633,(R (R Z5038 u76 76) u106 106)⟩,⟨⟨Z1447,Z6580,Z1447,Z1447⟩,(R Z2694 u100 100),Z3874,(R (R Z5433 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z2015,Z6845,Z2015,Z2015⟩,(R Z3096 u28 28),(R Z4668 u106 106)⟩,⟨⟨(R u15 Z726 15),(R Z6135 u74 74),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2252,(R Z7707 u94 94),Z2252,Z2252⟩,(R u63 Z3273 63),(R (R (R Z4864 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1021 u88 88),(R Z6459 u28 28),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u49 Z2509 49),Z3686,(R (R (R Z5092 u36 36) u78 78) u100 100)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),Z6615,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2814 63),(R Z4092 u76 76),Z5505⟩⟩,⟨⟨⟨(R u15 Z315 15),Z5865,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u102 Z2059 102),(R (R Z7112 u28 28) u74 74),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3140 63),(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R u79 Z752 79),(R Z6168 u74 74),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2295,Z7754,Z2295,Z2295⟩,Z3437,(R (R (R Z4914 u76 76) u78 78) u106 106)⟩,⟨⟨(R u24 Z1200 24),(R Z6504 u94 94),(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u49 Z2544 49),Z3742,(R (R (R Z5156 u36 36) u78 78) u100 100)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),Z6643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2891,(R Z4188 u78 78),(R (R Z5670 u36 36) u100 100)⟩⟩,⟨⟨⟨Z472,(R Z5987 u94 94),Z472,Z472⟩,⟨Z2139,(R Z7133 u74 74),Z2139,Z2139⟩,Z3200,(R (R Z4766 u72 72) u78 78)⟩,⟨⟨(R u79 Z794 79),(R Z6287 u118 118),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2355,Z3563,(R Z5001 u76 76)⟩,⟨⟨(R u26 Z1307 26),Z6543,(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2624 113),Z3793,(R Z5240 u106 106)⟩,⟨⟨(R Z1789 u36 36),Z6680,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2953 113),Z4468,(R (R Z5762 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5785 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z6767 u28 28),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,(R u127 Z3050 127),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R u15 Z621 15),Z6028,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2229,(R (R Z7439 u85 85) u94 94),Z2229,Z2229⟩,(R u127 Z3259 127),(R Z4837 u72 72)⟩,⟨⟨Z980,(R Z6408 u94 94),Z980,Z980⟩,Z2454,Z3641,(R Z5047 u76 76)⟩,⟨⟨(R (R Z1494 u85 85) u94 94),Z6590,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R Z2699 u100 100),Z3879,(R (R Z5454 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z5837,Z141,Z141⟩,⟨Z2025,Z6882,Z2025,Z2025⟩,Z3111,Z4692⟩,⟨⟨(R u15 Z734 15),(R Z6143 u74 74),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2261,(R (R Z7716 u94 94) u118 118),Z2261,Z2261⟩,Z3320,(R Z4880 u72 72)⟩,⟨⟨(R u24 Z1130 24),(R Z6474 u28 28),(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u49 Z2524 49),Z3692,(R (R (R Z5117 u36 36) u78 78) u100 100)⟩,⟨⟨(R u127 (R u79 Z1589 79) 127),(R Z6622 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2840 127),(R Z4108 u76 76),(R (R Z5598 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5883 u74 74),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z2104,(R (R Z7117 u28 28) u74 74),Z2104,Z2104⟩,(R u127 Z3154 127),(R (R Z4748 u72 72) u76 76)⟩,⟨⟨(R u79 Z757 79),(R Z6250 u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2327,Z7765,Z2327,Z2327⟩,Z3456,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z1235,(R Z6516 u94 94),Z1235,Z1235⟩,(R u113 Z2569 113),Z3758,(R (R Z5173 u78 78) u106 106)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),Z6651,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2910 u88 88) u128 128),Z4252,(R (R (R Z5710 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨Z512,Z5992,Z512,Z512⟩,⟨Z2143,(R Z7157 u74 74),Z2143,Z2143⟩,(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R (R Z4774 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R Z6308 u85 85) u94 94),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,Z2364,Z3589,(R Z5009 u76 76)⟩,⟨⟨(R Z1364 u28 28),Z6552,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u113 Z2635 113),Z3811,(R Z5261 u106 106)⟩,⟨⟨(R Z1813 u100 100),Z6691,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2977,Z4496,(R (R Z5766 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5817 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6778,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,(R u127 Z3063 127),Z4636⟩,⟨⟨(R u79 Z657 79),(R (R Z6111 u74 74) u85 85),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2240,(R (R Z7634 u28 28) u94 94),Z2240,Z2240⟩,(R u63 Z3265 63),(R (R Z4852 u72 72) u106 106)⟩,⟨⟨(R u82 Z1000 82),Z6422,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2478,Z3647,(R Z5052 u76 76)⟩,⟨⟨(R u26 Z1501 26),Z6600,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2738 113),Z3883,(R (R Z5465 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z5847 u106 106),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z2030,(R (R (R Z7070 u28 28) u74 74) u85 85),Z2030,Z2030⟩,(R Z3118 u128 128),Z4712⟩,⟨⟨(R u79 Z743 79),(R Z6152 u74 74),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2267 u36 36),(R (R Z7725 u94 94) u118 118),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3351,(R Z4899 u72 72)⟩,⟨⟨(R Z1180 u88 88),(R Z6483 u28 28),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2531 113),Z3699,(R (R (R Z5138 u36 36) u78 78) u100 100)⟩,⟨⟨Z1606,Z6631,Z1606,Z1606⟩,(R u127 Z2849 127),(R Z4140 u78 78),(R (R Z5616 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5968,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2121,(R (R Z7121 u74 74) u94 94),Z2121,Z2121⟩,(R u127 Z3165 127),(R (R Z4755 u72 72) u78 78)⟩,⟨⟨(R u15 Z761 15),Z6263,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2344,Z7836,Z2344,Z2344⟩,Z3463,(R Z4962 u76 76)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R Z6528 u94 94) u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 (R u82 Z2576 82) 113),Z3762,(R Z5179 u78 78)⟩,⟨⟨(R (R Z1735 u36 36) u38 38),Z6664,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u49 Z2921 49),(R (R Z4432 u36 36) u100 100),(R (R Z5715 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z550 79),Z5998,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2147,(R Z7166 u74 74),Z2147,Z2147⟩,(R u63 Z3235 63),(R Z4801 u72 72)⟩,⟨⟨Z948,(R Z6322 u85 85),Z948,Z948⟩,Z2377,Z3613,(R (R (R Z5017 u36 36) u76 76) u100 100)⟩,⟨⟨Z1392,Z6559,Z1392,Z1392⟩,Z2669,Z3830,(R (R Z5272 u36 36) u100 100)⟩,⟨⟨Z1871,Z6700,Z1871,Z1871⟩,Z2992,Z4512,(R (R (R Z5770 u36 36) u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5776 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u102 Z1899 102),(R Z6711 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z3015 u90 90) u106 106),(R (R (R Z4564 u36 36) u100 100) u106 106)⟩,⟨⟨Z580,Z6011,Z580,Z580⟩,⟨Z2153,(R Z7349 u94 94),Z2153,Z2153⟩,(R u63 Z3247 63),(R Z4811 u72 72)⟩,⟨⟨(R Z965 u81 81),(R Z6338 u85 85),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u63 (R u15 Z2417 15) 63),Z3619,(R Z5031 u76 76)⟩,⟨⟨Z1438,Z6568,Z1438,Z1438⟩,Z2684,Z3864,(R Z5293 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5824,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z2002,(R Z6834 u94 94),Z2002,Z2002⟩,(R Z3093 u28 28),(R Z4656 u106 106)⟩,⟨⟨(R Z695 u6 6),(R (R Z6128 u74 74) u94 94),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2246,(R Z7662 u28 28),Z2246,Z2246⟩,(R u63 Z3270 63),(R (R (R (R Z4861 u36 36) u72 72) u100 100) u106 106)⟩,⟨⟨(R u82 Z1011 82),(R (R Z6452 u28 28) u94 94),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R Z2501 u128 128),Z3668,(R (R Z5066 u78 78) u106 106)⟩,⟨⟨(R u26 Z1513 26),Z6608,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R (R Z2778 u22 22) u38 38),(R Z4072 u76 76),(R (R Z5472 u36 36) u100 100)⟩⟩,⟨⟨⟨Z300,Z5858,Z300,Z300⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z7109 u28 28) u74 74),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u63 Z3127 63),(R (R Z4736 u72 72) u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z6163 u74 74) u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z7740,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3432,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R u24 Z1191 24),(R Z6496 u94 94),(R u24 Z1191 24),(R u24 Z1191 24)⟩,Z2541,Z3729,(R (R (R Z5153 u36 36) u78 78) u100 100)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),Z6639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u24 Z2872 24),(R Z4172 u78 78),Z5660⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z5983 u28 28),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2135,(R Z7128 u74 74),Z2135,Z2135⟩,Z3195,(R (R Z4763 u72 72) u78 78)⟩,⟨⟨(R u15 Z766 15),Z6276,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2351,Z3517,(R (R (R Z4992 u36 36) u76 76) u100 100)⟩,⟨⟨(R u26 Z1294 26),Z6538,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u49 Z2610 49),Z3769,(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R Z1786 u36 36),Z6675,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2946 113),Z4456,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5782 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z6737 u74 74) u94 94),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,(R u63 Z3024 63),(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R Z590 u28 28),(R Z6022 u118 118),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2189,Z7396,Z2189,Z2189⟩,(R u127 Z3256 127),(R Z4834 u72 72)⟩,⟨⟨Z970,(R Z6348 u85 85),Z970,Z970⟩,(R u127 (R u79 Z2443 79) 127),Z3635,(R (R Z5039 u76 76) u106 106)⟩,⟨⟨Z1452,Z6584,Z1452,Z1452⟩,(R Z2696 u100 100),Z3875,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z2016,Z6870,Z2016,Z2016⟩,(R Z3097 u28 28),(R Z4672 u106 106)⟩,⟨⟨(R u15 Z727 15),(R Z6136 u74 74),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2254,(R Z7708 u94 94),Z2254,Z2254⟩,(R u63 Z3274 63),(R (R (R Z4865 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1046 u22 22),(R Z6460 u28 28),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2510 49),Z3689,(R Z5098 u78 78)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),Z6616,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2826 63),(R (R Z4096 u76 76) u106 106),Z5506⟩⟩,⟨⟨⟨(R u15 Z318 15),Z5867,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u102 Z2070 102),(R (R Z7114 u28 28) u74 74),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u127 Z3151 127),(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100)⟩,⟨⟨(R u79 Z753 79),Z6242,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2300,Z7755,Z2300,Z2300⟩,Z3451,(R (R Z4916 u76 76) u78 78)⟩,⟨⟨(R u24 Z1201 24),(R Z6506 u94 94),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u49 Z2546 49),Z3745,(R Z5166 u78 78)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),Z6644,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2906 u118 118) u128 128),Z4208,Z5702⟩⟩,⟨⟨⟨(R u26 Z475 26),(R Z5988 u94 94),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z2140,(R Z7136 u74 74),Z2140,Z2140⟩,Z3203,(R (R Z4767 u72 72) u78 78)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6290,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2358,Z3572,(R (R (R Z5002 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z6547,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,(R u113 Z2632 113),Z3794,(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z1791,(R Z6683 u118 118),Z1791,Z1791⟩,(R u113 Z2955 113),(R (R Z4476 u36 36) u100 100),(R (R Z5763 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R Z5786 u36 36) u100 100),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u102 Z1961 102),(R Z6768 u94 94),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u127 Z3051 127),(R Z4624 u106 106)⟩,⟨⟨(R u15 Z622 15),(R Z6106 u74 74),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2236,(R Z7581 u94 94),Z2236,Z2236⟩,(R u127 Z3260 127),(R (R (R Z4839 u36 36) u72 72) u100 100)⟩,⟨⟨(R u24 Z989 24),Z6410,(R u24 Z989 24),(R u24 Z989 24)⟩,Z2465,Z3642,(R Z5049 u76 76)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z6594 u118 118),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u49 Z2706 49),Z3880,(R Z5457 u106 106)⟩⟩,⟨⟨⟨Z158,(R Z5839 u106 106),Z158,Z158⟩,⟨Z2027,(R (R Z7056 u28 28) u74 74),Z2027,Z2027⟩,Z3112,Z4696⟩,⟨⟨(R u15 Z737 15),(R Z6144 u74 74),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2263 u36 36),(R Z7717 u94 94),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3324,(R (R Z4885 u72 72) u106 106)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R Z6475 u28 28),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,(R u113 Z2525 113),Z3694,(R Z5124 u78 78)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2841 127),(R Z4112 u76 76),(R (R Z5613 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u24 Z359 24),Z5890,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z2105,(R (R Z7118 u74 74) u94 94),Z2105,Z2105⟩,(R u127 Z3162 127),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨Z758,Z6255,Z758,Z758⟩,⟨Z2328,Z7786,Z2328,Z2328⟩,Z3458,(R (R (R Z4927 u36 36) u76 76) u100 100)⟩,⟨⟨(R u26 Z1236 26),(R Z6520 u94 94),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2570 113),Z3759,(R (R Z5174 u78 78) u106 106)⟩,⟨⟨Z1712,Z6656,Z1712,Z1712⟩,(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R Z4332 u36 36) u100 100),(R (R Z5711 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z518 15),Z5994,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2144,(R Z7158 u74 74),Z2144,Z2144⟩,(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R Z4777 u72 72) u106 106)⟩,⟨⟨Z917,(R Z6310 u85 85),Z917,Z917⟩,Z2367,Z3591,(R Z5010 u76 76)⟩,⟨⟨Z1369,Z6555,Z1369,Z1369⟩,(R u113 Z2636 113),Z3813,(R (R Z5269 u36 36) u100 100)⟩,⟨⟨(R Z1814 u100 100),Z6692,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u26 Z2978 26),Z4500,(R (R Z5767 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5818 u106 106),Z88,Z88⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z6781 u28 28) u85 85),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3071,Z4637⟩,⟨⟨(R u79 Z660 79),(R Z6119 u74 74),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2241,(R (R Z7640 u28 28) u94 94),Z2241,Z2241⟩,(R u63 Z3266 63),(R Z4856 u72 72)⟩,⟨⟨Z1004,Z6428,Z1004,Z1004⟩,Z2479,Z3649,(R Z5053 u76 76)⟩,⟨⟨(R u26 Z1506 26),Z6602,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R Z2774 u38 38),Z3885,(R (R (R Z5466 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R Z5848 u106 106),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100)⟩,⟨Z2038,(R (R (R Z7071 u74 74) u85 85) u94 94),Z2038,Z2038⟩,(R Z3119 u128 128),Z4716⟩,⟨⟨(R u79 Z744 79),(R Z6155 u74 74),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2274,(R Z7727 u94 94),Z2274,Z2274⟩,Z3352,(R Z4900 u72 72)⟩,⟨⟨(R u24 Z1187 24),(R Z6491 u28 28),(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u113 Z2532 113),Z3701,(R (R Z5141 u78 78) u106 106)⟩,⟨⟨(R Z1629 u28 28),Z6632,(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u127 Z2850 127),(R Z4144 u78 78),(R Z5635 u106 106)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5970 u85 85),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2125,(R (R Z7122 u74 74) u94 94),Z2125,Z2125⟩,(R u127 Z3166 127),(R (R Z4756 u72 72) u78 78)⟩,⟨⟨(R u15 Z762 15),Z6267,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2345,Z7839,Z2345,Z2345⟩,Z3465,(R Z4963 u76 76)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z6532 u94 94),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 (R u82 Z2577 82) 113),Z3763,(R Z5183 u78 78)⟩,⟨⟨(R Z1736 u36 36),(R Z6667 u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u49 Z2926 49),Z4440,(R (R Z5716 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z551 79),Z5999,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2149,(R Z7169 u74 74),Z2149,Z2149⟩,(R u63 Z3237 63),(R Z4802 u72 72)⟩,⟨⟨Z949,(R Z6323 u85 85),Z949,Z949⟩,(R u102 Z2382 102),Z3614,(R (R (R Z5018 u36 36) u76 76) u100 100)⟩,⟨⟨Z1393,Z6560,Z1393,Z1393⟩,(R Z2670 u36 36),Z3854,(R (R Z5273 u36 36) u100 100)⟩,⟨⟨(R Z1892 u38 38),(R Z6702 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3002,(R (R Z4513 u36 36) u100 100),(R (R (R Z5771 u36 36) u100 100) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15427 ok15427)
