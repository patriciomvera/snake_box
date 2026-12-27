import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s29460 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178821) (lf 846777889042399280) (lf 155655)) (node (lf 56628540153895) (lf 3490021400) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704851525) (lf 900822184887795764) (lf 5704851525) (lf 5704851525)) (node (lf 6778560549) (lf 1826920) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3187075) (lf 114361557975096) (lf 2885787659)) (node (lf 1053944578863022218) (lf 819740897712701468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241738821) (lf 9150512912042392404040) (lf 6241738821) (lf 6241738821)) (node (lf 16846315731) (lf 801717702841729036) (lf 16846315731) (lf 16846315731))) (node (node (lf 46730922074117) (lf 102265520603180) (lf 990902975675990090) (lf 46730922074117)) (node (lf 64325255864341) (lf 8043681228427855724584) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 105013293416468) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 101165002326036) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 1135014320695902262) (lf 121508719730837) (lf 121508719730837)) (node (lf 102816351084699) (lf 1117002666804314156) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 1004413779524010034) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 7453367401470543560740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 103361072824368) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 927837185984806936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 56630151012359) (lf 1117002666804314164) (lf 56630151012359) (lf 56630151012359)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946263563) (lf 13086654488) (lf 909830485801779260) (lf 1946263563)) (node (lf 25841409253391) (lf 954848888547180572) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 860285394489851912) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641320661) (lf 828739304229896204) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838921751) (lf 123156241842220) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 927837185984806956) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1004423674189283364) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549853) (lf 9932963860) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319063) (lf 116559171977280) (lf 1319063) (lf 1319063)) (node (lf 33539064438813) (lf 1008926169741606956) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232471708) (lf 1099000916973879352) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3522845) (lf 11006705700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 990902974870536240) (lf 10000375941)) (node (lf 26940786647049) (lf 119852807749656) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 1008906378532094006) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925323) (lf 101164197019656) (lf 1925323) (lf 1925323))) (node (node (lf 9597722761) (lf 878297595318222876) (lf 7674755369545411149892) (lf 9597722761)) (node (lf 1369121227842879528) (lf 963862685005742120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1712335) (lf 860280996711710732) (lf 1712335) (lf 1712335)) (node (lf 16712130791) (lf 114358605185036) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 981891932828155950) (lf 1946378251) (lf 1946378251)) (node (lf 35737953558553) (lf 138546787024940) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 891817740988891178) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 846766893926055972) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 954876383787122766) (lf 4362346525) (lf 4362346525)) (node (lf 12685099164) (lf 9150404811357684154414) (lf 12685099164) (lf 12685099164)) (node (lf 1013431976714698912) (lf 945863686705791044) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375405) (lf 107763280150566) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 7674728338052042227762) (lf 11208417415)) (node (lf 101166412513416) (lf 819740897712635932) (lf 101166412513416) (lf 101166412513416)) (node (lf 114362699792520) (lf 954873077803057216) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040911023) (lf 6936642381429482881036) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 92361929850915) (lf 114362497499206) (lf 5570207763)) (node (lf 1089973376418857106) (lf 1116985074618105896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605092925651) (lf 1098983321835044876) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303956283577) (lf 91269397528596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537319477269) (lf 117660831105076) (lf 33537319477269) (lf 33537319477269)) (node (lf 136351858475176) (lf 981886979388424236) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 122608834625584) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 6936804524210208047140) (lf 8657838145) (lf 8657838145))) (node (node (lf 1351717) (lf 1135026965952036954) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 8265069182209072152622) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 13557555274) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 7674674290458467172394) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 936849882931986480) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 109955994976280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276696404162) (lf 1135009369000722484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 1098999268176199772) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033385995) (lf 3506557) (lf 12348883000) (lf 5033385995)) (node (lf 26941055131661) (lf 954848888547082268) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436383245) (lf 9298276015816687157320) (lf 5436383245) (lf 5436383245)) (node (lf 2007157) (lf 891789696731316236) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 109955994976291) (lf 13959495760) (lf 83418980840616371454885892)) (node (lf 64324987297813) (lf 7896134297435675148328) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 105014366699556) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 9002857866071852417044) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939732) (lf 927843788759089210) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 1008919572671741996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766869) (lf 14966734898) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178765) (lf 9002893903664964468772) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 936856480001851440) (lf 2483101701)) (node (lf 1384489) (lf 100059182432280) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 1117005965339246644) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273269289) (lf 9002749773083725561864) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10537246853) (lf 13086752792) (lf 9002947960054632546364) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 1134992876326354972) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125265038) (lf 1004410478170505224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641205973) (lf 8117414146134136815628) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642887) (lf 95668450787374) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 1116988373152940076) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 1004410480183771174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345000124) (lf 6789149506826970382372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 119859854393408) (lf 1269911) (lf 1269911)) (node (lf 35738221977629) (lf 1135043453861691436) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 1004411581171810364) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 828753594659766310) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 990906273405468720) (lf 13221666949)) (node (lf 57727112224777) (lf 927851479636181016) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 103363220307976) (lf 16846250155) (lf 16846250155))) (node (node (lf 14026907785) (lf 837759151358033948) (lf 9002920942854914785348) (lf 14026907785)) (node (lf 32439284441139) (lf 1134999473395957800) (lf 32439284441139) (lf 32439284441139)) (node (lf 1843409) (lf 860290892316508172) (lf 1843409) (lf 1843409)) (node (lf 16577880247) (lf 120955675049996) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 1116988373153112110) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136281) (lf 927841584031383596) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 945860936517435434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 936838887815643172) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 1117005970372755534) (lf 6510092321) (lf 6510092321)) (node (lf 138551150198940) (lf 927837185984954414) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 990899682979577924) (lf 843877) (lf 843877)) (node (lf 3506477) (lf 134151559610406) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 9002902918560800620594) (lf 40133852209159)) (node (lf 32438613270539) (lf 927827290380140572) (lf 32438613270539) (lf 32438613270539)) (node (lf 7181295691) (lf 1008919572671742016) (lf 7181295691) (lf 7181295691)) (node (lf 17181819088) (lf 6936714439023520940044) (lf 17181819088) (lf 17181819088))) (node (node (lf 12013707411) (lf 107213658423336) (lf 120959567364166) (lf 12013707411)) (node (lf 31339638579221) (lf 9150404808059149271080) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 105013292957716) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754200477880) (lf 828743699055116308) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85837127537679366701088780) (lf 136350381572148) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16644513960) (lf 109955995140140) (lf 16644513960) (lf 16644513960)) (node (lf 8389369947) (lf 1826864) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 101166076067876) (lf 2105593) (lf 2105593))) (node (node (lf 88253503491431971867082756) (lf 85764859985944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288176160) (lf 8265096203806836424750) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990891) (lf 1099000918181838922) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 103365502009386) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 101162049536048) (lf 1204359)) (node (lf 127005338443943) (lf 119852807585816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276495052932) (lf 117653516058676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 6051198663690790535176) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3408255) (lf 7674728343549600366652) (lf 11476770955)) (node (lf 33538393350181) (lf 1134992876326256668) (lf 33538393350181) (lf 33538393350181)) (node (lf 1495245659191197708) (lf 12818645087) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 66528306044981) (lf 990868890009862156) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 116558702747794) (lf 113260637044780) (lf 134154512400466) (lf 116558702747794)) (node (lf 31339772796967) (lf 9150593959243499175976) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206611) (lf 882810541331480612) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658288700) (lf 108861583835156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 1008908582051905594) (lf 270363) (lf 270363)) (node (lf 1548349) (lf 981901273039798316) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 1099000916571226162) (lf 123709890928797) (lf 123709890928797)) (node (lf 3408153) (lf 7674755351953225105444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 1098986069003108400) (lf 4630618117)) (node (lf 57727112241189) (lf 136347495333912) (lf 57727112241189) (lf 57727112241189)) (node (lf 7896134315035445444742) (lf 1117010363385823284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282128667113555558440) (lf 7231889363602151653384) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5301985295) (lf 117660831105048) (lf 12617318460) (lf 5301985295)) (node (lf 855780147877691534) (lf 783718697226567720) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223439) (lf 12818907144) (lf 6510223439) (lf 6510223439)) (node (lf 1117027414004498644) (lf 7674728317161321299980) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 31337759285257) (lf 95668450885678) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 4295393324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1004423674323501094) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007727) (lf 91270471270436) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 136352529055808) (lf 1237135) (lf 1237135)) (node (lf 68723839311901) (lf 954858784151732270) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 14966816828) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 91266444820518) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 14764703792) (lf 4764803079)) (node (lf 57728185999369) (lf 6420223628153316507676) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532530700077023240) (lf 1116994970222854202) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16913350884) (lf 107761266884616) (lf 16913350884) (lf 16913350884))) (node (node (lf 936836692953890952) (lf 900827138327379996) (lf 115461874925636) (lf 936836692953890952)) (node (lf 92487031301390908245950482) (lf 7822203205952626606120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026200147) (lf 891817738975625228) (lf 63228026200147) (lf 63228026200147)) (node (lf 9150697582724241866934) (lf 6567779561946705330196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 102265520603188) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 1008906378532012076) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 1099000916034355242) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1827007) (lf 1098968476816900132) (lf 1827007) (lf 1827007))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 516155) (lf 1008901980485582894) (lf 516155) (lf 516155)) (node (lf 942183) (lf 909835989198389318) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 891806189405732906) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869319544422404) (lf 3309941) (lf 103366441533496) (lf 79791760605869319544422404)) (node (lf 90067113590792198824411146) (lf 1116978477548273692) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398212802) (lf 1135023662652096576) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 954870334661230632) (lf 114362765934666) (lf 12013756563)) (node (lf 64325524299827) (lf 927833887450071080) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206032956583854226) (lf 860290892853379092) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615723) (lf 990873288056373268) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736230924) (lf 107214598045750) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 32439015923739) (lf 119852807749676) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 134155384815664) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 7305757420083579682852) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 783718697226534936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 9298276001523035996206) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 14094426194) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 108863060230186) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 909830483788398640) (lf 1335435)) (node (lf 100617059360903) (lf 95661001654296) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435608825863) (lf 138546787123252) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911047) (lf 738665108900970504) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 10939105304) (lf 9002902924058358759484) (lf 13624369291)) (node (lf 11068316686594672508940) (lf 9150422815860589019164) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 43435743043599) (lf 1004384089891045384) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434528969722038816768052) (lf 6936804511016068513804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 117658683621420) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 819750793317302316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 945860936114782244) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599005) (lf 8117477200926966628372) (lf 16980599005) (lf 16980599005))) (node (node (lf 221199) (lf 109962102112320) (lf 221199) (lf 221199)) (node (lf 68723839311931) (lf 981902372551442476) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197329564) (lf 1004413779926663224) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375389) (lf 936838889426518052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 1098987168514752560) (lf 9463472261)) (node (lf 31338833174537) (lf 1116992771199516696) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 1135043453861691444) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 936823494652854280) (lf 1925227) (lf 1925227))) (node (node (lf 1695887) (lf 138551552344088) (lf 7674737355146901635140) (lf 1695887)) (node (lf 26941189365801) (lf 92363272060968) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448521) (lf 1099000913752653832) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 9002902897670079692812) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598984) (lf 927848737299611694) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772813353) (lf 117653515960364) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 860288695306485802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 6936741473815424745508) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 963880284506996808) (lf 1826959) (lf 1826959)) (node (lf 68723570745373) (lf 1135002771930906670) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326247) (lf 828753597881057318) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 6936804531906789441586) (lf 11208302727)) (node (lf 101716168319113) (lf 8264898035527627112476) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 8043735281518988918842) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958119) (lf 891787499989942280) (lf 1958119) (lf 1958119))) (node (node (lf 114359947853960) (lf 981891931620196380) (lf 9003002007648207601732) (lf 114359947853960)) (node (lf 133602945163411) (lf 9297942731852075089960) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438002440724053245970) (lf 12818939916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466164280) (lf 90169885884436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 109964249595956) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023577) (lf 900822184887795756) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 122608163455024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 7305712384087305895972) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351843) (lf 1008923977362178134) (lf 1351843) (lf 1351843)) (node (lf 1564855) (lf 9150485876150976970798) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1004423676470984774) (lf 1925349) (lf 1925349)) (node (lf 3195187) (lf 990885382684278826) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13490004101) (lf 3424633) (lf 882806689014251576) (lf 13490004101)) (node (lf 129205167055019) (lf 7600842270470639566876) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1135026961187029056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 6789167508031340363788) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 4496719916) (lf 9002956974950468698186) (lf 1220629)) (node (lf 33538930286629) (lf 1008898681950699560) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045651) (lf 909832138022010900) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 7305712375291212873748) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 963877534855512118) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648939) (lf 927851479636181036) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 103365099356196) (lf 3293443) (lf 3293443))) (node (node (lf 125355399856260) (lf 1008898681950502936) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630403) (lf 954863182198259764) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1099000918718709842) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 134151828045866) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 882806686598234160) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 100059182366744) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899512325) (lf 954865381221548084) (lf 4899512325) (lf 4899512325)) (node (lf 2007269) (lf 16376127604) (lf 2007269) (lf 2007269))) (node (node (lf 5033271307) (lf 3219847) (lf 936849884542795832) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 837755296490618908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5033730061) (lf 9150539933640156676168) (lf 5033730061) (lf 5033730061)) (node (lf 16846315699) (lf 828739301008605196) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801155093) (lf 107214866432044) (lf 9003002010946742485066) (lf 46732801155093)) (node (lf 33538661720085) (lf 8265042157312772997160) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 1098983322371915796) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 7231970434992514236436) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730829) (lf 102265520652346) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001260109995) (lf 1135017065582231596) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890978005) (lf 945860937054306354) (lf 123709890978005) (lf 123709890978005)) (node (lf 3211529) (lf 7674728330355460833316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1098981670956531760) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008901980485435416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 1135017065582231604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 7674584199774221926408) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3020136461) (lf 107214597963800) (lf 9002920938456868274236) (lf 3020136461)) (node (lf 61026049810471) (lf 981870486714056732) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 1004400582565707784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576213) (lf 9002839847275296391180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 123158389325868) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 954858784151683116) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 105014367158308) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549821) (lf 134150351650836) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319055) (lf 116561319460928) (lf 1319055) (lf 1319055)) (node (lf 68723570860077) (lf 1117012562409111596) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 882810542942093372) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 134151425392676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 111057654333488) (lf 11074117765)) (node (lf 57727649128485) (lf 123151745286168) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453641) (lf 1116992771199598646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925291) (lf 828737105206640648) (lf 1925291) (lf 1925291))) (node (node (lf 14026924173) (lf 89620667072540) (lf 7748542345840383574084) (lf 14026924173)) (node (lf 1369129474381430824) (lf 981877083783659560) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101206729) (lf 105012756086796) (lf 15101206729) (lf 15101206729)) (node (lf 16712130775) (lf 8117504218126684389388) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 1008901984982138926) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023607) (lf 837769590141796396) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 909832139498405930) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 882795691481890852) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 6509830173) (lf 6509830173)) (node (lf 16912982202) (lf 7822257252446690033710) (lf 16912982202) (lf 16912982202)) (node (lf 1153045214564941984) (lf 1004418178778546244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391789) (lf 882796793409601574) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 107764085456946) (lf 13355901063)) (node (lf 101166412497032) (lf 837755296490553372) (lf 101166412497032) (lf 101166412497032)) (node (lf 114362699776136) (lf 1008916274136809536) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040714415) (lf 81373255860236) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 92369915838504) (lf 936857581124190278) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 1134999473396023336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211795902611) (lf 1099000914021089292) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754200477940) (lf 6936741465019331723284) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 33537050976269) (lf 119859854393396) (lf 33537050976269) (lf 33537050976269)) (node (lf 16644513974) (lf 1008908577555300396) (lf 16644513974) (lf 16644513974)) (node (lf 53332555816989) (lf 122609103093808) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 7231952429390097743908) (lf 17249050873) (lf 17249050873))) (node (node (lf 29140078370853) (lf 1117015865977405536) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862534705) (lf 9150512897748741242926) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 14966931530) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 101166478721066) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 945857082320945200) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 113254932512792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954873085387358340) (lf 109955995140148) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 134153237332072) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3539325) (lf 134152767569976) (lf 5033517067)) (node (lf 33538124898341) (lf 963856087936040988) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241787917) (lf 9150593980134220103758) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867123) (lf 909804095509233676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108525670547) (lf 109962102112300) (lf 1098992666073170000) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 9298086847040151207976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 1004400584444756004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329235005) (lf 7453367392674450538516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 927848738104918074) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 1117005965339246636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455517) (lf 990896933328093234) (lf 121510733455517) (lf 121510733455517)) (node (lf 3277077) (lf 7674737337554715590692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 13153894448) (lf 4630585349)) (node (lf 26940786663461) (lf 102258474123288) (lf 26940786663461) (lf 26940786663461)) (node (lf 113812943986823) (lf 1008922871206674484) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 6789149491433807593480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 85771370446980) (lf 109964249595928) (lf 115461338054716) (lf 85771370446980)) (node (lf 96218744414351) (lf 7822320292945868685340) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 891817738707189768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513108) (lf 846753702739410956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429905047) (lf 107214061076526) (lf 14429905047) (lf 14429905047)) (node (lf 135801968320663) (lf 1135002771930857516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1004413778718703654) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1056887) (lf 6936723459416915230756) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 123156241842240) (lf 1269903) (lf 1269903)) (node (lf 68723839311925) (lf 819750793317351470) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 1004413780195098684) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 846767993437683750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 114356189265968) (lf 13221798021)) (node (lf 31339370061833) (lf 1008916274136809496) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 9150485880549023481910) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 846751503716155400) (lf 15772246187) (lf 15772246187))) (node (node (lf 14027071629) (lf 878304192388087836) (lf 114362363281476) (lf 14027071629)) (node (lf 32439284424723) (lf 783718698434543656) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 1004406080392364044) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 9396092940) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 10537361547) (lf 10537361547)) (node (lf 35737953542185) (lf 954863182198259756) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 12819185706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 11006246948) (lf 2023615) (lf 2023615))) (node (node (lf 1319069) (lf 1135020368882270286) (lf 1319069) (lf 1319069)) (node (lf 16912982172) (lf 954858784151830574) (lf 16912982172) (lf 16912982172)) (node (lf 876645) (lf 107764958167108) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 828755793683021866) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 11946229810) (lf 40133852209157)) (node (lf 58827831877675) (lf 954848888547016732) (lf 58827831877675) (lf 58827831877675)) (node (lf 7181393995) (lf 1117005965339246656) (lf 7181393995) (lf 7181393995)) (node (lf 1990771) (lf 7231862344203410636812) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 92369916002344) (lf 13288407110) (lf 14161191059)) (node (lf 64325255864371) (lf 837761893963087912) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056162730178) (lf 860285395295158292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200461496) (lf 846758097833033748) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85837127663781805736280084) (lf 136347495456820) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 113254932676652) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 122610311200816) (lf 6241869853) (lf 6241869853)) (node (lf 17249018081) (lf 828752498369429540) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274414894044227608610) (lf 85766202163224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268019740704) (lf 8265123225404600696878) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925315) (lf 13960208464) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 7674728333653995716650) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1098979471933243440) (lf 1335431)) (node (lf 100616656707719) (lf 123151745122328) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 119852807749684) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 6567707497755597504520) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3506559) (lf 107764756545596) (lf 13624254603)) (node (lf 26941055082509) (lf 837755296893321244) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495245659191148556) (lf 134153237332063) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 66528305913909) (lf 76972793659404) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558232961156) (lf 113262784528428) (lf 134155183489116) (lf 116558232961156)) (node (lf 30239992635415) (lf 9298167911833444024360) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785941) (lf 1004410480049553444) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020102025499227422780) (lf 9002902902068126203924) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270359) (lf 1008913531397734458) (lf 270359) (lf 270359)) (node (lf 35738222026805) (lf 1008922871206674476) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 860290895269298232) (lf 139103322218653) (lf 139103322218653)) (node (lf 3424537) (lf 111061680865316) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 936857579513495600) (lf 2483200005)) (node (lf 31339370061863) (lf 100059853537304) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486430125394151096454) (lf 1117012562409111604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 828737101985349640) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171595) (lf 119859854393368) (lf 134153036005436) (lf 1171595)) (node (lf 1071961176664260774) (lf 92362466754600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 14966390792) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980628) (lf 107761535320076) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330320810210796666888) (lf 107214061174830) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076653868811560468630) (lf 109955995041836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248573974) (lf 1099000915765919782) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 115457138689183988937637950) (lf 747687705076613156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 138551552344128) (lf 1564823) (lf 1564823)) (node (lf 33538661785629) (lf 981880382318608430) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 105015977771068) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 6936777503711955402790) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 852016) (lf 4765048839)) (node (lf 101716168335525) (lf 756690503600504860) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532530700077006856) (lf 1135009369000771642) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1957999) (lf 882780300735184904) (lf 1957999) (lf 1957999))) (node (node (lf 114358739894408) (lf 927848736091652124) (lf 120959433146436) (lf 114358739894408)) (node (lf 92487031319405306755432466) (lf 7895990182247599030312) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033483997203) (lf 909832137485139980) (lf 50033483997203) (lf 50033483997203)) (node (lf 2039929) (lf 6936714443421567451156) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 107214866432052) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 1116992771199516716) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 105015306240048) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 6789203550022498926628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 516151) (lf 1116988373153087534) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 909820588183650346) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11342520455) (lf 3342709) (lf 846777891995222072) (lf 11342520455)) (node (lf 90068884478223274941366282) (lf 1134992876326191132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 1117010363385823296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 8117306059743079727116) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 95668450738220) (lf 8117504252211544850506) (lf 14161240211)) (node (lf 29140480991253) (lf 954855485616947240) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 1098959680723877908) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 900827140072210486) (lf 86322065875085) (lf 86322065875085)) (node (lf 67623924949035) (lf 123151745286188) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 860288695843356722) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 7453331372673524531236) (lf 3195139) (lf 3195139))) (node (node (lf 92370051022980) (lf 92362466721816) (lf 92370051022980) (lf 92370051022980)) (node (lf 614467) (lf 837769590141796404) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 14966997074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 114360618450986) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 936852081955274800) (lf 1597579)) (node (lf 127005875364007) (lf 819750793317302296) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 954873077803057204) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 6567779555349635563528) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 13086588952) (lf 7674755365147364638780) (lf 13624500363)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 860280996443275272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676543674628493180980) (lf 7231952416195958210572) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910023) (lf 117660831105068) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 837765192095219756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 12819136548) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598973) (lf 9002920916466635718676) (lf 16980598973) (lf 16980598973))) (node (node (lf 188431) (lf 109964249595968) (lf 188431) (lf 188431)) (node (lf 33539064504365) (lf 1008923970718318636) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344028) (lf 12819300408) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3391773) (lf 9002947946860493013028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 936859778536783920) (lf 10000343173)) (node (lf 57728185999399) (lf 109955995140120) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 7822257256844736544822) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 9127198728) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 89620667007004) (lf 108864805060676) (lf 11745222795)) (node (lf 35737416622125) (lf 900812289283031080) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448521) (lf 860268902083624972) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 7748542315054057996300) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345582600) (lf 954870335063883822) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772813337) (lf 119852807651372) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 1004406082405629994) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 7674611236765148987428) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 981894683016511560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 95509714816837451367415836) (lf 819750793988456494) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 106390194929471084095471648) (lf 909834889686761540) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162411) (lf 7453331373773036159014) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3424615) (lf 101167015591986) (lf 13355786375)) (node (lf 828755251310133384) (lf 9297915703657241051164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114362699792580) (lf 9150593969139103825978) (lf 114362699792580) (lf 114362699792580)) (node (lf 1958095) (lf 936823496263729160) (lf 1958095) (lf 1958095))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1098986069003403332) (lf 1204243)) (node (lf 837769598262853778) (lf 819747494782468136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438020455122562727954) (lf 14966423564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 738671709728833556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043618171440365453450) (lf 113262784528436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 927843783054671916) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 107764957872176) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 97867541135396) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 9298059828740921819182) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 108864469794886) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 93465468076074) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13490266249) (lf 3449251) (lf 108863999754296) (lf 13490266249)) (node (lf 837765199679471754) (lf 7822203199355556839452) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436432453) (lf 1117015860944044096) (lf 5436432453) (lf 5436432453)) (node (lf 16443662515) (lf 6936741460621285212172) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074131) (lf 13086654508) (lf 120959835799626) (lf 46730922074131)) (node (lf 64325524332597) (lf 1116985074618204200) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 945860935041040404) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 97866467393556) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638229) (lf 981891933365026870) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399583387) (lf 954873077803057196) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369941) (lf 1004410480989077554) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 8117414159328276348964) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 1116985074618007576) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1116992771199516724) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 14765514844) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 828760191729549360) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3260741) (lf 891813885987192880) (lf 1106053)) (node (lf 56628540203047) (lf 102258474057752) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704818693) (lf 1008908577555300404) (lf 5704818693) (lf 5704818693)) (node (lf 1876165) (lf 16376389748) (lf 1876165) (lf 1876165))) (node (node (lf 5033287691) (lf 3391869) (lf 115461069619256) (lf 5033287691)) (node (lf 26941055131685) (lf 85766202359836) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241738765) (lf 9298113886230101524552) (lf 6241738765) (lf 6241738765)) (node (lf 16309182643) (lf 846753699786522636) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 10939269164) (lf 9002956978249003581520) (lf 46732801187861)) (node (lf 64325524299813) (lf 9150485872852442087464) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995510293) (lf 1099000914557960212) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 7674692292762348781588) (lf 16846119099) (lf 16846119099))) (node (node (lf 6936696433977169445004) (lf 107214866481210) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001260044443) (lf 954876376337989676) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 1004418177570586674) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3490127) (lf 891820483057057840) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1116988373152940056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 981897974504865844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 90169080578056) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887652997285959254020) (lf 107214866432024) (lf 114361826410556) (lf 9887652997285959254020)) (node (lf 91277957943850287122169870) (lf 1008892084880932892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 1004406080123928584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 7674692288364302270476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 136350381572140) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669463) (lf 963865983540641836) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 1098983323445657636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664395965) (lf 1098959680724336660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564833) (lf 117660831105088) (lf 1564833) (lf 1564833)) (node (lf 68723570860061) (lf 1117015860944044076) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1004410481660166204) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 1098968476817358884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1098989367538040880) (lf 13221601413)) (node (lf 31338833158153) (lf 136347495432216) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 1135007169977516086) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 7231970428395444469768) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026924169) (lf 107212853116956) (lf 111063828348996) (lf 14026924169)) (node (lf 1369129474381414440) (lf 1008898681950535720) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206729) (lf 860285394758287372) (lf 15101206729) (lf 15101206729)) (node (lf 16712130743) (lf 9002947933666353479692) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 6107144219) (lf 6107144219)) (node (lf 31339772715033) (lf 100059853537324) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961290) (lf 1004413778987139114) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056383) (lf 891802890870849572) (lf 2056383) (lf 2056383))) (node (node (lf 4362346521) (lf 981897981551394894) (lf 4362346521) (lf 4362346521)) (node (lf 138551150198940) (lf 8264979110216524578862) (lf 138551150198940) (lf 138551150198940)) (node (lf 9445746397716005126304) (lf 13154902084) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440941) (lf 936839988938145830) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 1400875) (lf 85766202294300) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1117002666804314176) (lf 1663051) (lf 1663051)) (node (lf 1958097) (lf 738667307924226060) (lf 1958097) (lf 1958097))) (node (node (lf 10134659219) (lf 92363473387560) (lf 9002947965552190685254) (lf 10134659219)) (node (lf 33538930286643) (lf 819747495453573160) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605361361107) (lf 860277698713649172) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153058410315284664) (lf 7453250299084138692628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569877) (lf 123158389325876) (lf 51131384569877) (lf 51131384569877)) (node (lf 136351858475176) (lf 1116994970222805036) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241869909) (lf 122609505796144) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 7305739405685070168100) (lf 2105597) (lf 2105597))) (node (node (lf 29140078338053) (lf 1135030264486920288) (lf 29140078338053) (lf 29140078338053)) (node (lf 96716463925156082222497824) (lf 9298086850338686091310) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 1004423676739420234) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 7453331375972059414570) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 12348489776) (lf 1597573)) (node (lf 100617059377319) (lf 116553870049304) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026930679425286276) (lf 113254932676660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 5460866824533992112136) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3359103) (lf 7305793462074738245692) (lf 9597722763)) (node (lf 24741897609229) (lf 1008892084880834588) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241689613) (lf 9150593986731289870426) (lf 6241689613) (lf 6241689613)) (node (lf 68727597867093) (lf 936825693676109836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771907383428) (lf 109955995164716) (lf 120960372670546) (lf 85771907383428)) (node (lf 93091568025198314593222676) (lf 8265105207707556298792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509764628) (lf 860288694903832612) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 14020102025499227619420) (lf 107762072190996) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414155484147122316) (lf 954870335869190202) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150619963546) (lf 1135020364117164076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 105015306682418) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 108862657576996) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 990899676335603760) (lf 1409392645)) (node (lf 31338833174565) (lf 4295393304) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 1117009263874179124) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004680) (lf 747672311913824264) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 113262784528408) (lf 945859282820808764) (lf 1171471)) (node (lf 131403384971431) (lf 9298059818845317169180) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 909832137216704520) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863588) (lf 9002857861673805905932) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870385950048390) (lf 837765199141748782) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 100059182432300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 12819152934) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 7231871364596804927524) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 123158389325888) (lf 1564827) (lf 1564827)) (node (lf 35738221912093) (lf 837765192095268910) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 1004418178241675324) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 936839987327270950) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1098992666072973360) (lf 1105927)) (node (lf 57728186064937) (lf 1008919572671741976) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 900822184887844922) (lf 57729796874249) (lf 57729796874249)) (node (lf 2072811) (lf 7305793433487435923464) (lf 2072811) (lf 2072811))) (node (node (lf 14027071625) (lf 89620667170844) (lf 936856481612562500) (lf 14027071625)) (node (lf 63225878470707) (lf 7379481348182792060968) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618231379) (lf 882810539720867852) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 134149814779916) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 1135002774548742190) (lf 12550643867) (lf 12550643867)) (node (lf 35737953542169) (lf 963870381587218476) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825607806998102042) (lf 990896932791222314) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1958111) (lf 990882084149395492) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 963886881576763476) (lf 15100813469) (lf 15100813469)) (node (lf 1564735) (lf 963865983540789294) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1098986074036666436) (lf 942181) (lf 942181)) (node (lf 3408175) (lf 846770192460939306) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 1098976173398753330) (lf 40134926082057)) (node (lf 32438747488267) (lf 963856087935975452) (lf 32438747488267) (lf 32438747488267)) (node (lf 58829979607051) (lf 1135020364117164096) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255348851) (lf 7453223273088327909388) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 107213658521640) (lf 134153707094086) (lf 12013723795)) (node (lf 33538661834789) (lf 7379535391378320605224) (lf 33538661834789) (lf 33538661834789)) (node (lf 8043744303020015894674) (lf 1004400583371014164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056315) (lf 882786895388868628) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 136352529055796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 116553870213164) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 12818645040) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105569) (lf 9002839860469435924516) (lf 2105569) (lf 2105569))) (node (node (lf 88255274378863047984037892) (lf 1008892084880637976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 9150593962542034059310) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 14966980688) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 107763548586026) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 882808885621522480) (lf 1597575)) (node (lf 127005875314855) (lf 136347495268376) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834058006599) (lf 123151745286196) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 9002677715489687502856) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 107212852920344) (lf 882808888037507132) (lf 11476787339)) (node (lf 33538393350157) (lf 7379535384781250838556) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 860264503768612872) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 1098955282677366796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 116559171977260) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633258023) (lf 9298275998224501112872) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 909832139095752740) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025498824769596) (lf 7748542319452104507412) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270351) (lf 1116999922454822970) (lf 270351) (lf 270351)) (node (lf 35738222026797) (lf 1117009263874179116) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 882810542673657912) (lf 139103053717661) (lf 139103053717661)) (node (lf 3490073) (lf 114360215797796) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 13288128560) (lf 4630683653)) (node (lf 26940786663433) (lf 900819985864507416) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 1117015860944044084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757367775272) (lf 846751500763267080) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1171591) (lf 123158389325848) (lf 990895279094595644) (lf 1171591)) (node (lf 1071961176664260750) (lf 819747494782402600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 105012488110088) (lf 6510223433) (lf 6510223433)) (node (lf 1135043461982748884) (lf 8117450174931155845132) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330428900450345598996) (lf 900827139535339566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 113254932578348) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 105014769352746) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105595) (lf 765702099828031524) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 927851487487967304) (lf 1826967) (lf 1826967)) (node (lf 68723570810925) (lf 1008901980485484590) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450695248) (lf 1098983325056270396) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162407) (lf 97867675353126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 16375513136) (lf 9597689991)) (node (lf 92919941079177) (lf 7379454319987958022172) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 9298059835337991585850) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 7674737322161552801800) (lf 7449731119) (lf 7449731119))) (node (node (lf 114359947870348) (lf 954870333855924252) (lf 13154189380) (lf 114359947870348)) (node (lf 102816619585683) (lf 8264925063722461151272) (lf 102816619585683) (lf 102816619585683)) (node (lf 63227623530515) (lf 1004417075508805644) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306077753) (lf 7231862348601457147924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 10939269172) (lf 12550627467) (lf 12550627467)) (node (lf 35737953443865) (lf 1135007169977434156) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 105015708942384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 6936777502612443775012) (lf 2105473) (lf 2105473))) (node (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 516143) (lf 1135002771931004974) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 13289119814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326257) (lf 936842186350526506) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 9002857885863061717048) (lf 13490004103)) (node (lf 90068884532266470469812234) (lf 783712100559470620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053955576127045770) (lf 1135024762163740736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 738667311682322444) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 107214061027372) (lf 115462277578826) (lf 14161436819)) (node (lf 64324987412517) (lf 963862685005905960) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1004410478975811604) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 6936777493816350752788) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 927848737836482614) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 136347495432236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 860290894866645042) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 7674692301558441803812) (lf 3219847) (lf 3219847))) (node (node (lf 125355601207458) (lf 819747494782369816) (lf 125355601207458) (lf 125355601207458)) (node (lf 680003) (lf 100059853537332) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 936842187961401386) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 12616958000) (lf 1335443)) (node (lf 127005875298439) (lf 95661806960664) (lf 127005875298439) (lf 127005875298439)) (node (lf 47833655336967) (lf 981894675969933364) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781959) (lf 6789140484234552836104) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 95668450738200) (lf 7748542341442337062972) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 900805692213428252) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 105012487651336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187076642734132) (lf 7305739392490930634764) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691192343) (lf 119857706909740) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 95661806960684) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 14966620196) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249050845) (lf 115458653700116) (lf 17249050845) (lf 17249050845))) (node (node (lf 86441664369572614215221262) (lf 113260637044800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33539064504349) (lf 1117010363385823276) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520860) (lf 14966784056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440925) (lf 115459727441956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 945866977925742640) (lf 11074084997)) (node (lf 57727112241161) (lf 113254932676632) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 900819985864589366) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958123) (lf 74773770403848) (lf 1958123) (lf 1958123))) (node (node (lf 11745222791) (lf 107212853051420) (lf 891820485338775620) (lf 11745222791)) (node (lf 35737416622121) (lf 927833887449907240) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206735) (lf 860277698176778252) (lf 15101206735) (lf 15101206735)) (node (lf 7986667575) (lf 111060070252556) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 963877534318641198) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 123151745187884) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553853078) (lf 882810541734133802) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105535) (lf 93469494558756) (lf 2105535) (lf 2105535))) (node (node (lf 1318945) (lf 1008916280780783688) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 7822239238048180518958) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12987084341976450596896) (lf 1004413780731969604) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195179) (lf 7674692302657953431590) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 9002839868166017318962) (lf 11208351879)) (node (lf 101166412513444) (lf 783712100156801052) (lf 101166412513444) (lf 101166412513444)) (node (lf 936859236700815496) (lf 9298167921729048674362) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1958063) (lf 9127657480) (lf 1958063) (lf 1958063))) (node (node (lf 1812111379) (lf 1116999920441557020) (lf 111063962566726) (lf 1812111379)) (node (lf 1089973376620322978) (lf 92363272126504) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020456222074355730) (lf 990896930777956364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710125199416) (lf 9002749779680795328532) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1286173) (lf 116553870237748) (lf 1286173) (lf 1286173)) (node (lf 136901614297257) (lf 954865381221548076) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 122608700391472) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 801730900605157412) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 1008926176385433690) (lf 1400995) (lf 1400995)) (node (lf 35738222010417) (lf 7822347324439237607470) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 1098987173548294214) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 1098971775351783466) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900812293645844612) (lf 3506553) (lf 111063023042616) (lf 900812293645844612)) (node (lf 1053944579064422562) (lf 8043564128240474112028) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241787979) (lf 1135030259721961536) (lf 6241787979) (lf 6241787979)) (node (lf 16577880275) (lf 93467883945996) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 100066497314860) (lf 13556842570) (lf 29139004497941)) (node (lf 31339638464533) (lf 1134999473396121640) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 12819005460) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 801722104512135188) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 1008913531129298998) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393259) (lf 963880277192015916) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820701) (lf 891817741525762098) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 846766896878944292) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 1134999473395925016) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 1135007169977434164) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 14967079004) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 846774590507466800) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 909828284765110320) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 4295327768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 1116994970222805044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876133) (lf 120959097700444) (lf 1876133) (lf 1876133))) (node (node (lf 2885902347) (lf 3416479) (lf 120958627840056) (lf 2885902347)) (node (lf 33538393350187) (lf 900805692213329948) (lf 33538393350187) (lf 33538393350187)) (node (lf 6241787973) (lf 9150593976835685220424) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 882782497342357516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 13086752812) (lf 120960238452816) (lf 83418980840614172431630340)) (node (lf 64325524299797) (lf 9298059825442386935848) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 860280998322323492) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 103364025614356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 900827140340645946) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7010609527555859234970) (lf 963883575726948396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 12819251250) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326217) (lf 882795693897973796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 909834881834975280) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1135002771930857496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 1008919572671742004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 738665112659066888) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10537246859) (lf 4496818200) (lf 936852083566051388) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 1116978477548437532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 882810539452432392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028053) (lf 103363488743436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 136352529055788) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 1008901980485435436) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 1099000915631702052) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980353213) (lf 747687701318516772) (lf 16980353213) (lf 16980353213))) (node (node (lf 1826977) (lf 119857706909760) (lf 1826977) (lf 1826977)) (node (lf 35738221977645) (lf 1135030259721961516) (lf 35738221977645) (lf 35738221977645)) (node (lf 778327) (lf 891817742196850748) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 93469628776486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 13959299120) (lf 11074183301)) (node (lf 57728185999397) (lf 138546787123224) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 7896107283534492270646) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250187) (lf 7674692286165279014920) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805682313) (lf 878301993364799516) (lf 8117477227315245695044) (lf 10805682313)) (node (lf 1466419) (lf 1116985074618040360) (lf 1466419) (lf 1466419)) (node (lf 1712329) (lf 860288693293219852) (lf 1712329) (lf 1712329)) (node (lf 16577880279) (lf 115458116829196) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 1116988373152940067) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136297) (lf 900819985864507436) (lf 66524279136297) (lf 66524279136297)) (node (lf 104575551798932480008470554) (lf 936853737262678058) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 909817289648767012) (lf 2023663) (lf 2023663))) (node (node (lf 6509830169) (lf 1008919579315667022) (lf 6509830169) (lf 6509830169)) (node (lf 138551150198940) (lf 900815587818078254) (lf 138551150198940) (lf 138551150198940)) (node (lf 1153045214564843680) (lf 14966882372) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457325) (lf 11140923430) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3342697) (lf 108863597101106) (lf 1122313)) (node (lf 32438747504683) (lf 900805692213264412) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107553867) (lf 1135017065582231616) (lf 6107553867) (lf 6107553867)) (node (lf 2105553) (lf 6789140486433576091660) (lf 2105553) (lf 2105553))) (node (node (lf 10403094675) (lf 107213658357800) (lf 115462009143366) (lf 10403094675)) (node (lf 31339638579237) (lf 8264961092519480180776) (lf 31339638579237) (lf 31339638579237)) (node (lf 133604958691475) (lf 860280997248581652) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905708437688) (lf 93468420816916) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85835946946058649289785356) (lf 136347495333923) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136351858475176) (lf 1135009369000722476) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398294557) (lf 1564720) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050849) (lf 7674674287159932289060) (lf 17249050849) (lf 17249050849))) (node (node (lf 55528894341157) (lf 1135043458626453624) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241696) (lf 8043735274921919152174) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 1098989372571549770) (lf 1892515) (lf 1892515)) (node (lf 3522871) (lf 7674692304856976687146) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 990893079265738800) (lf 1138823)) (node (lf 96218610196615) (lf 117653515894808) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 116553870213172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 6051162634893771505672) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3383707) (lf 7453367414664683094076) (lf 10403029131)) (node (lf 33538124898317) (lf 1116978477548339228) (lf 33538124898317) (lf 33538124898317)) (node (lf 1495245659191197764) (lf 1564767) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 68727597867061) (lf 9395634188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 109964249595948) (lf 14093713490) (lf 954848892909928580)) (node (lf 1499191) (lf 9298122875837170237480) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 860290893927120932) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025499227619388) (lf 9002893894868871446548) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414157133615890572) (lf 981886984287633466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 963886874261880876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218709) (lf 1098983324385181746) (lf 139103322218709) (lf 139103322218709)) (node (lf 3375385) (lf 9002902910864219226148) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 107759119401008) (lf 2483134469)) (node (lf 22542605918217) (lf 109955995041816) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 1135023662652096564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004648) (lf 765686706665242632) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3154239499) (lf 117658683621400) (lf 120958896275516) (lf 3154239499)) (node (lf 131403384971407) (lf 9298140883638609985564) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 1004418174752014344) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863572) (lf 7453367388276404027404) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 31337759301653) (lf 878304193596047406) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 102258474123308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 14966636582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007735) (lf 7674593222366639472676) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 136347495456832) (lf 1826971) (lf 1826971)) (node (lf 68723839311917) (lf 95661807009838) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 12819333180) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 11140464678) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 14093533232) (lf 2617319431)) (node (lf 57727649128457) (lf 756690502258327580) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101424440460528091144) (lf 1008908577555349562) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2072805) (lf 7674728314962298044424) (lf 2072805) (lf 2072805))) (node (node (lf 87970460827784) (lf 107212853215260) (lf 9002947964452679057476) (lf 87970460827784)) (node (lf 92487031319406406334308386) (lf 7600842277067709333544) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 47834460741651) (lf 1004410478438940684) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577650871) (lf 9003001976861882023948) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 107214597963828) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023605) (lf 981884780365135916) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 1098983323848310826) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 90166933192740) (lf 1958079) (lf 1958079))) (node (node (lf 1843361) (lf 981901280086278228) (lf 1843361) (lf 1843361)) (node (lf 532543) (lf 981880382318706734) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1099000917779185732) (lf 876647) (lf 876647)) (node (lf 3506479) (lf 882798990016774186) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205152082650513412) (lf 3277173) (lf 7674692312553558081592) (lf 9740205152082650513412)) (node (lf 58827831894059) (lf 1008892084880769052) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 1117009263874179136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 7674584201973245181964) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 900827139132686376) (lf 1098987168515031110) (lf 14161207443)) (node (lf 33538661834773) (lf 900812289283194920) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929188018558074372242) (lf 860288693830090772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615731) (lf 9932505108) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663780156267462668) (lf 138551552344116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67624059232307) (lf 117653516058668) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321749) (lf 134153237332016) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 7231970443788607258660) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 92361929850904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1098992671106433104) (lf 1990851) (lf 1990851)) (node (lf 3277117) (lf 7674737340853250474026) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 891816085010481200) (lf 1204363)) (node (lf 127004935774343) (lf 138546786959384) (lf 127004935774343) (lf 127004935774343)) (node (lf 56630151028807) (lf 136347495432244) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118569510) (lf 6125057697579801018376) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11476885643) (lf 107213658325016) (lf 9002893916859104002108) (lf 11476885643)) (node (lf 33538124849165) (lf 8264979100320919928860) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139655) (lf 860268901815189512) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676557187077582389332) (lf 8117369110137863028748) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558702747780) (lf 116561319460908) (lf 116558702747780) (lf 116558702747780)) (node (lf 93696104730989123407855654) (lf 95661001654316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 1004413778584485924) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599029) (lf 111060607123476) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 1135014320964337722) (lf 221207) (lf 221207)) (node (lf 35738222026781) (lf 1135023662652096556) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520916) (lf 891817741928415288) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3522841) (lf 8117504231320823922724) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 108858631045168) (lf 4630814725)) (node (lf 57727649128487) (lf 981884780365135896) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466157489704943750) (lf 1135030259721961524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757233557544) (lf 882780298319101960) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1433743) (lf 136352529055768) (lf 1098981670956892220) (lf 1433743)) (node (lf 1071961176664227982) (lf 837761893560320040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 1098983321566609416) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 927837191689322542) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 116553870114860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 860285396771553322) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 6789167521225479897124) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 954873085252239432) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 1116988373152989230) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738600452128) (lf 891820491177246788) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 101166210285606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 1098999263142838320) (lf 10134560903)) (node (lf 101716168335497) (lf 7895963154052764991516) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 9150512904345811009594) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958123) (lf 108860778528776) (lf 1958123) (lf 1958123))) (node (node (lf 114359947870344) (lf 963877533110681628) (lf 134153572876356) (lf 114359947870344)) (node (lf 133603213631667) (lf 9150368779262130241576) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618214931) (lf 945860934504169484) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259515448) (lf 7305649324896429572116) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111115) (lf 13086752820) (lf 14698111115) (lf 14698111115)) (node (lf 66524816023593) (lf 102258876825644) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 105015977410608) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 7231925407792333471780) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 1564859) (lf 8265042160611307880494) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 14966898758) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 11408900138) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11342520453) (lf 3375481) (lf 107764488110136) (lf 11342520453)) (node (lf 102816082649227) (lf 783712101364776988) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053962173196812426) (lf 1117012562409111616) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 765688905688498188) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 10939170860) (lf 8117513259410799607882) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 981877083783823400) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995625029) (lf 891817739512496148) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 7231925398996240449556) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186381) (lf 954870335600754742) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550600218) (lf 138546787123244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 1004406082942500914) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 7748479277853414228004) (lf 3285391) (lf 3285391))) (node (node (lf 1026913085091496068) (lf 92363272028184) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1614019) (lf 900819985864507444) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 11409358890) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597587) (lf 3408207) (lf 990895278289027120) (lf 1597587)) (node (lf 6715398561535624495238) (lf 900815587817930776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56629748359175) (lf 1008916274136809524) (lf 56629748359175) (lf 56629748359175)) (node (lf 16577781927) (lf 6936714436824497684488) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 107214061027352) (lf 111063291478076) (lf 1155085)) (node (lf 61026184060971) (lf 927827290380304412) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644899552838074382) (lf 122604673695752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028083) (lf 101164465455116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 119859854393388) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 900815587817930796) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 990896932388569124) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249050813) (lf 120956211920916) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319067) (lf 113262784528448) (lf 1319067) (lf 1319067)) (node (lf 68723570860085) (lf 1135024762163740716) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703452) (lf 105015709335608) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490077) (lf 120957285662756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13556596784) (lf 13221568645)) (node (lf 31339370061861) (lf 116553870213144) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 981884780365217846) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056427) (lf 9002812823478508863496) (lf 2056427) (lf 2056427))) (node (node (lf 13892968591) (lf 783715955829489692) (lf 9002902928456405270596) (lf 13892968591)) (node (lf 35737416605737) (lf 954855485616783400) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206735) (lf 1004392886252634124) (lf 15101206735) (lf 15101206735)) (node (lf 16712130803) (lf 9002920912068589207564) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 981880387217866798) (lf 1946378259) (lf 1946378259)) (node (lf 35737953558569) (lf 136347495333932) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 828752495148138532) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 1117002671837872200) (lf 2214830105) (lf 2214830105)) (node (lf 139100906021021) (lf 8264961095818015064110) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564942032) (lf 1004417079266902084) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244331) (lf 7674728331454972461094) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 92919873962120) (lf 85765396987932) (lf 92919873962120) (lf 92919873962120)) (node (lf 110514207752328) (lf 927851479636181056) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943791) (lf 6051198665889813790732) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 8117477228414757322822) (lf 3422724115)) (node (lf 1089971177395601554) (lf 900812289283096616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410953392339) (lf 105012756545548) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554745) (lf 6936723450620822208532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537051025429) (lf 116561319460916) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416630952) (lf 963872580610506796) (lf 12416630952) (lf 12416630952)) (node (lf 6510321755) (lf 108864469516336) (lf 6510321755) (lf 6510321755)) (node (lf 8658034753) (lf 9002812838871671652388) (lf 8658034753) (lf 8658034753))) (node (node (lf 1466531) (lf 1117012567442522202) (lf 1466531) (lf 1466531)) (node (lf 70922862567473) (lf 8043708253324154880046) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876131) (lf 1004418179181199434) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 6936777505910978658346) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3539321) (lf 9002920936257845018680) (lf 1138699)) (node (lf 1053937981793255562) (lf 8264925057125391384604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436432397) (lf 1135043453861691456) (lf 5436432397) (lf 5436432397)) (node (lf 16577880243) (lf 8117333081340843999244) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 107214597963820) (lf 134153975529546) (lf 46731190542357)) (node (lf 64325255864357) (lf 7600959370658021179432) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 14966489108) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 9002812830075578630164) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 1116999922186387510) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001394393243) (lf 1008916274136809516) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 909832140035276850) (lf 68725718556701) (lf 68725718556701)) (node (lf 3350935) (lf 9002857874867945439268) (lf 3350935) (lf 3350935))) (node (node (lf 30239321546759) (lf 95660598984728) (lf 30239321546759) (lf 30239321546759)) (node (lf 1613893) (lf 102258876825652) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1564776) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 11945787440) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p29460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152a89cc5b1017e44e28afc09308ed129e1fc82b7094e019421b47018e0213942aa515b8b46072483885bb22a31fec426c84f109941c60e483ea9d3f0104072802086eb1bdc0a3837490bf195c3a9480b8b5616442e147b58b5a0f5c3828752831f1a1407a82de831b06340cf818e8f070bdc28480df02111dee2fd81ee8eeb01bc3b8c7ab0d6b220c3c14031806242220f6c041021900c62fa85df0bb6180c84581ed1c82456c8a8907d07e6181c7b481d1049200c47db8613009e181483b844b22ca1dc43da820b061e1dd40f7830905ea3c0435a905a8eeb112c3d5877510be457a018c60503da39043038f69049207448ad8603211617d42ef85db20ee1dec0f78309060a0bd4780907120b603a417083791fc600c474f804102fa04323bdc1ed1c8241dc225860322b6454483e83f3211617d43d8877b100e101c241848109ea14244058e9f210e3c04032804102fe45ac087480b83da390483b844b0c0e3da4124915b22a241f41f98603211617d483d861122ca1dc4405516583a21ea4400885d03de101c3498632901707b4720907b00a2184422f90770896181c3018f6904920744373915b22a241f41f9908b0bea202c42991330c9e098c5838b0508d21a2c2ea515f8c2608f431846eb8dfe1d4a373c6eb0e6e1b9a8aec1830155456e015802922d241da8a8d15107de457a8a8d15122bd45660bf80aaa2ab20c4447878ea2a345448438603211645540f68e41089645644008771101617742ec847522b6121c84051518c06422c8a8915503da3904225915910061dd43c188010ee220a48ae85410a9e421433784db0002181c7b4824900dd45768aa85dd0bb211da8a8c5090a0613f47809087210a03ac8a851598bea17742ec84070a0613f48ac8476a2ab07b47208603211617d400b80931d3e0094302907707de112c8aa840722ba4544843515583da39040498e9f004a026c7f191550bea201c3bd87b10c0e3da48a7c2491ec107b60f6860520ee4574843914f1fc6024404d916ca2bb1234240915ca29f17d48b286071ed240348a387b10ef6201c302907707de07b400b800f0c06422c2ee85d722ce41f404991511d3e101c2448439087a453c84051678c0a41dc241847b22cd45462ee85db09ea13f48a8514784860a147b044a18bba175c22b843283db180c84581ed0c0e3da48a384a122bf181483b51478bbe177418482f51e02416c01d80e900411286301908b0bba17648af87a90ee220a4250803900763a7c7808483091a142483e9087228e11da250d15f0f621dec40386071ed200dc1f781ed0c06422c2fa85df0bba175c010916b1e0214242038439088e10f4840907b08660324250916d9d3e120c83e516b81b61ec43bd88070f521dc441483ef0c06422c2fa80e901d6416c842867109fa1364203852d22d5457e3038f69006e07442fa915f03dd45ae2ee85d7087210f421a907a83db07b48b2c6070c0a3da401b9076a2a70dec0dd41eda2ca07b48a951679d3e032484041ed80b23edc0e980110c06422c2fa85df0bb608c40f681ef060a0bd4838905b05c20de47f182852019459602d907b009a00448b3907722ca45a63068f68a2cb013402d907b0f521dc43da80591f6e074c3088231041245947f1829d2019459e3d8877b100e1ea43b8880b0c220fc4301908b0bea17742ed843d084a101c29684f509fa13bc842516580b641ec30880591f6e1ea43b887b5009a074c11882090536177c2ec827ea2c703340dd51618c2218c28afc2432019457683e80931d3d456e24a84a120f618440288422a2b3421c2a79084a2af1b3c095832ea2ab0a348a9c6071ed14546842854f09e1453e83d84a1086500c601881d5051a18040f6514d8a020384084514b8bfe0c240f851498d9e04ac29d51478a82153c84283f50cde038426d514582121e2e3d788690f15450e022840ca283047c35c81390db644fe3ca884f10f944f632e82b690ef0f4c08e86bb06361b6c3f1888f10ed045e37e85548223045c0048110a27716ac2e340e787f6192c04d847481cb039c07281baa273198c25342b587b60ad2891c1df224544de09281ba8f7316c4253477f8efe1ee2409c881102544d63b8880a83ef07640fb512d9016220442e482b87ee44b23ddc8810f751dde3bb882aa267184421151318eea217a897c60d22551ede3db88830fb144b6304852108210ac61ed82b08f7b1edc44187bc8fb722043da47bf8fb621d43df512b83b207e2092c12502520082894c12702460082893c6fd029e1552892c06504490fa61e783e88d6b03a416f46af80e601dc01043518d6a176c357433986720d3c19b834b15d10ce61a88c4306722bea1a8c33d06a22b9219dd12506760d4c19e8a3286774494621833b148944961a78337069a28e2891c0e90cf60b7a890c1a10352062a88fc1db002a1794113511d834606ac0c54e57887a112c72b505d863a0d8a7b0c1d103d93d4e7a98f6120ba3dfc173905e9ea73d4c17d82e505f23d7a82cd05905f60be47a8511b8e7a1cd40a6838aa0bb0bac17f8f549ec33d847a9d05d05e20c147a9505d9eda0bb482e50599e7e0c148094f619ec2416417a9074a2330d341a788b6a22f017403081ba9cbf01142084e0f80820452706ce0f1c1a00940148e5e9c1b383c708802f1c19383e013802d0066383a88ac1c907cd) (ReplayFast.packedGroup 6 0x15123bec7ff0ef91ff63ff87fc8fdb1ffc3f647e78ffe1f9a3cbc7ff0f2d0676427819c8f3f213c3cf481b909e206a412c84f10491fc6427883e8f2b213c3ca40038fe2000a3eac7f10fa91ece3f887b28f0f1fc43c347dd8fe21f723b9c8430ee5209e4218826904721ac411481190d620423e3c86b0f8d185e43d8616905f21ec41747e190f61f8241ac87b1069203e43d880e90b3221c442483b910e20ea40cc88710311f7e44387de8f87221c3e14853911e214a3bcc88f0ef120e644788389063223c418481d911e20723f4c88f0fd11f8e44787e290af21a443747ef90d21fba3e9c8750fa51f4644187d08f4f22043d345a79102169a414c88110511cce448873290ab224c3994853911a1cca30bc85b0c2d175642a85d48f4f214c2ea47a590b217523d1c8570ba906763d2819c8efb1e9c0ce47798f460672001c77d00051dce3bc80028edf1dcc00145a78ede000a28ec0490a3a10421bbc3d106ed15362d2854c8a5f169c29745318b4e14c2299c5a70a65127e2d4849e893b16a424e44db87ea136a8fac5a30b7116d62d185b48b6f168c2db51e187ee47828eec5ad23b947560e491d4a39b09548e651c387ae470a08bc5ad022d171e2d585c6a36b076c8da4e5f87ee397a8ddc3f7237546b61eb91aca2f318848bc50718ec241c28cac63b232945d61fd9174a2ff1a148bf515f87f6457a405c1cd1015128602d84a086eb0f441ba516787f6459a8a1c3f722851c062d68700a27b0f6c89e51278b1a449a159c3db056507ce0ec81f283eb07640fa44ab8b6212aa13dc1dd04f509fe0ee827e84fb077413e440f87ee103a206c3f7081915462d6855088170fdc205441187ee1042204c3f7081111e61fd847888e70fec239447187f611c2252c5b10949128e2d884a2895316c4254432d87b20cb2198c3d906610cce1ec833289d70ff4275438f87ae0e3a1c4c3d707110e1e1eb8386844b076c112422183b60882113c1db044d0a060ee828085b7077c16d42df83be0b7a279c3fd09e513b61fe84ec843f076c10f443587f210d229fc5af0a7d14f62d7853c8a7716bc29d432f87b20cba171c1df05c50b760ef82dc85c3077c170428383ba0a0a21bc3f9086d10ce1fc8432885f0fe4217443187f210c223ac3fb08e911de1fd847689e30ff427845378b5e14da29cc5af0a71170e2d585c28ab316b42ac45558b5a15522a9c5ad0aa5155e2d685568b8316ac2e045bf8b5616fa2e2c5ab0b89476e1fc91daa3e7181c8bb51b387fa46ca8d1c1dd234545262d79148831f077c0c7515787b2455a415c049105547c632e8668a3df03fc61651ed81ae017411151eb826a47a6424879390f61e4a8f3c035080d1f9643d87e490e31a64203880710e147963c68870a3c7187c37251e18c0a10428efc64d0c9e17ca8eec157022d476e0328621086d02f605e80bb0041101e1f78406a3b300342ee81f6a3af179400a8222a3ab168c3b085b8a3971d842b980ff13ea45ac8e551d3a3a6140427e8f0ca3a73c7428490d0a3a31bf42c68728a39f0f6c05b913ca39b076401e91b50bae07da8e5c1c1072e050c0b548338eba169c2a484cd107220ec4478887108a20cc2dc81930a6147263ae857313ea471e0e191c590a205ac3d0c7ff0f4146be0e491ae8a93051c37b84cd0a91470e37f83888b7b168c2de51c18cb2195c2f9518d82920082519c84910f321ec43c49f58b46070c2b985b8868f0d1c51989f7068627d2519c35906922b921a3c35b068e0d5c5194ae98c1a463251ccae914712d961fe83f70a4d2a665b28aa715320e5453851bf9a0a37e427f8dcea37b1d9442f91b10be546be2d187610b7245441f44547828a13342a34c4393620e5c4ca4b65a35e2dd41cb8b6487170f5c1c54ae998860d541a08ae898872bec1a28c42a377012c2084a39947227ec19f8a44a37346c48da51b79f3a13dc7c251b580b208928d9c5ad0b5e13aa8d8c61f0c361d4a168c1d705a146be1d083ad18a146b637f838a90bf1d9442f44ef87fa13ba8d5c8650f0b210c3c250398662049c03e4ec5a072411424b904c9d733ae475f84971d8946a685f90c9092e433a1c6c3d70719469e1eb86ff071946960a6818aa347192c04d8280a3431d5c3478710856f0f6c15b41f983b2182c0fc519f8bf218ca138c1d5010209c2330c6610cbe17ca2e3c4c30eda171a8ced19d21aa111485d519d889610fc875519b889617e420351998916122423f90c694530cec514919917ea0d645fd519986820d2460b4a29867628c451483431459465e39f87350dd146560ea808b04e946460ec9190900f210c40351938c161ab23c6c8430f19464602181f8a31f180c39186aca31b012c0fb47078bb2176c38351258c4244928c5c10502d5462605b80d4a30f1d6c1f351858f761ea28c1c6f90ec61d4a8c0c3f90b6216bc21b5169839e45a23ebc08b04e5036644087d681a703640d180d281a302e4068517f81ea13ca18cc3d3063145f635a8802a0e30f3c838517b87f2017c05f8436a2f30c7489242d9804244a416c832ea2ef010c0fb5175812611ca8b9c5af024a00840a481baa2e31fcc3e5c88f0f9545be0d281b701a145b62d185bb02d245ae423879b910e1e6a37cc6fb0df217ca8b4c0b701ad3eb67a48fad045e38e2111c1db0445459e0498474a24b076c8925165828a)) (q (ReplayFast.packedGroup 6 0x220c05380a922e630c491e9147906221142de4883a4262a3c0e5900b182e2cfc15d8bb7016e44f415f8ae1041a2fec2648c3503921d848a380cf146228a42dd811d11062122909d00b182e2cfc15d8bb7016e44f415f8ae1041a132461a81c90ec215dc1d692610b75402e2648c35182e07242648c350332305c3b084c112da25a459f927f151e484c1d783951872301c0a691ad0dfe469c073921704ee02dc89e928b15c24a34054821917f60d840c7833f0ab2402c437925b200d086610c82d500414a360e58185019e00ec074805900414a2e0cc8c17242e02dc89e84c1167e132461a927f151e484c1d78c39072a301c0a691a701ce1bfc8d68761041a063c2ac8c330abe28a4437521783322cfc2648c3524fe2a3c90983af18720e54603814d234e2edc90b80a70c9a09fa909c4c7184213249098c34a42f072c2648c350ec2451c2dd9205108a1f2c40e9216a4ff15dc1d69204a42f072c2608c29033202c493a926f24fe30cc132858d029e30e41cc9217180d49ee0a691a50dfe06ec1c58189014e02a493d8728a41f1d9c90752898292052c3575287815245ca940d28115c14a160a4814b0041451e0cc9146a50705440dd51478ab6157c8a3528186aa28c293fc199234a062c603813d029e30cc93a924d103f20ec40f527d829a469a93dd129224549e62de91e902753a4605f913c9d173a4474384811d1549de3638752a4eb119c939c655093549c6381838b0cff19fc3a9526f8caa0a92023c047225549b6319926ba2621eaa934c6710f4d499e933848d090a409a933d02d090641028a3d1470315498e2d387a903e148ce0a1839702d948c61d8875b07d1485e382838ca3130eb459f440b8af21d642dd41998332485c0e5840b095a48cc0c19267081612b490b81cb033212d425892308817485c0e5926308164624933c5c11869462660b9263242e2cfc8c48c39077e1d9460391f1176e0aec1338fd5249f190c13e5189967e305c0e487610816498c90b81cb07221c248c3857507861bb437990490b76053461982bb108e155c5db881908ca462404f84908817305c9319217039606641c8855b0306462406980d5176e01ec03b80b3017228c40e2840b186a481415d8b3e881730a461085870b2230cc2398c2d0816493a931c199072213242638c351842305c9098b3f05762edc05b913d041a498c60b84c9186a49960e487610b79498e60b87610722498642887fd14521ffa92fc3e90e2621643fa48119022212a92ec8350a65220e0338882a4b7150c619523b8b7a47a409c52178796485c61a8767039e132439385c4a42f0f2c90b84ad0e631d943985217951e070c59f81990722305c3b08577242e16ec15d8851176e1ff405b913d24761ffa32fc2b1056e197c14052598286495e0b692558f36211c2db525383de49463d98808a49f100423390c0a49b1bdc925c4670a9549261f392478f2a04e2922c0b10939490e25685bea4831c142ac5231984230a403d9230a47f15642ab84df0b4148f620a86bd024214ca91dc20d145148e68e08668a46f02d406b52358e26222e3d0888aa46712b406980d500f602e461484af184148c605c80d6a447122c14c4199833248b461a8ae10722305c59f876103920afc90d4199895a06643b2922d186a1cc625892228843051c2a54199a45a30d460b8c3915c20e442ba91af02830afc59f413f8eb2070c2bc85bb108e216440c879b108a20740519187092605b40b884910e2a1cc437886f30dde066409f81410a121a6443688130f4e169c2378421093948be02c8222a30f1d642ba91870b7548b6264876d23f548ae08f8138a45307342c985c4a44f073489d5225839e171a911ca391851488630381f4a43f053c2ab521d8c4210d23cbc7971081486e90692198ff621342de52178722070c2bb9205182d485605c80d4a42707243b083e90ff6213425a85bca42302dc15a520f8b2647e2906c76107d1482e01e81f6a41345ac0b65207816e47da902c76107d2480e8a885baa403024c05551ff8b4e20028fec1cf0b85131626291fb839e44ea3cac7950ff547e60e685c2a3ef197415a51bd8cc60ad28dcc655054d20163bb8804a337120c7c151878e2645b642c8846a2cb1fec42691d4a2b7201c3d1514b8b8e30d28a3c14f1865015e3bc884480ab015402b81baa2671dcc3d151158cb612a281cc5fd10e128e632d8668912700f40f948919e8617f47a8488f8af247d2446c65d0565221e07a868505c1221642c871491071e4c09c488183b646f2253c3db094d0b661ec82d890671ae4419487b87b240e243bc1db237121d60e1916c8a8f16942a345b98eba16e2437c3cf22b521ae1a488768a9316942a4485f8056466a37dc6fb10bd0d1e1a38a3890d30f3c8c347d78c761f5a42dc5a522c9213e1f89132908700cc8a5477b83a21dea3c1c0350f0520fe2fd914683d307440f443eb879e0faa152c3d5054909d60ea827484e70754139446f87e611ba2ddc5a30b7510961f8842486370f4c18d420b83a6082a103c1d3040d08260e98208854f0f54153431787a60c5a154c3d5055107be0e881ee83d707440f541f183a207c2169c1d705a50b3e0eb82ce8fff0f3c88a43e7879e0f9a1f2c3cf07c913661fa84d888470fc4211442787e2109a26ec3f509b9152e2d2854a893716a424d45458b4a) (ReplayFast.packedGroup 6 0x4b4e304851b1cbd4b461eb83d901ea1a1417152cf807e1032966c4c101ad4b2e1eb83db255d2d4e5ba834116a54b261eb83db249d4b1e1a18341020e479434c52c582fa0f02961c67b05b94ade96083d7034a06b439392b6a583181c8c852bf872e3022952d2a503dd4af61ec8362a57705fc70752b98cf21c8435952b7830e0f0295ac18502c64ace5428a8307322a42958c72707894abe048827aa55b041c3c5877aa5571b4c1b152a9888a18440288424a33f10f4308919ea54f07c4952c6992547215c3d752a187ae0f6416e82db0bb600240fb529ba5360d8294fc72307854a761ec835ea5371cf43a586e2a53300f430581f6a52f0f641ed8059043d44562609114a52b0eac43452938fc61fca928d2511ec11a0e0ee81db056519fe341867ea5231bd438941e9806607a2947c609228547f63b691fca4e702c4939528d8d72047c29948218ac21bcc3ac81c308160edc410528b80e21dc63b881eea50305643828554a4ff02cc05a8020a4fb16443b591f8a1e7157c23384b121e549ee2bc816ca4e3047c35c8530a4df1ecc3d25261848a3d3a92fc5790a5f0e942974e339c66497c7b582412021497e12782491e7d38ce7198e43048638723f3c5bd248e1f9c4284e9f8122077474f525d838605142b19209a41247d20a4c3490291491e1a4923b823a1aec18d5235a34607742ac809702a60a042f58020a463091c829522b825614fa911c1c7027148560e3922aa41b1ae436b4b4d823a047c5a64149823a4632079c149030903be07980ef03752abe2ba85770abe2aba8fdc459007e01f28dec4df0a6d46363ae914b838e48ea7ecc005001e02aa7cbc1c507561d6c1a683e69d871d6c379856924bd35661eb814d0375322e0a6838c98b71cd43344c57851a3422619cf411d0a0a347e647cd82f603923e1c091054b190c13f40ad895a1d9451c81cb0eca12b48f88bfb0c9a30e461a8c33015a31ec5d28bed19160e5415d826701623f3493787270f9a3f643e19222815b12b425884b517c631ac5c58c810576072403d80d301ae027c05682a4987309fc04a809101a930d61df927c9867316c2588c568f8331ec63284b318d51cb60e4920c854b099c1ca82990f821f1c3e587f9054a1cb41f44c31829a46b2616c67b0d6130a63e587f307d530860a285672315305e26f853a80af168c08f80570b7925b64b6815305b5301e30186ac92db063c4b682dc967f19241404a8f832e0dda518c6f30e2525b634185549097208c42548838ae2071c441496b81d20b6a4b4c12b0a79220e8fa8821a2da1c422a9c3fd07f6154a3f5c67b231d1cc689c91a302951756008810c8b834974410454585c20cba297c1430dea48d40b644a99d860a4c7cb442b8fe21faa0ccd1310ba9063626f9148829702fc8de41418c6604fe89888028247019c0fd826081a3034461a876d027e12b48fd40d18246305c068813f095a35640a04123982e034409f84ad024605064b58c388247050454781cb0aea048a0a0c13f095a05043988c388283305c3b0813f095a15e409181a3146212c425a8c291842475432d84a91092211c2098429106a2164618811f0a661cbc3894123982e07243b0813f095a12c425a8c291842475405c885101ae1ff444183e681a306644b689690282048c06881cb0b82305c61485b101722cfc1d783951872301c3b283d724f5034609f84ad0282048c2978c35033225b44b481cb0b8230a42d880b90cb612a425a8c210856034405380a9004205240c48daf01c9034605c81cb01a20634890818b007606b40a585448b83050409f84ad024614bc2588c348a8b16c425481bb08564632297c1cd0b81048e0a0813f095a156c60b81231ab230e45fd858d0b2a30d46198c2d096a12c40e48761184230a405c865b0f7212a42328413085230c426691f51092211441a88390a5e1cbc2a24d59982e0ebc59f41238332050409f84ad12da25a409180b92295048e6ab8d590396035406b80a7015205e402a80210376048c1b18a292001452e0a081cb027e30a425784b1229630828f7c75b248e0faa8c4c04523c1407e1eb927092cf42cc78385092125160e8b691f4828304fc2568199151e305c0a08967186a073c2e2876718720ec42c149678282305c54781990aee462480f4141827e12b40a0876512ce47ec61a506f8356035a4b3cc17151e46242ad8966976f0eb49144ae18f261fdc1f5488380f64a020a0c55b151e305c0e08c3907621d6c91887fb0f3e220c04f922902e205146198967028230d2441ca8f182e0ec44418c2112ce489461a4967a35e305a441c13f095a12d42578c351852073c90a45838b02407a0a0ca310b0647ba09fc199110604fc0e58967182e05045708b3f05762edc05b913d01ae083412b8255145241bc1488f66a40b0724902516981d2044a09fc883027e259c60b896b967e0aec90b8bb692cf220c823413f951e220c0cc896b12ce30e49308b3f01460ee47528c1705760afc5db8ae1016e197415a80910c8602ac328802300ee17d48b4813f18694986441819920360ec460b525b807a181c895523d9076211a914c3e902da1e7c3fd52178cba484e3b28668a01749442034bfb8ece48a2441c96d12d2132426384c1186a3084614900b182e1d840e48b3f05760afc5db8ae107b602dc89e820f041a2fec9098a8f0396))) (q (q (ReplayFast.packedGroup 6 0x5c679866b0bd200cc28082830ef634f43d488290f4e136c31d854122be36ea6bac6111ae9362e0378d7da35618c26bac4410c6133be17f830919dd35b60be80aa9a5b30f41a48c64814300ac203917d00dd013669680a10099357e1a483591689350e1ec8a289a83089c002912a99f317843284cf787ae0f641ed827d25ba09ea050c0a1036e069496080ce8143095494b404d8142013467b85fb0bf2344267bcdcb0c02348a026c0a1009a34b2668c181021d32d608f920d195b44fc09a4cab8c82459a307c6030e421aaa026cd1b1a86013439e874b0c1e1b8c95e4ca1806e45bc0f74c9d80a201c2307c73d0e961b9497180d0877b1b54068404d9a864ba41ec83db0c1e00cc0268db71b9637443088ca7252e016466882291ab6089c6ca81ef0bc61ebc3d587ef2262327438487230e42368c1de8dc8993b180c64e404d8c1e350c974804d1ba9327635686d30c5d0136026843d1bfd0ef60b283dd05220ef2026cc9d009a00cc30183d907b632d494b80590452089c0f785e30f62201c20384f50a0a1acc3908e06980300cc09882452515183e6a18d8d0c1e300464ecdff006e35f2600c0670d12328401b86031a864ba41eb8ddb19ee092422581ef0f62201c9648d411aea33e41b6845f1801183e30192e9193a183c6558cd11b16357c6cb87232536369a64ec603196a33446c58d6d1b3e1c8c94d8db28c1f3634026c04d048e3272026c43d0c1e00dc1f7860303a21d140d683d907b607bc3d487b10f5644d44039131080e467c27a86d306a21ac439085e30cd617a433c82270f4e1554026800f00b2108c23b8469195936369748db71b9636343918da31ba2329c6688d5b1b2a4a6e14883dd1661374630883d9049200a422281ef0f5644c431986d314520d8c6ca4d8d9b964ba46db86031b16329c0148d7c9b171cf41ec874b07b6016466882270bc61ba43564d7d8c2209242228dd09a870f5c6a18d7d1a2235e494e82ed1b9a4a7c6d14d7d9afa346a6c1c5a70f1202926bec3d71afa32841768e0319f20f0c6d74d75a5d235d427a919d080d35d61ec83db0d66178c11380050022044a67cc7231b5d334612b9296993b08a494b822907b233441218249193932866a192e91b1e33e46c68d750452092494b8ca09aeb35d401b8d831ec135d61eb92c91a6e0a2c94f8d749b0710f430187b10f56201c8988407233e13d436986b106a219e43908d8309ee362a6bec0371a864ba434482f505fe35cc6be8d8d087a4a6c1148d53255a1ec43d588072262101c349919ea55b20fc9648d36a5370f6494d529d9a2249b617a8d78a2df1eac705d131233d377680581ee9ba314b40f74d7f80a204c40384d4387ae0f641ed82dd05b6178c008822699f30f5c1ec8cf89a030f5c1ec8dcd258635e267ccd7d25863772669c0910505183e97483d907b6183c308822700b232aa212c425100532361eb83db10c7192c04d828281431814050484f8012104234bc5a70f5207ba050c73d07b21d2c050929d0dd20d1c6cd40a19a5a334c43180a1196113be1eb83d92585028627780a1081a1a5c646884f19fa0144114843907b237fc70186111a0217dc4338cf90c65213e6468051087213d41eb83d90a2a146c9758cfd1bfe37ec6f880e11a022034416884f092a4b7c6f0854309b619ac33982dd1b0d3406013822907b21e1c038813106c6366a646c22907ae1cf41ec874b0da61b8c35086e905ba094c67e8439004e37fc6c38d1b0c220bcc2fd926d0ef5218e69692e91ba91a5e27780a1081a10e427a92e91056147428b8dd5034a1cf42e181ad0e8a15543a586e304520f646ff8e031bf637c4308866f19f217dc319886310ae1a5c2ba85691919334e8b784ef0142334c2064cf986c64b8a669c4591bd533461af8d9e992f0f5c1ec82dc8a7b037c17992ac81434ba41eb83d907b6001400380090046012401f804b008a087c11382290bc2178c30782e30a7a37541eb83db050602846808c9719ca339c2fd8445051a3d84296c7ab084b44c431840a199620fc41eb83d905c60f6c1418051014211dc67c80831a3610942228dfe884b074402883f107ae0f641718d43226a169c21280e101be14b42798d82814313d49758d871a36074417980df01421dec0f785ff1c1502863d487b10b4e1e3405081088a7b0f5c1ed828319be32ec6688cc5192a32f4669844505e6014423a877b092a1ea489a884e89df4ba41eb83d907b646ec2088409000a001c0048023009200fc022821f044e08a42f085e30c1e0a0c66c874b036614f427783d707b20b8c6ea83f11afe340464b8ce519ce33ac67d85fb00a20744146808101c64b947b04d7f9a960fc40408cb10872346c02883d707b20b8c0e88d43226a169c21280e101be14b42778d829a871e040374cf999f237446a18cad1a2a35fc1f881d5051a020402882f301be4b940f44cd399be32ec6688cc519a6325465e8cc107e2075c17980df00a2022c3bd92e58ee61ec28b7c4ad25ca00fc022916ea5cb4ba4972840ca5d71d140d685150a361552974c3d907b64b9e3108065044d4b96256846100f64a5a971cd9b1c061b546ff52e180660bf409892aca5bf0f641ed847108e64b762f0800f044d457e320915ea5b7153c8af52d980b610d21e3c72703060f1a96bc15d0e120f1a96ac3d707b6190c8f080070505) (ReplayFast.packedGroup 6 0x80c60480af0b1e1df46028851096a1d842dd42cb82ba1d441b68c591a9d09a602683d707b609a467892cb19ce0db45158bac84d319c43008037009a0f6406f8269191e1ea43d780d910ae0b4434c83110da60d8c6c9426981be19c4300803704d22e42135c26d0c0200dc6628cbb19922fcc67080df03e219c4134c7a90f621ebc06c878d10ae0b4c3c183a50d35041e6e280871a3602140838cbd09ea09b413487af10ae1ec43c68601006e0f5c1ec8cfd07820f0c0ae87090212037c6c78d7314521b4c34e42698c0200dc6a3804c820f346c6e28601006e021c27a80850596331465d80df05e6041c67082690f1609aa083c67105e6037c026887d020d0b2e0438cbd059614aa18aca810dad0b2e1eb83c684db1a5c67583091b1d09ae1eb83d903de08a41e186a706c109a627a83d707b204240ae83c50d4e0d8a043c0871b89080606c87a8820f00cc2ff820103dd021e0438d1b010a336408382690a0a33f2134c10719fa37ec2848c971c0507fe0e09228820f4b2c0838ce7259634dc17981fe84030f5c3d887af0f1a215c08492d70d3507fe1ed8c0f17622cdc15d8d34820f041c65e8ceb1b1e0c246a9804d07b60a745d84107997a180401b83ef009a1a5c13680df020e08c429e81ef0f521ec43d780d90f1a201c42b8109080e217c0df8447196e19c434d869905a616043ab852e820f32f413686970722041c65e86970c0200dc1f78c9b050a35ba083c0df0c0200dc1f7804d03a60f5c1ed8671020e210c0f78bbd03fe08040fe8bc304d209ac89941078ce2037c3d487b10f5e03643c6885705a20b4c3c181070d361a64188831506e206fc2c0875702da1b6c43c879c84db1a5c136828519d109b65de804d07ae0f6c5ae8b23059609b4101469785ea0bcc68142038c0200dc1f781d303fa080c34b4bbd87ae0f641ed8c3b177a099c5a54cbd87ae4a7a64ac0e31929326e0f882cd0f51325e1eb81830e4a0f1264ac67309b5021e0438dae99231c84601c6030d650b3602681d307ae0f641ed8bf918062ec41668d8c991f01340f7822b1aad021e0438cd880ff0db466080df07de0f641ed8165074a0e5c66e8721188a2f54166804d03a60f5c1ed807e98b301340e983d707b60b341cb8baf00ff081410187a50b4e18e403f828297eb0f5c5978b31072e297a5f9c28b25923302043cd1b010a021c6e24be7853a359a5c8c04d03de07c4115828b259634d2515c29d19d1021e1eb8087172233ac1768c0306da28aa5c8c3d70606300c6078395166d021e6c38087145613fc28485052596353c6a48d4d0c064ae2515d2cb19cd021e1768601006e01341eb83db05160db40f88bad0f521ebc3d5829d0fde44c4674836d07ae0f645f9804d07b62eb4189831105420a7410183ef03a6037c2d380871aaa0f5c1ec8bf3009a0f6c5d681fd040a2ffc1e6836314561b4c0e280ff07761d6c1f584010ff618cc648819c95031ff443f475187ae0f645f98bf5072e2a02042c085191e32f496883d707b20f6c16d896b05ba005c2f4867b0506341c64a83c31a32344467284ff07ae1d441ed83c10306449c68f852922be34542a18c5917ce099c5c84c9587ae17a41ed82831a0e349468c8d1119ca13fc0268d0f060e325414e8d08992b0f5c1ed8bb1175a2ebc2948399072e2ee42ca8a74991f13bc0428c8f192e0fbc6cb92d1009a4b249608cd7198213f464d8cc7254208a412c8c9519be330c027885f0c260a744008cef8fb6082264dc3d719364adc1e14c9b99760c049648cc1009a0f6c6648cc3053a0f745d74c97a5823332647cd2525823382042c2c7010a18042ff8d0090fb08ac66140859b8a00dc6cb92d1009a021419a822d191e33ec2778d0319de13f433781ef0f5e215c43e4c8f809a02141168dc5006e0bf40f787af10ae3364647804d006e08b417e81ef0f5a1f4c026822d192e01342f4867b193635bc6a7829d050a0b02647c509192e19ac43ec6990da6350a3bdc7270ca102166e28d970ef621f467e92d109de00dc7018c8f1be20c2404281ee9b3f1124050487d809a08ac11483d906be3552042c66f0a0203841fa804d03a60f343d487b10f5e20a43c6885709b2136c8a681070d321a6c35c811f0de615b40a281bf0eae1b6c8a0887d009e1fc40ce85a7010a152a6cbc3d707b225aa6c6c20504de1e9a6a3c1ef19a708ac1168d5494370d0c1ac8a1a99370f5c1ed8cd28ef70f5c1ec896b0ef5216e27e86988f2f1b5434c477b99fa363401b83ef009a184c11892d103a6367c3bd87a90f621ebc3c6880710ae326c284885f1be220a4070866f229a041c3d384d909b61a6434d81bf023e11ac379856b10b61b543cb813899370f5c1ec8c9b2586338264dc037009a08c43bd87b1100e365c64d83d707b20f6c04882830bd20b7264dc3ef25a2352427f885f080e326c22380c91a8d365e01b804d04621dec96883d707b2365c9618df69b2f013430983d707b2038427f8d9705b932de65b80c91bdd365e335867b1b2d367e6c68037009a184c96883d707b20f6c18482db05ba036c00b866b0bd219ec1418ce11a9e37dc27f8d97107e35ba6cbc3ef009a074c3d488290f4e136c31d854122be379a6c6c2c707ae0f646c6896b1a020c246794d8da5a237041fa8ccd009a184c11882c703a60f5c1ec83db05b625ac16e8d0101b6)) (q (ReplayFast.packedGroup 6 0x13d42908cff01c24a3c23e84391bda116465980270ea217342fd84db1a3a20b48f9884f0f0e08a46bf8d9c8ea3081c30492d31bfa341c6f1847d1bda1164659928f08721e144328da70ea235a23c2c2070a4233fc9698dfd1a0e378c3048d47251e10e43c2887188fa37b23c2c78508b232cc6b48051004e093c0374631a2ea378a103c6311a8e372410346319976371c1f88d471b9217e401a8407100644c46978da70c6221c468e82431ad132ee6e383f11a8e32cc6a68d48995f19ec3564c9d806645140f7484f8c16094c0fb47d783a2210c8c287d689db13fc6f943f187e213b46e385091c0913b627684f51a4913b61f884ff1b8d0fc630283f109ea00fc8f043f189ea351c2d785ad1a2a32ec72f83f1109e13b21f8c3f1195e140465b8cb887e303e470684f519c23474028844507e2369c2fd82491a4235f464e4d21849217ec0e8810301f607bc3d485a71bc6020c66d4cbb89ea348465d8dfd0a0e3812690cdfd09f637ca68cc0271afd345627a91ba99d309242fd82fd25c20004600469d81b2075c3d382d30c721a72658c5fb0486374493581ee90e3095494c4629871e0f0a313c24903dd18962e485d10c4a21c4203862724a518962e485d10c4a18a49524c2782fe1662433c25723691e063ed8780900f17a42ed86508fd700dc6ee420799fe36d468f85ad040e32fc8af882b19d2345c68984811a4118ce048827e840f33fc1038ce91bf9081e4038e010bf633fc68f85ad1bd6336c8af8c2710ce34ac6de803709ee101c400880910061f6c3d991310c661fac68c8dab04620bb47b08d810516448c6a2830f0c860244103827e8fd716b48af86030e46358c41f83c71a8918ce69585fb048e0b9c17c86331b0236ac36987ea984f16b48af855b184e32c46e142078536081a433cdeb10cd30962d785b11875219e2408dc6901b1e1c406480799fe38044038c250da617ec301882b1a523574121863310ce1ecc0f58291050a369468a8d3e984b201c3698cff1a3e38042d68cdb22be34c41218231049233a46b585ad22be376c69785b10b5e476c6128d611aca125c6b14d31806e17ec0f787ab226218cc6958ce9090234c2658cdf50902377a403cde71c0217ec67f8c270c06347c2d68deb19b6457c6e383ef006e07bc3d487b1100e101c27a8ce90d6219ac658848109ee377a658c5fb03a234c46f28dd30f4d309e28c8cb0984b16ac2d685b1184a157c6134deb905633fa6f3cd1f1c02090c1248cdb1bb2376e0648c9e9bb31d3439d86689bab18148a14dd38b5a16c42358469184937462fd82430c61372621e8dc69b8b347c66d4dc1869a36ee09a8db78f2a0f9a6dacd1f1b6906660cc862e9b6b4b0466d4db38a2232ea6d3c6130c22351a6ccc0170229347e6498d1e9b2f06046c9c0e90219108e24b84229a3f347c67f8d031b2504fe09f84069b27339c6e3462d8c5a200a6c7c613009e08f41044d8d8bf6453a2cdc1810b5616b428f859a9ae7190c1404d6f8c761e9a6abc67b0a3e32426a9c1c90ec245941f54d038906378a65bc5ab0b5a146c6818cb69a9f1c943594d2b8b5e16c430986111a56476c6e94d298b5e16c430986111a52476c6dc4d4d849e35a26a4c051087a17e40504d478b5e16c469791db1bad350e01d82571a6f016403e404980924782698c5af0b62184c3088d3123b63762692ccbb1be532562a18c948c5b44c43164d1f9bfa12146f14d199b560bb46958d991b020c748914d158e460f1a0afc60102bd343e01e912a9a0f16b42d89174996f4b4c2d581a7035e16b44158cb69a071c942cb442380a618542114cc78cde331c8a64d0194661b6a67dc11f038e1d6467cd1eb23e933c602d91808a2b145465d47718ee23272675c5d719f133a639085ab0b5a147c2cb4ce78c0a147222cc459259d11e62d685b10136192c23c459b8e4a166a672c67b05c133862d685b108e611c400385d90821337e02392c1030d3376305919099af16bc2d68c9a99930ccc1b14cc7a3ca1a6a662c4c70372069c30292cf2286033a660c4390b5e16c47008cb3089611146e38dd7086210bc00285d7081932c62d785ad196132ee33c91b2996f06142cc4cb181d613b264dc3fd22fd325e18481ee808f181c0234c938b5a16c462cc64108e130ee02d843097e71d6438a4bc38e0a05641c64bbda4ce3a2a515c5750dae28cc8fa487d83b6076412e479d80ca48723c5c5a30ae21a342dc8a330dad1e0e3b486e88dd71d943754751849e18c234ec36b05011a5e34b82f505ee384234bce130612386a1b8c29706e114f6182829703e114be39383c6879b1bf42a843c78c8619421b8c30302c645140f842cb8c8211d2136c64b08ed09ae2cb814f0b4109a60a7855884070c741124201863a0b7a0b0c6cf2455057e01b81f08213038c17682d3040207c2083c5cd03e102be00b80aa810f08a41af407f9a36021404384f51b8a00dc3008107015e057c6628cbb19922fcc17980df03e21ea43d887b301b21e34084816500fe337416985110ce6335a0afcd8702be0bb41798cf082bf36bc300803707de13d45c887b1100e101c6ff885f088e32c40648dea815f13d4136826b1b0e180401b83ef09ea01341eb83cd07b609a46818db51926037c5c887a90f621ecc3c688070212101c0ae816502c2057c3a88e0906260b2c5ff8bad0762) (ReplayFast.packedGroup 6 0x3d7607e80ff166d3cde08e879310f204e4127906c8f031e048a04ee780ce097a76bd1c70b7538a68b591f49a573b641428ee6901b34ac76b8f5d1f4901be02892a9101a01ba0b7c16f1c511c3e387872f0dad39e679b8e67050a39e279bc29305123cda7aec2f706123d72986cb3d0d1e2e9a985c369006117062e0849ca61304747ac530785220a547385305823a4ada41bc4150a664c0c41b8195104612726a6cd4d1f314c0e08f853322ab455409c53018af20ec487752ff9f460a4c76652fd86c6097297dc40108ce431297cc0f90a513fbe6a682851fde10f47f552f7882625a297acd49219d35366a68f828a67047c2994e5b832e21d2711c3691c651dbe72d824f0486388a35ac06f0d6a1dba72dcf990482396a979c3a7224d4bc63b092030ffd4bbe3ae8edaa5db1e544584533882a1ae42994edb838e1f9a76bcd2b1db534c66988ed696872cb41c98b42a5d72cb41d48a60a5cb0ea489352e38dc6285232fd19d0cbd4b867118f8308963e6209dc0fd02750ac615881baa5bf01448719160a5bb039409652d7870206ea961c6bb06921b6a95ec57b0e294ae63ad8f58a56f1d848a54db7838a03f41d48db7026d221644287f4a55b0d341a08b2ca54b25a45b752a18052217c22280510ee938fe3ae8139227e1b5a718c12b0661385601b81ee99df153c238469799de1ea20c9c029006e38c20c8c7d10f563d820b8c6a90dc505be0f086971c2a0bcc71f413b82de06440b841378276064c09b529d832e05aa205c579081645ac0b8529b82a21aba94bca29006108ce12682331e654a4e3ed8d44a4931d7c7ac4f8f80c208927acc1c52491379e7ca8de71f413b5e7c78ed705ee3d62947c03922fd4a2e12c8892a4f71334290527982b20e3a8bdc0650445395e70b82371c4d38a634b8e289ca31d7c0e2917a8cbf397472b8e50856306ac32f82b0a4eb05640a783c8a4cf071c35d811d0eba16f442492618f261f9443c92608f03009c3c052619ba204d417b86d6861b040c349830ca4a71ce43a386e8a49b1d5c34786d6a467001c007807ca4573e8411b8f30a43b072490e5229838a487625990e4a3cf1d748f2c1c70b79478625d80d6a37712c48a851b3823a452a3dec00522fd08263de8208a3570a74558518580ca10ca8bfc08f02ee02aa8bece251f0a10fc7c640a180a202828bdd24725260f9a8bac3431405204640885bc8cbf0dec04b865ea2df0dec14051658eba34028a8c1c521c9453e1ac835b1571451e0c08110a28b060c2955141a3d616f2899c4150a65449e0e490e4a22b06c406750efa3aa45443ff50e58ec248643ff50e3a35601ba279c0ef09e5433639c87470dc5340668085bca17b2dd485ccb3106a6281a83ac10314d541b635d86daa0d305642ac4a33946616f27c5c3ab15653d6e347834f20e92d9e7ad83ab07262d9a7adcb57073e2dda792cb7501a20d3450a4f13816e072c06b4efd833e06ac0674efb81da0b7a77cc38d191605540554e8b8056112c3c0c04f1b1e1e040374e598396061272ac05b0865394e57e83b914a5393e05b8e4d8396033a647c09704fd129e8bd84a6821319cc0844b919722323a70dc1c724f1384e3a08c5a80af071c02b421983be086216cc5ef05b11e5e2fb87968c4b00dc3124371805e0dc23c5c7570f1532862fc8ca098030bf46004e11838649ea441c759110521de94b88769a4303c4690416d8ac605b2313c5fb0c4d14562fc85148dd70f5c3754d8d816249d22b3c1472499151e2b385468b73168c2dc4d63824e358a42fc0291b19102e0e1840a87df0fbc42f484383a2210a3ffc7610ffd382607c8db49c0f02e488a4dff8b5a449a6fbc911096224826facff5053a3f126f7c19f035603526f5c99d095e26626f4c291050a3f9a6f3c4411f1923ae47582bb057a238a475c8eb057224126f2c1df03ba377e1e18ddd879605341c747858a021e126edce33047e09347134dd38a9e11da4b4c6cf12d135fe2c58d7e9ba31aec18c4dbd8122023415a4d818b76212c24e4d7f89be35f60a785549ad701b41a2922288631d1c3a086872381018e03184309acb18642194d6384260cc26b0c24b04a2498224fc0b10caa127a694cd291df60bb476c4d2986060bbc7ad4d25839602d40dd44439ac234946948445088534966b08d251c9e11047294d619ac634a46b084429ac734947264d619a52113485c444388864332694c4491a51353621e84471f1535266a4843d0876442a6a4d0ef088e43926a2c613041134c669882f505e63c4a698cef9061241a2695cd2b20da0c2477e4d2b85ea0bcc7924d29889610fc8714443889a110c85e4d259a4a396c21e8e549a4b111c21d8e5899a7334c0264d21835e06b433f82e0954316c405c81ba9163071409a48af915e22c42f94a3f9542348460780fd147d348608280ff14592a864f58a8502062a82546c393072e2a32545c393072e2a2a68ac66904be338632c8226976f070c3b08bb690df1d844374cc781220a0265dc7630dc5114e0e784c901a90666229844f0c2206620b6c145038605b2432c1c12465213e3ae920c8f0b00cc1848cc68ea337a423c8d508b9b094c91045218eba071c8a392708a2b10f48f34207840e145466d8cb71bfa12146498de28a2b081c02286090822081c9698dfd1a0e378c28a8df30a8601143048d2f1a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x40c0e3811d238d064691681908edf02c42e0c1210b811bc67c1828505261bc47f547118e22222c0b546f18c663ac2336cbcb057e2b420ccc69501a106460c8865b0cba1ce43a381991432180c37786e30cd91bbe37782bb096228f2377c4b1144119b6332865d032206644f886050c0e28643ac82290cb6175c32991ed0ede0aec51d88a7147a29148c285751caa16d43368c1311062114423888905221a3c40e88190e26491437886ee8edf06440cc865d13ee2862312c4b1096a29220ccc7390e8e31440cc40b581a6345405a84df800a003c0e580aa833319940c8865b0cba175c0cc84030c0e181426f82bb18f631a43128c63230a12bc72a88830d1e3052336c4af11061a3c329882510364914939841708d235fa312d1ed0805137e5e88bed0ebe0ebc0e28359182231ba201c40305724c82201cbd1057e2b520ccc6650322196c2fa86530eb2071c3b782290c0a066415d857523da47d44228847103a206442c84df0f8218944d78c6b18ca02c46c092730826105c2348c131106100c148866d0e251f0625884b518bd189632d8191038e19943b78199057618148f687590aea47d4422881d108e216426f8819109220d43a086248ddf105c6bf46258576303460544df8aea1d643a08653076a4c3c5188c6b0f82319463b80b11b0249cc20a846509be31ca30bc4b11b01066630286070452071c3ac865b0cba17d42eb86530aea47b483487d117a62f8c4a4894717b20ebc91484b1230a160c8c383350b7a019c72a872f0dde1bc412e8849108e304c0fd880f10320a4c0cc8403219e105c31286168fa315d430286070452071c3ac85f50bae47d4423885110321ff46378bc905862f1c25887d1230a1eac72a8c13052607bc01b8492a0d30ed45118bd317c62f641a692288edf071c3ac865d15ae1dbc15c82bb0aea47d44238859261e2b726bfc5f51826220c34584028edf071c3ac865b0cba15d48fa88510ffa31bc5658bc909621dba637c3af06b221a2628c6030dc5304e30386051a99100e0e882930f4e124c3d4840303dd02d606b80b51a291c3e43c88590e1d288e34793169433288c15d8a4293ef27dc50c47158af61a5438a4c118fee1fd443c88590e1e2ed226fc3b50e2a4a4434a8c5109be31ba606c2bb181a14cc9398d8d182211946099069052a0ee48678a851afe303a834d2bd2522303c5ff84df89be41a28a8cf9701a128761ac915093ef15d43ac8a25261e45b42da413b814604ea387c68f0e1d27c64f882bf057228724f8c9f1057627da990c2bb15f1170620a86bd0b81102e051840a95af2b5c15f82b917a52b5e56b82bb15f54c661a9835915b94bb697682bf05722f1a976cacd05762bba56fc68f15bd4b8e5bd8b3302064bb47cb4191a45a0642162cd01141106460c887390e8e180c16292e29e5f0eac87742c58c061ce43a386e303220b1432d883726311dbe303865d0bae3cbc917876ea6332dd45d2921f01a1453e8a78a06a61b487c559510b958e2dd415e8b28a1b72c9c15e8b729f8b090c1158e2c9a931d648a542c5898e18148f686050c0e180c26381910cb619742eb82c522162c847979320832348b40c84d01895e282a442c7571f2e0eac347888483233f14991865b0bae19943038605106e4c340c891851caa220c36a9108906f4c9c25a84af171106467e286650c0a181c30193230cb6175c0c890db0c0a181c32d865d0bae194c98691852656019c72a8837110625a468048838c06352444141918cb62cc498c868f032142e685c8359069e2802995ca0b1426280459cc3ab243920de41b92b7243e047c59c5329876229ba986cb6914122dfc90f8b32a1b74c9c8c28e55261a42fe6a490db088242fa986c7090d1e4c7c986532796fe12c45bc4837971220dc5cd4d018eae1c24347930d162e280459a8b2d038e15d405881490d7636042228d00a64b2da415e8b1ea6332dac2578b689e5f3cbc98c5323898e18147e291ed80f6118a7e2d22d1f8941d607c863303093f1632d865d20ea453c5908fc5158a0af45934b21a3da0af4590514f93de0af44ff4fc5a29e45441d58861962e0af455942c5898e180c83a82c50e721d1c3718ba4858b180c32d87390e8e0b1425886e317150b162eb865d0c0a442c3038603087217d41628f991f8a08ac99042c59e5e0b1431b87d310c14c8639c87470dc62b1a98fcb3509662cca98ec2411f4141d63ab865b0cba194c30186070cca2ae45038b7316d62c741ad8575038e02c425885b51b021dbc83a8849108a104c033868d1e6e20748c68b6d168a363408f8b7116de4c6e26f8160a6333e641158fc4a62f1d5c2c151ed958a12c455e4f9ba45e47b22c1c575038e160a590cb2109622c9a0c8c6650c0e180c2fa907511063e6c162803703213cbe12182371e5d4c56127823504823cca8c2c443230a097a95ec7570d1a4af2867c57b0802124a441c6030c0a1994867478b838e1e2c346872f110505c639c874702e1487e3b081c50aea480c7cb458d8b1a487a989c75d0d1e15d436b872f0e1932b665686d6a6230de413e440b81fa102a987c75d076a1a3c2ba8714a5531d742de51c7a3d616da72dc0fd06a61d7472d9140a2d704ac199476f8c0e19943b7440b876e102a885d22f22f611725f9c1bf0eae15e42c1c58317e541d688582431f353e967ae907514bd) (ReplayFast.packedGroup 6 0x196432b875d038e1d3c3a0874d0e8e32248348693020632d445e91c11102077c8b58918917b0ff41fc81611235220e32e8171163a24144838b310cb647045b58b7116da22f46ff888296e31d740e38693020632d45b78b5716e215748fa8849108a1e4c43c8839026a1b5c0cb872f24952d5e2748dfe969f2c645a48b4f14db12c46c64a69a2ee07dc01e80d2917b196c5b584e5110712c444144e18eba071c97181710e821ce485c84e106c629b4534918507224bac08e88bd0d461ca42ad91f510921e4c3f28f37026a04e49238dd100ce07ec1778261156522f632c865720d222f45ab5185943a323e256865b0cba05c4590883700f63ac41314b578cb2195c83488ff2382047429888ba94d31d7432d81c70cba1d0439c8fa514d20e44975811d0d7604d465687930d122124394855b23e929b65988b450cb6499c2588b6a89c342e43ae92e30cba05c45ab91cb09c229b4531ca6314be0e5c5974a6d8722196432b8741191e41a453688bd875222f2270c6590cb6195c3a0873921de156c27083c10e521a8c5cc44e18ffe1fdc41a90ef0cb2196c32b84e1173346ec6a64a6d8e9e1d043a68747238222040ee81df230913863a087470d460b5c34384cb09ca13849388b990ac629b28e5c65d0eba42e40b88b570cb2196c32b874102223e9453483912396323c64486b120d21a4c79151cb94c62cdc52f91cb165d298e1d4839314c529a67d281c7143a1ffc25687f70ff61e4c3f088790f3e04d409b81970236019c069809f02ce29745348a6b14be0af49148693061a217c36c4b578e8224144838b3114ca195c8e080fd16ae4c3e2bb910896af0e441ce8c8f16ad4b9632b8650a5c7195c0b88650824f0cbc19681270445323e16b8389191e0e2a95ed30114c12c8e5918b6ca55b055413f529d8aee12c42dd8845103a36349398a1108ca1ede2c487b6a2db1d6407e916ca4bb06c406b48ff91fe23f48e0522b83620352906c4b1166946168c28332a40712c4534431586b23e5c34783149ebb0ea47ae4c758b2a31d28f5cb1b07262c728d0c6570e820534645838b03ba09fc16b91a082471d7409151c589c214ea8d0c01b23811c462bf87108d6b0f5440e80b1248a49cc3bc805101121ad28cec143073a462a89bc0a7226d33e60e381030ae233e28c2c1a9071d45b62bc9108a267047435d8ff4a21306fc8fa8849108e1e4c3cd883ba53a04d2399c83b0e65217e014877510bd3d760e38f5d18e615cc4fa81972389438634485269b7704ac6dd8160a1b7003400d80aaa19f2da45c18b47023a2ccc1a692e2a0db0edc5324d7d89ca35f2090c121226514c60e28530a0d323ec47b85f29feb040c3498cac9b771a141994d45866e4b92609c7390e8e304c7d24c85a55a4bac893483187fa0fe448d816111fd14c607e83a91b750c6635e811d0e821d1c3c787930fc620c43fb83190a623e5c16384cb174e1a7c34347b789ca15421b7c6bb023a0d640e283cf1092211442887930fca21e442987fd026a04e418d8319190a0f9c08180fb009e0dbc6a287b705a53fbe2c68ba29fd7476c2304537920a241c2f941298a7614dc09484329abf0ff41fc853696a7357c5a947818f0241b27e3c39316b13e0e09583331bb64522758d19101a5376e0ef83fd0d0a17ca091cedb024605226bfc899113617ca6b5c925124e17ca6a6c911122617ca68ac921124617ca644c915122e17ca0bcc179015532161a1906c98f300e403e4c758d461ca2639c1c701fe47ac4fa4c71823e14849068501228131b633c86e298bf10248ce4c138d421b8a608c1dd03b6223236ed22b048608ac7e346d98dba1cac36c4c0d89c24522579cddb049638ca336c66d05720aec5794b23857a2c8a5f8d22d21b62b12513c759144d2fb6051886497cb4bb42598af097ab15d40c8c68f0eba064257ec5750756480c4344a47a45a2fb2513c5750b6906462da8849108e21e442c86d70e5e46820b6c1c302d905c657e8171032219743278a270576291a57ec1710322193c50b41718c9e05c256ac0a324b905b60b685b695a30d34068416d908e028c3cd816c94933564522c09504fd28f625981c705720aec2b784010b6e2114423881d103236349398af708ca1634529888b8146124a441cb7316d62dc40e392a9109636320b8c65d0322288451e865b0bb2175c30186070c0a19944458171039e30e452282bb18da220c6334a4597b62f94441d185095e3954378cfef1a9a0a147fa41718cba288432d85d90bae220c15d8c6d18fa319c25791850de2019c72a840118e229140b88c7e948b071c25792a9029221244228c45106a20742998d8d18ea4c6c63c48838e721d1c5ea8bdb17ca2fbc44191851caa35341488a1d243a2fc419a86e49117199430286070c0619740c88a21147a196c2eb8b2b17062ddc8c280671caa48b40e28b83171a12bc39c86530e8e2e9c3b085bd108a20749228415173e2914372835d02e20cd44454a45974e2e0c5c684af175205244b48b54947b064432e84c70c0a193c8f68a21944228f415d82b915f928f65ea82bf15b128865958ac9057a2dda4fbcc89190a1a4c61149af974e12cc5c64949a212432c21e90e0928f2e245b18ba1103f159c40f8d8c914f2cd46c68b3a91172e5c5d38b4116aa1f462b787d091072f945ed84b317dd206e08e8d6a8fa3)) (q (ReplayFast.packedGroup 6 0xa4c74c431998e6065c18c45c18b1635f229bc1c7255221143f4884910f21f841a9869302060c3436b9141050a1cbc547431981fe4722094c11d0d764982093c57322110486454834912e1046e2ad852881f705c408d80fb0cae14da07dc1710cba046c09387390e8e03ec37489190cb2196c329835d0d6a04844ff8a0b140628240588129141e34042e041218cb6246419a835d0d6a1c0432c842f024248b45a68b73167a2d445cd81c502060c6409a4121969a2e145bd8b9316da2e3c5a584c9038a1af4440812100ce4552380c6590cb604a235ac6590cae1c02094c7390e8e31b409440fb82e2197408d81270e721d1c374833506ba196c48c8657124e03ec5058a0314022824503921d0966351441d839313d2285c50281cb186a199461c40fb866a0d7432d89190cae249c35a85b30cb21ce43a387d101f610bc5a686e30d3e433c62f92b7263e20ec4d740fb8b66196c41b8761079e071c2f885ef0b4608a432d86570e9e1d3432990e50b7a0e4442488450f26207407d886111624adc07c81031826019c59a8b17039602c49228779082604f44a38185018602a489b486187221d043a68119023a2d0c64281cb1492322a07dc1c716f22c7c4868909168e047407d47d1838e196c5b58b4516622da408e81030966218235ac6590cb6195c6bf86b511fe1f448344927941a2e145bd8b6d16962cdc0e384b30ec243946a2811d07220e4c1d58a6b22822d745cb81cb186a053483a4919898e2462430c56f238d049e093865d17e1217e9168b7e8e0348b468a46b59a9a12cc487890b0be5049e32b811b02e2049c29bd0cd0d4e1942093c65d229e046c39c87470dd20d7c08d86590cae19740b887390e8e1ad437281270cf614da35ac11b0cb2195c32e81710e721d1c19a87010a6e1b8c33c869f229228844938759023e33e442f453790c214da080c4b3082a2c942de40fb8b4616f48a0914b108a03ec08086b4964b212c9224b21802610ca4a3c0d32286110a493cb6f15820af45924923816212cc2e0491b81d24aea473c1c107520f9a453c7210ca1220e85f92f49103034c8c4844290c321842f988eb11e5218647a82bd11cd217e4308b30907715c479747b781fa0ea429847338b52159c37b87328a6306fc29883e6823748b408d470196462afa298c7f70ff61e4c3cf883a82cf047435d8cac823719740b887410e72046c4ff8899113628545098a070cae196c8e08a0b0a62059c4f486510b2a1a8c3948391096242e489341678cb6282c50381c90eba226444d91c10e82059c94e8a168a63196c5058a13140e072450a89ff0e8228342988701142e15bc25885b9108a20749398d8d08ca16345084701940e07242b885b910a21ff485c9295140114c65068a130eba27a44fa88510ffa281c85c8a0107521ffa0b3ca0721724c0208dc65d02e21d0439c811b124a249c5d28b75221647040b38a710a624b9405685950d461ca41c8854d95a2449a298c16714e2196c5c58ba516ea1d840e38b290e822e5429880ad0b7a211440e92731b1a11947f7453196ea1d840e38ba90ae247d442884e98ffa45420b3cb290cb62e2c5d28b750ec2071c492892723821d040b38ba909d215dc25891f5108a20749398d8d08ca1edc5d144e9974a2e543b080d1069a3d720b3cba516ea2b44980411b8cba05c43a0873925c6046c5b98b271242248c32d875f06b207148e08b8902ce29bc27485950d461ca41c883bf07ce2d8c3fd87f30fe21fa42708ba109ca37fa270c467028e1bdc1ba84e10a9913a65b98b2702ce29bc5c98921124647045b981c506b21d7c59e8693020632d45cd8b5709d219e48a4913316a113a632d8b891742119c5c985650cae11c45938f1b220641fc0bf851d228e0d8c75f90c9234212244a341679242248c8e083590ebe059c59e44e189960b1c21841678cb62e240e283a901fa0f9c3fd879f104a13840b3813d028a2e842c4870082cf05ac0b3848b090a49ca270c1c507520f9c3fd879f01fa2e4c2988db71842065c08f80671742462c0b38b9b09d2156c04f8efd022d046e27092e30cba05c485c88830cae196408d836311024614453885f0d4641a493388fe9103196c441875d038e19740b88881114e449c9548849108a21e440e885f0d1219e436b8dff0d762d3a42fc3910cb6195c0e5873923a2199442f8c391869229e32d865d02e21ce42568b21106e01ec75880b49103196432b875d038e3224834913311fd046e97184e12172220c32c865b0cae19740b8811b11021a8c8348b9907220e4c8d089011206477a440c5950cb6072c32e81710e821ce43948665072228746fb8b21106e323c03d80d301ae02a48c8825f23da0c741fb84312382139c93f411ba5c6138485c88830cb6195c32e81711102246c33c8dff08e2046c1c891a110be12b439088a707264832453cb6121e62d6a42fc1c72552211440e8b71114e2c5a08dc6890396071c50e87ff21de12b45908837096a1fdc2ad822900f61e4c43c80d301ae1b643919191231206ac0c480f9026a04dc08d885f1ee612047b7491ba5c6138485c88830cb61d740e3865d02e21d0439c891b072246848e887290ab647d4422881d16e22c5c59a84b1114d2dc68f5839316c229b45ad491ba5c6138485c88830cb6197450e84ad164220dc48cc07b01a622f68c484629103) (ReplayFast.packedGroup 6 0x249e4d8834112fd24668409077087641ea486c4ad229505560aa929a897f073c05c84bf01a9242612c825506612046197825706651146408845091ff00dc0198f0c90c3095c664483b8ebe0f9a417caa5189e0e9463e44e789ce22f23f4c66501a51f9e753909f0906424a3f0c619086d1f0618e825e8f0302e425244e78e821d1c273878089c7138c29d47998392070c0e389ea8e5f308c60f856118391c068be8d3102de10fc86b82f520c51bbe04e80208daf068488a46878ebe071465a466b823e047462346538ca6446406883591141194e4ab89b106a622a22e0c95713621a3c4d945a987260ea41d58a9a8ae7068492e454d951a317454b83b71809151e0e281c1039227b229bca43037e2a92298c9c7095e26f2218c3ab1eb5102e3a087470bde1a1c27380208563266c46883a912b10abe33d9192855b023c04681ba82f31d3c3a682ad055e0ac20b9c74f0e9a15cc522915280bf017c2194169811e05e209dc097037504460b980aa815b03ec32e80ad022227c209ac2e10665044633280fb015a19749168a190cb61bbc32b84308217287c15d8a3a816b067c83740ad81f619740858ad7016a042c97180ad0cae03ec32e81710a8d02d608580fb0cba2b5c088865d02e202d408580d1022203ec09a82bb0816139432d8aa702d231ec0df83b30aee495409d440b8216034432b865b01f604d415d865d02e22a9c1e58c7f0a6206fc0b485370992102c63d45378ca61b647ba863305263a920b4cc6b095e3192088c10b01f619740888ad68217197409a92e302d2483c29b85a9039605c42a684c700f6194c06980d704be098c8f680a9035606c40ed905d07ee49fc8e0810b09ce03da2a6c65d026a4b8c0b4920f0a6e15342d4c5950cae196c07d82bb057205c43a088eb15e223b420191c10b8211c441d8af68a9b199432d920f01f60aec24f86570cba10c60b884308a6f05a497181cb0cba195c2a684c7187230d4907865b01f604d415d82b9123219b4578840315ba2bac3ae84b1073614da2a6c0fb026a4b8c0b4920f0cb619743a0854d05760ae43368af1080628f4577454d8cb64b8c0b4920f01f604d415d849f02e2195c32e85478cca10c6329870082d310c4971816909ca03ec09a82bb057219740b880b514a6100c3f38adc816b131c32d873900f6194c069825f016a436c0ed91c1181a3faa218c66525c605a4272865b01f604d415d82b90cba10c45298403037e2f9405185771cb62b72218c1710ca610c224fc7c118d212bc6314431a5c605a407d81350576197407d86570cb61c046f584e50dae05c42a680fd0cd610c408680770082034a218c01f01d603a48e086a308610c664d684b1133d05a6971865b01f604d415d82b90cba04443368a5315e205a4201831906a62b720b4c0b10b5203fc0df82bb05720f548fe85850ab62bdc051814508ce05a43cc881d10721de424f8547023a104c57a896915c9044633281108e033e5414982851d8218cc7f946d99bd23dd41438f3a8223195c07d8135057619740b88a3f0222194c33546d7953e12c4552466b9a563b6431982931cc5194e895919100ee034a2a6c7c1182914c61d983b9183114363ab857523e913861ac890c89970d64980436f896216da0cdc59123f904d632e80fb026a2f4c523819b061b0e9c068419b8cb62f8c258854c826b4b8c32d865d01f605c43a087390996066c3af81c506b20dbc18683e7026a1fec3f984e50fe21fa44a18be1128a29fc8e085950b821a8c5f5872909c20efc5e2430d874e29d49078bb4826b0d640e2875f07ce1fdc3f987e10fd214349078be9176a21e43f0879301f605c408181290d260c3409a8bbf0dae0a140cb872f06ee2f141df91a08a1b195c32d80fb14f229fc53d81cf099247f461c858508e229f42338a7502060c3408882851dc90dbe0cd84cb0cae03ec0b8836f0a1a0e441d383950ca623fc29881cb0b2a30d431991a48ca71d0439c8c7514e914361ac865b0e8243bc8dd855f126e29e449c8bdf0b8247021b7c0fb03360afc265865b02e214341d3839506de23fc2988c3503ba24ac8e04531925e24b48e0436f8cb614341c886530cd629d42988bb10b4607143af856f06de47d2298cbab23422eb2286c35921de46ec2b78bdc8337132c53b819b241e2f420cdc171126624c48e0865b1792195c3a0819b179616542e0847110762f3a0cdc1c70cb62f2425892a9109221e441787930eba194c2b78baf06a6040c09487010d2604dc5dd86d90a1a093c225819b178d132e07d8171037e24243af8359075a0f9c3fd879f124e14c42728943128a132c8e044e58b1e47f2265c3ad0cae196c3a088610ab615ac5f584e523ba132a298d22d06b21d7c2988be8924f0d6407d83ad121b15dc877490981f624249168bd09213028c32d8bc9037e12c42bb8e5b175d23fe45f88c1238122c60d0922a91030a54248486182762ed241dc66521e51f9e1a9875d076603f498747d182320cca3c0c6a30d0d142e05c807b23c1132e23a8550880b15e47148e1086331d7418c419b979a15bc0e386930206471c70d850d0a16066c20284cb00de05846c08429179115ce322827c8633071c2b9831901fe27d46398295108e065c3cd81688a630eb407f857d0a611c0608f86b906a63fd235ec1c72552212443c875d023a1f9c3c081488d6b))) (q (q (ReplayFast.packedGroup 6 0x2c7458d8393162d08266ad8da3259234f4104828519e63442104cd5b009a33346538235009e368c9648cad1a7a32f46e68cf31a2200a466e820900fd33ce1eb81a5035a011c1e183c125822fc2666cd5b1b464b246568ccd24b6356c6d192c9195a0f6c69e82891a2232f46e68cdd19e60c2458b4cdd87ae0f641ed8b1712d649b2666c3d7199a3374962807e99bb02146bc8ccd1b96013439e83d90e960f6c9458cdd1b2a1b946e683110daa2f026bfc4c10f7132b6026829d1a791dbe32a876e90d3012c656470f8e421c8c75446978eb60d3c43487f70e1e1fd2139c66f09b5082604086970b96172410482728d2f3d8434b87a90b9e1eec13946978d2e3d8267ccbc5017e2e3a354cbbb029a46940c4804122d11a8635486a10be5055e0e1920882a7055c0a94c3f807233e2520d1c117b928de5208359068628da520ca41069230fa204c609081135161fd86031a89054e0a980209afb4b3c06941b1894612943a381b10a7d2d2e37e855889f3056492044778bfe13e438583051695026604c84769a9b001c6cc4d458c8217ca695cbeb22cd34063b48c14859f19c417a82ce99f3024c0104cc981220082656c60d0819023604680930f71323e114807c991703ac01042d18ce60b42138c29506da0a741384c89809644ba153c0b1054d32160e492f099070f64362875298eb1adc3a3831b03f60ada639c65d17b931b63b684c90cd109b604d826c98d7130405b913d171f01945c74c698d861b920b8c1710cd1317e88b822693ef27dc18482f51ded31767598eb7087a3b2a60dce7305ea3a5a5c7c62108651b7636e8b8e967f0df459f49f79daa0bdc7ab46778cba44f433b82b28d1f27dc0cc8c1b0d1e320a340c5ff254d02ee00780bb044a44f20ccc68d033119f6340867d0ea5313e36387530d0214fa623c605081919de05d82808ceb19dc33a8752988b182c35944eb8dfe0e3a07bc38b01ee1c1438184ea987302c48dc4c319b3a366c0dd4c218d821afc2f94c178ed2477c35f869f0dc9305636186e298271a9c65d4c05839639645f8c727030d2fae32d84c124252fa634f8cba97cb0d346db4ba39c76414c225902a848f2e8c116c22d048e08ec7934be38c3a1d4a207c60d081d02f63418021017a016415b47cf845608fc7dc42a78caa49cc3e782a696a72d4c8154b218bce2c825f0cb3316d20eac5c143b5876a302c1d78c22876b0e9c1da8c66921f242c48780208a0f141c81690570a123bc25d1d01117463cfa435c62b10d52a5e0e48a96904b0da419747cf904a1f3a5efc2071c011dae3b5913a97bb1da4334482f888a362a2a6c54d105d057e284815e906740bc749848320851e162ff87848abb157441945c58ece1712497c75d125d2f4e36391c497a31b3c6dd4bcf8caa4912313c0290c4d2f363b584c48b1b1bf42c64bcb8d9e38c25e2c62122f52eee1df8c3094570cdc963495d8eae28aa166c95d05992ec67508e9d087a3a6a5d7d011200610f4802422d9f6208b47a74baba4623d2a5d1c2311f512cde8698ec9090643ea378d2ed166e1bc25ccc48708fa409a5cbd0cb172b123476040138016004c03e4b9380b635925c7cf4b20a608c47d74b858c0a4b3a3cac1390f2a0f925bdc05916b52dc6737847b1cd92a9e55390208a0f141c77985031dd9141e283850520612a9e7a082311f55186e30d8220845f2a9c1174b6d96d221bc5bf4b618bf6111402881ee96bb2ae44f78359158d2d667538f79051a3fa25abc29d16ad2a9e98a8fc51cad057e0af8601006e402a122c245154e389c70b823b1c392a9e5538247045a38b2553cb591c8509165538251047209147994b5b8c36088a5acc2311c55224644885ff0c0240c25abc23d1d152d4e82a85091ddd2d3e71e82471c3102be00480ae969719bc34d4b4385762b3a59bd2ed096a100a117ce3b1f5e08bc7a54b35a06a40ac21f8e3a964b40d471d844520a52bf657f84b116052bde0e1925695d73f6c810828b1e9d2b965728e392096112c8144ae595ca111c2268e3695cb38f4224902e80bf15cc05a80d71542017a554cf4b0492414a553cf69045e3eda4bfc39712fd17162c785c48eeb1dd47258e45088e391a3bac775089a112c8484775a12a112485341ef80521dd40f74a9ba06a40ac21e9052952b2a5454e8b69074231322a3c547153640bc21d90368a8f40a4819843d209514de2a3853695472d4c5034a95952a0eb41cb8b58952b299c1ca8a9492ff050c0ff479996a645d450a45378f3214da493c00b003202aa090c92712fe0d640904a9fa0a240ac240903e953711042239024952f48648384a8fa01a2a3682986d520a92a060e48761243529f68e192ad235928161d68397140929ee1fc83f708bd29e61fe800d07ee007c53bc10d0a4929d660b859c924f249c45b4a338c0632ba427c75d1466213a535c5590b2d2936540924c911f1d5c4474a4b873a0e7c554492f8ebe24ba524c5650e65291e131832104bd220e3478882947f306419e8c44947b15845514a1986b246ea506c1c90b7927d60e4876115f9212e42585ba8faf0a743eb49af823a26ba4f6c35322d927ae83b847b20f914c629884b1096a26d24d8d0cb1d82120c87849af87623d62312c625149612bc52642a981620aa24bfc1210686228a4a3c43d1a6124be3ab8c7c925741ec844843d20ed) (ReplayFast.packedGroup 6 0x2b224b6c81d179d082610480f5229125ae7c28f9d09fe3b62352c69f0d4a17ca47cc03724a2101a443cfa10daa3e8a431c0ef0fd60352415cec709fa3b323f7c61d0d8610da0fcc1f90dcd1fae0ee805b07f200e466447cf84b24a623ddc6dd0452224a3c6c8930db91e163b490cd0cd11d1628f9146812b190c04a422b84563cb411b8f868457090c1158fc28e1702e405984748d033edc14e8fe28c1b420c2448ea08aaf14f479482371ed5153e05692130ca114f612187ce8a3b36f40554511a14a11ec84f45038a22140a28cc4871729144e57c834315cd144623d84831d81140e87884891d7913be39b84778e8e19a204acd7304fa025415b43bb8c021faa1b8c88722ad0b6e08f915525190b3605b82b6858302e432d8d7e8507131c8f842758c86331a138c4c718e509be3508c1484131b3c8b542059a223e220d9ccdd23b506b641484da83130bd418283091de906160c282f30606417a0c2cf0905da3bfa0b2c20d056d04267308eeb05263b4a06fc07b13e5036e12492a0810b021410480db1912346a06dc0df1b5e0f5c94f80df1b5e0f5c06d8dfb0e4e0f0a06dce03021217fc9648d4b009a074c1eb873d034a0f642ad85c302ca036c59e8b2f11f22cb42af826f040a07f459d81eb12da1ea49348d8682cb037c6d783d70786069439e855b0b864b246a58745035a0f6c58b8bb5051a157c66c8bb30aae1904695410987ae0f646e540df810a08240d281ad0722042467e80df030a06cc0b1816519b24b4c6fd418583124b4c0c241b383660f5c5418a85072a2fd20d9c0df021233f417784ef1b0d062e95985a914962a4a06fc10919fa380c18383910366346c01985ff01be062c5c887b10f1a021410483d7231209c43858dfb0a1e37c48a683b1074a2ffa138d2cb1a9601341ed8be71771037e0d98d1b021233f470183070722021410487450e7a1c24394860504e2397c06f850f1be109c63a283910e7a1ca438481b31a36042467e8e03060e021410483d7034a06b466c818502c62a0c3c28df125a2143c6c392d506da352a0d9c085191208220c5c10919fa0e441eb81a5035a4ad466c4109810a08240848d1b0c1a14741eb83d912d6361c0d98e0305e20e443a2873d034a06b46fd87290e16302460c836d072e352c54892cb031506ce042882b04110426042820910560f5c1ec896b1b0e0bb4042820907221d1439e81a51c0604246f885170366170c6fd87290e1630bc2b78c368367021467382088213380c1eb83d912d6361c1768085041201343a2873d07b604246738dfa821317fc1c8855b0e1611dc3948c1917fa2ee44398c0903fa1ecc1ca81ea81bf19bc28085ff00661a6c9518b9081b74b246a582851acd02160428cfd01b6027c1ff81a5035a03ac6d7818501be058c6c384ef25a2380c29391d3060e2a2206fc0db013e02140758daf2592352c1b680de81d70f5c0d281ad07822fc41e140df810a33f406d809f07ae06940d68daf030a2c6a042c0470109036e04292c119b102161ff80db010a3364138807e810b036c06f87231a3602146c383d701d60bcc1e28cfd030206ca075cd1b2592352c1468601006e07c43d687d32592352c146804d1ace08ac14e82c081b7037c68d80851b0e00dc30083d707b636bc07581b3059a0bb414b81f10f5203643dd808106da09d408491950ba637c46f082d30cf214442a780db09e103ae0758d1b010a361c6d780df0c0600dc30083ff07b6336403f87c31a960db414581091be219e428c86b281d7346c0428d871b5e0bb406f80370c020ffc1ed87090e4206cc66c807f0f862e446a587af06da0a2c3f78109077637c40ae80eb0a32383a0d9c48d1bf5037e7018d1b010a361c17a804d07ae0f6c06f81b319b21f0c6a582711b5e0db45d6427187ae4b120d9c3d70506140c6fd8271036636ba138c0851b0e00dc1eb83db0a7a1ea43dd8271059b352c43184831bc109c602682711acd0a0e0428d8705ea00dc30082831b5e0a5c29e87a9090612346f08dfb191a352c1b682cd0212144c6f8428387ae12346fd81b383024ac206fcd1b010a361c17a860107fe01341eb8cfd00fe142406f848d06e237ec6d78727078a05746b3822b193902161eb83d909de380c042830912d633f2042d2d11be213bc701866f09fa0ffc04280370c0206cc1eb81b7034a06b41ec83db12d60b7416d8cfd0a4e17a406d801717f2303c1418a2b1a9630c414686809b1f0a746c74bad97ce2eb26e5c30905ea33f44b58d86907b16bc93b48238cba31b22a5c57d233907fe05181fe832b119c37b81470ace152c41e81951046126a6ddc52b1ba6149a6dbc12b0d9e455c199820d06d114f62ff853c9b47072c0c44c8b8076322a6cec017001e0b8416d88870bc6452421a843708ae44e21e9c3d3023a1df26cdc55f08ce152a36dc3690661152e2dd923d0a9508e611c823d0db5366696080d28c37186c334413b84f6025409d486b83fa21aa6cad0311d2a12248264ae1826e071457042d181c60b426bccd7923363e426bcc47f09123e026adc74716f60cc269ed2dd03752a8e2f685df0ca11e663cc8aa29a2307844fb906505e63c3a679d077210a13fc7804cdda2924492666c76906ba1ba2656c6c5065d329e94281848d031404955868096370bbc0b18a828413356c1eb83db04124b2469e8cad050e)) (q (ReplayFast.packedGroup 6 0x14641c287530eca2e3c104862119f20e0c15a86170cce455c34187b90e620de416b8d450db20a4435a46d995722b24563843115651b3e5f28a728c1b2ea49808a70870b0b6c15a864907090e0e07281b305b60ad41ed8c2500b60e0c321848b0ed21d4c1c28e91012a1834219438585b60ad430b83db184a0e1215ac88d19f20ad21c2ccf9224a04ac91982811c260e148b1438381ca06cc16d8c250706178430e86210cee18363758cea870703940d986171caa3a440a591250c861464095923305021834072820911260e0c1218e710706093412180e5036639540a5864324660a044498e5504123a44892805b00fa31ac6f7803f1c260e2c18e8f6709123d8a1c1c0e50366224c02d86cf070601f4635803f1f3212247c346cf81ca082444983831ce918361bc8824870708fc12181b301ca39540a58e91224a146430b82db24663094367864305020f6c1fc915705aa08641c187eb007e1d4c83c86670c191b3e72a8e91224a185c340d1791b6d19b61d8818a8b53062c2d492be8c2f1e747488c3a8b6716cc18281848b6716cc76e82f11da116ce17783071ebd144e38e87190ea5128653a85a0880b180c330422b8eda47e20d9c51301ca016c03e803d246631e411582a5080a06cc1ec804d068e0d9c73c91ab1a7110160729233054a2f1411580ad080a16cc02d807d007a31e426084e9116219a40e587550e6e1d9436d834706ce39e425044578eca33aa0d9c0e50456144c05684050b66016c03e803f0076309403384130866175c2f0861d0a9e12b4333875308ae06cc67545198c3a1b3c96c440581ca016c03e803d178a1b74072805b18f2146425f84048a331464202453d8e3633aa28cc0e500b610cc2f185d700260fe4264876d2471144e072805b00fa00f41158bc506d210a2286c399252113a605c84c101a91286510834714564c942508b75140e2c744358b4489430af452e9301164d122e30e86c325b110a629e82330aad08ae21484c10942116426484ad00b6039421987ef0456304c675422b81ca016c03e803d178a019c20984570456122c3368b228917122c20092ec891710049924457880a14640e384570ade16dc424880f089e4bb455d444f8802113a22bc66d157d10a607287690cd20b6e32d8b92840b27dc102420980b631e207bc1cf0ed5039622b80f701ca1da4334865b00b61d1c39c863d24a61f843718603085a0d7a0cbc63d0c7e1d4a072c45701ca1934327854e81cb03dc8e780e50f76115c22a8aa3032e08242ec81710eaa1cdc39e8a210a3248b420281c7116237bc20985750a1a212441a928d09d2185c29d82db09622b3c55e82bb15e10b6e4d88cef220d082691680f701ca1eec0338413032e122c4fc8b1304122c3457c81c506b20b6a104c757245a27e422b8def00f2115402d806707f210a434080d50412072c2898ae715f226bc52c448b81ee1eec24591cf0a3327c44f7448b832e1d7407b91cf01ca1eec22b84550826071c36c8ad9091616e42538849161620d4214928d161d122e28c8b9709163aca36cc5750db11bbe08e834924451b6622b80f70f7603946f788b1010a104c0e385b9109220d494684e9108e216443c87930eba473c03c845500b6019c1fc86170d0208241a393130272047456d420987f210b410486410c861bba340c0b324fe0b2c1048503068e0d9c83b461795a6129c58444e988522a840e58af50996295a0cbd22d01ee1eec5888b150aea065a253c0b10caa185a0cbcb110eb227ec0e391f510a213a457d40e581ee030443187c3018e47cc01c87bb08ae115402d83f9015a48b4334873b0e7a1d9451084050d022b5c4f880e52402129c19a819705764c04528419781ee1eec5298e53032d129e07b87bb08ae11541e586d9263227aa072c0ad07f2029c5518ceb00424a1c1b880e501de10dc1b3834719e61ee4253866c8d0348b455888e316ba28ac340837106cd10162018ac4832f071c3ae91f3013e03dc3dd8067111e2fcc20289ed10921a240cb87932446221c36a8ab3050a3fda431c0ad056d1a1630088f8885b10b43678f828cf30aac9418d728cc319842f986430569129e3208dbb0c0635143518650864f0c9c96b40f787f2016c22b81db25d218848c0807900f644945e280b701ee0dc694281cb03760354053912881ef292c03d807900b6115c33c86e7015a19a403d8bc51496016c03c86790dce02b4908912503b60fe439b80f70136468c8948219065d03de525805b00f201ec33c86e7178a02b407b91250c42460422b84a71b26455a07bca4b00f62f1405b912500f2016c310918125d2076c22b845507f203dc33c86e70a4e02b49088863034219a439b832f01ea008413b809b1b3906ce38b87190a5503de525807b224a01e422b805b01ee06cc36287630dd106ce02d845700f201ec52580f7178a4494310918103b60fe40569211036600846b98151043246b438f8668836744945e2862104ee026c39884a706e206ca07bd125178a076c1fc86790dce02b490880f722ae452434280f5004209dc1704679978a2a1405b91250c42076c1fc86030be61b2433c91f705b206cc04d82c081ef4844310918103b60fe48ed84a70e62026c9008219004244a46f783cb01ed2a1631e86432421292e03d8a4b17892a0e7bc82931d4d292e138836894572b1455c8a4f2602) (ReplayFast.packedGroup 6 0xfec48782bb126a0b0490389b505020dac3ab84671f260a4484f44bb8b8229ec33184bb21b5198e1fb83fb091a2cdc2e3c5dd0bd61dea246c481091a3af225dc3f707fa05f40c18525136e12ec1de4241848239222e2c5dd001a44aa2e0c3f707f2197a2ddc6c5199916de2b08cfa899b2eec08a425b8bba003412d912b1e95096e53d8e3b07ee0fe459a85b7045240ac015903500a20ff482781e10c0216ec806825b18023bbc2e081611372133482a82ff09fa0eea266c3fb207e0ff482785ef003e25641738fff05c20dac3ab8543099a414428f89b68b8300542f28973044e06241a083370ee116ee0f08a7b1c760fdc1fc8b350b6e0fec81f83fd209e17bc2ee89590b761a242e08fff05da0bcc80e8eef0b8a25cc16487570a86414428f8d4e8b8b0cd41fc83fd02c20d744dc89bf039a1a1c45545c18bde007c3e082de8b7725641fe904f07ee40ac006905509fa0bd41828309136e3ffc80e8eef1b2e148a2dbc8ef23b22aa22b6c6011ec114fe766848321fd12ee1fd83fd090213dc87a44a3803e4aea24bc3f707fa10a68e990d71e4613fc88843a5930205844ed42e38962256a123c429048d04be2f785dd0bd617941fc83fd023204bc29f88ae839b0fe41d289ad092e233c0e182e3095a15dc2db8845103a062449981cd094626a20e6c3a5135a125c46781c305c612b42bb85b7108e1e6c0e689b307f60ff427c83cd0b121ee44c2449d87f2381a24bc3f9092e07344d98189093a0c4c4c2449d831224cc1fd81cd136616344d482e3095a0e944d683198abe207a189c01b0bd609fc61a42e386320e944d681cd13660fdc1fc83fb0f02267c25982e3119e16344d4846721e643042ca840113450b8e1d289ad06320fe41fd8781133e12cc0c48933016219542d181cd13660f542f7801f002a0fdc2f283fd038615dc2db8845103a12746c684151352269427c83cd0b1208ac0b082e3134604f4113897108021de47df831320c10c664cd831909230fe41fd84bb0f010c661d289ad039a26cc1fd83fd063215b44d484f91bfe0f342c48985119e156c4d181c3092216da2b6c3a50632267c23384ab898e0fec87843a5839a26cc3b384ab039a26cc3f589a9039e0fe41fd843909920e92255c4c513350e963c085c5133e268c233882484570fec1fe8b4a839b073411584ad05f60c62115c3a5119e062449983f90456053c4d484ab108a2074251cd8d092f381c4cf42fb87f20fec3c0422b8e12073417d85410b2e26b42ba8759092e12ac42384a310b203e4389870d1152255c11585c08957073451389ac894707344d685750eb2125c1fb83fd108e2164870870c85f726a40e689ad0aea1d6424b85b5108e216438983fd07f613e4341898484570bec67d8662839b0e94467858713520734115859113460a0c4cf84670b8e2092115c3a50456233a24bc3fb07fa1bd425543a587f248b470389ad03861d642c0818912660fec1fe899f063216ec4228847103a21646c689a909f20e944c2428387f20fec32d84bd094506264ab8283031226cc46780bf133e17bc2ee83f907f60edc41189ad0ada12cc4cd82710b821ab41e590a3092e42622b6c1890506233c1fe83fb0e3a13e44d4814513661bcc41189ad0eb20edc0e18681134615b476b882101f21a245b2471d803617ac2a54563821a2d92141c01b0bd60fec1fe8283135213e42a5c281240d1246423879b0a96255a141c189119e218c4d681c3017e267c2b18283133612cc2db88471032241c23380a309210a0e435871d0505221e263866890d706244678863135a02fc4cf83fb10d6266c26390f290d7119c2b183f707f20fec86390df087a4402431c767039e170c05f899f0fd626a423387670b1e268c262882587ee0fec4cd840121891fae2c283cc8f73268c8ce8956831317742f58651016e0fec2c689a90312241c05f899f03960f6c00d85eb08ce19748e7920702ca0a0447691d91776255c19381e31a2d06262ee85eb0ca2006c2f59207050217bc00f82df177506160c481848ed722cc27c88a48eaf0fec1fe898709f226ea38cc97d02c22762388c3fb1396278487989e48db317bc2ee83f707fa1ab429146b5918e058446b469598363b3a1e6c3fb07fa0f322bfc6c3237915c62b8857f0af227422b8c8d50ae2236a341c39f12ad1a0608286950e21161e2c3814e8cc7185c4d243a5874a4a4205fc663017d12ae4c286f309f226a205fc3f907f602fc255461d8d8a1e0a1eec3f707fa0f7230bc6c31abd0f7688690d309fa444a1dec3f707fa443486984ff1e3d0e162b7856513b9053e0a78552870715ec2b289e0856b0fe41fd865b095506ce4bb81611399042600f800d0226368a072c0e5184a06cc1ed82db077a04243b48753070a473a084c0e503660e0c16d91cf18d631b45c7866904121d9427481cb02122d74515410981ca016c0d982db0c2e0ad48e7912500fa00f401f8c6b171e082427481cb070619a43b2873102120da48ab83790c3a394c14a83dd1ccd18767348f7509123dba28cd3071ef10ef630e85191caa449474841098366473c340838316ba03940d98617224a0b6c67c82b50d0648cc5c782090c420fe41488293021231ac3984109866a455c0f0821906f20b5c01d8109080a0bf475683bd1d551a0607281b3224a185c34080e505b606cc1ed8c25224a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e4308862d0a290b862e283fb1f260fdc1198f8481bf17141fb83fb05c2037c17282e905ce3de476c8f851f263e8c116823389023e7a116c51f0cc5037e2e280df082e08b411f8232882f037c11485c501ee475c0c482bf17550c463008e1481bf037c20b85c507f23d2c81a8ca120a5037e20b8419082e037c2e283f907fa3e747c682d10fb244c48cf8fa081bf0c3c188841b01be062220dc5c501ee006c2f5911f04fe3cc41428fa681bf105c1a085c504b60fe420c81e901be256220cc0f7003617ac1fe8601050a38543d487ab01b244c420d910f1fee038c33984188837006c2f583f907fa467c31790e71fe21744071841985020dac16944178b8a03dc00d83ed07ee0fe41fe90bb21a23e14071867306da40ac86a82850c2217ec7f6862f0d3a21721b6c3f70b8a140c7c2432d8bfa19c416887dd10e6216a175c6c506590b861758689066a1b9c06842b181c60db416987bf232903de2e280f683e3096c1fb83f918ba03240f5410784b6003421c801500f903de12d80f7020e0fdc1fc83fb03e210ec21e8949019212ea0f8c10707f203dc12d83f707f643748758447129203242418c5c83d7252421d844721d507a67c6843d1f4107461fd903e820f0ac407b83ed07ee0fe41fd83fd217643148688f8503d213d40f5810709a2134c1708eb303e211ac0e841f18bde0fdc2ff8c9121ad074601781d108da07c420f926e85c307a417082b109ea128a083c2e105620fdc7c281e903d613d41fe90d107f643141fc90bb0836128c759802f020e172c2e785d303e21ea489a882909ba00042348426820f0fdc7c282b103d213d417084a31d6600bc20c81eb03a20ff486883fb218a0fe485d80f707da041c07184d520c6355c86b85ff03e21ea440987a7082e11ba20dc2b105c210641fb8f8503d207ac27a83fd21a20fec86283f9217603dc00f83ed083a133c20d8107005e4aec759441987ee0fec862801b001a020c20c441b87ee0fec862801b07da00342e5846d08334564759410783a2106c20c84150006169c41687a9020d106e0e8846f0836205c40a841d0f661ddc083c10709b9106e001881708dd0b8615881e9092e13d42f78c9083d713d41fb81eb1e1a125c33683030e4a424a0f5c01f001a044a0f4c3f71f0a0ac417081eb21ae07a417682f321261d1478641e987ee07ac86b82e11f0a0ac407b81e90a3e257a0f4c3f703a210e412d8015001a23fc786841b0f52323c0f4441b87fa0fdc86880e30ce60fec86283f92176006c2f583ed01b220a416984d906d610742d3808b05023fb20f5c3fd07ee434417080e31f0a0fec86283f9217603dc1f685ff05ea106c78684d720ee136c28181ea89b70ff41fb90d10ce61ebc42b879721a9135e1fb83fb218a0fe485d843904b60fb46a18fc100a6435423684411d660324865446d83a2136a170c3f71f0a0ff486883fb218a0fe485d82b101ee0fb4831857121ae106c78682e1060a424c0c0868285c30fdc1f680f707f242ec1fd90c507fa43447c290630ae2435c20d85ff03a20ac42f7801f05be0b840b084f912c2258c20e84d708da3acc26dc02f0106498a236c3f7003e3c34006817f0219106e33785ff03a200cc42180e10f521ecc41484d909b6106c20e87a508da169a2b8c3f70562355c7868f8501ee10e412d85ef003e00542ee800d05be15c465788fb05fa41dc1ae807c8ae31c84158420b80a61854105830f0622448c83142b18562007c1fb800d07f60ff42e090c521a2150c34385530a4a04340a7891e8aa70fec1fe89cf079a154c0a7855113aa067c39a85c30ae11a1e1fe83f721a2007c00684f509f6044c78645c184b60fdc1fd848d0902121c06490f08a0708fc81542b181ee096c1fb83f907f6434c874843b220e032424640f784b60fdc1fd80f70a060ac42e090d321f611ec06491068b83053c2f785dd0bd6179448f922d0abe3452288d20f12c90ac647d850301ee05fc2e085ef07ee144418182b11e1a180464884f50d0e23e2288c50301ee060c12d80c90a2119b62f785dd09ea1acc24b45038bba17ac1fb83fb091a140c3bd866c8a0703dc2e085dd0bd619441fb83fb091a1c8429f83050a0514fe1fb83fb0a7e435a281c7210b2a007c00681158e26257a07bc01f07ee00341fe80f70e3a04521e2c3f707f6140c4d890c508fe3aca08ac0f702290ac618283031e4503de2f783f707f603dc86d8c91091903de12d83f707fa1d5c29283c50562032428887210bde17741fd83fd0d5a03dc2ce81cd09f216a2288c3f707f6144484942b18e4219b40e683f707f20fec1fe82b10b5213e422d84c30b3919b61fb83fb0fcd16a633685a8878b0ff41fb87570a4a48b439283fb07fa0f123b8c4c708b50f162ce84f90789123659b848d218a12147594757803e0034086471d821a149a389c113092d1bce1fb83fd0b22148a08ac00d003e045424b89168d0f08a418182f9002a17946948f0104063b841188f208d070fdc00690631b263c32340c01f07ee00341fe84f5236e25ac08a81811f3d198e00f800d19a117061fd8f9307ee3e1412d848308f639c40648f94897743f42418eca84b70fdc1fc865f0036007c00a800d14f6243c1fb83fb04b643142f5849d136a119c3ab836b05023fb490382671269096e0e684bb0b8a170412d8a7b003e005400d85eb001a) (ReplayFast.packedGroup 6 0x1d744558973136a04741a486bb1db64b0c0a481f10472009c35e806f179d07c60e3914082cf066c08a80df0236038c4eb83fb04b607c417d89c30962059a116c5f90a2a18448ad41f180ce17ac2f285dd0bde22bc00a800d07f612b48f38149108a25e440e84c700fa0b0406289c30cca36340b2893c8337046c2c7801f07ee00341fe920f14ed045606f811b07f20ff44ec816112fa045445a416d80f6096a08ac115038a073208ac3fb0582271c1a4811d01c627742d2811502da1f8c92381fb239e25140588779028a051c46d8313132505b63c781d10271059e23390f0826f0eb40b64133838e0fdc1fe825b16ca148c03380f90ab604cc8f485b881c716241e640df81be003400f810d07ee0ff45b280e30a49037e06f811b1142194c09b84ad17f625941fc83fb0f020b8a09bc11b0b2a144408f83f707fa1d740e3884f22821a2497c40df8ca6037c09b88b502ce073497980f682cf12d425888ab092222b209bc137241e046a09bca7901be046c2ca858f0b12225445a88b30eba03dc1d98ad481bf046c00f800d06a6047c07b80df0b2a163c08690db16ca04dc39280fd07663c1a09bc25b00ce236c1e2875d1219037e12d806701ee0d4c1fb83fd0a46149434480df01f204dc3c887df06160e9c0e6411b81ee066c4b789e711720d4c0b385ef0bba1ab41fb83fd039a1d7c08d81c5074e237c1f38dc10ff603e442685290ab616448ea89e483af39e4119419b8bde1774356801f001a073432981d70336034445081c518de1fec42681f112ca1bcc2b141f1a3aa1584980896303e223120cdc1cd0eb6194c11685dd0bde1ab40cd88b71f2e1fec426811b11ba0a340f889e313be15848ea411b803e0fdc00683fd02ba1edc086811a851b1bcc46e419b8eb60a34168924d10fe1ff447387ff033622d2168c5ef0bba17ac2f283f907fa1ae435d88af02c2228a146c1c50d2d075e3ad85ef0bba17ac2f288fb113635ac0eb831484673f2c79f828d1d0508b60e683ab075e23ea080c6550201082e1ab930083e3162c0a741e987f20ff435c86bb0e31066e0cd889483cb0fec1fe876a83c70fe41fe897502c2270a0ebc6b90d7620c20e8c06704b5059e1fc83fd023e04741d2413f87f20ff435c86bb0d6904561e783d503122512089cf4b020f041c73e82931fad041e142828d1d1d037e06f802f0da6038e2f785dd0e421ab206fc02f01be038c08386d30bde177408986d90d55041e00f800d021a038c08383f707fa0452089c10707ee0ff49078113022b14944af4113866a1a241fc83fd01f22594450875d038e059c65a894f02c22582071c689005e1b4c2f785dd07ee0ff4358852501f20b84176918f0831037e01786d30b8a17bc20f80df05ca0b9c8c78f7881bf107c01786d30bde177406f80e307ee0fec86290d307fa43442a1836d07f242ec01780150bca32542a9882d0a4a1dfc3ee820b05a23f0418783430312089a06fc5c507f6037c1198f9281bf00bc36985ef0bba037c071c4f50d61037e07b83f707fa257c29280e30226037c148848103a1044e00d83f7001a0fec6b6848c81c700bc36985ef01c6463c85740e381ee0a4482840df87f6105c84f402f81be04fc01780e3020e0fdc1fe80d112be185c29286a712c203e44b78a791142053c93e89630b6e2592083c01f001a13d408983f707fa10741de84fb0a0a4342071c02f027e007c1fb800d07fa148c08a402f827e075c2e2825b00360fb41fb85e507f20fec1fe81e303d20ba40178f851f263e747c68fa301c617f419684fd0d320c3c43688671e6218543d3869d0c763cf2017c1e301ee0ff40838297052600bc0f2860103e213d424b9147215613f485941f187ee0fe454d83fd05d208b20f2c3f72055041e1fe81e305d207a409f81d704b6006c2f583ed07ee17941fc83fb03e2041c85d90c521a2435c07185ff0d3221b406c82d105a60c3c1b5886705023f047f686151add041e0f4813f07f20ff43008037020e08a470a81e50f56439c705910e83e3007c1fb800d07fa13d424b810f02fe20ac759410787fa0ba40f4813f03ae096c00d85eb07da0fdc2f283f907f6041c85d90c521a2435c071869910da21cc06c82d105a60c3c1b5886705023f040f88fec820f0ff41748107045b101c400880901b208b2174c6730ce24442116c1e9027e075c12d801b0bd60fb42f283f907f60ff481c90ff222243b407182d105a60c3c1b5886705023f247fc81f180a6022c00141e9827e037c2e283f707fa3da483b90852116180401b867309fa1a6481c88730f660c44114810683cf17742f5865083cb07940f8840683cb171412d85e51002202406c87b305a20c4418788670db9078e2ee85eb114d04fe07b83f707f207a40f282ed03c6079c17982f50832106c174822d0e4a3c34788866d1e4210f409f919e85d3007c00682e91e45106e0f482f30836107220fc3f707f641dc83e8481210d10761fb83fb07fa3c342928f171e3a3c7c2a184f70aa5106e1fb83fb03d20bb417982f50832003400f810d02fa123220cc01f07ee00341fd90932166427c78381130a3e105e24090ae83d30b1c2e2801f07ee00341fd8f851f2607a47bc82f11a5212047d18f9f0a3e044a0f4c5c5003e003417081e91f460bdc76c82e9830204320f4c5c50d020fe47c683f71f0a08b476c8fa103d2)) (q (ReplayFast.packedGroup 6 0x47f43b684ad244e167a05fc06f0036041405f85ef0bba1aac07184ad05f6015c06f83f707f60ff408a84f90b2e1c440a2868d08f64362082c0e3095a0bec00d805700de17bc1fd83fd020a48b408a84f90b3204840bf860f092d048625683c4822b264c258898a8213122427e8ebe820b47f407183f707f6466408284ad05f6015c03781150962262c084847b1d6a436c1df81cb0d51042607184ad05f6045425880571316041400d806f003e17740068108822b038c25682fb079a041400d805700de007c2ee800d13260454084c121028a30b426641058036156c2b78565025e0f344ee40e3803601bc09981090266041400d805701be01bc2f785dd07f60ff409f86ab028a165c27c80e31326265c376875d0d1a053a09fc1050036037c03785ef003e17741fb83fb07fa1ac40a2813f2186432428086931e164aec3318eaf211e055c47d413f803604142ee85ef00de1ac40a2813f01ed055e1fb83fb052a409a09fc3fb07fa055c87c85091e2a04fc75d8727207a0a5484e415787f613f427f8f1b027e3afc3939045052a428a0a2c3f707f60ff486390f709fa440a09fc17f21b504ce08283fb099243c2082d22d020904be2ad91fc820b006c03781050213156c1c283cd017d041600d805701be0fec1fe810909f2264c3ae812f1bfe08ac465813d0266120c43a810512a504ce1fe80571bfe037c3ae85b5108e20641fe83fb09f2232c4458902825f037c02b83fd07f6042427c801b00de17bc2ee86ab132e1a3409f410980ae127408488ad08ce0792084c0df093a04543ae85b5109221e400d8109025e119c93d81e2825f037c00d83f907fa25ec0b089d7025e073208ac9dd08ce271a084c0df03a2052207fc3fb07fa43e423d9104817f03fc2bd811511bd006e06f81cd0ebe01bc1fe83fb00ae263427c89cf122e006c46a81450ad60eb4051816b02ae02b463689d0803701bc48b81cd02ce27541fe83fb00ae263427c89cf0266037c00d85eb029a0efc61a8bbb021209fc163855b0b2602fc32e89d11382475423388490fca062415f88f1059a07ec106897706860c5a0c4c06f07f640641d3895e82d705142b583ad03fd059e38481e6829f1c34444884d23aa073209fc3dd0b4214fc0bf8496825f07243ae835918e104562ad814f070503fe2c0857d13a9015e0f3805701fe0f342ad822b027a1fac06f8115013e07343af81c1072e21940ab879b0fea0f9c1a78964822b015c07f86fd079a0dac00a800d07fa03dc2e285c7074248d45ac405781fe0f342ad822b0356067c09e83fd1bfe1fac1e880df00de0fdc1fd88db11aa1d7408a85b510922144407812f056a131c46988d1080204fc0678067112a113c0e380570932431209fc0c904b504be0d5819f0036003405580d4822b0fe41fd84ad0962129446940578b460fe41fe805707a61ad207fc115099203fa090c3f707f60ff486390f709fe3c6207fc1150ece16fc07f8823022903fe2ad811517f6059c07f88c1050624e42b388410f4207345f688f481ff156c08a8bfb02ce0f4406f80ff027e0a0c4698655032a1cca07fc1890ab604540b381470b4a0f4406f81cd0ebe07041cb828301fe04844e185670caa02c442087330efa1e843fe86b702d604bc41d41218ebe051c37b85a507a21ae42a488410fe21ff43f6885507d20a7c1bb40ff839a0e5c0e080df0ebe051c1fc83fd02c204841f387fb0f3e1fc40b5856701fe22b20c4c55b022a2fec0b386f70b4a0f4406f806f11aa04cc14189c10ace21043f887a1031224ec32a8855032b1d7c0e6418983122fb448b413381be01bc1fc83fd0265059e03789cf022a037c264891f050627141fc83fb17f623641d090db0afa028c3878eb90d26258a08ac06f022a273c4ee80f70ade0dac00d85eb05020fe47039207138a07344a084b1072a0aec9024115822a07342af83fb23aa211441c85670582037c03789c10aba078c1a190ef072a244a08ac06f07ee0fe41fd89d1039a045470384c7138e4bec4de411581be1d7c1b5801b0bd60bec4e381150caa152c4a241338d721aec0d9411b89620c6208ac1150abe12c40ca411587a2037c03781e91492274206fc0df245a278c03789d30ade0fe41fd83fd1c0e2724258811513be13e46ff899513ce1d64513884710b214340e64115a45a278c1fc8e07139212c403789d30ade119c0e691d5108e206425589bf0802123a06fd22d13c601bc4e983f907f604542cc89df1c0e272406f90f3098e26fa08ac3fb07fa13e44ca8115245a278c46e81c300de274c2b783f91c0e27242588c4324b1045646e80a301ed038e1fd83fd0ab209ac2a840df87ee0fec2b284670802431a037c06f0336278c08a80e31296062406f8653224d037e037819b13c6038c4a581890bde17742f585e501be35aa071c06f0236038c4ef83f9022a07343b08a0d108a20747038d8d1391045603783f907f612b43c084b11391037e186806f81be01bc08d83f907fa059c0b0819b022a038c45188b3095a1d741fd82c1115a157c23385b5108a211c40e88191b1a227c0c4834310de43bc440889a80df0fe41fb845b00dd037e0b3825b07f20ff429c81191abe1adc033819b022a071c09986890ca638fa037c19b07f2059c1fd83fd036214c40b0811501be17742f583f707f2153c2a388ab23ce211440e884910f2) (ReplayFast.packedGroup 6 0x88a185c5751909012628b8048831f05643828bc30716026c0c784f885f7196c25c866885d704740e1409b8136192c13f42e99efe0bdc7aa42e781523962172c05121c635d2154c6050c822fac32841118caa0aa2047c08f02210b8e3a387390dc90b8631b85c90c690b6630c8be285a70d3c5269294801b003452042d1801a1982166c00d06e10b260068404856b0034352426f801a09ba151c00d19150a8600686a0853f003461f4153801a054a146c00d194d0a0e0069238817b003405e426b801a4a1a12dc00d250909360068c16849700346104155801a055211dc00d251108e6006927e8467003474f4219801a0862115c00d23bd07fe006918283d300348b941e7801a1be20f2c00d22510496006812483c700343574021801a00820e8c00d0be507360ec81db0db9070e0e2879483830d9c1a381d6837f0134691823b1a1906ce1c885b281d74b040754179898e31aa0a7c179029d051e0e381468363379400e41338be204ca082c1510209067601b856c82cb19740b2419b8d7e2fa20cac8eb022906260488b3e8097012c207417f868a3cda0b9c5f1081504a619e812882db1d642c14167838e396a0abc1c712b9053e3228172828f15bc1b74145876e45b209fc359249104ce36482d8825f09245b0411b837e223a086c3411ca1007608a81dd021a04cc09f82671f9a0454099813f003a2a8c00c85ed057604bc4d58beb08ea26742c6811b134d04fe5518beb154600742f6801908ea1634086811503b60774488891d08ce3f947dd829d203104ce0ef81dd1546470c086801d022a00642f6920f17d6264423a81331202260c2c682bb131e157c9024133932212c44c4410d821a04cc1ca839311ed04ce086890507362552097caa30eca007408a80190bda2fec25e84ad08ea26742c689a7103e159440589a0821b077c0ee8aa32386260c0a38900821339dc1458e64803b04240ef88c303ba2a8c8e188c902660074086811504ce22ea086c1df03b207747ef81b11e71007600e800b021904260a281df03ba2a8c8e181150be200742ef80190bda002c493813f1202241409784bf122211d427291fd122a10442ad8585123a13c43908467103e423c084909c827f2a8c49381df03ba470c0cd8983025e04fa0a2c14503be077455191c3022a076c0b3816d120222ec4908143038604cc0ab8fab06e60a8c150817f11fa053c482417f859223da099c1df03ba2a8c8e18132829f168c08a83d503be076c3b0872d0ff61fcc0ce814f10a505b60ef81dd1546470c0998927027d059e0a28167050e0a140bf4167822a077c0ee8aa3238622ec49080fb120a23ac09785f10bbe17b42f3889909c235ac0b38bdd11fa12b41a09126828b05140ef81dd1546470c0ec8905025e3f7c79c801d001623dc179810d02d905160ef81dd1546470c0a28195130505160ee81d903120e8479c81b3124e05120d9c1dd03120e847e641b185e63b8a0c4c1df03ba2a8c8e18115031223320cdc3a1027d06560ef81dd1546470c08a8189857604bc7e6417f822a07640ed81dd1e823ce414e8f2a82db04540ed81dd1dd63b8c14e8ede82cf077c0ed835d05d5055e08a81df03b607747ef8ffd053a3eca0a7c6b70fa1051e1d38950826704cc0a38901076623220a3c39b073a22ea099c8f712a20e84461412f825e22ec1cb8900825f0e541d688c882431bd42b4846708410456608812f022a250c8fe87271545045608a8147026624c400c85ed240a15dc2ba855f029e22fa08ac121025e23cc0ec81dd15461c9c8fe8943022a22fc05185771cfe0a147394115926204bc551872723fa250c0a38133003217b45f5892908ea04542c68c850abe24fa090c147025e04cc4988927030647f44a18157024232120abc12f124e060c8fe8943003217b42ba855f029f253449f8beb08ea16320a3caa3028e250c2588beb126d051e0978aa30e4e1d94921412f826623cc097813f83b2077409f81451cd20a2479c4145850a0a4c73d413f83b20774619413391e624c41d38928825f24c40ef80190bda04bc45f8aa314fa483c5f5892d128624dc23a8761039212c42c6893f028e1bdc6cd412f82ba249a090c929022b24c41a6889c81bf037c373810f8d8a0d7a082c2d5071d03fe1c583870c9218ca05cc0b9259903de33286670ce9038e32e8d5a80af1b04311405380a62e64820847b2059014e81d9049090240a2017c65b17b9007e6288650803717f42034015840a251c406400d801a08a400a805700361b4c2f7801f07ee0fe412d80f7005e0b7c82d906320d6419c12b919f039a3ffc7da885d0576014c949406f8caa248a00ac01b00de0d74006c01507ee00341fc825b0ee201f206fc7690dc502fe3b08a9680df187400d405780ae01bc1fb83f91535015e0e6805701be02fc44b82bd113d02fe41180df093a0f8c1f0806f00ae17bc2ee85eb0bca0fe41fe8897115a22d4126824b067e12cc22888a3082a02fa06fc05711360aec44f91cf041a228c19b88a0817f0584457406f817e05b403740bf80ae22aa037c1cd00ae225c1a588a080af015c0e68341069a253a02bc1cd069a0d5400d85bb11d1006e02b80df00de17bc00f85dd07ee00341fc83fb07fa006c07184ad05f6041435580bf022a13e42c3899713161a348d4847b01fe13fc0878f1a822b038c0378105017e))) (q (q (ReplayFast.packedGroup 6 0x409a16cc54717262b92166cdd50c0a35f2157c05f08850ab66ee8388854f072c0b14127830a0ba4769410382060d343b083a9024d018633388b080bb018402e805084a31d74961913f0ddd057e184815e846f11d423986470aa905060658140846b05641c6838b01ce376c27c423386722b6c068834315b9000e00182d881ef000c07b4231800619e20cbc003032d08b60018512840f000c19341ff80060b320fbc0031a7904ee001813a83c3000c62741d580060ab20e9c0030cf906ee0018c5e8373000c64141b5800634920d7c0030dd5069e001867e8303000c3e64163800635620a0c003046503be00180ee81d3000c80f40558006015206dc0030df5022e00191b08107000c43b4081800607fa038c0030ea5014600181ba80870cd46b08af3169d009e001867d09e5000e02180030912009a001cded0006336c0218c931a05000e0648002809707f415340439b8e33146ec4035a25a108a016c4f50775009e0168cda8007330465980271a3a000c700402d8b5a16c423d86308007000c6d382490c4e17ec2964027a58206e40d380ce8007094400180270b9a34ba013cd69000600b464482350006382467f802700e216bc2d68e051b12371c2fe8c9b06623802016c25100064a2c659400380e236240168cff01d2000c06d8dfd030207b46e2402d804e38141848d1c804f010c68e82510006036c6fe872500a238046d38bdf0cf60cb4025802d0b3636cc3e782af188a00d436984f5010232a464f85f9046e009a040ce01047a0cda028c0711b11012e021800301b637f439280710872014428d860900961acc33d8d0a80a3010c1288d1d1b8e1f3c0418e008087380402880810086371c041c44b1965010e0218dc680a301446e380818006036c6fe872500e2146c30486b30cf63622028ce0107fe010c21c8dc90631010e5ef8e010462010c0f0802d01b637f46d98df309fe0c5c342404385f2000a016c00301b637f42cd8cfe804f05042034003804e000c06d8dfd0086147c6d8802d1a39010e03880db1bfa010c0288d1f19fe362448d8cda80a30c0c6d8404380063472016c30319fd009e7028db100060c1468e400380e2036c6fe8003004e36cc66b8d90804f000c128807101b637f40138d911b0a1f3c6518e0117be00b465b8d7a805b08f46d38e0900e2020c67640278e8606bc013838d0006022c6448db5005a058c7008e09008637e46a88cb91b9e46fc1fa80e103aa020402891ff07dd058e945825081171d0c0d78027071a000c02192c119c5010e12880db1bfa19ec3058ce505ba00240fb835d0e42464a013cdb1000636d40138042810717e427f844b084a0fba013c1b904a2069c3e78027019d010e013826504a21d446718043251632e2021c163005a020c6fc80e107ea0944028804304a634cc6b881d3052a360a021cae90906373a001cdb5060e081c66580271a7607540014027808609443a681b9225647cc2ec8253056e18ca001c5ad0b5e38240da8c9b1b6a0c1c1038ccb1b5a038433783f51c0217dc6d382ed0f4a08b4652802700a2000c0458d071b5508b62d685af04a238240da8c9b1b6a0c1c6d685010cde0fd4700825915d2482c6d285d7045a33c46d442078b5a16bc1288e09036a326c6da83071b5a038433783f51c0217dc6d3802d040e34ec0ea808105da1e8c3b9805125163292176c5ad0b6218ec18a42079b6a0c1c1038c891b49081e6da830708f2120c6d541b580e235dc1838cec80e301c417882ef05da06d46828e091a4d06d606d8dfd0b5616b46da8cff1a3e147c6138cbe80e301c40dc81b5034e06bc1038c3084a301c4179420784a20b1c103928b04a20b1c0da874905ee2f7c0fd833306be094406d8dfd1b663804114832d19660cde19b85f91b8d0cde6e383319b4e112c21284ed07dd0cb606d8cb71bf90bde70082f7197248841298d331ae2181c8c88ce3065a32246e7432d96ae120c3a842f981b637f439285ab0b5a060c2ce42519b62094467f429d800a1752128c0db1bfa166c12882f51c0909467048d1c82630014111407184a238047048db506020a745ef8d2f07e2351c0da87491912373c21e851510121e1c03891cd1212224a038c335026201c465c429d866a1d240da81fb06621cec374833a84a309441968d1d05f20cd406d8dfd053a1c946d8429d81b637f414e851f19fd0cb617e8d1c853b1cec3a486e906a1094670282ff1a3901c6128802700e2346414e41319b4234140988cb8806b0cb401a802b19310cb667a802719510c666128dd6862f336c68e82931ad10b4e0e486b905a50c5662c8daa85e706e40da81a7035e30c214ec04f1a8d081e6c482f31a39014602780511a8d036e06d85b10b5a081c2388de281b70c54240848508fa380418b8ccf1b7e036c9608d1281b735740648ca9049e369c2fd802901b634fc3e181791b72014441740db80520a1441f80db0f520a746a343179baa331466a43158e9a1cec4434207840e21c43208de2840f19046f1848519b63314103429d8fb6363a103c4811c0206e432191f70bc217a42f6822b0c7234fc6ae84c703aa12041f98da70b5616bc2d8842f1b7203246548445049e0c5414e82071b9e17dc8b0885d0f4e19bc3388dc319ae35ea18acbd70aea2f6a189c57510dd0c46086811d03f63b9c09f41bf99a606fa186cf9b09be) (ReplayFast.packedGroup 6 0x5bc102802b07490e9e6078c2f061630aa1d2c16f101a4b7c698439d84be0834131836304220a6c08a83db18e6190c25c80331a02476c1cd837308bd0e6e32e829b022a0f6c3278080870f30f4632923b14750e1630283c687031db4261866886f72abc8774377898e118a1b8c00308650dbe1e083cb0e3e0bdc27543518d9a1b240e8434b854243321a4c2b519750d0636f86e100e10cee361807085270cec1498bb086773d8c7b5843d1ec90ace62e82931f423e1421e8f8c852b0a6c08a825706c60acc36686c90c860742144c2ff19410a1e00b812c83033a8c1498f6c820f041c73882891e7905ee39383ca82eb3d9c1428fe081c31c8c65d402d830205ec0ba802c812b0dec04b8d72807b181c542865080030004910803d06760004303912b000e0a94070833b007a0004303912b000e0a9414382951cf900f619d80010c0e44ac003803d012a0984108865d003a484405b80d31dfa35cc168866701d10256000825307b6181c89580090cba223489e8643012a06ac328814b8eca052c0d7433ba5820002196c349148506a60d281b701ad04ee0d4815502750c5e0f1823901390c2615d8a1b17820d04512427386960aec13942e5824a018a15fc01d02aa0e3215cc02b0bf24b7a139cd2d147508fe12586e4846b065c116865084073bf472c414b86de46b2070c0e11fd104de0fd804d034e0ca40cb81d081c30a24753404583f6013402881e50375006e112825b03ca0142000c351239e0c5c00d80c900023de418b835100360114000865d1b7a199c2568dd507b6007405b920710462a1406581790982023c13a803322fa038412083b481c319741ed801d0462193c0d786ff0c3e1ca416882350ab6069c0d98c1d150e307c09b8c0a80370c5c1a8801b0406481a00dc045062e375400083510cba36f411f82b91c3e3dbc7ba8f7d005617e412782e51ee22e3c3989139029609e48af848702820afc2a08f7b0c06010496d8f7f1da63ddc284801b01c2201413942b98002011418b8dd5047e06b41a8423fa5c208fc710844d1f0d08fe22384491c4d08c611882b9153908c61d783ad155901162638351062e08c411f80450cba36f415f42c3808a19746de8037057f3c4c0554291835e1ed42cb423f898e08fa047c0cb011d090605b83db015205345dd81630432017409282be847f118c118c31706a2473c90380c90407031c100c65d1b7a00e405e83db04ea08c40a880ed18b60e2a0f7c44525bd06b690b83b4830b394c1d683af14b5050690b8650811f01040a0808f00b900b6096805080030c5c1a88001006e00b48e741598c06229a01bc4c71ba900b6148802d212500ce30180f70ca100b61488317000203241b8829106760c5c048800101920904333827506a2197432183db003a00cc32880f7035e1bfc394861f03a2069c0748bbb02b202ac41180410b32061401640338c06193c148833b062e024400084ad04ea0a4c1a88823098e00cc09e8381029a05640558041030a1cbc60f8af7150d00ce18b80010196131c1a888230c06193c2ed833b055612b413a83db00ba01440a08033040e3bea019c2910716061401986ed183e308c60583e1230d00ce1c581850e0a1cbc60f8c85181500061a891cf06a21974334921706760c5c04882750c860a441ed801d05560db432885f50c061814101823f0eea00cc7259095214e42dc014803722be150424390b525b642b427e866f080e367c4008001035900de853909508f64282019d2170c86194430283db04ea197433482ab003a0db411f87750122080c30185f5053600dc8488e45212e00a4172908d065a125406b81cb015601047818967061233a401981ef19621ec43d787ad0002174441388570fa6327425b869b26020b0a01bd2170c86194430283db04ea197433482ab003a0db411f87750122080c30185db0bea1cd414d803706ee117405a80d704020e2a1bbc037242e190c328860507b609d432e8669055600741b6823f0eea024410186030bb617d439a829b06ee457c0ac838b08c6035c100c1cb015602bc02089670776101c404880304021f54898826305860b842188b0687070c241dd4377a2720cb62318b8e847f024400e803900b202ac063826b03fe446c15f8162840708a411f8243048241cc01c80590406446c05540f78c9e1d9407b871706590dce302865086e3392422590b08103092c040436f863e0bda1b6c5d70bc2178c006854e85730ee4633427b857209ea1a8c36f050e0d441b687c31e790dbe1a88f7886db14641a8c3170f860cee148833a869f0c74973404f809e184c6c540ff8072016407f427b96862bc207fc6330122178407f827a86972f1c50f835917b10d0e709838c867b1da4929866886770a147f443398ed2465c2dd83378116089a198c7690dfe193c12580710cb20932196c08b03a10c9e3c186e70c06092a18cc6030ca10b560b180aa81ff0074010822702a20b5407f4317a60e2a0a180c0fd14c90bf617e83011ea10c5650189ff1412282c3b78a0e860f3d24746829720350c0e0d281b701a90afe076812c806717fc0198c9685730afc15c8bc885f3155c80642f7834e0b7a179cb9f17062e345958ba700de2d52178c18b0a9a16a42bc8c1885df2d0452f8b31167a082c55942d397022e0c5be8b6905a62dfa176c1b51fb10ba6743902908fe)) (q (ReplayFast.packedGroup 6 0x74e0e98667002a072c06a80b3054a00dc92d810683a702140b681cb09d200dc19c80ad0cd233ac72a8aa3047601dc0628073002a074c4b481e9044e0c2430392fc861319441e386410139074e01b8339015a19a406281cb154608ec0288073002a00040e982bb820e088c1528071002e04b4192832b04b9074e0e58aa3047601446758077008e181c0c38651078e08d42f48641013a079436841a3814e2a8c135402b902200dc033816d002a00041c884a1247e00ac0d184a90c4a127c15d837b0695068e55783cd03460aec2c08aa4805714dc184833b03a600ac2bc8a3c86974c245df433b80020e4418481d3005647d44238859146228dc63b4339806e00043b48339019219a418cc657219a1c8c18c4339806e01dc0fc83390ed205b401b80010e46193c32686e3081a122c12582b302290ce60008015006e01cc1e581cb07860f5c2dd87690672088c1528017016603540b18665067604b219cc03700ee07e4083432984ba1e0c3a5833883f309640fc4115822a0aec4cc431f8ed201cc0db410b82da005408541878476061a14fd1e30dca1b1411342238c92088a049c03901260a7c09280ef0a7503b607682f684f71c1493c416d800205b413d8723098e1e1213dc16d098e1da40b8416d815a00040b6871f110d07560ea80aa82db0c7c056803700f6224c03c8015000206542638ad713e20e04709866908061cf40b688b107960f0c0e58163016608e41528105038105b600a87c3006e030406380e51c0e09ec510889300ce00041c88ceb061a45fc1238051023204fc56584b102da352436a8df4863f00dc03d83688527195c1a54287801e0a1a13ec095148a088c028832500e1000e00184350d8e08aa0ddcceb0c7e1944303825f03760dfc93a870684470df413e41a398fa0aec5f7403785260054000803701a63bf43f481a51c9a199c05982a50446181c1de81a303ea44ac3288235001218fc119c629063e0bda111c015052600dc72680b302eb0a9408340378526072c05c8001013e029c96080a902ee05f41948175098e00dc03f839d002a065497682e50cbd05d614981cb017200040c18177035215cc17680d7065247f405480150f864b040ca827b08060db411c8223045e05d43b287230c9e193433490cd0a9d05d6709800102e20f0c3b4810506c208cc2588174865300041498177015200543e192c1014e072c12f826303b607ec026805d00420ca4061839d008a291c1e28cea865307ec02681db002a0004709836d03760ca408283c282e305c4334429387a20f4c06987e9098e13042648667002a00041c883cb07820654976827b08061c9c391871b0c9e19340d781f504960d441b083b30466075c90e837905262b720b8c17125c90f4e00083d107960f040ca87650e36193c32683d71fb20f4c141819b0a9d06de1b8853d086506960d281b7019d0f4e00a84c70982199c9768dd506e2197a1e8c3d11dfa000400a87e907a60764023860701d644ac0038009054a0f2c1e0836f0c9a0d440d743d387a2034c33387e904be098c0fd804d03b600041e5871b0c9e1934194808b01020d8a1e8cfd9002a0004960825f04c607ec02683cb0eca1c6c1948336879f098c13086071a810f365578a7f0b022fba0adc39d03aa056a1e2c1fb009a1c6c38f917f077d0ca61e28000863f0ca418f8260878b1c6c38f83a4877f022c0dd43bd8e4e068a1d2c1fb009a0c8c1ae80ad00e10e7606580c300a10cb667b8efd1c9a072c52285e10375005600a92068537197414d811507b619343b2864f0e360a761a88070803702a400d429586be494a0c0c7630371005600083bd0e361c7c3218015030235cc00782948303005400083bd0e3e1c6c32781f50536045432183db0cba01c41a8839d06d20ecc90b8723012a0de41df839d053604541ed865d00e20d44514801506d206041e64293878a294a0c0c39d002a07d41ed865d00e202dc8e784c702f20adc045832d000a3f6414e8c47052606047068b050d220e921e6c00107222b744f98adb01a2473c0fd810c878b028c2bb869483db02bc0f642b7853604541ed8071056e0d4430f822482cf15dc0b343bd8002025400a83c3079609dc1be8ceb074d0ece123808315e50e9e32e829b022a0f6c05b81cb239e014402e822503ca0cac054806100e10e7632e829b022a0f6c3b4824b00e10a5614d811507b6197432782950ced0cb68da80cd0656014214ac07101160d44112420f947631946318c670f1631820d1c1a30356337a00ac015240d045e39f8c510c7e1c0c0e84015841e193c00a8d0f0002083c14d81150eca193c321865d07b61c6c038824b002a0a5404a8727242e032422c825d0422045c11542ab8d1e4bfa136c83d0d960742107c0b7000200541e1827902ca473c10888670ca2180c373929683a728fc63f402d8e6e1da44304015802a000401687650c0e190c14d81150cba0f6c38d807104960d44393809519124b041b1826104220aac168811783a6045c136848c805b005430383c6805731041968c7a802b097c106821104c60054321839b06c500561ed80010786097c10682ab0cba098c1be827704f20de41e5839d066a083c114829b022a0d8c6398769068234043718373095a1e7412585f5005a39348a2829b022a0f6c1c888231c9a072c054817d004203bc21483a7002a) (ReplayFast.packedGroup 6 0x493c02886ff0256018c54d83b52039006606280cd01920c9400c40eba5920452051c3630023003c064825d0022083404aca29005700048008e83052e3cfa008c00f019209740fd804d098201ec5c286670cca01cc00e80110056065c01980e704ba07ec02680c5019a000492782071ea62a3c068402b83f6013406280cd01920cac00cc0510276039a00ac64d0c9e079c14e401183f601340008227066e175c30f8ceb0dfa08d462c8bbc801f00440158d990056004400a87690002131c2608869001e0d7412991cf008e181c33292c101d6015c89580070012006415282f71bbd003e0ec876904c207ec02686070cca015c03881b904962a1400740578e3618fc328400f84c21da4089800f042e0a9412681068057004400a807703f1004600a87690022015c131825f06ba07ec026802b016a15cc8f88e13005b0bb419b402b802a015c12f81fb009a076c131835d066a004404f8769072208a400084c70982030c06586651baa2e3c016865f04ca02543218189011e049414c839d006601c45a987c50232224435b802b0fca0c6c5fb4057802a004403d80c9005e32ac6ea800102f6014a008c0150ed2028c903811500ae1b5c77e826304be1fa41ae8113002206d41b74057802a015c18c8bdc80af01cc03d80a3022a481c00a87690002130433280cd170a031418f832906ba095c02b801907862a8c1e5816301da045c15640198e461c9c326817300320b2c5de40e1832e00ca051c015014622c45ee814f0e8e072c07083ca8147190c96481dd002a028c131825f06ba00cc0b983cb02ef393c19641738ed2193c03040a38cca025496480150ed201cc06680c500a2028c1ae8257239e088c1528071002e1b0c09640a3802a190c0ee8326808b0ad4866402d83f601349038667005a1c6c0dd402d83f6013419b87bd077d005605192c1002a028c016920704c6097c0ed81fb009a011405a85731c260bb40f187650e46193c0f4866902260c741c783c1014e02a40b9841108c605da0f1c1fb009a0bb46758227063a377a0bbc0a31baa00043b287270cd2196c6558052808b005412f81db014600b49038001098e130406180cb1baa32ac0bb8ceb008a0f2a0bbc727153d011605381770152011200ac0a3258201dc051917f00f603246ea80c1018e01cc04f800102f60814334873d0eca33ac55183cb014e09ac0f192d9002a381c11b8a9e840b0324102417b830605ea102c65b195600046ea9047205611ec81f410799d6481c1e740a3840a06940698667020e181c3f484c7008e21a40518651032e18fc77e802d2256002411940a39dfa00043918727180a141c2958ba31556028c7474205a4b6041a0f4c7650c9e0a0a0b2c2cd02c9074e0ff83ca82cb2e3c24f86250a8e0d6464384b1190104560008d3518ae330a089c1fb009a089c29e8336820f00b4073c0010225027603b8073047602740f4402d8722000413292c9012a00b404f87c303120a648e7820d0f8a1f243e387e5109a1fe40738107239e0cd416181fb016e0e44000811501ae2b940de83e508c60e1a08ac65d104602dc25684c70cce0e740bc80710232197c63a8a351892479c6254107805a039c960826281cf1f0c05b827501224b240ee800100f601dc06380c903c637548ae80ef2502457c029402d81ce00b40b780d30cce1fa432192c903ba088c52280711c9a0d8c1e5864f06a100b6073864304ae473c988810711620d8c0168477066500d601a9160820f190c96486670cca033413e836281cf000408380d304c6131c260860710d2039c2978bbc820f041c05b8115242e042c06a4115820e473c12a80b702ca1974411807700f6190c04a92c903ba00042568667188e05e4066803300a228a40768f3f20263fec5d782f5022a28ba083c073020e05d692d825c820f190c98882232592041c4588175036f089c22b833682eb13bc197410784464b243338665019a0cdc038832b020d05be05b816506c505b604b916e824b0de416e85e9198d04560688c1f02462fda085c1cb0795028603a9236812707941b24037a51e02d2015cd31040a05bc38080a0802b0a8c03f80ee800300040498037007205b4015923322ba03248fe802b006e224c049816d1baa00543e180e50de1041e1528095259202cc0284093805600dc449816d002a48cc0ba406184961b8a001c765000601c2015c339015a00dc01580c90cd21d9439e80c1018e01dc000917f00a204641e5816d067202b401b802b019200543e18dd5036e000433487370e7a1d940498061022a042c3aa80c1018e48b403b807300ce0e44053818302fa07fc0f1827301de3d64292820e812701cc06080c7154633ac96c8e5501260b02030cde703d60a147f6402b806e01dc0b6802b188e06dc0008727002a041c04d848c805706dc09287370e6a00040e980610556199c6f78755245a0ce401b8015020e026c3219311058200aa155c12500021cdc03086670eaa48b419c8037002a06dc083809b0c864c44160881102da00dc61d8015020e026c033800107220b34159810b04e619ac4d88f59093d06de92d8036824b00040e983c907ae48b419c80ad006e01dc039816d002a19a406680c50982311c55181b702aa014492d82b3057604941848603020e026c111923f00e2167429a852305550aee19c80ad006e01cc00a82bb0001)))) (q (q (q (ReplayFast.packedGroup 6 0x40142fd803481b3008c03f80ab08aa381c65580c900021c9c0c990468157008c055865b1956031c064803701821d3c32c807f00ea384c00080d902a210dc91681a3247e167454f41518046032422d807e81b3000439380528157008c03f80750192030401c8007000219a439e87651546074c1a383672012400c23d8487200e0594807407f819200dc0638007059a01fa011c0230cca19740038b7b0e8e00040a888b1000e1b6a011c0eb000e02ac27788b10cd21d945518ceb004601d403c816d01b21b6c083c107245d0366003834706ce00c2011c0ab059a19a43b28ceb154622c42778007000248cc0b685f50c0605f418781250db6008c01d922f16a6481c6b9836b06f240ac8238063080e200406c8d95091239941678e8082fb001c0be416d99d619441e38a85245e062a055c0cd018a199c26380eb000e48cc05585d70bb2069c073816d054a2cfc02891cf065601c20d3c4c7000e48cc0bec347236a473c152817c81571304263800724660b2c5c280010156069a0bec36503ad02ae3938bbc80ff00e404f923318f202ac02a817d00fd069e1e380e6832740fc23e905083171b6c0e041898796029c0548092829b08c40a68048809f08f402741259a6e04920c1c1f503e6175c098417785fe0eea0b9cf13061905960c1920082a30d9c1a3900c824b48cc0f286da820f02dc0e940e995de2a04581404b88ce012a05ecae313fa0d4c58a4097848a06fc0458220811f408471a844b20290096012818a810302440ee80c30196131c2608179010209fc00285e1086500ae7a090211c6a09240154011812e0a0413f81510cba02f2003c00725820042012c3ad07720e8462940078022001c92d80d2800f00443039191004a131c008886900022e8c003400f84ea190c3e180910ca2147412091ce800f004430386650cce0094263800f024a3bf4003912b008e0ed417391a71529001e77e80110c0e0494007801d008e44ac1018007152a0a9407480b7239e0844168408d842a0052040c091255e0b9416a40498092319c1d18c4c80930ebc1ca8c54804b496c00840198a160b040e592008023003c114801100320094131825f06ba07ec0268049010202d42b98bdd18e60bb46704081800200ac0fd804d0ed2007426386650196375432f8081076a190c13a87c3012209040834049a5ce05e46394025803200440078001004a097c092808f098e02d47098165058646243e1838d08c20d3c973808d245a188400e91db181a45241158c070a1e012482881b31b460bc2097c001051638bc7ee8fd1060a04ba0b2c08f098e0044231408f824a004412f81fb009a006400782290002375404780b51c262b940a5838d152a02040e5862100bd02060008080829706b43e1408f80323754092801104be003c114800109822e3c32f808f01032bac040828b0295023e00880191baa097c2608b8f0cbe199c06580c30cca132409281fb009a027c007801d0c8609d43e18091011e00cc1da82410422193c00e800103ce08ac39481a701d2156c0d9813d1816307c5db8a868297000432f8aeb03263f4471785fb25bd049600780a380024072046c2a90581019603280011c6a40840fd804d003a37545c790150cb6130416080b9011a112c70986410396000c32880ab0c060104811896707063baa040ce191e8a0ae47a1402b9e82408471a90170bf600a40f740258022098a00cc011001e0074114800101a6069405184c709821994333864304be2e3c012802b02ee0064083865f0c0a0dcc6238081000e08441524107952a0ed437f864f01160202015c4c1098e2e3c3338665001e007410a801506e6197c1da40259e823a1481090171c6a17ec01281ee8023003c00e800100f6004401580c9005e2f746ea8cab0e8e196431e82d902760d241da402b80221da4039807b001e028c075864300560d7412b91cf148a026c152924f002e025c0838bdd1c261d1c1c582df0cf61b8a083c4530ed2007400080cd0cca2e14028814b025a33ac361826f05222ef2015c00f002201cc00e825d00562f7463988b105c6338465686030cf60032015c01104ba003c01580a30c8603ac3b486d300e601ec00e8229000213045c2803306522e3c8f1839b020e41641da81251e9e3d1421e8f42824b000414b8e931d0e328474441079e82408480a90230512405a008c07700e601ec007801d0002004408380c11c2637540928257239e1f0c57582bf06c60f640ff92010276044c54a84471f9e0a2c7a1414f8182031c70382c125b2068c9004125820e01ec0088dd51c260304063807700e6003c00e800104ba07ec02680ff057e04940ff920105822e3c2a38a950277406c80a847b2031049690381fb009a384c0db40ff840203fa08bc0011a6a0a2c684411580023cfc1458fca822700047a4828b1fa9041e008807700e601ec007801d00020c0c6f780a30c860064709810704ae473c04d924f148a0b041c581ff05ae07a480e8231021300041668ceb1caa151a083c00f0022041c05180190c8601ec000802b04ba083404d8a450582114c0b2410780020c1a00cc3630031028e0008b5901460a5c1478f3481470004084409580023a3c14b8f4a80c7414c223902a8033003c04a4011801e007426080c90cca199c0088257239e03ac051801900e2039c03d8b85018a033400e80010276) (ReplayFast.packedGroup 6 0x2d8a0bbca7107622ea2011c391167a0e4c5b1818f106e008a048cb7f163e2d1c5bc907103fa02420b6c4b50aea2e0a0b5c4b11715059604c8b7f14ce15dc5b6415b821603ac1aa80be829b27fc5098a0b14221d840e48a6d0abe212a06cc0d91425052e04c8b7f06262e0a097ca131412282c25980be822f284c0898d52822b12c450541138aea285a087cb3d075229ba085d329174d04263af875b175103fe50289e881e312c42ba8b8c81d7285c1d889e881b307243b08a0f13fe28240808a0a818f0eac1d48a72817b41c405f87f70f2602f42598a0b242a2e1a05eca09242a2df2057cd210665028e56289ef242a2b0204ccb6906aa282204acb75171648745d2404b80962e942ba8ba881270bbc0684091a2e230e2047cb3116824c0452f408194122e0c5bf814514cd019607c828c80b7016c5ba83551429016e1ab835b140d012e5ba91af174901265b98a6f174a02f45b1403796d2449c5bf4025a1de2dd45988b7716d612cc0c84023964e2b145a88b8900962e8200dcb691aa62dfa007ca0700da2ae2005c2a10811001e1758b508003000400392208003028c01b80230036193c3268765012a002c00e8007004a130426486650196030c6558001240e331c00786ff000a0ada000c6651baa193c3268765003a00043e18aeb022e016c024822f178a00cc0978f431e8e019430f823509023d32032c765002a088202dc00100b60a2c7e7844b1c5d016e7a1844b1c31013e06580af02b501265778b03072a1d8406c8aec804b028c04a80371baa008c00d8765000219a4572814b0cb6009408940378046131c2b98095003606a405a82ed0c9e1d94005801d0cd20a0c32d8463231211845e987e08047006c04a80c90132008c01b81131baa1d94334865b004b32ac0124037812a008c6ea8099018d008e04c80a3022e01d404a80c9018200e400d864f0eca002c00e800700020a0c7098ef9006e46240cd86a300460da40ff8115151a2a6201bc0070016006c326864f013201d40518765012a0324334801d0506481c0b2865b08b61f840cd842d00450096000802505163d0c23d8f46804b3f3c23d8fd280470d1c1b3811480370254005801d000e01240118dd5004a4b243e18091016e473c027803701960204675865f0462053402e801a809f473c04a800b00023d0471a9021005609240324025812a008c6ea80490016001c00092071746000457583b5004900de04a80231baa01240008ae50769009604780288047012404a800b003a001c0008439098e384c05a80250c861f0c6638271016e473c78982c3071611743109179100e0b2401b8023030900de7a09015200200dc81140258092131c0d48573016a384c21c8095001600740038001240e2bac1c68029004a072c05380a9036a33ac05c802108c213bc21b84630c0a138c20840299e8238d401585fb00522f140278faa809302640758117012a024c6ea80c91c2600e4005800119d63be402481090a8e016c0a740eb812a02640498dd5018f002c0008aeb240e03247098039000e406c80a8447018e01640b240c780023f345538acd04ce3be45764099812a0324063800b0f8603fc8e7409380ea0254064920702ca028c04a80c91c2600e400580931df20092049c0a3022e01d404a80c909de030406380390016007400380a70132096c4038051001a024c1a38114812b025405140df871609dc10c40a38016028a04cc0a70152026206cc001186a2f0c52a816b160102661ec81e500420144078833280bf1904165805f050e014204bd22d0b39017e0a98098806b35e401a8e6a8017037c06c880719d62a8c00587690722001c000810b01d6130426384c90cca030c6ea810f17461b9c8cb82c90372025c02f410f81d6002c332810f00af180c65e8056821f1da4003810f0dc5042e06f80d9100e2a8c00580c9001903ae00580d901d3201c551800d8ed20032073c2df1bbd037e06c810b01ce033c05980b701bd015e02b834081cf0364005876901ce201c551800d89de314400640e781b2002c3b480eb01ce007e0cb801e81cf001c263923300161da439f86c50106473c06fc2a501cd0366391800b000e037a05ec75f12fd017e57e80e88047010c719400b817a008c00584c902da002c3b684c5017a002c26481cf104647f43938ceb100e2a8c3b683d90046001c00080d315ca02e41418f9b00be32ac301822f15fe2c145838adf1d89002e05e802301b2002c263816d87b2001c06984ef016a15cc16182ed0db605960038b5b061a115c334400b81b2181402b80bd004637543f48605081a002c6ea83d9059a199c03883510c86039a06cc02306ee0364011800702a3010c71140d9817a008c0038391000205440b28ae501b105960038391000212b45d180e882a3001c1ec83910eca1934327871b0536054427780d3016a15cc33482ed16b61b6a0a8c3d9000e000425684c10cca03a4038865f16420d4206ccaef160e2c0c2ba91ae817b001c1b38007068e000480640ab929207ac85d844121a9000e327864d000607840e8807f8d96188a01bc2ff01a200dc05e819902ed00de1ad8357145900d66bc8b708047008c06480370182031c01c8007000201fc21c8075015611543028e07195603645518ceb070a194490385e9061a0a0c39e805103a606241a3824720123ea48088f3f200e)) (q (ReplayFast.packedGroup 6 0xdc407d803f0a8d006e000800711c61da45e68669158a19641498abf24461e4c424814680272e045bf8bd5170500460858b72801f092c030871700e1001e114801f0026001c32e801b03060542003c00f0072030c065801b03b6004c0088765000e0f64114864f23e6193400a8351008638cc045821d035e0c8437e8087009d00e600986d70072003c260801b171e076c26484ad00221d9400383d904520004327864d002a0d4411a808b043a06bc38d80a10132197c574803c8037004c025400fa45a08a400980d30022006c8f9800101f6197432c80390eca28e4186800e8073004411484c70026034c909865d0cb20c3403c4013803e001c11480130072016c3a3865d16f6033c114805b0cba024a02dc0130192006e9098010802708a400080130cba03ec5bd806c8027006c260801f0452001c008805b015608a402c91fb002648cc1ec864f0c9a0b2c1a8822d091902ae00d84c1003e08a4003801100b6004c91980a78eca0f643278015170a193416583510c4608b40728bbc8037007c114800700221d94458801a80b7131c45884c70eca006e0558668802348b4008866501be007c0538001002203ec32c805b01a608a4000803b1baa08bc572817317062dfc00d857914cd037e11480110cba2dec3c640cf86d221ea055c36901c5029e008865d098e029c06985730cb2007c0038229061a1d1c11486da814f004432e822901272dec03cc4c70219008605380a9004101d680d8fe721363ef47ba90a90fae3c12031d20d167900f65928075049e090c712401180c6007c0088229000233ac03c803d026207ca03cc05b0452388a03ac2290cbe2c9472e8ae92639018e008804b845e08a4910403ba3e6034a011c57516ed004600887bb0452131c009801f018a00046758807245e0b4402d930a802333ac008401796ee051453240118002007c02d82291126384c6368007002248cc00b87bb245e34dc90380b7150a00fc01d8039050203546f7838b03960c745198093004602040728918802f001c277801f000231b40e680110452049401c88b10db648bc9198def1c260e9c01f8391002e381c41b80ab019d005e072804b208e018c5b48a0917062dfc2658a66802307347098007045201e4086922f240e2a14008807501be09d4114922f240e001c7098079150a004406f801f0282176c45884ef1ae6005c1b4854480eb01e403a83d9020d043600f822906d206b204cc099006f2a5401b40cf813200da011d05920020bf4775401f800e007c36280230cca060438b8cba8143072c00e808701864472043c0cf00a202a412d400b80164332041c3cb054e0f0a00fc01f000d00ce675922e803f1b143b483d9003d003e41b8fac800f00cc0038001010602b40438c6d0452281c5a28b6916ea2dcc007862b04a1021e0198083015a001c1148001098e0e043348b73140e2d141b38b750eaa1d940e381b316ee05fc050884902362992041c22900660d1c0c7406d84521b747d79053112608f471d40338346132426384ad000e08a40008a07168a2da45b98345023a003c40d914b0f1e1cac3f1831b03f607f48e78b1c80471da427786690dc6195c32c8603039a0ad43284007804600cc26384c9095a08a41b380070eca00040c9806d057a04343279207239e020c0fa8e32810748cc04186ff1ae501b605f9011174a18ac5bf40338452008c1b380070eca08a490b861b0359008e04381170992131c25680070eca08a40008023057a0654086864f0c9a0f6c8e78033047d008e04381170992131c26084ad000e00040c982291aaa04bc05f892116a22dfc08e806d0386043c0be8023186a09e4198410d8326052c3b08b26812320dc80440078002064c048815b0212059425684c1098e132429b810d000e16f4893884901d605dc0bf8a6109962d520b2d22d0452056c1b380910002064c0868165032a062411481a7239d062615e82290311069e01e8e3306da46d20c4ca211652082c52e41658002056c114836703264032086c15b01220004085810c82b702440008193022e12b426084c70992001c0ad8087239e08a4675803d236a38ca0adc2bd032608a4510875b0295001e0c9812f02ca056c05f806d000d05b6000866901f6069a08bc229022e021c000819302d9045e3b491f10c3502469168229039606d40cc8091000204240c988370312045a0dac22901220d9c0008193098e02840b641b3898e06b611482470c0e29a20b6c229006229a417c40a1898e072c05080bb043d0246916816d0002064c1148091095a131c08b83df03130af40a580bb99d602ea0a5cb27163227fc58f806d236502ee0e59207016e473c05d8f8f02c635ca08bc193022e02fc0a581c516a22e9c036811d23dd02463b481cb0002064c11481890332000433491f101f602440d3c2cd05b106662748e07041202e20c8c76901f619a20b6d22d033208a400081930396043489390ef095a05b4050818f032a06448e7836d0449066691680010326068c25684c7224e066401b41a384520d7c19e419994262d445d3806d023a4ae20b6c0010326449c0b690ee83270d5419f8a02832308a42ba8a20831f08a41b3900c821b00045098ba516a204340fd81fd239e2c9a089c113022a32120c4c2290311062e5048113096a32120c4c769098e0a54334418588262f3a0becb3d0726) (ReplayFast.packedGroup 6 0x1b200bd12700460092008c007000227bc5648ab3002212b42648ac5243e2ae2008c0070002072c05c8abd11c6473c06985731c2613bc06b80a90f8632ac1998239058e041407a8ab704d20e7c561812108560dd2005c3630016000c1af825f03b236643b286650c9e1934029400da582011c101400b8016131c0018001000e0cd48e784ad09821324006825f0022005c1b14037818e41b45bb401787961da426388690992130425683350002181c96086512256069477e86430c7e065c002838d0fde197c01b4011a39e000c00584ad0982131c2648001000e0cd4006825f03b2201c67586072582011c0e8912b0406190c31f800901cd003655888e111ca27bc55a8ac9158a2af455d83d5023a1d642d181c723ca02c403785751a9207c442288471582129c034806b103a1de440c843f14da49cc09e80dd1586119404485a70f1200340ae8143247e1c1455b400d814a124a005c003239e001c00080d3016a384c04f87c3001606f40e781cb07960e340068ac915722b145278ab70eb6497a005c00301a6002c006d2c104bd002e06980070002238c1b287690cd2196400582931179002e0d480d3000e000455d8dd5055d000e8e783350002000c0de819f0342073c06681cb09de002c025833303be00343b2864f0c9a07a433483690a9e0b5c32d807b106e0b3416c8036801b019c19a8001009e00d40068011002d00d65b98ba500da2e9a008c1090c1a01b4367400b80ce0cd4000800b0eca193c334835f01f6196c03b807b106e103416c8042801b281c50b930113d1002e03383350002002c12c807b001a00d40288011106e0b0404d83cb068501465038a1301d6062a01ac03f00a2004425a803480a3281c50980ff031500361668335000206440178bdd05b220dc021400b9546201c00683668007019c8e783350002002c1ec8055095a130426384c901920314030807906ba01cc001806512422dcc5d28b7f17122cf40e2875f26062f945cd8a6f025608ec028406580ee01cc1ec8067000201943ae918d1c360464028807d120a2cc411d830080fb019c8c681190eca02fc50e80ad0722193c326801d06a205540574065924a2e045ba80d1012a1d845f283911c36019453840038eca0f6444c8a0701b200f4097812b0dfa02b400140798192132426384c1000e00044718abd24662b1405380fb008a2ae2030c3d900ce0cd4003800100c20d7402d805f125e01d44908b73167a2e9c5f283ab14de04fc11d811900a101d602f892f00b601dc0398067231a386c08c80f900a2020c00e828d02aa054c027808116ce2abc0124061866a2ac44f78ac9157a2b143ac80b10caa35240e38575023e360497b8ac080ab002c1ec8067066a0004277804b00aa1d9406d864f0cd2153c32c865b06d201cc03b807b086610342a3890b16d2018442f406d87561a5a030ce1307b219a4141837101f62f4405e405f97022dd40688ba90756025202dca091416281c5008a171672284a02ac00b00960cd4000805504b201cc03b807b0072016c8fe876d0ab605b45048b8116d22ccc4428b8280b733ac21982cd100e301c2778e13000220dc02b805f00b604244978b7480bf2e945bf8b3d11062e9a02dcaa300ce473c0008e1b229603e408c811f0666016c0d580b3018208e415282cb020a03d41e1816100ea39645b78a8b16bd016e1ec80d503fe075202bca071402285c50983ab022500e601c84e880ab0da4025c067066a001c000835d11c6009c0cd81e8808b12c405f4027800e00043b4866901f62acc55c8ac90002001c4f78f970fea21643fb87930eb60eac0e28ec30e2a2b0c55f922d031a028a005c00b06c5004e0098b328023004408e8b51168a4af45aa401f940e284c0758112802304e43c987f70022006e5a28b7502922dca008c109256e00441f3400b803e13242568067066a000401386570cb2002c02580448017196432b8741003601ec25684c90362002c000807b05b603ec19a80671536010a013c001066a019c8e7801b00f6007c25684c90ed2031406484c1170a009c327864d0096014e042800e809723f444c8921260a2412013c01b066a01ec03b8073004e012a027c08f1679012e0008067154633ac72a804b009e316404b848c809f02140a98051023215fc17983151a922dcc00892b8809702144038aa30b42300c680805f0919009e00d8073154601dc12d876919d6201c042805101da012c02780270b1609ec1e19120804f3164013404f854a190c1378286804f01cc03b825b013a0c5c0fb802701e6015c293404b80e601dc12d80510ed2300c3718d010e7e017c09681f701de29ac0c3404394122d1c5bf930516d1007e00f8362807f299c5c18b7f26022da201ec14d140d00e603d807700e6196c3348beb0e7a33ac0a7403596e62e945a880110621007e8e7801b00f601dc12c8001005e2f7407d801f0f86375465582d916662da46ea805302d205ec1a18fc70275007e36980d5000203ec32b8007059a1c2c16c803510660ba4170926b0339006e0338335000e00044f78ab5023a006c25684c9158a4adc55c401b86ca1da4000800713de2ad408e8067066a007c00d8669157606646ea80fb05b1006e00380010ed2006c334865b1579007e7098001000e27bc55a811d00ce0cd41818def09d2015455e83650ed2006c3348abb00fa))) (q (q (ReplayFast.packedGroup 6 0x2af456292b703f645948f38445239e21144b68ab0802f00040038ab9038a1d7c3b2866901f62acc1f581290fed001600080070006002400289ef157207143b2801b004e00a400b8abb158a2ac425684c10ec2499455e884501621954080881d09362b046c6846518d22b0c2c686a7149e2afc0818ab2800b005c43e80250009005e3b280168053473c6088765004a47c2013d1fd18da1c84171402583f601343b2864f0c9a03dc11f401d8cd203ec32d809080371d9426380178cd21964171824d0e460072004c009239e001c000801700361e641068b5c804727bc5638ac525de2ad2005cabb1412002c5bf401fa11241ec018892b088a1164720401b80122a1432880030061005e0048c1100062a14193400b9702048c5a340098012008c263801709822e3c26484ad03f601340ed80030002199c3328ceb0036009c012800b04c6181c4348651026e1904321819722ae1adc32f8b6917062e045bc8b7f16fa0b4c00f81571432148482d8fe320fa1a2c15840278006005c67580110441006e6758b8f03f6013402c922f044e006c012801f16e62da45bb8b1d16d6071c3ac81012549007e08481c506b225a400f4025940e25a406c401b818a032406684ad0036015a011c0230006008401282cd00460024277801703f60134001800100ce095401391fd039e1db401c819702e205b40ac8a0916d22e0408483592006404c79f815f15c1009e0048001004e00a485e835915a100a6004800121722852013c003210200940018001106e0b0432080310ca10096001802300f60082011c0170046034c675830c804700cc00b40219b32098a00fcb8116522e945c581011739006e02f80750045006600d8a06802f000c002800b8012001c0008ab913de2b2456381c500da2aca004c0e90012002c0fd804d03b61da40018ceb0022084c36280e1053d00461138059079d002e001800500130024001800700022ae44f78ac9001613249868ac480171da433480fb15660d348044009895a03a2002c25d24b60982001c00b0012001400180110cca0d8c009c76503f601340ed808c801f00f406c86fd04da01c2004c00b000600143b281fb009a076c332864f0c9a003a002c0050006004412b800b0982131c5c784c9095a0cd40008009150a004a002c001066a0044002800b098212b426384c90012000c1918257171e07ec0268667032e004e1b9865e800b0d8c0008335001612b426384c9002200241ae800319d60014113400980122dfa002c0030022002c2638005188e095c2608b8f0cbd004600080070016131c55d84c9158a27bc2608abd095a000c0fd804d03b60cd455c80452452499407d88450f9620740068ab100221d94542801306ce086c00a40138c9e1d940294011800e000400181fb001612b42608abd09922b1455c89ef066a131c55d922924ca21143e5881d001a2ac405b8ac926020e645278ab70396058c19080ba801b0e44088927314da09942328ac317862adc1cc839715921634527400b801a000c0fd804d066a0004008825701a602d42b98e131baa002c3b292170cd2022c17680fb0cb6089c16c835d14122c7c5b48b791702071461c875f1851002e00180111c26095c2b980b501a6094c00681fb009a000400581cf10461db463680b900ba1f0c1df83a51aca078c0b68be10055002e008800b18e605ba005c0030022003412b80d31baa384c05a833500021f0c009905d071e377c00b81cb0172002a00bc03f009e2d9c3ba40138006003412b80d31baa384c05a81fb009a0cd4000876917ba00bc1ae83bf01f6072c16c803e802300340038001002e2b1400980111591005e00080071576073c3b6819902d9004e0008007001a2aec55c89ef066a4c0452781cb03322af47c59228801b000c91283350002005c3b2800d04ae004c17d80d3016a384c33492171956027c3e1905d01f60e3c00c83c103da007c5b9817d0092406c23e9018803f007c0108a0716622dac53284b102cd008605f8a6300c6045490180fd1dd5007e5ba816b017d0066001800d0026489400b905d04ae02d406981fb009a15cc17687650cd2076c0f484e70041005e0018335001a095c12980d31c26004c82e8363041a1f0c6ef8389002e0064000800a8033000400c8041100e013c6038b67024d005e00081cb0a16002e02b800b167a2dcc0e280348017002c00b8b3116ee2d9c5114017804a287407890ee80172dd45d4816b0015004e0018e1304ae15cc05a80d303f601343b4827106ba00b2006c00306d21da413886690cb22dec18687e8801727d4068400997062da45f0830a8007000c005800d0026097c6cc81d90eca0f64332864f0c9a4b0400a912b06a21b5c2f18009035e04d2009c0070002004425684c9158a2acc19a8ab906d2449c05f86c5072603ec0d78ab68023000400388e30eca07a433483690d3e4332006c00b00060cd4000800d00220d7412f8d99095a130426384c9003e017c01f804f004600dc00b4011801a0cd4003800113de2b245278ab3002213240a28ac480230da4001803b1c26001c0008ac9001600345598a4f076e473c19a87690372009c1e580fb203640842268028801b002c00183350002072c05c801106ba097c6cc84ad098e132402d805f0046004c1c8800c804b2d9c5a08399165d004e00b801280472e9c59e8b73038a) (ReplayFast.packedGroup 3 0x19a407d865b20122af425784b115764894562400b800a002400180070002005c00884ad098e1324005800f02f2007a007c0050012005c00884c9098e000c0008007095a002c00792e7003d003e0028009002e00442638001000e000c26484ad0016130443e826100ce0064332800f038a006c0118b2716a22e243b7811d173604e403f878f082625b2011c76124ca452c8d98845169a2c645a4881d030a01fa00dce55003d003e004864d0c9e0004002806700321d94042800e80231d9400192170cd219641e7801102e9005e00280090006001c0008ab913de2b1c55a81c5023a1aec00b84ad0982131c264800b0046)) (q (ReplayFast.packedGroup 2 0x1d94000866909de07a407d865b1ac60084804807b00ee0b1400e813323fa13942c98d4d1f4a3ba2003c00b07b2001400487650006001c00088e3157227bc563800f095a130426384c9157a2aec562921d24ca02fc424884501f620d43e5881d002a14cc5608bcb03f6086c0068ab0801f000400180070eca) (ReplayFast.packedGroup 1 0x14000800321723c92001c0090006002c003800d0982131c43e83d90eca193c3268665002a0d440098261179630ec311400d8006001c43e800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29460 : (runProg 6 (evenMask 217) (s29460,get4 s29460 0) p29460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h72 h76 h86 h88 h90 h96 h102 h108 h116 h118 h120
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29460 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7501 u88 88),(R u1 Z9 1)⟩,⟨Z926,(R (R (R Z4938 u76 76) u86 86) u90 90),Z926,Z926⟩,⟨(R u38 Z1723 38),(R Z5522 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2551 49),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R (R Z7668 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R Z5102 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z1929 38),Z5766,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2955 113),(R Z6946 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z474,(R Z4266 u86 86),(R Z7812 u116 116),Z474⟩,⟨Z1304,Z5272,Z1304,Z1304⟩,⟨Z2146,(R Z6158 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,Z4468,Z716,Z716⟩,⟨Z1490,(R Z5380 u86 86),Z1490,Z1490⟩,⟨(R u38 Z2368 38),Z6420,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3351,Z7249,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R (R Z7519 u88 88) u116 116),(R u65 Z34 65)⟩,⟨Z965,(R Z4958 u76 76),Z965,Z965⟩,⟨Z1784,(R Z5549 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2636 113),Z6754,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4068 u76 76) u90 90),(R Z7709 u116 116),(R u38 Z256 38)⟩,⟨Z1141,(R Z5141 u96 96),Z1141,Z1141⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨Z2994,(R Z6979 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z531 15),(R Z4298 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,(R Z5319 u86 86),Z1375,Z1375⟩,⟨Z2182,Z6220,Z2182,Z2182⟩,⟨(R u118 Z3220 118),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4526 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1508,(R Z5408 u86 86),Z1508,Z1508⟩,⟨(R Z2400 u102 102),Z6492,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3458,(R (R (R Z7284 u44 44) u108 108) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7542 u88 88),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5007 u76 76) u96 96),Z982,Z982⟩,⟨Z1824,(R Z5604 u96 96),Z1824,Z1824⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6824 u44 44) u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u72 Z380 72),Z4132,Z7741,(R u72 Z380 72)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5202 u86 86),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u120 (R u72 Z2066 72) 120),Z6042,(R u120 (R u72 Z2066 72) 120),(R u120 (R u72 Z2066 72) 120)⟩,⟨(R u127 Z3049 127),(R (R Z7017 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4352,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1400,(R (R Z5339 u86 86) u90 90),Z1400,Z1400⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7204 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4624,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5441,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R Z2502 u108 108),Z6546,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3527,(R (R Z7357 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,Z7590,(R u65 Z128 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5075 u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5710 u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u127 Z2850 127),Z6890,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4189 u86 86),(R (R Z7777 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R Z5233 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2112,Z6098,Z2112,Z2112⟩,⟨Z3110,(R (R Z7063 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z683,(R Z4400 u90 90),Z683,Z683⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5358 u86 86),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2351,(R Z6368 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3274 63),Z7227,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨Z1623,Z5484,Z1623,Z1623⟩,⟨(R u113 Z2530 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,Z7427,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7505 u88 88),(R u65 Z21 65)⟩,⟨Z940,(R (R Z4942 u76 76) u86 86),Z940,Z940⟩,⟨(R Z1759 u102 102),(R Z5531 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2575 113),Z6698,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3878,(R (R (R Z7679 u44 44) u108 108) u116 116),(R u1 Z212 1)⟩,⟨Z1079,(R Z5108 u90 90),Z1079,Z1079⟩,⟨(R u38 Z1937 38),Z5788,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2965,(R Z6950 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z484,(R Z4273 u86 86),(R (R (R Z7824 u44 44) u108 108) u116 116),Z484⟩,⟨Z1308,Z5286,Z1308,Z1308⟩,⟨Z2156,(R Z6178 u88 88),Z2156,Z2156⟩,⟨Z3177,Z7127,Z3177,Z3177⟩⟩,⟨⟨Z720,Z4482,Z720,Z720⟩,⟨Z1495,(R Z5393 u86 86),Z1495,Z1495⟩,⟨Z2380,(R (R Z6432 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3372,Z7256,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z7524 u88 88),(R u1 Z38 1)⟩,⟨Z970,(R (R Z4966 u76 76) u90 90),Z970,Z970⟩,⟨Z1796,(R Z5564 u90 90),Z1796,Z1796⟩,⟨Z2657,Z6763,Z2657,Z2657⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4080 u76 76) u96 96),Z7717,(R u72 Z284 72)⟩,⟨Z1155,(R Z5147 u96 96),Z1155,Z1155⟩,⟨Z2028,Z5992,Z2028,Z2028⟩,⟨Z3005,Z6988,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z556 79),(R Z4314 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R Z5325 u86 86),Z1382,Z1382⟩,⟨Z2187,Z6256,Z2187,Z2187⟩,⟨Z3226,Z7176,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z747 79),(R Z4536 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1512,(R Z5417 u86 86),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6500,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,(R Z7308 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7548 u88 88),(R u65 Z70 65)⟩,⟨Z986,(R Z5013 u76 76),Z986,Z986⟩,⟨Z1831,Z5613,Z1831,Z1831⟩,⟨(R u113 Z2744 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4142,Z7747,(R u72 Z392 72)⟩,⟨Z1236,(R Z5207 u86 86),Z1236,Z1236⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6058,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u127 Z3057 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4363,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1404,(R Z5344 u86 86),Z1404,Z1404⟩,⟨Z2318,Z6326,Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z7208 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4644,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5456 u96 96),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2509 49),Z6554,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3533,(R (R Z7391 u44 44) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z150,Z3823,Z7604,Z150⟩,⟨Z1031,(R Z5080 u86 86),Z1031,Z1031⟩,⟨(R u38 Z1874 38),(R Z5728 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),Z6906,(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4200 u90 90),(R (R Z7787 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1291,Z5245,Z1291,Z1291⟩,⟨Z2121,(R Z6114 u88 88),Z2121,Z2121⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7083 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z693,(R Z4414 u90 90),Z693,Z693⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5363 u86 86) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2356 38),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z7233 u44 44) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z885,(R (R Z4905 u76 76) u86 86),Z885,Z885⟩,⟨Z1630,Z5490,Z1630,Z1630⟩,⟨(R u113 Z2534 113),Z6628,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3589,(R (R Z7439 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R (R Z7509 u88 88) u116 116),(R u65 Z25 65)⟩,⟨Z950,(R (R Z4947 u76 76) u86 86),Z950,Z950⟩,⟨(R Z1763 u102 102),(R (R Z5536 u90 90) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2597 49),Z6731,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,Z7690,(R u65 Z226 65)⟩,⟨Z1087,(R Z5114 u90 90),Z1087,Z1087⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5943 u116 116),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2980,(R Z6955 u88 88),Z2980,Z2980⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4282 u86 86),(R (R Z7836 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨Z1343,Z5308,Z1343,Z1343⟩,⟨Z2168,Z6194,Z2168,Z2168⟩,⟨Z3200,(R (R Z7140 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),Z4498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1500,(R Z5398 u86 86),Z1500,Z1500⟩,⟨Z2387,Z6448,Z2387,Z2387⟩,⟨Z3433,Z7265,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z7530 u88 88),(R u1 Z42 1)⟩,⟨Z974,(R (R Z4977 u76 76) u90 90),Z974,Z974⟩,⟨Z1813,(R Z5575 u90 90),Z1813,Z1813⟩,⟨(R Z2670 u56 56),Z6783,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4100 u76 76),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z5193 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2032 38),(R (R Z6010 u44 44) u108 108),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z3015 u90 90),Z6994,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z579,(R Z4326 u96 96),Z579,Z579⟩,⟨Z1392,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1392,Z1392⟩,⟨(R Z2212 u44 44),Z6280,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z7183 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4548 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1516,(R Z5424 u90 90),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6516 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,(R (R Z7317 u88 88) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u1 Z92 1)⟩,⟨Z990,Z5058,Z990,Z990⟩,⟨(R Z1843 u44 44),(R Z5661 u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),(R (R Z6843 u44 44) u108 108),(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u72 Z401 72),Z4152,(R (R Z7754 u44 44) u108 108),(R u72 Z401 72)⟩,⟨Z1259,Z5215,Z1259,Z1259⟩,⟨Z2089,Z6066,Z2089,Z2089⟩,⟨Z3068,Z7040,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),(R Z4374 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1409,(R Z5348 u86 86),Z1409,Z1409⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨(R u127 Z3262 127),(R Z7214 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4660,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5460 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6570,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3546,(R Z7402 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z165,Z3848,(R (R Z7638 u44 44) u108 108),Z165⟩,⟨Z1044,(R Z5086 u86 86),Z1044,Z1044⟩,⟨(R Z1918 u102 102),(R Z5737 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),(R (R Z6912 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4228,(R (R Z7798 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1295,(R Z5260 u96 96),Z1295,Z1295⟩,⟨Z2134,Z6126,Z2134,Z2134⟩,⟨(R u63 Z3126 63),(R Z7091 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z697,(R Z4428 u96 96),Z697,Z697⟩,⟨Z1464,(R (R Z5368 u86 86) u96 96),Z1464,Z1464⟩,⟨Z2360,(R Z6400 u88 88),Z2360,Z2360⟩,⟨Z3318,Z7239,Z3318,Z3318⟩⟩,⟨⟨Z889,(R Z4922 u76 76),Z889,Z889⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,(R (R Z7456 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R Z7514 u88 88),(R u65 Z29 65)⟩,⟨Z960,(R (R Z4952 u76 76) u90 90),Z960,Z960⟩,⟨Z1772,(R (R Z5541 u90 90) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2632 113),(R Z6750 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4058 u76 76) u86 86),Z7704,(R u65 Z238 65)⟩,⟨(R Z1100 u54 54),Z5136,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1990,Z5960,Z1990,Z1990⟩,⟨Z2989,Z6971,Z2989,Z2989⟩⟩,⟨⟨Z512,(R Z4290 u86 86),Z512,Z512⟩,⟨Z1364,(R Z5314 u86 86),Z1364,Z1364⟩,⟨Z2172,Z6210,Z2172,Z2172⟩,⟨(R u118 Z3211 118),Z7148,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4514 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1504,(R Z5403 u86 86),Z1504,Z1504⟩,⟨(R Z2396 u102 102),Z6464,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3451,(R Z7275 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7538 u88 88),(R u65 Z62 65)⟩,⟨Z978,(R Z4989 u76 76),Z978,Z978⟩,⟨Z1818,(R Z5586 u90 90),Z1818,Z1818⟩,⟨Z2700,(R Z6799 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4120 u76 76),Z7734,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1183,(R (R Z5197 u86 86) u96 96),Z1183,Z1183⟩,⟨(R u120 Z2062 120),Z6028,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u63 Z3024 63),Z7008,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4340,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1396,(R (R Z5334 u86 86) u90 90),Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6302,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),Z7191,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4568,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1520,(R Z5430 u90 90),Z1520,Z1520⟩,⟨(R Z2477 u44 44),Z6536,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3506,(R Z7340 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,Z7567,(R u65 Z117 65)⟩,⟨Z1010,Z5069,Z1010,Z1010⟩,⟨Z1857,Z5688,Z1857,Z1857⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6853 u116 116),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4172,Z7765,(R (R u72 Z405 72) u88 88)⟩,⟨Z1277,Z5221,Z1277,Z1277⟩,⟨Z2107,(R (R Z6082 u44 44) u108 108),Z2107,Z2107⟩,⟨(R Z3095 u44 44),(R (R Z7048 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4384 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1413,(R Z5353 u86 86),Z1413,Z1413⟩,⟨Z2347,(R Z6360 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z7218,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4680,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5471,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6588,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3555,(R Z7407 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3860,(R Z7649 u116 116),(R u72 Z180 72)⟩,⟨Z1064,Z5094,Z1064,Z1064⟩,⟨Z1923,(R Z5746 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6934,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,(R (R Z4259 u86 86) u90 90),Z7807,Z459⟩,⟨Z1299,(R Z5264 u96 96),Z1299,Z1299⟩,⟨Z2142,Z6138,Z2142,Z2142⟩,⟨(R u127 Z3151 127),Z7098,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,Z4448,Z706,Z706⟩,⟨Z1478,(R Z5374 u86 86),Z1478,Z1478⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨Z3325,(R (R Z7243 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4933 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6672,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3617,(R (R Z7482 u44 44) u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7502 u88 88),(R u1 Z18 1)⟩,⟨Z934,(R (R Z4939 u76 76) u86 86),Z934,Z934⟩,⟨(R u38 Z1725 38),(R Z5525 u90 90),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6686 u44 44) u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R Z7670 u116 116),(R u1 Z201 1)⟩,⟨Z1075,(R Z5103 u90 90),Z1075,Z1075⟩,⟨(R u38 Z1931 38),Z5772,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2956 113),(R Z6947 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z475,(R Z4268 u86 86),Z7814,Z475⟩,⟨Z1305,Z5273,Z1305,Z1305⟩,⟨Z2153,Z6166,Z2153,Z2153⟩,⟨(R u127 Z3163 127),Z7118,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z717,(R Z4470 u96 96),Z717,Z717⟩,⟨Z1491,(R Z5381 u86 86),Z1491,Z1491⟩,⟨Z2375,Z6426,Z2375,Z2375⟩,⟨Z3352,Z7250,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7521 u88 88),Z35⟩,⟨Z966,(R Z4962 u76 76),Z966,Z966⟩,⟨Z1788,(R Z5550 u90 90),Z1788,Z1788⟩,⟨(R Z2645 u116 116),Z6757,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4072 u76 76),Z7711,(R u38 Z267 38)⟩,⟨Z1142,(R Z5143 u96 96),Z1142,Z1142⟩,⟨Z2024,Z5980,Z2024,Z2024⟩,⟨Z2997,Z6981,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z550 79),(R Z4300 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,(R Z5320 u86 86),Z1376,Z1376⟩,⟨(R Z2183 u108 108),(R Z6222 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u118 Z3221 118),(R (R Z7166 u44 44) u108 108),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4528 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1509,(R Z5410 u86 86),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6494,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3460,(R (R Z7286 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R (R Z7543 u88 88) u116 116),(R u65 Z67 65)⟩,⟨Z983,(R (R Z5008 u76 76) u96 96),Z983,Z983⟩,⟨Z1825,(R Z5606 u96 96),Z1825,Z1825⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6826 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4134 u90 90),Z7742,(R u72 Z383 72)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5203 u86 86),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u120 Z2073 120),(R Z6046 u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z3050 127),Z7018,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4354,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1401,(R Z5340 u86 86),Z1401,Z1401⟩,⟨Z2300,Z6318,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z7205 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4628,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5447,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2503 u108 108),Z6548,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3528,(R Z7359 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R (R Z7592 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5076 u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5713 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u127 Z2852 127),(R (R Z6896 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4190 u86 86),(R Z7779 u116 116),(R u1 Z426 1)⟩,⟨Z1287,(R Z5234 u90 90),Z1287,Z1287⟩,⟨Z2113,Z6100,Z2113,Z2113⟩,⟨(R (R Z3118 u108 108) u116 116),Z7071,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z688,(R Z4404 u90 90),Z688,Z688⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5359 u86 86),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2352,(R Z6372 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3291 127),Z7228,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z875,Z4716,Z875,Z875⟩,⟨Z1624,Z5486,Z1624,Z1624⟩,⟨(R u113 Z2531 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R (R Z7429 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7506 u88 88),(R u65 Z22 65)⟩,⟨Z941,(R (R Z4944 u76 76) u86 86),Z941,Z941⟩,⟨(R Z1760 u102 102),(R (R Z5532 u90 90) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2576 113),(R Z6706 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R (R Z7681 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1081,(R Z5109 u90 90),Z1081,Z1081⟩,⟨(R u38 Z1939 38),Z5833,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2966,(R Z6951 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z492,(R Z4274 u86 86),(R Z7831 u116 116),Z492⟩,⟨Z1311,Z5291,Z1311,Z1311⟩,⟨(R Z2159 u44 44),Z6184,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3196,Z7129,Z3196,Z3196⟩⟩,⟨⟨Z721,Z4484,Z721,Z721⟩,⟨Z1496,(R Z5395 u86 86),Z1496,Z1496⟩,⟨Z2381,Z6434,Z2381,Z2381⟩,⟨Z3417,Z7258,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z39 1)⟩,⟨Z971,(R (R Z4967 u76 76) u90 90),Z971,Z971⟩,⟨Z1798,(R Z5568 u90 90),Z1798,Z1798⟩,⟨Z2667,Z6767,Z2667,Z2667⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4084 u76 76),(R (R Z7718 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1167,Z5150,Z1167,Z1167⟩,⟨Z2029,Z5994,Z2029,Z2029⟩,⟨Z3012,(R Z6989 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z557 79),(R Z4316 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1387,(R Z5326 u86 86),Z1387,Z1387⟩,⟨(R Z2188 u108 108),Z6264,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3233 63),Z7177,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1513,(R Z5418 u90 90),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6504,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3489,(R Z7309 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R (R Z7549 u88 88) u116 116),(R u65 Z71 65)⟩,⟨Z987,(R Z5017 u76 76),Z987,Z987⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R Z6836 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u72 Z394 72),Z4144,(R (R Z7749 u44 44) u108 108),(R u72 Z394 72)⟩,⟨Z1247,(R Z5211 u96 96),Z1247,Z1247⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4364,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1405,(R Z5345 u86 86),Z1405,Z1405⟩,⟨Z2319,(R (R Z6330 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4648,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5457 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R Z6558 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3536,(R Z7399 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z156,Z3830,(R (R (R Z7624 u44 44) u108 108) u116 116),Z156⟩,⟨Z1032,(R Z5081 u86 86),Z1032,Z1032⟩,⟨(R u38 Z1879 38),(R Z5730 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2912,Z6907,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),(R Z4210 u96 96),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u65 Z441 65)⟩,⟨Z1292,(R Z5247 u96 96),Z1292,Z1292⟩,⟨Z2130,Z6118,Z2130,Z2130⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7084 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z694,(R Z4415 u90 90),Z694,Z694⟩,⟨Z1447,(R (R Z5365 u86 86) u96 96),Z1447,Z1447⟩,⟨(R u38 Z2357 38),(R Z6388 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3296 127),(R Z7235 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z886,(R (R Z4910 u76 76) u96 96),Z886,Z886⟩,⟨Z1631,Z5499,Z1631,Z1631⟩,⟨(R u113 Z2535 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3595,Z7446,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7511 u88 88),(R u65 Z26 65)⟩,⟨Z951,(R (R Z4948 u76 76) u86 86),Z951,Z951⟩,⟨Z1765,(R (R Z5537 u90 90) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6735,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R (R Z7692 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1088,(R Z5127 u96 96),Z1088,Z1088⟩,⟨(R (R u38 Z1950 38) u54 54),Z5951,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z2981,(R (R Z6956 u88 88) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4284 u86 86),(R (R Z7845 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨Z1355,Z5309,Z1355,Z1355⟩,⟨Z2169,Z6196,Z2169,Z2169⟩,⟨(R Z3201 u54 54),Z7144,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4500,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1501,(R Z5399 u86 86),Z1501,Z1501⟩,⟨Z2390,Z6450,Z2390,Z2390⟩,⟨Z3434,(R (R Z7267 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7532 u88 88),(R u1 Z43 1)⟩,⟨Z975,(R (R Z4980 u76 76) u96 96),Z975,Z975⟩,⟨Z1814,(R Z5579 u90 90),Z1814,Z1814⟩,⟨Z2671,(R Z6794 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4104 u76 76),(R (R Z7726 u44 44) u108 108),(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1177 u88 88),(R (R Z5194 u86 86) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2035,(R (R Z6012 u44 44) u108 108),Z2035,Z2035⟩,⟨(R Z3016 u90 90),(R (R Z6996 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4328 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1393,(R (R Z5330 u86 86) u90 90),Z1393,Z1393⟩,⟨(R Z2214 u44 44),Z6292,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7185 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4552 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1517,(R Z5426 u90 90),Z1517,Z1517⟩,⟨Z2454,(R Z6522 u116 116),Z2454,Z2454⟩,⟨Z3496,Z7321,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u1 Z104 1)⟩,⟨Z998,(R Z5062 u96 96),Z998,Z998⟩,⟨(R Z1844 u44 44),(R Z5662 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2806,(R Z6845 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4160,(R (R Z7759 u44 44) u108 108),(R (R u72 Z402 72) u88 88)⟩,⟨Z1260,Z5216,Z1260,Z1260⟩,⟨Z2090,Z6070,Z2090,Z2090⟩,⟨Z3071,Z7042,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),(R Z4376 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1410,(R Z5350 u86 86),Z1410,Z1410⟩,⟨Z2343,(R Z6350 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z7215,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4668,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5462 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3547,(R Z7403 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3849,(R Z7640 u116 116),(R u72 Z173 72)⟩,⟨Z1046,(R Z5087 u86 86),Z1046,Z1046⟩,⟨(R Z1919 u102 102),(R Z5741 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),Z6913,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4254 u86 86),Z7799,(R u65 Z450 65)⟩,⟨Z1296,(R Z5261 u96 96),Z1296,Z1296⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z7094 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4432,Z702,Z702⟩,⟨Z1465,(R (R Z5369 u86 86) u96 96),Z1465,Z1465⟩,⟨Z2361,Z6402,Z2361,Z2361⟩,⟨Z3319,Z7240,Z3319,Z3319⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4923 u76 76) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5509 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3614,(R (R Z7469 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R Z7515 u88 88),(R u65 Z30 65)⟩,⟨Z961,(R Z4953 u76 76),Z961,Z961⟩,⟨Z1773,(R Z5544 u90 90),Z1773,Z1773⟩,⟨(R u113 Z2633 113),Z6751,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4060 u76 76) u86 86),Z7705,(R u65 Z239 65)⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨Z2001,Z5970,Z2001,Z2001⟩,⟨Z2990,Z6972,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z517 15),(R Z4292 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1366,(R Z5315 u86 86),Z1366,Z1366⟩,⟨Z2179,(R (R Z6214 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u118 Z3212 118),Z7151,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4516 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1505,(R Z5404 u86 86),Z1505,Z1505⟩,⟨Z2397,(R (R Z6474 u44 44) u108 108),Z2397,Z2397⟩,⟨Z3452,Z7277,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7539 u88 88),(R u65 Z63 65)⟩,⟨Z979,(R (R Z5002 u76 76) u96 96),Z979,Z979⟩,⟨Z1819,Z5591,Z1819,Z1819⟩,⟨(R u49 Z2719 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4126 u86 86),(R (R Z7736 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1184,(R Z5198 u86 86),Z1184,Z1184⟩,⟨(R u72 Z2063 72),Z6030,(R u72 Z2063 72),(R u72 Z2063 72)⟩,⟨(R u63 Z3025 63),Z7010,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4344,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1397,(R (R Z5335 u86 86) u90 90),Z1397,Z1397⟩,⟨(R Z2238 u108 108),Z6308,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),Z7195,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4572,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1525,(R Z5432 u96 96),Z1525,Z1525⟩,⟨Z2478,Z6538,Z2478,Z2478⟩,⟨Z3517,Z7345,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R (R Z7573 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R Z1017 u88 88),Z5072,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5703,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6866 u116 116),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z406,Z4176,(R Z7767 u116 116),Z406⟩,⟨(R Z1282 u90 90),(R Z5222 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2108,(R (R Z6084 u44 44) u108 108),Z2108,Z2108⟩,⟨(R Z3096 u44 44),(R Z7050 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z669,(R Z4392 u90 90),Z669,Z669⟩,⟨Z1414,(R Z5355 u86 86),Z1414,Z1414⟩,⟨Z2348,(R Z6362 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R (R Z7222 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4692,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5472,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6590 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3557,(R (R Z7408 u88 88) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3861,(R (R Z7655 u44 44) u108 108),(R u72 Z186 72)⟩,⟨(R Z1070 u86 86),Z5095,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1925 38),(R Z5748 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2947 113),Z6935,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z463,(R (R Z4260 u86 86) u90 90),(R (R Z7808 u44 44) u108 108),Z463⟩,⟨Z1301,(R Z5266 u96 96),Z1301,Z1301⟩,⟨Z2143,Z6146,Z2143,Z2143⟩,⟨(R u127 Z3152 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z709,Z4452,Z709,Z709⟩,⟨Z1481,(R Z5375 u86 86),Z1481,Z1481⟩,⟨(R u38 Z2365 38),Z6412,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3326,Z7244,Z3326,Z3326⟩⟩,⟨⟨Z917,(R Z4935 u76 76),Z917,Z917⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5519 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3618,(R Z7489 u88 88),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7503 u88 88),(R u65 Z19 65)⟩,⟨Z935,(R (R Z4940 u76 76) u86 86),Z935,Z935⟩,⟨(R u38 Z1730 38),(R Z5528 u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6688 u44 44) u108 108),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R (R Z7673 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z1077,(R (R Z5104 u90 90) u96 96),Z1077,Z1077⟩,⟨(R u38 Z1933 38),Z5773,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2958 113),(R Z6948 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,(R (R Z4270 u86 86) u96 96),Z7822,Z478⟩,⟨Z1306,Z5275,Z1306,Z1306⟩,⟨Z2154,Z6168,Z2154,Z2154⟩,⟨(R u127 Z3166 127),Z7121,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z718,(R Z4472 u96 96),Z718,Z718⟩,⟨Z1493,(R Z5390 u86 86),Z1493,Z1493⟩,⟨Z2377,Z6428,Z2377,Z2377⟩,⟨Z3357,(R (R Z7252 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R Z7522 u88 88),(R u1 Z36 1)⟩,⟨Z967,(R Z4964 u76 76),Z967,Z967⟩,⟨Z1789,(R Z5561 u90 90),Z1789,Z1789⟩,⟨Z2655,(R (R Z6759 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R Z268 u8 8),(R Z4076 u76 76),(R (R Z7713 u44 44) u108 108),(R Z268 u8 8)⟩,⟨Z1153,(R Z5144 u96 96),Z1153,Z1153⟩,⟨Z2025,Z5988,Z2025,Z2025⟩,⟨Z3002,Z6985,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),(R Z4306 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1377,(R Z5321 u86 86),Z1377,Z1377⟩,⟨(R Z2184 u108 108),Z6230,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3222,(R Z7171 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z745 79),(R Z4532 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1510,(R Z5413 u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6496,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,(R Z7291 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7545 u88 88),(R u65 Z68 65)⟩,⟨Z984,(R (R Z5010 u76 76) u96 96),Z984,Z984⟩,⟨Z1828,(R Z5607 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2739 113),Z6829,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4136 u90 90),(R (R Z7743 u44 44) u108 108),(R u72 Z386 72)⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5204 u86 86),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R u72 Z2074 72),Z6050,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u127 Z3051 127),Z7021,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1402,(R (R Z5341 u86 86) u96 96),Z1402,Z1402⟩,⟨Z2316,Z6320,Z2316,Z2316⟩,⟨(R u127 Z3256 127),(R Z7206 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4632,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5450,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2504,(R (R Z6550 u44 44) u108 108),Z2504,Z2504⟩,⟨Z3530,(R Z7380 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7596,(R u65 Z130 65)⟩,⟨Z1023,(R (R Z5077 u86 86) u96 96),Z1023,Z1023⟩,⟨Z1871,(R Z5715 u96 96),Z1871,Z1871⟩,⟨(R u120 (R u118 Z2888 118) 120),(R Z6903 u88 88),(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4191 u86 86),Z7781,(R u65 Z434 65)⟩,⟨Z1289,(R Z5236 u96 96),Z1289,Z1289⟩,⟨Z2115,Z6102,Z2115,Z2115⟩,⟨(R Z3119 u116 116),Z7074,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z690,(R Z4408 u90 90),Z690,Z690⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5361 u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2353 38),(R Z6376 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7229,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z881,Z4720,Z881,Z881⟩,⟨Z1627,Z5487,Z1627,Z1627⟩,⟨(R u113 Z2532 113),Z6616,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,Z7436,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨Z948,(R (R Z4945 u76 76) u86 86),Z948,Z948⟩,⟨(R Z1761 u102 102),(R (R Z5534 u90 90) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2577 113),Z6713,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,Z7688,(R u65 Z221 65)⟩,⟨Z1082,(R Z5111 u90 90),Z1082,Z1082⟩,⟨(R u38 Z1942 38),Z5864,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2977,(R Z6952 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4275 u86 86),(R (R Z7833 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1314,Z5299,Z1314,Z1314⟩,⟨(R Z2162 u44 44),Z6186,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3198 u54 54),(R (R Z7132 u44 44) u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z722,Z4488,Z722,Z722⟩,⟨Z1497,(R Z5396 u86 86),Z1497,Z1497⟩,⟨Z2384,(R Z6438 u116 116),Z2384,Z2384⟩,⟨Z3418,(R (R Z7260 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7527 u88 88),(R u1 Z40 1)⟩,⟨Z972,(R (R (R Z4968 u76 76) u90 90) u96 96),Z972,Z972⟩,⟨Z1799,(R Z5570 u90 90),Z1799,Z1799⟩,⟨(R Z2668 u56 56),(R Z6776 u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z300,(R Z4092 u76 76),(R Z7720 u116 116),Z300⟩,⟨Z1168,Z5156,Z1168,Z1168⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R Z3013 u90 90),Z6991,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),Z4322,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1389,(R (R Z5327 u86 86) u90 90),Z1389,Z1389⟩,⟨Z2189,(R (R Z6274 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3234 63),Z7178,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4540 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1514,(R Z5419 u90 90),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6512,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,(R Z7313 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7551 u88 88),Z88⟩,⟨Z988,(R Z5032 u76 76),Z988,Z988⟩,⟨Z1837,(R Z5653 u96 96),Z1837,Z1837⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6839,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨(R u72 Z397 72),(R Z4146 u96 96),(R Z7751 u116 116),(R u72 Z397 72)⟩,⟨Z1248,Z5212,Z1248,Z1248⟩,⟨Z2084,Z6062,Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4366,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1406,(R Z5346 u86 86),Z1406,Z1406⟩,⟨Z2321,Z6334,Z2321,Z2321⟩,⟨(R u127 Z3260 127),(R Z7211 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4652,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1553,(R Z5458 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2511 49),Z6566,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3538,(R Z7400 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z161,Z3842,(R Z7631 u116 116),Z161⟩,⟨Z1037,(R Z5082 u86 86),Z1037,Z1037⟩,⟨Z1891,(R Z5731 u96 96),Z1891,Z1891⟩,⟨(R u49 Z2917 49),Z6909,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4212 u96 96),(R (R Z7790 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1293,Z5248,Z1293,Z1293⟩,⟨Z2131,Z6120,Z2131,Z2131⟩,⟨Z3124,(R Z7085 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z695,(R Z4416 u90 90),Z695,Z695⟩,⟨Z1452,(R (R Z5366 u86 86) u96 96),Z1452,Z1452⟩,⟨Z2358,(R (R Z6390 u88 88) u116 116),Z2358,Z2358⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7237,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z887,(R Z4917 u76 76),Z887,Z887⟩,⟨Z1659,Z5504,Z1659,Z1659⟩,⟨(R u113 Z2536 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3596,(R (R Z7448 u44 44) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R Z7512 u88 88),(R u65 Z27 65)⟩,⟨Z952,(R (R Z4950 u76 76) u86 86),Z952,Z952⟩,⟨Z1770,(R (R Z5538 u90 90) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6747,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u76 76),(R Z7694 u116 116),(R u65 Z232 65)⟩,⟨Z1090,Z5128,Z1090,Z1090⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨Z2984,(R Z6958 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u90 90),(R Z4286 u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1356,Z5312,Z1356,Z1356⟩,⟨Z2170,Z6202,Z2170,Z2170⟩,⟨(R Z3203 u54 54),Z7146,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),Z4508,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1502,(R Z5401 u86 86),Z1502,Z1502⟩,⟨Z2393,Z6454,Z2393,Z2393⟩,⟨Z3437,(R (R Z7273 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u1 Z44 1)⟩,⟨Z976,(R Z4981 u76 76),Z976,Z976⟩,⟨Z1815,(R Z5582 u90 90),Z1815,Z1815⟩,⟨(R Z2672 u56 56),(R Z6795 u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4108 u76 76),(R Z7727 u116 116),(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1179 u88 88),(R Z5195 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2041 38),(R Z6018 u116 116),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z3017 u90 90),Z6997,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),Z4332,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,(R (R Z5332 u86 86) u90 90),Z1394,Z1394⟩,⟨Z2231,(R Z6294 u88 88),Z2231,Z2231⟩,⟨(R u127 Z3248 127),(R Z7188 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4560,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1518,(R Z5427 u90 90),Z1518,Z1518⟩,⟨(R Z2475 u44 44),Z6530,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3498,(R (R Z7327 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u65 Z115 65)⟩,⟨Z999,Z5063,Z999,Z999⟩,⟨Z1848,Z5671,Z1848,Z1848⟩,⟨(R u63 Z2826 63),Z6849,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4164,(R (R (R Z7760 u44 44) u108 108) u116 116),(R (R u72 Z403 72) u88 88)⟩,⟨Z1273,Z5218,Z1273,Z1273⟩,⟨Z2093,Z6076,Z2093,Z2093⟩,⟨Z3086,Z7043,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4378 u90 90) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1411,(R Z5351 u86 86),Z1411,Z1411⟩,⟨Z2344,(R Z6354 u88 88),Z2344,Z2344⟩,⟨Z3264,Z7216,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4672,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5463 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3551,(R Z7404 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3854,Z7642,(R u72 Z174 72)⟩,⟨Z1048,(R Z5088 u90 90),Z1048,Z1048⟩,⟨(R Z1920 u102 102),(R Z5742 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6914 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4256 u86 86),(R (R Z7803 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1297,(R Z5262 u96 96),Z1297,Z1297⟩,⟨Z2136,Z6132,Z2136,Z2136⟩,⟨(R u63 Z3128 63),Z7096,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,Z4440,Z703,Z703⟩,⟨Z1470,(R (R Z5371 u86 86) u96 96),Z1470,Z1470⟩,⟨(R u38 Z2362 38),Z6406,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3320,Z7241,Z3320,Z3320⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4924 u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5510 u90 90) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,⟨Z3615,(R Z7471 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z963,(R (R Z4955 u76 76) u96 96),Z963,Z963⟩,⟨Z1774,(R Z5546 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2634 113),Z6752,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,(R Z4062 u76 76),Z7706,Z244⟩,⟨Z1130,(R Z5138 u96 96),Z1130,Z1130⟩,⟨Z2002,(R Z5974 u88 88),Z2002,Z2002⟩,⟨Z2991,Z6973,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z518 15),(R Z4294 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,(R (R Z5316 u86 86) u96 96),Z1369,Z1369⟩,⟨Z2180,(R (R Z6216 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u118 Z3217 118),(R (R Z7158 u44 44) u108 108),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4522 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1506,(R Z5406 u86 86),Z1506,Z1506⟩,⟨(R Z2398 u102 102),(R (R Z6476 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3454,(R (R Z7278 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R Z7540 u88 88),(R u65 Z64 65)⟩,⟨Z980,(R (R Z5004 u76 76) u96 96),Z980,Z980⟩,⟨Z1821,(R Z5598 u96 96),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6803 u88 88) u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4128 u86 86),(R Z7738 u116 116),(R u79 Z343 79)⟩,⟨Z1187,(R Z5200 u86 86),Z1187,Z1187⟩,⟨(R u120 Z2064 120),Z6034,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u63 Z3037 63),(R (R Z7011 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4348,Z618,Z618⟩,⟨Z1398,(R (R Z5336 u86 86) u90 90),Z1398,Z1398⟩,⟨(R Z2240 u108 108),Z6310,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3252 127),(R (R Z7197 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z758,Z4576,Z758,Z758⟩,⟨Z1526,Z5436,Z1526,Z1526⟩,⟨(R Z2479 u44 44),Z6540,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3519,Z7346,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,Z7577,(R u65 Z126 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5073 u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z1867 u116 116),Z5704,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4184,(R (R Z7771 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R Z1283 u90 90),(R (R Z5224 u90 90) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2109,Z6086,Z2109,Z2109⟩,⟨(R Z3097 u44 44),Z7052,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z671,(R Z4395 u90 90),Z671,Z671⟩,⟨Z1429,(R Z5356 u86 86),Z1429,Z1429⟩,⟨Z2349,(R Z6364 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3270 63),(R Z7224 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4696,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1617,Z5481,Z1617,Z1617⟩,⟨(R u113 Z2528 113),Z6598,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3561,(R Z7410 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3863,(R (R Z7662 u44 44) u108 108),(R Z191 u76 76)⟩,⟨(R Z1071 u86 86),Z5097,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1926 38),(R Z5749 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2952 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z471,(R Z4262 u86 86),(R (R (R Z7809 u44 44) u108 108) u116 116),Z471⟩,⟨Z1302,(R Z5267 u96 96),Z1302,Z1302⟩,⟨Z2144,(R (R Z6150 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u127 Z3153 127),(R Z7104 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z714,Z4456,Z714,Z714⟩,⟨Z1482,(R Z5376 u86 86),Z1482,Z1482⟩,⟨(R u38 Z2366 38),Z6414,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3327,(R Z7245 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z922,(R Z4936 u76 76),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5520 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3619,(R Z7490 u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7504 u88 88),(R u65 Z20 65)⟩,⟨Z939,(R (R (R Z4941 u76 76) u86 86) u96 96),Z939,Z939⟩,⟨Z1736,(R Z5530 u90 90),Z1736,Z1736⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6690 u116 116),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R (R Z7678 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z1078,(R Z5105 u90 90),Z1078,Z1078⟩,⟨(R u38 Z1935 38),Z5784,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,(R Z6949 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z483,(R (R Z4272 u86 86) u96 96),(R (R Z7823 u44 44) u108 108),Z483⟩,⟨Z1307,Z5276,Z1307,Z1307⟩,⟨Z2155,Z6174,Z2155,Z2155⟩,⟨Z3175,(R (R Z7123 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z719,Z4476,Z719,Z719⟩,⟨Z1494,(R Z5391 u86 86),Z1494,Z1494⟩,⟨Z2378,(R (R Z6430 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3359,(R Z7254 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R Z7523 u88 88),(R u1 Z37 1)⟩,⟨Z969,(R Z4965 u76 76),Z969,Z969⟩,⟨Z1791,(R Z5562 u90 90),Z1791,Z1791⟩,⟨Z2656,(R Z6761 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4079 u76 76) u96 96),(R Z7715 u116 116),(R u72 Z275 72)⟩,⟨Z1154,(R Z5146 u96 96),Z1154,Z1154⟩,⟨Z2027,Z5990,Z2027,Z2027⟩,⟨Z3003,(R (R Z6987 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z555 79),(R Z4308 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R Z5323 u86 86),Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z6232,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u118 Z3223 118),(R Z7174 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4534 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1511,(R Z5414 u86 86),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6498,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,(R (R Z7302 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u65 Z69 65)⟩,⟨Z985,(R (R Z5011 u76 76) u96 96),Z985,Z985⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,⟨(R u113 Z2743 113),Z6832,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u72 Z390 72),Z4140,Z7744,(R u72 Z390 72)⟩,⟨Z1235,(R Z5206 u86 86),Z1235,Z1235⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6054,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u127 Z3056 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4361,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1403,(R Z5342 u86 86),Z1403,Z1403⟩,⟨Z2317,Z6322,Z2317,Z2317⟩,⟨(R u127 Z3257 127),(R Z7207 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4636,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5454 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2505 u108 108),(R (R Z6552 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3531,(R (R (R Z7389 u44 44) u108 108) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R (R Z7600 u44 44) u108 108),Z141⟩,⟨Z1025,(R Z5078 u86 86),Z1025,Z1025⟩,⟨(R u38 Z1873 38),(R Z5716 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R u118 Z2899 118) 120),Z6905,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4192 u86 86),(R (R Z7782 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1290,Z5243,Z1290,Z1290⟩,⟨Z2119,Z6110,Z2119,Z2119⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7077 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z692,(R Z4413 u90 90),Z692,Z692⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5362 u86 86),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2355,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2355,Z2355⟩,⟨(R u127 Z3293 127),Z7231,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z882,Z4732,Z882,Z882⟩,⟨Z1629,Z5489,Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6626,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3579,Z7437,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R Z7508 u88 88),(R u65 Z24 65)⟩,⟨Z949,(R (R Z4946 u76 76) u86 86),Z949,Z949⟩,⟨Z1762,(R (R Z5535 u90 90) u96 96),Z1762,Z1762⟩,⟨Z2594,Z6714,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3881,Z7689,(R u65 Z225 65)⟩,⟨Z1084,(R Z5113 u90 90),Z1084,Z1084⟩,⟨(R (R u38 Z1945 38) u54 54),(R (R Z5935 u44 44) u108 108),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2978,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z507 u76 76),(R Z4276 u86 86),(R (R (R Z7834 u44 44) u108 108) u116 116),(R Z507 u76 76)⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨Z2167,Z6190,Z2167,Z2167⟩,⟨(R Z3199 u54 54),Z7136,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z723,Z4494,Z723,Z723⟩,⟨Z1499,(R Z5397 u86 86),Z1499,Z1499⟩,⟨Z2386,Z6446,Z2386,Z2386⟩,⟨Z3432,Z7264,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R (R Z7528 u88 88) u116 116),(R u1 Z41 1)⟩,⟨Z973,(R (R Z4969 u76 76) u90 90),Z973,Z973⟩,⟨Z1812,(R Z5571 u90 90),Z1812,Z1812⟩,⟨(R Z2669 u56 56),(R Z6779 u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4098 u76 76),(R (R Z7723 u44 44) u108 108),(R u15 Z314 15)⟩,⟨Z1171,Z5186,Z1171,Z1171⟩,⟨(R u38 Z2031 38),Z6008,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z3014 u90 90),Z6993,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z568,Z4324,Z568,Z568⟩,⟨Z1390,(R (R Z5328 u86 86) u90 90),Z1390,Z1390⟩,⟨(R Z2210 u44 44),(R (R Z6276 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3237 63),Z7181,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4547 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1515,(R (R Z5420 u90 90) u96 96),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6514 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z989,(R Z5057 u86 86),Z989,Z989⟩,⟨(R Z1840 u44 44),(R Z5659 u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 (R u118 Z2790 118) 120),Z6841,(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4148 u96 96),Z7753,(R (R u72 Z400 72) u88 88)⟩,⟨Z1257,Z5214,Z1257,Z1257⟩,⟨Z2087,Z6064,Z2087,Z2087⟩,⟨(R u127 Z3063 127),Z7033,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4372 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1407,(R Z5347 u86 86),Z1407,Z1407⟩,⟨Z2326,Z6346,Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z4656,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5459 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6568,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3542,(R Z7401 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3847,Z7636,(R Z164 u8 8)⟩,⟨Z1038,(R Z5084 u86 86),Z1038,Z1038⟩,⟨Z1897,(R Z5736 u96 96),Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6910,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R Z7795 u116 116),(R u65 Z447 65)⟩,⟨Z1294,(R Z5258 u96 96),Z1294,Z1294⟩,⟨Z2133,Z6122,Z2133,Z2133⟩,⟨(R u63 Z3125 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z696,(R Z4420 u90 90),Z696,Z696⟩,⟨Z1454,(R (R Z5367 u86 86) u96 96),Z1454,Z1454⟩,⟨(R u38 Z2359 38),(R Z6398 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3317,Z7238,Z3317,Z3317⟩⟩,⟨⟨Z888,(R (R Z4921 u76 76) u86 86),Z888,Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6650,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3602,Z7454,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R Z7513 u88 88),(R u65 Z28 65)⟩,⟨Z953,(R (R Z4951 u76 76) u86 86),Z953,Z953⟩,⟨Z1771,(R (R Z5540 u90 90) u96 96),Z1771,Z1771⟩,⟨Z2619,Z6748,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z237 65),(R Z4056 u76 76),Z7696,(R u65 Z237 65)⟩,⟨Z1093,Z5134,Z1093,Z1093⟩,⟨Z1978,Z5958,Z1978,Z1978⟩,⟨Z2986,Z6967,Z2986,Z2986⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4288 u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1363,(R (R Z5313 u86 86) u90 90),Z1363,Z1363⟩,⟨Z2171,Z6204,Z2171,Z2171⟩,⟨(R u118 Z3208 118),(R (R Z7147 u44 44) u108 108),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4512,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1503,(R Z5402 u86 86),Z1503,Z1503⟩,⟨(R Z2395 u102 102),Z6458,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3439,Z7274,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R (R Z7536 u88 88) u116 116),(R u1 Z45 1)⟩,⟨Z977,(R Z4986 u76 76),Z977,Z977⟩,⟨Z1817,(R Z5583 u90 90),Z1817,Z1817⟩,⟨(R Z2673 u56 56),(R Z6796 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4116 u76 76),(R Z7731 u116 116),(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1180 u88 88),(R Z5196 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6026,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3018,(R (R Z7004 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z589 u44 44),Z4338,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1395,(R (R Z5333 u86 86) u90 90),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6298,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),Z7190,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4564,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1519,(R Z5429 u90 90),Z1519,Z1519⟩,⟨(R Z2476 u44 44),Z6534,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3500,(R (R Z7338 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R Z7563 u88 88),(R u65 Z116 65)⟩,⟨Z1004,Z5067,Z1004,Z1004⟩,⟨Z1851,Z5685,Z1851,Z1851⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z6851 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4168,(R (R Z7762 u44 44) u108 108),(R (R u72 Z404 72) u88 88)⟩,⟨Z1274,Z5220,Z1274,Z1274⟩,⟨Z2096,Z6078,Z2096,Z2096⟩,⟨(R Z3094 u44 44),Z7044,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4380 u90 90) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1412,(R (R Z5352 u86 86) u96 96),Z1412,Z1412⟩,⟨Z2345,(R Z6358 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z7217,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5469,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3858,(R (R Z7647 u44 44) u108 108),(R u72 Z179 72)⟩,⟨Z1063,(R Z5091 u96 96),Z1063,Z1063⟩,⟨(R Z1922 u102 102),(R Z5745 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6932 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,(R (R Z4258 u86 86) u90 90),Z7804,Z455⟩,⟨Z1298,(R Z5263 u96 96),Z1298,Z1298⟩,⟨Z2141,Z6134,Z2141,Z2141⟩,⟨(R u63 Z3140 63),Z7097,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z705,Z4444,Z705,Z705⟩,⟨Z1471,(R (R Z5372 u86 86) u96 96),Z1471,Z1471⟩,⟨(R u38 Z2363 38),Z6408,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3324,Z7242,Z3324,Z3324⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4926 u76 76) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5511 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3616,(R (R (R Z7480 u44 44) u108 108) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7518 u88 88),(R u65 Z32 65)⟩,⟨Z964,(R Z4956 u76 76),Z964,Z964⟩,⟨Z1775,(R Z5547 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2635 113),Z6753,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,(R Z4064 u76 76),(R (R Z7707 u44 44) u108 108),Z247⟩,⟨Z1133,(R Z5140 u96 96),Z1133,Z1133⟩,⟨Z2003,(R Z5976 u88 88),Z2003,Z2003⟩,⟨Z2992,(R (R Z6977 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),(R Z4296 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1371,(R Z5317 u86 86),Z1371,Z1371⟩,⟨Z2181,Z6218,Z2181,Z2181⟩,⟨(R u118 Z3218 118),(R (R Z7163 u44 44) u108 108),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4524 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1507,(R Z5407 u86 86),Z1507,Z1507⟩,⟨(R Z2399 u102 102),(R Z6482 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3456,(R (R Z7283 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z65 65)⟩,⟨Z981,(R (R Z5005 u76 76) u96 96),Z981,Z981⟩,⟨Z1822,(R Z5603 u96 96),Z1822,Z1822⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6817,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4130,Z7740,(R u79 Z346 79)⟩,⟨Z1193,(R Z5201 u86 86),Z1193,Z1193⟩,⟨(R u72 Z2065 72),Z6036,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u127 Z3045 127),Z7015,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4350,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1399,(R (R Z5338 u86 86) u90 90),Z1399,Z1399⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R Z7203 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4584,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1536,Z5439,Z1536,Z1536⟩,⟨(R Z2501 u108 108),Z6544,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3521,Z7355,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7587,(R u65 Z127 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5074 u86 86) u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5709 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u127 Z2847 127),Z6884,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4188,Z7772,(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R Z5225 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2110,(R Z6090 u116 116),Z2110,Z2110⟩,⟨Z3101,Z7057,Z3101,Z3101⟩⟩,⟨⟨Z677,(R Z4396 u90 90),Z677,Z677⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5357 u86 86),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2350 38),(R Z6366 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3271 63),Z7226,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4704,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1621,Z5483,Z1621,Z1621⟩,⟨(R u113 Z2529 113),Z6608,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3564,Z7412,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z7666,Z194⟩,⟨(R Z1072 u86 86),Z5098,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1928 38),(R Z5752 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2953 113),Z6942,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,(R Z4264 u86 86),(R (R Z7811 u44 44) u108 108),Z472⟩,⟨Z1303,Z5269,Z1303,Z1303⟩,⟨Z2145,(R (R Z6152 u44 44) u108 108),Z2145,Z2145⟩,⟨(R u127 Z3154 127),Z7106,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z715,Z4464,Z715,Z715⟩,⟨Z1483,(R Z5378 u86 86),Z1483,Z1483⟩,⟨Z2367,Z6418,Z2367,Z2367⟩,⟨Z3328,Z7247,Z3328,Z3328⟩⟩,⟨⟨Z925,(R (R Z4937 u76 76) u86 86),Z925,Z925⟩,⟨Z1712,(R (R Z5521 u90 90) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3620,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29460 ok29460)
