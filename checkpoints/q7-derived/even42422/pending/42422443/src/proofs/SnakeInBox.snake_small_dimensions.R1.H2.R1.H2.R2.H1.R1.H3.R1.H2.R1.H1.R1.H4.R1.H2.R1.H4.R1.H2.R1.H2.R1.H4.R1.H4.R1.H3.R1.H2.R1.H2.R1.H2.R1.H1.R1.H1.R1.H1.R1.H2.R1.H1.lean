import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 6936741474914936373286) (lf 57349)) (node (lf 1368227) (lf 927836092177694764) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 8043555121041219354652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033566376) (lf 105012487716872) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 92368641532038) (lf 3293511) (lf 12616958008) (lf 92368641532038)) (node (lf 129205167055019) (lf 1008911880586788928) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369477) (lf 113260972589096) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084153425) (lf 14094426194) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10134659219) (lf 3482023) (lf 846774590507515954) (lf 10134659219)) (node (lf 65424633258007) (lf 774698303697911824) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526963769369) (lf 113261375242286) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926621122665) (lf 6936723444023752441864) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698373275) (lf 105564055535640) (lf 9002956972751445442630) (lf 14698373275)) (node (lf 12685107357) (lf 92367030124568) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 927847084408291392) (lf 876647) (lf 876647)) (node (lf 909407) (lf 945837291782946836) (lf 909407) (lf 909407)))) (node (node (node (lf 1597575) (lf 3309863) (lf 129753513033766) (lf 1597575)) (node (lf 100617059377319) (lf 954870335063883822) (lf 100617059377319) (lf 100617059377319)) (node (lf 1941701) (lf 102265050841116) (lf 1941701) (lf 1941701)) (node (lf 9224444023324234301610) (lf 12819005460) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611119755) (lf 3342673) (lf 118759872987196) (lf 11611119755)) (node (lf 130304812884139) (lf 16107044931) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132995510293) (lf 6862972516317008347180) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255348851) (lf 129755190755384) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981044251920580612) (lf 3375485) (lf 945863679390810168) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 6862963493724590800912) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626072629275) (lf 9298239972726016966702) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 9127559176) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684894365) (lf 756694358065217564) (lf 9002984000946279481426) (lf 12684894365)) (node (lf 516155) (lf 1008901980485435416) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 131955623329876) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 458788) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 111062083518506) (lf 13221568645)) (node (lf 57727112241189) (lf 981884785264377910) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 954848890963263516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484331) (lf 107758515421220) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 3490139) (lf 118760544075846) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1135020368882270286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9002984002601856041108) (lf 8264979109117012951084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 909835989198389318) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 127550328897592) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 864770301345923088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 8265069186607118663734) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019293) (lf 6936741465019331723284) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319055) (lf 963877533110681628) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 927847081589604376) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443580645) (lf 138554572243056) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 5369167908) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 8707773023381373927466) (lf 13355901063)) (node (lf 1400875) (lf 963877535123947578) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 8855220874082240544808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449960527) (lf 891817740988891178) (lf 7449960527) (lf 7449960527))) (node (node (lf 1224996691971784712) (lf 3309923) (lf 15838576720) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 1008926176385433690) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 954857687056285740) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1098993770618060882) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 1008895936393117712) (lf 9003074060844199149628) (lf 84628054252196339615170568)) (node (lf 35738222026797) (lf 783712100156669976) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 138550948364346) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 801722103706828820) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830169) (lf 11275624488) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 1008923970718318616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1008926171352268890) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 972888576092618788) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 8707628905994274553894) (lf 90119)) (node (lf 10773348923201055662114) (lf 981891932693938220) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175328513094792527882) (lf 95667980976156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 891787499385962504) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033385995) (lf 3244363) (lf 655416) (lf 5033385995)) (node (lf 8633859947400709554314) (lf 1135012670153392192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 123156577386536) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577380161132323209296) (lf 14967046232) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 3195253) (lf 9002893911361545863218) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 79172890460176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159866687700) (lf 123156980039726) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528305946681) (lf 7305676339897124077576) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569877) (lf 113262784528408) (lf 972888576092667978) (lf 51131384569877)) (node (lf 12953559213) (lf 864785690750451736) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1008911877701107776) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 91263223513124) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3375405) (lf 1062940778772758566) (lf 1335443)) (node (lf 127005875314855) (lf 95665565057059) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806795) (lf 7822284264148849655836) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930661) (lf 846758098034458644) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187973) (lf 3277139) (lf 134153036005436) (lf 1187973)) (node (lf 1433647) (lf 16912449571) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 8264925065921484406828) (lf 134704738771155) (lf 134704738771155)) (node (lf 8255332403) (lf 909834889686761540) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108525670547) (lf 3506557) (lf 1098986069003108408) (lf 117108525670547)) (node (lf 66524816023577) (lf 774698308798349328) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 9297996782744185028662) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 846751500763332616) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 819744752848519196) (lf 9003074076237361938520) (lf 270359)) (node (lf 1564859) (lf 864791188308672536) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 123159664394326) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 13556596772) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3211577) (lf 11409260586) (lf 1105927)) (node (lf 31338833158153) (lf 1080971125167358006) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 9298140883638609985564) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823917) (lf 115461539381284) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 3318163) (lf 134153707094086) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 1080980471888609364) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106587207) (lf 8265006130714777223212) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681428) (lf 1062958370959122502) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642887) (lf 878301992559493136) (lf 1099008059235991608) (lf 14429642887)) (node (lf 138001394393267) (lf 117657408552976) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861204) (lf 1008906380142968886) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 103364025614356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 1008913529384468508) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 13825064984) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 8855401038958056620110) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 129749620293668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 9002956957358282653738) (lf 13745036271623)) (node (lf 32438613270539) (lf 1008913531397734458) (lf 32438613270539) (lf 32438613270539)) (node (lf 118211795902611) (lf 8264961092519480180776) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194319) (lf 12819251250) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023081257508872) (lf 3228009) (lf 129756465823826) (lf 1225023081257508872)) (node (lf 16443220117) (lf 1135026963804553306) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002144061472918) (lf 1008900882584829996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 127550328922204) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 1134996725959720976) (lf 107758314192964) (lf 3959660571)) (node (lf 68723570860077) (lf 927827290380009496) (lf 68723570860077) (lf 68723570860077)) (node (lf 106389051217826615441096736) (lf 1008908579166224442) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153060609606910140) (lf 7305757411287486660628) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10805813393) (lf 1008898686447255592) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 1080987063388209176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 1135030259722158176) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 118753162035236) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 107763280150566) (lf 1106053)) (node (lf 1368103) (lf 94568939716652) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 7084369465202851627036) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 972882532000006152) (lf 16846266603) (lf 16846266603))) (node (node (lf 1400971) (lf 3457359) (lf 15570108472) (lf 1400971)) (node (lf 33538124898341) (lf 14228676692) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 8855364989270316662824) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 15570108511) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 3252619) (lf 1098976173398655026) (lf 14161436819)) (node (lf 1107989974220161190) (lf 7084252365015470014480) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034163412) (lf 927837188803641390) (lf 15034163412) (lf 15034163412)) (node (lf 113643749955258445950812216) (lf 97865662087176) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958042) (lf 119859854393368) (lf 1098993765584617552) (lf 10478164998020239958042)) (node (lf 139101174472877) (lf 1008900880973791256) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876131) (lf 119860592590926) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 1098969576328445988) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 972868784883367974) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 837769597188259894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 113260167282716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 1044916484390510612) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11611119749) (lf 3408215) (lf 115461874925636) (lf 11611119749)) (node (lf 11142328850567594852366) (lf 954876383787122766) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704470319253) (lf 7084369473998944649260) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 945863680263340100) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 3408255) (lf 1098989367538040888) (lf 14295474325)) (node (lf 11511308769138242289688) (lf 7084369458605781860368) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1126021967331803290) (lf 9298023804341949300790) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 8707773004689676255240) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 864780749122306076) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 1008906378532012056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 123159932829786) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 753700) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 801734197529428010) (lf 4765048839)) (node (lf 10920940896786378440712) (lf 1135014320695902262) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271052884099088) (lf 1134992876326813724) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980484325) (lf 6376095780) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3473761) (lf 13556744266) (lf 13892706443)) (node (lf 16308953267) (lf 1008923975214694486) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 113261241024556) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576213) (lf 115461539381328) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346069) (lf 13087408144) (lf 9002920938456868274236) (lf 48929945346069)) (node (lf 102816351084699) (lf 9664659472) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 864793391090106426) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 9932767252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627507527822) (lf 107212853674012) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 15033171992) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8855446078252865290324) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 945863679390810148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 3227973) (lf 103366038880306) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 107214866939962) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 102265856147496) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 13154902084) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3195245) (lf 129756868477016) (lf 1204243)) (node (lf 16376021140) (lf 123158389522528) (lf 16376021140) (lf 16376021140)) (node (lf 66526426882133) (lf 7822239238048180518958) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880279) (lf 666607514057605128) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 107213658325016) (lf 9002956971651933814852) (lf 10537361555)) (node (lf 68723839311901) (lf 1134992876326060056) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345441441) (lf 117660629778496) (lf 141302345441441) (lf 141302345441441)) (node (lf 1056887) (lf 7305793440084505690132) (lf 1056887) (lf 1056887))) (node (node (lf 15100813457) (lf 107213658980392) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 138546787581976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 860268901815189512) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277077) (lf 972892974139195428) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 115459861659686) (lf 1597573)) (node (lf 56628540203047) (lf 878304193596047406) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 8855256896282189807644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1062924286098661384) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3211601) (lf 108864268189756) (lf 13624369291)) (node (lf 1351112876580225060) (lf 15033720928) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 64327403610181) (lf 9298167911833444024360) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541480) (lf 16375513183) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46730922074131) (lf 3506553) (lf 972880879511109688) (lf 46730922074131)) (node (lf 35737953558569) (lf 9297861653864642740240) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398212635) (lf 981880384332185646) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 111059801817096) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 10939727896) (lf 127550328897616) (lf 103914386186389)) (node (lf 16980091037) (lf 837765192095219736) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 138552290541646) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 972870983906312228) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3195187) (lf 11408965674) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 12215148598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 123155772080156) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358828) (lf 778276) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 774704907479498884) (lf 3211609) (lf 129755526299716) (lf 774704907479498884)) (node (lf 131403384938639) (lf 1008919579315667022) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 819749698234925100) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315731) (lf 1044942872669577284) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 119859854393379) (lf 1044950569250865208) (lf 1677910035)) (node (lf 67623924949035) (lf 102264245534736) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 123157516910646) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 882786895388770324) (lf 16846119099) (lf 16846119099))) (node (node (lf 778255) (lf 927848736091652124) (lf 778255) (lf 778255)) (node (lf 11806492703664705568800) (lf 981886979388424216) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 131956428636256) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 97861903990820) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 9002857878166480322602) (lf 13355786375)) (node (lf 127554691580040) (lf 927843788759089210) (lf 127554691580040) (lf 127554691580040)) (node (lf 63227757764691) (lf 8264916056523206393896) (lf 63227757764691) (lf 63227757764691)) (node (lf 9298240007368016167084) (lf 12819185706) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 14093533264) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 117660831383638) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 131952938975276) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 115455097012306) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846101) (lf 963859940119330832) (lf 945859282015502396) (lf 48932092846101)) (node (lf 9224227824150620029082) (lf 8855391997673941401616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 119859250413626) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 127553281785876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346525) (lf 819747502097350696) (lf 4362346525) (lf 4362346525)) (node (lf 1459221260487139394) (lf 963883575726948376) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257863) (lf 9298140915524447191126) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 108857020432420) (lf 3211529) (lf 3211529)))) (node (node (node (lf 756683911430455428) (lf 3162439) (lf 115460666966066) (lf 756683911430455428)) (node (lf 129204361732267) (lf 13087801408) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206032956583854226) (lf 7822284270745919422504) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974385) (lf 13556768842) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3285391) (lf 16375513180) (lf 5570207763)) (node (lf 31339772796967) (lf 1135039058432458864) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 8855274920576303972398) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 74770549080072) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 100066497314840) (lf 9003074065242245660740) (lf 12550627475)) (node (lf 106115557187757) (lf 11274616856) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564909216) (lf 12885884992) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007727) (lf 9002902902068126203924) (lf 1007727) (lf 1007727))) (node (node (lf 303139) (lf 878304193461829676) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 8264898035527627112476) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1080992019110461608) (lf 860280996443275272) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424537) (lf 1098997064119549988) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 7305676356389798494246) (lf 90117)) (node (lf 1400995) (lf 954870334929666092) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 8264916049926136627228) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 882810539452432392) (lf 1925227) (lf 1925227))) (node (node (lf 92368641532036) (lf 3342663) (lf 13153894456) (lf 92368641532036)) (node (lf 129204361715851) (lf 1080969474624847936) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327403610195) (lf 116559507521576) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242088) (lf 14093639762) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3506545) (lf 7969840214434912895026) (lf 10403094675)) (node (lf 65424633159703) (lf 819734300642705424) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987498068) (lf 116559910174766) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 70926621122617) (lf 8707610875103090622472) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 8043618171440365453450) (lf 107215269134360) (lf 972886377337913414) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 783720896249823256) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 954868682172563520) (lf 942183) (lf 942183)) (node (lf 909375) (lf 972858889547218964) (lf 909375) (lf 909375)))) (node (node (node (lf 1204363) (lf 3424553) (lf 134151559610406) (lf 1204363)) (node (lf 96218610196615) (lf 963877534318641198) (lf 96218610196615) (lf 96218610196615)) (node (lf 15839346884) (lf 837755300651417628) (lf 15839346884) (lf 15839346884)) (node (lf 1941613) (lf 9932890132) (lf 1941613) (lf 1941613))) (node (node (lf 1286283) (lf 3162451) (lf 12617220156) (lf 1286283)) (node (lf 15906218155) (lf 16107724912) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045589) (lf 7084333445201925619756) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 882810542942093372) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 972885277557686328) (lf 10182981046450943836164)) (node (lf 66524279136281) (lf 7084324422609508073488) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 1135002771931463726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 127552476479496) (lf 8255332411) (lf 8255332411))) (node (node (lf 12684861589) (lf 774708756574732316) (lf 1098993765584699474) (lf 12684861589)) (node (lf 516151) (lf 1080959575597105176) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 14228062292) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 12616957988) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1220741) (lf 3424567) (lf 11409162282) (lf 1220741)) (node (lf 31338833174537) (lf 981891933365026870) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 8043744272225569259548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 108864469516324) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301739535) (lf 3244381) (lf 13288308806) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 963886881576763476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 837764096744439852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867123) (lf 108864469598278) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 756694357259911184) (lf 129749620588600) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9298023783451228373008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 927841586850152502) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 765693306687799316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 981874339434151964) (lf 1564833) (lf 1564833)) (node (lf 140750441922720) (lf 981890277923356696) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638241477) (lf 16912449656) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 118753161838628) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 972870983906623530) (lf 13356032135)) (node (lf 32438747504683) (lf 981886984287633466) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 6863008542915004121128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449731119) (lf 105014769713194) (lf 7449731119) (lf 7449731119))) (node (node (lf 1225023080250851336) (lf 3342691) (lf 16375513168) (lf 1225023080250851336)) (node (lf 12685041813) (lf 1080983768276009050) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061571270) (lf 8265105209906579554348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147507) (lf 118753631895640) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054252200188107210760) (lf 1008913528579162128) (lf 9002902928456405270596) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 819740897712504856) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800657) (lf 8043744288718243676218) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609606975724) (lf 9002812830075578630164) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346513) (lf 13087604776) (lf 4362346513) (lf 4362346513)) (node (lf 15369674949) (lf 117655797940248) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 1135026961187274842) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 1062960569982205988) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 97867675353126) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1008900885470511148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519691862294538) (lf 8043564128240474112028) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266859) (lf 909832137216704520) (lf 8255266859) (lf 8255266859))) (node (node (lf 5033517067) (lf 3260747) (lf 14093533240) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 13825761358) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995624981) (lf 131952670539816) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132188991568) (lf 1564764) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161207443) (lf 3277173) (lf 7969939293626715226162) (lf 14161207443)) (node (lf 100617327796375) (lf 6198808649475800924176) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 131953073193006) (lf 123159866687700) (lf 123159866687700)) (node (lf 66527500640313) (lf 7453250292487068925960) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478020867438799962132) (lf 116561319460888) (lf 9002956974950468698186) (lf 10478020867438799962132)) (node (lf 12953559197) (lf 11543085080) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1135012667536113728) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 91264834125860) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1098969576328593446) (lf 1597587)) (node (lf 100617059360903) (lf 95665565229102) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806791) (lf 8265006121918684200988) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930605) (lf 882810540257738772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611119761) (lf 3293523) (lf 108864805060676) (lf 11611119761)) (node (lf 25841409253391) (lf 16912769148) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530389) (lf 783720901215895596) (lf 119311307530389) (lf 119311307530389)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295408787) (lf 3539325) (lf 1062958370958917688) (lf 14295408787)) (node (lf 66524279021593) (lf 9297933711458680799248) (lf 66524279021593) (lf 66524279021593)) (node (lf 1126021967331868874) (lf 105565330604086) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 882780298319167496) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 878301993364799516) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 12214255640) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 131955757547606) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 655396) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 127554758180906) (lf 1543577607)) (node (lf 57728185999397) (lf 100066497855542) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192721) (lf 8855446047466539712540) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 115455096930340) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3375457) (lf 13556645962) (lf 11745239183)) (node (lf 11289920815357025861650) (lf 116561319755860) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 65426915254343) (lf 8855301941074556616748) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724918087124272316500) (lf 111063492853834) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 837759150552727568) (lf 882808886426894396) (lf 14429905047)) (node (lf 103916399583387) (lf 119856431841296) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441861148) (lf 9298167919530025418806) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 107762072190996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237135) (lf 1080953531236483100) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 14227767320) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 963883578008715342) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3219847) (lf 134148203675684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 1062942977796309034) (lf 13745036271621)) (node (lf 58827831877675) (lf 1080966176089964602) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605361361107) (lf 8855256902879259574312) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194287) (lf 1564728) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3309929) (lf 134154512400466) (lf 9731956873)) (node (lf 12617924756) (lf 1135026965952036954) (lf 12617924756) (lf 12617924756)) (node (lf 9076798001593970114710) (lf 9298167914032467279916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 129749620613212) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107144219) (lf 1135014318145765392) (lf 1098986069003206724) (lf 6107144219)) (node (lf 68723570860061) (lf 981870486713761816) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 1135009369001230394) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1139548161054703804) (lf 7453331363877431509012) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12953329821) (lf 1080956280485314600) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 123153356161048) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1135039055815180400) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 6174670884) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 108862791794726) (lf 1138821)) (node (lf 30239724216359) (lf 107213927415852) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 7822239228152575868956) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 105012488011784) (lf 15906726091) (lf 15906726091))) (node (node (lf 1663115) (lf 3490127) (lf 15838576696) (lf 1663115)) (node (lf 59926403964965) (lf 14362894422) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076869) (lf 8265096200508301541416) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837160) (lf 15839256684) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 882808885621522488) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 85771570872336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 954858786567913518) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 9127264264) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478164998020038606868) (lf 123156241842200) (lf 118753430536272) (lf 10478164998020038606868)) (node (lf 139101174472861) (lf 94566053412888) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 123159127523406) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 11408850980) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 91265639776294) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 878304194132918326) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 116558702215196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144620) (lf 1062954525352886292) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1286277) (lf 3424599) (lf 118760409858116) (lf 1286277)) (node (lf 11142328850567594819598) (lf 963883583041880142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704738771141) (lf 100067101294636) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 972885278027612228) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 3506559) (lf 118753162035256) (lf 14295408773)) (node (lf 1531963) (lf 100065222246416) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 113261912113206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 74772965359624) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 10940022812) (lf 778267) (lf 778267)) (node (lf 11806492703664705601592) (lf 1080963973643681816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 131956025983066) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 15570108452) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 846770193803214890) (lf 9597689991)) (node (lf 128104447402121) (lf 864793393975787578) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756624) (lf 6715389554328785485864) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 139104127590573) (lf 127550328922148) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 3490145) (lf 127556905664586) (lf 11745222791)) (node (lf 12550824083) (lf 1008923977362178134) (lf 12550824083) (lf 12550824083)) (node (lf 103366625961301253300994070) (lf 116559775957036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549875) (lf 12818546768) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301641) (lf 927831143100301328) (lf 972880879511273532) (lf 31337759301641)) (node (lf 138001260109995) (lf 138548129792016) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 9298023806540972556346) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 115458653700116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 1134996726765027356) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 16107044888) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1008922872817385556) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 972885277557686308) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098481635332) (lf 3260741) (lf 107764085456946) (lf 9740061028098481635332)) (node (lf 90068884532267569981440010) (lf 1135009371618508858) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410953375891) (lf 8264979106917989695528) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 13154115652) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3244397) (lf 134154915053656) (lf 1543675923)) (node (lf 134153036513428) (lf 1135030262339436640) (lf 134153036513428) (lf 134153036513428)) (node (lf 48934106603545) (lf 819750797746552878) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880247) (lf 81372987424776) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 94568939094040) (lf 972885277826285636) (lf 10537361547)) (node (lf 68723570745373) (lf 774711497837576216) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668568) (lf 119859653066816) (lf 140752589668568) (lf 140752589668568)) (node (lf 1056879) (lf 7748515297854340235284) (lf 1056879) (lf 1056879))) (node (node (lf 15101075617) (lf 1134999476013858856) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 6715371533333206204444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 666607518017028104) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293461) (lf 115454895603748) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 118758396592166) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 11678277678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463941) (lf 819740902141902876) (lf 15906463941) (lf 15906463941)) (node (lf 16846250187) (lf 1098983321566609416) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3244369) (lf 111063291478076) (lf 13624500363)) (node (lf 1351139265865949226) (lf 15033983072) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 48933972254741) (lf 1080956277599633448) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663525096) (lf 105015306289202) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 15944596496389) (lf 3539321) (lf 103360267518008) (lf 15944596496389)) (node (lf 35737953558553) (lf 92368640737296) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 8855446057362144362542) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 9127460872) (lf 8389615731) (lf 8389615731))) (node (node (lf 12684861595) (lf 13087211544) (lf 129749620588624) (lf 12684861595)) (node (lf 139100905906333) (lf 864786790262095896) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990891) (lf 117661971955796) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 93464662720548) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 103365502009386) (lf 4630814725)) (node (lf 1384489) (lf 13087719478) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 131951865233436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091627) (lf 105015306240036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3277145) (lf 134153572876356) (lf 1171471)) (node (lf 855780147877691534) (lf 1080977171206242382) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098997070630109380) (lf 9297978762848117375020) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 89619861536784) (lf 1062964968028782648) (lf 1677910023)) (node (lf 67623924883483) (lf 9297996761853464100880) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725718605909) (lf 131953610063926) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 81370034765844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614215221262) (lf 954852741669879836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 141300197728417) (lf 102262634922008) (lf 141300197728417) (lf 141300197728417)) (node (lf 7852564517) (lf 15033368672) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 972875381952888868) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 9002893906963499352106) (lf 11208351879)) (node (lf 127554691580040) (lf 927848738104918074) (lf 127554691580040) (lf 127554691580040)) (node (lf 47834460741651) (lf 774711502937882664) (lf 47834460741651) (lf 47834460741651)) (node (lf 1957999) (lf 11409285162) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3195235) (lf 14496235600) (lf 1187857)) (node (lf 133603213631667) (lf 1135024764781297750) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415315) (lf 11543707692) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549845) (lf 1044950569250971730) (lf 16980549845) (lf 16980549845))) (node (node (lf 48932092846089) (lf 963877532305375248) (lf 9002956967253887303740) (lf 48932092846089)) (node (lf 9224227824150619963546) (lf 8265123208911926280208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 123157785346106) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 129752305074196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 837761900606865448) (lf 6509830173) (lf 6509830173)) (node (lf 1459212463387459588) (lf 981897974504865816) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257831) (lf 8855446079352376918102) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 1062958370958917668) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79174032212100) (lf 3211591) (lf 118759201898546) (lf 79174032212100)) (node (lf 102815948431499) (lf 927847087293972544) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 8265006128515753967656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946281) (lf 655423) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422740499) (lf 3375473) (lf 129757942218856) (lf 3422740499)) (node (lf 65424767508519) (lf 138549404860536) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769429) (lf 837765196256067630) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393833) (lf 846751500763168776) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111123) (lf 107214597963800) (lf 7969903275824812474438) (lf 14698111123)) (node (lf 106115557187741) (lf 954855485616750616) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 138551351017536) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 7969903248337021779988) (lf 1007711) (lf 1007711))) (node (node (lf 319523) (lf 864785697394393132) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 756690507358601244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 9127321608) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490073) (lf 129749620588580) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 7453250308979743342630) (lf 155653)) (node (lf 1466531) (lf 963864889196724268) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 774704905868115996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 882780300131205128) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3162443) (lf 13288128568) (lf 1138699)) (node (lf 6862972516324592599178) (lf 105564055994432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972369429) (lf 117659019165736) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577312605488510992464) (lf 14497079384) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 3539313) (lf 846774592655032370) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 864770297587499024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 117659421818926) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528306077785) (lf 93467615510536) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 1335320) (lf 1098987168514932806) (lf 1286173)) (node (lf 139100906021037) (lf 819749693805658136) (lf 139100906021037) (lf 139100906021037)) (node (lf 942187) (lf 8043744292016778559552) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 1098959680724238356) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335435) (lf 3162411) (lf 846767993437749286) (lf 1335435)) (node (lf 127005338443943) (lf 981891932828155950) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 9297996768450533867548) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 860285395295158292) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1417355) (lf 3195219) (lf 127555966140476) (lf 1417355)) (node (lf 15906349229) (lf 1335416) (lf 15906349229) (lf 15906349229)) (node (lf 64327135043605) (lf 95669054717996) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 891820491177246788) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 3416479) (lf 107758314094648) (lf 10182981046451145187332)) (node (lf 35737953443865) (lf 94567664025616) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 7822257256844736544822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266875) (lf 129751499767816) (lf 8255266875) (lf 8255266875))) (node (node (lf 846764701413228692) (lf 878296495806578716) (lf 9003074072938827055186) (lf 846764701413228692)) (node (lf 516143) (lf 95665565057048) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (node (lf 8658067577) (lf 13153894436) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1613957) (lf 3506487) (lf 115460130095146) (lf 1613957)) (node (lf 57728185999399) (lf 1008913531129298998) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 8265105201110486532124) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726061) (lf 108858027065380) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301985295) (lf 3277149) (lf 127556637229126) (lf 5301985295)) (node (lf 1466419) (lf 981901280086278228) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 9297996777246626889772) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727597867093) (lf 945864779774967878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 774708755769425936) (lf 134148203970616) (lf 14429642899)) (node (lf 103916399648939) (lf 113259361976336) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 8265123229802647207990) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 9002776801278559600660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 981891931620196380) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 1008911876090232856) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 8265096221399022469198) (lf 16443613413) (lf 16443613413)) (node (lf 1157563658807279808) (lf 6174474276) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 93464663031850) (lf 7305658333200028598407)) (node (lf 25841543503883) (lf 981891933633462330) (lf 25841543503883) (lf 25841543503883)) (node (lf 120410953392339) (lf 7084369471799921393704) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194347) (lf 93464864456746) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023081257508878) (lf 3178857) (lf 118761349382226) (lf 1225023081257508878)) (node (lf 16443220147) (lf 1080983770423492698) (lf 16443220147) (lf 16443220147)) (node (lf 8191327264458147414166) (lf 963864886311043116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1044953867785855064) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054252200188107194376) (lf 1080953530431176720) (lf 9002920942854914785348) (lf 84628054252200188107194376)) (node (lf 68723839311931) (lf 864776894657298456) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555735073) (lf 8265105217603160948794) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131196) (lf 972858889278521364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830161) (lf 954870334661230632) (lf 6509830161) (lf 6509830161)) (node (lf 14295801989) (lf 1008926169741606936) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 1080987063925211232) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 1098989367538040868) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 11140530214) (lf 155659)) (node (lf 10773348921001831055364) (lf 1008913530458210348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 8855220867485170778140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 105012487913480) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171595) (lf 3293515) (lf 14496235576) (lf 1171595)) (node (lf 8633913991695749628042) (lf 13826023502) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 11275272232) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 778332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013756563) (lf 3309941) (lf 9002956961756329164850) (lf 12013756563)) (node (lf 135801968418983) (lf 6346382602065745772560) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376788) (lf 11677925422) (lf 14564376788) (lf 14564376788)) (node (lf 113643749955258445950943320) (lf 765686708812726280) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164982626875818004) (lf 117658683621400) (lf 1098989367538188362) (lf 10478164982626875818004)) (node (lf 16980123837) (lf 954857684640038936) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 116562057658446) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 972868784883023908) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 846767994779959334) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 107214061633582) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 864776898415689756) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792429613) (lf 882786897200971796) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1286289) (lf 3342675) (lf 111063828348996) (lf 1286289)) (node (lf 61026049810471) (lf 16912449603) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319301) (lf 9297942734051098345516) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 107764957970500) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 3359103) (lf 1098987168514752568) (lf 10537312389)) (node (lf 11511056563710617518104) (lf 95667175669776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 999919527894007962) (lf 7600923349557583544374) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 846751502105542664) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 837759151358033948) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 927841584031383576) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 14362280022) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 14093533220) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 129753781469226) (lf 2617319431)) (node (lf 57727112224777) (lf 107214598504502) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513271053890756686) (lf 1008892086491807772) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104396091565) (lf 118753631862820) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892722831) (lf 3408225) (lf 115462277578826) (lf 13892722831)) (node (lf 12550856883) (lf 1135023667417153620) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 864785694508711980) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 111057050501194) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13745439023113) (lf 864780748316999696) (lf 882808887232200764) (lf 13745439023113)) (node (lf 138001394393259) (lf 123154966773776) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492372788973043740) (lf 1135007169977974838) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419772) (lf 108861583835156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564823) (lf 1080971123422527516) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 14362001432) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 9298122896727891165262) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 103359462211620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 1098971775352143914) (lf 22541666230281)) (node (lf 32438747488267) (lf 1080971125435793466) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410819158163) (lf 9297978760649094119464) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943823) (lf 12819333180) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 3342697) (lf 14496268376) (lf 10805715081)) (node (lf 16376103090) (lf 1080987068958376032) (lf 16376103090) (lf 16376103090)) (node (lf 1777753) (lf 1135001672419835948) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 134148203970623) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107389979) (lf 89620666875928) (lf 7969939303522319876164) (lf 6107389979)) (node (lf 35738221912093) (lf 1008892084880637976) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095471648) (lf 113262583201856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609204256956) (lf 7748479269057321205780) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 15100813469) (lf 1080956277062393896) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 1135030259721961496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 12818571356) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 129749620490276) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 111061815083046) (lf 1204357)) (node (lf 30239321546759) (lf 1135001675037114412) (lf 30239321546759) (lf 30239321546759)) (node (lf 14698504331) (lf 8043600157037493141532) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 74773166784520) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3539279) (lf 16375513144) (lf 11476787339)) (node (lf 59927477723179) (lf 14631067738) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672078421) (lf 954855488033030184) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507124990184) (lf 15838576735) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220629) (lf 3424633) (lf 909830483788398648) (lf 1220629)) (node (lf 1107989974220062870) (lf 8043483056850111528976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398278219) (lf 8265105211006091182126) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 103363220307976) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020239958036) (lf 123158389325848) (lf 1062968266563715152) (lf 10478164998020239958036)) (node (lf 12684992669) (lf 1135001672419213336) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 131955220676686) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 909820588183601188) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 1062940778772955174) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 864791194952532022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 117658213859356) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314407980) (lf 1062930883168428052) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1417349) (lf 3473751) (lf 13154091076) (lf 1417349)) (node (lf 96218744414351) (lf 981897981551394894) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 7822239236948668891180) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 107764958068804) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 3539327) (lf 6174670904) (lf 954848892909928580)) (node (lf 33539064487979) (lf 819734305072136208) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 116560447045686) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 1062924286098538504) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 13087506460) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 1135007169977434136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 14630715482) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 15838576676) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 846770194608521258) (lf 10134560903)) (node (lf 11342758024) (lf 12483584058) (lf 11342758024) (lf 11342758024)) (node (lf 1728595) (lf 7084324435803647606824) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 129749620613156) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706439) (lf 3514795) (lf 129755928952906) (lf 13892706439)) (node (lf 16308986035) (lf 1080981571400237142) (lf 16308986035) (lf 16308986035)) (node (lf 103367511432038939215151126) (lf 119858310889516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662549) (lf 129755190755408) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 954852740864573456) (lf 1044938474622943292) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 7822347307946563190800) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 113262180548666) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 118757188632596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830105) (lf 1135014318951071772) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 983064) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 8265123247394833252438) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 1062957271447273508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 3293509) (lf 108863597101106) (lf 92918464454791)) (node (lf 102816082665643) (lf 1135014320964337722) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056162730178) (lf 837761897721184296) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040714415) (lf 13289119814) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 3260781) (lf 15570108508) (lf 1812111379)) (node (lf 16376103060) (lf 1135030264486920288) (lf 16376103060) (lf 16376103060)) (node (lf 66526963769431) (lf 9297978763947629002798) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 7231790284410349322248) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 107213926793240) (lf 9002983993249698086980) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 819747494782369816) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 123709958062240) (lf 123158187999296) (lf 123709958062240) (lf 123709958062240)) (node (lf 1056863) (lf 7969876226739257507860) (lf 1056863) (lf 1056863))) (node (node (lf 1008911880453062800) (lf 819749701120606252) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023109831) (lf 7084306414808068325404) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 105012487553032) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326229) (lf 118753430536228) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 11140825126) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 13087653934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663173) (lf 9297978754052024352796) (lf 1663173) (lf 1663173)) (node (lf 16846250155) (lf 105013292859412) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537279627) (lf 3260753) (lf 12617121852) (lf 10537279627)) (node (lf 1351139265865949220) (lf 16107044899) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 64327403610133) (lf 1134999473396580392) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 1062954527366152242) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 3187075) (lf 1044938474622779448) (lf 46731190542357)) (node (lf 66524816023607) (lf 7822176171160722800656) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 1008901982096457774) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 115457848393736) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805813397) (lf 138549404860440) (lf 134148203970640) (lf 10805813397)) (node (lf 9298023808194401632412) (lf 11677319192) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925315) (lf 119860995244116) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 1062942977795899428) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122437) (lf 3309875) (lf 107763548586026) (lf 1122437)) (node (lf 31338833174565) (lf 927848737836482614) (lf 31338833174565) (lf 31338833174565)) (node (lf 999912930287337614) (lf 10469965852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175177963) (lf 12818251812) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973579) (lf 3359067) (lf 13288210502) (lf 1140973579)) (node (lf 1071961176664260774) (lf 1080977173353726030) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 972894631594852500) (lf 7084387488397454164012) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 107212047581200) (lf 1098993765584617528) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 105562780467216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 12214796342) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 954870333855924252) (lf 1319067) (lf 1319067)) (node (lf 106115624304800) (lf 1135009369000722456) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 138553498501216) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 103358120001572) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8707755008982864412714) (lf 13355835527)) (node (lf 127554691580040) (lf 954865386523361338) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026216531) (lf 9297933724652820332584) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211023) (lf 860290894329774122) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361898505) (lf 3228003) (lf 753744) (lf 44531361898505)) (node (lf 133602945163411) (lf 1135024766928781398) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415303) (lf 138550008840236) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 1062964968028889170) (lf 16443547861) (lf 16443547861))) (node (node (lf 84628054144109948558278664) (lf 981874338628845584) (lf 9002983988851651575868) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 9298140877041540218896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 131953878499386) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 134150351650836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214797329) (lf 864783498371137576) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259480481796) (lf 116556286296088) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 1008923972329013334) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 1098987168514752548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 756683911430455428) (lf 3227975) (lf 127555295051826) (lf 756683911430455428)) (node (lf 129205167038635) (lf 954868685058244672) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 8855301938875533361192) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 1564752) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570256915) (lf 3408241) (lf 134155988795496) (lf 5570256915)) (node (lf 30239992635415) (lf 138551552344184) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332377) (lf 105564793733166) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528440393785) (lf 882780298319003656) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627467) (lf 102265520603160) (lf 972886377069412422) (lf 12550627467)) (node (lf 139101174472891) (lf 1008898681950502936) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 7896134310629814681664) (lf 876645) (lf 876645)) (node (lf 974959) (lf 972858889278717972) (lf 974959) (lf 974959))) (node (node (lf 352291) (lf 11544059948) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 9297915703657241051164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542568) (lf 12818907144) (lf 128108541542568) (lf 128108541542568)) (node (lf 3244315) (lf 1099008059235991588) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 765703201487142950) (lf 548869)) (node (lf 10773096719422698307588) (lf 981879287706239020) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175256455500754599946) (lf 7084333436405832597532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 891817738707189768) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885902347) (lf 3195211) (lf 13556596792) (lf 2885902347)) (node (lf 8633913991695816810658) (lf 107215269593152) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995625029) (lf 119858042454056) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242064) (lf 14496292952) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161191059) (lf 3178869) (lf 7748515314347014651954) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 9663873040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687700) (lf 119858445107246) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528306077753) (lf 6936741458422261956616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025429) (lf 1597464) (lf 945866977925791818) (lf 33537051025429)) (node (lf 139100906021021) (lf 837764092583575576) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 8855446067257749012544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 11140382756) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3309867) (lf 882796790993584166) (lf 1597579)) (node (lf 100616656707719) (lf 1008913530592428078) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 105563585773596) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 105013293023252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10537279621) (lf 3227987) (lf 129754989428796) (lf 10537279621)) (node (lf 129754989961386) (lf 1597560) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311307530437) (lf 8043564137036567134252) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896947) (lf 891820484734795844) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312403) (lf 3441021) (lf 1044942872669356088) (lf 10537312403)) (node (lf 66524816023593) (lf 8264916043329066860560) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825607806998102042) (lf 8043618185729653817398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255135803) (lf 134149546344456) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 878297595318222876) (lf 1098997064119582808) (lf 270363)) (node (lf 1581247) (lf 1135002771930857496) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 119861129461846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 13288128548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 118758665027626) (lf 13221666949)) (node (lf 57727112241161) (lf 1080963977066709046) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412305) (lf 981870488727535644) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 111057050353700) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3293533) (lf 129755660517446) (lf 9731956875)) (node (lf 11289920815357227327522) (lf 1008922877850550356) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1761367) (lf 105564659515436) (lf 1761367) (lf 1761367)) (node (lf 66528306045013) (lf 108858027245638) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 819744752043212816) (lf 1099005860212703288) (lf 12282159239)) (node (lf 103916399648923) (lf 116557896908816) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 9298140897932261146678) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 9932570644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 1008895937198424092) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 1135012667535654936) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 8855392031758801862734) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 127550328602660) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3506497) (lf 1062942977796210730) (lf 1122313)) (node (lf 58827026571307) (lf 1008908582051905594) (lf 58827026571307) (lf 58827026571307)) (node (lf 133605092925651) (lf 100066832859176) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194343) (lf 1044928579018416170) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3211625) (lf 14093615186) (lf 10035389081661512728584)) (node (lf 16443138197) (lf 119859854639194) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002144061571222) (lf 981879284820557868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1062968266563772504) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 107212048367632) (lf 972885277557784644) (lf 1269787)) (node (lf 33539064438813) (lf 10469212184) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537232) (lf 8855419042361449857082) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153060609606975676) (lf 1062930883168108564) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6510092321) (lf 981877088682983464) (lf 6510092321) (lf 6510092321)) (node (lf 15369543813) (lf 1135026961187029016) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 9298240000213807661152) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 115454224498724) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 103365233573926) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1080958479508570156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 783712105122873372) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 945860934235734024) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 3359055) (lf 753720) (lf 1269899)) (node (lf 1417261) (lf 14228414548) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 138549740404776) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 15570821224) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 3342709) (lf 972875382221635634) (lf 14161240211)) (node (lf 855784546461073558) (lf 6420169578360718196752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15034163414) (lf 138550143057966) (lf 15034163414) (lf 15034163414)) (node (lf 113643749955258445950943288) (lf 765686709618032648) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 117660831105048) (lf 9003074068540780544074) (lf 85837127663781805736280084)) (node (lf 106115557073053) (lf 963864884028997656) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876163) (lf 117661569302606) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 1062940778772611108) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1089541) (lf 3408175) (lf 846767995585265702) (lf 1089541)) (node (lf 127005875298439) (lf 1135014320159031342) (lf 127005875298439) (lf 127005875298439)) (node (lf 43435743043599) (lf 9298023790048298139676) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 81370236551188) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1417361) (lf 3359063) (lf 13153992772) (lf 1417361)) (node (lf 11142328850567594852390) (lf 16913031292) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 117112149942421) (lf 6863008545114027376684) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 945863686705791044) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670533) (lf 3383707) (lf 1062960569982206008) (lf 117108525670533)) (node (lf 11511308765289750265880) (lf 783705508053106704) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126021967331868826) (lf 8043645207327418089526) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 8707754990291166740488) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 878304192388087836) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 981884780365135896) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 138552827412566) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 14496235556) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 134151828045866) (lf 4764803079)) (node (lf 57728185999369) (lf 1135007172595253302) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513262256791076880) (lf 9298167905236374257692) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175177901) (lf 12818546724) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222795) (lf 3440993) (lf 118760812511306) (lf 11745222795)) (node (lf 12282388627) (lf 981902379597906006) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 9298023798844391161900) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250566740) (lf 1044946171204460618) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759301653) (lf 10939924496) (lf 909830484996472892) (lf 31337759301653)) (node (lf 138001394393243) (lf 131951059927056) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 105565599039546) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 111060607123476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564815) (lf 89620667629596) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 14630469656) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1008919574282502222) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 103360267517988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 11945836594) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 102265521111098) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133604958691475) (lf 7084387486198430908456) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040943791) (lf 12617244732) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 3178861) (lf 127557845188696) (lf 87970662170760)) (node (lf 134153036513428) (lf 123156242038880) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332287348821) (lf 7084369475098456277038) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 1062977062656868447) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957988797898440714) (lf 107212852920344) (lf 945863680062013508) (lf 85232590957988797898440714)) (node (lf 68723839311917) (lf 85769960259608) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471083827036192) (lf 116561118134336) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056891) (lf 846758099980615700) (lf 1056891) (lf 1056891))) (node (node (lf 12953329809) (lf 92369916461096) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 131949449314328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 127556167467103) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195157) (lf 134148203872292) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 11140726822) (lf 1335429)) (node (lf 56628540153895) (lf 878301994572759086) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 8264961085922410414108) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1062954524547579912) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3178833) (lf 107764756545596) (lf 11476885643)) (node (lf 59927477723173) (lf 14631329882) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076821) (lf 1008898683561574440) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753663541484) (lf 16376127604) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496403) (lf 3449251) (lf 945859281344233528) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 8264843985735028801552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 963865985822670894) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 107761266884616) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361557) (lf 131954482479128) (lf 1098997064119550032) (lf 10537361557)) (node (lf 16980091053) (lf 819750793317302296) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 13825409102) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 93463857414180) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 8560262118987189125158) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 119857237147676) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 1564708) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1417373) (lf 3490135) (lf 127556503011396) (lf 1417373)) (node (lf 131403384971431) (lf 1008919577168183374) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771093) (lf 8264961094718503436332) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 107758515617860) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1335363) (lf 972892974139195448) (lf 1237015)) (node (lf 32439015923739) (lf 7084387473004291375120) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 119858981978166) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 9932406804) (lf 16846250171) (lf 16846250171))) (node (node (lf 778263) (lf 927831143905607708) (lf 778263) (lf 778263)) (node (lf 11806492703664705601568) (lf 12482723864) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693605) (lf 138553095848026) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 16375513124) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 8707709972986590625834) (lf 11208302727)) (node (lf 15570641062) (lf 13087752250) (lf 15570641062) (lf 15570641062)) (node (lf 50033618231379) (lf 94569274638376) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484269) (lf 12819152934) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892968591) (lf 3539297) (lf 134153975529546) (lf 13892968591)) (node (lf 16308920467) (lf 117658683899990) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215052822) (lf 123156845821996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 134153237332048) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945329673) (lf 954870333050617872) (lf 1062952873400860732) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 8265096187314162008080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 116560715481146) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 9932865556) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2214830097) (lf 774711505823563816) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 16912449560) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 981902374564741206) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1098986069003108388) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92918464454789) (lf 3342661) (lf 11946033202) (lf 92918464454789)) (node (lf 96218878664843) (lf 12886237248) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929188018558074372242) (lf 105564391079976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855513644349823500462) (lf 13288333382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3342701) (lf 15838576732) (lf 3422724115)) (node (lf 1499191) (lf 131954482544752) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 7822257252446690033710) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 9127100424) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 107214061027352) (lf 1098986069003305028) (lf 14698127515)) (node (lf 12953559227) (lf 864783491727163416) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668512) (lf 131954281152576) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007735) (lf 882786896999645204) (lf 1007735) (lf 1007735))) (node (node (lf 1335331) (lf 837764099630121004) (lf 1335331) (lf 1335331)) (node (lf 118211393151111) (lf 92369446043676) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582820) (lf 74773166325768) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375385) (lf 1044953867785797668) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 127554489745446) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 927848737299611694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1941707) (lf 7084387479601361141788) (lf 1941707) (lf 1941707)) (node (lf 15772246187) (lf 81370236092436) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187979) (lf 3293521) (lf 115461338054716) (lf 1187979)) (node (lf 12684992683) (lf 16107462768) (lf 12684992683) (lf 12684992683)) (node (lf 64327672045637) (lf 6715398563727063498796) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986913395) (lf 107764957872184) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046451145187346) (lf 3219847) (lf 1098981670956531768) (lf 10182981046451145187346)) (node (lf 31339772715033) (lf 6420241635954756255760) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626072694811) (lf 1080959576134516782) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615707) (lf 118756383326216) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 138551552344088) (lf 972892974407680082) (lf 103914654638229)) (node (lf 532543) (lf 954858784151683096) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 123159530176596) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 11945787428) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 108863060230186) (lf 10000343173)) (node (lf 22542605918217) (lf 954870335600754742) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 138548935098396) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507057873069) (lf 107764957872164) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973575) (lf 3391835) (lf 115462009143366) (lf 1140973575)) (node (lf 1071961176664260750) (lf 1135020366734786638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070630109332) (lf 102266124582956) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 734172510832263184) (lf 118753430536248) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 7822284257551779889168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 138550679928886) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 93468420816916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 963859940924637212) (lf 1319063) (lf 1319063)) (node (lf 140750441922748) (lf 12885426200) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 16107110512) (lf 15906709733) (lf 15906709733)) (node (lf 17248952545) (lf 107756703383588) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 909820588586516522) (lf 11208417415)) (node (lf 15570641032) (lf 963872585778118714) (lf 15570641032) (lf 15570641032)) (node (lf 102158438020456222141603906) (lf 95668786282536) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991))) (node (node (lf 44532435656713) (lf 3260771) (lf 15570108496) (lf 44532435656713)) (node (lf 133603213598867) (lf 1008926174237950042) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 8265096202707324796972) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 1098993765584617535) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84628054252200188107210772) (lf 981891930814890000) (lf 1098981670956793916) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 9298167898639304491024) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 12483231802) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 7748434233061047418900) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346521) (lf 878307491728326696) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 981902372551442456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 9298167937122211463254) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 111056043720740) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92368171745412) (lf 3260743) (lf 134152364916786) (lf 92368171745412)) (node (lf 102816082649227) (lf 981890282822516800) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076883) (lf 9298023796645367906344) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129722695761) (lf 778320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3457393) (lf 134156257230956) (lf 5570453523)) (node (lf 65424633258023) (lf 702640708586242064) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426865689) (lf 864786794020339758) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528440295481) (lf 91268592222216) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111115) (lf 107214866432024) (lf 7969939304621831503942) (lf 14698111115)) (node (lf 12685107373) (lf 1080956277062172696) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 8265069192104676802624) (lf 942181) (lf 942181)) (node (lf 974943) (lf 7969939277134040809492) (lf 974943) (lf 974943))) (node (node (lf 417827) (lf 13087637548) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 94568469331996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582760) (lf 860285394489851912) (lf 131957033582760) (lf 131957033582760)) (node (lf 3391773) (lf 93469628776486) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p36316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dc2ef82bea5e73edc978c7431f614a26091928907bd208e48b8822916f235445b4843922e210a977c06d1e254bb636583df25d721d448652e98fe62432973c05b25c208d215cc7a105720742972c0630bca1002971c2050e5e1ca417052e181a6033c01643df878e0f7a96fc597004208d296ec5510f6e15aa96dc7b709fa150c08e8b7724ba4b3296ad2d50906127424c8f72a5b30d8c96852d5a5aa12442468f74a5ab3dfc252916ca5434b5495092d796f20c6c63352a1864a4a8296acbbf1a560c7c63b447787aa11da969c36d25a3150c95a52cf875a032c8fb52cd83b20d8c45ec169031d22c63d78555258e115c45e88bf125e249446588b1250606a426a52cb8b7e17f2964c7af09f6150c5bb81db11ae063c402c86b10094ad60f392b4a58f05b439384570a454b1639783568adf15442b743e980820fa2961c5db0bf92f8627f84fb09e22f82632c6670cca169a5d4c8cf122b245c48a4b778aa2076c2a1856a93bf277c5d48b77063a2dd25d4c329064631924efc32b06420c9c5d44971a58625c419489dea5870cac1938982a583176c2fc4f859f0a45dc24791a2a57f1e243c88762a57b0f1c01c812125120f7a23bc6bd08ed4aee85d8f5d091e43aa23bc11108ed4ae65ea806d16a14ade3dc92412552169a4f8c9f1150e0c944cd52b58aa21edc2b5924923794ace1e9861f0b4d4ac62cb8021046d0d661d48358a55f041c23c4fd3a5524aaa7e8cfd1090e11fc7e94fd19fe2124c7e852ad85c200b413f817d06b54aae02b823688eb156c2ae8474a553178c2ef87a0859307fc16452a787aa041c23b52a58e5e0d62920c7b924814a8e1ea8476a5432eac18c8bbea53f23ac3eec8c90fb94a7618a814700fd45ae1e885d907f9459686490d7084e438a8b1d16322ca109c8b551e98402176c119482da3d220b294dc0c105650d6e1d4835aa5330ea4397835aa52f187c04d828a85830eb41605295874e07ac1de5293857a4a46339866f0b4d0f6e1e383daa51f13e427b8dba87871f0c1e1528d9e8e3c4c0ab908ca5171e9c3a748278796183441381fd011609c21f0c5b507c121d646488748fe723243f9528990ee1fd642e87f4a50f07b43cac7950f0e15da942c5930b2a1cea8e0c5e523814a0e27d856aa5031f0c2bb527f8896079493ec0c124f723443f3c9010fce039293cc7c303e60f0293bc65f074a030415848fd9246249447e5275872649ce3de83c0876f1ea41cf81e706de0eda938c65f0c561a1a937c7ab076949b62a887b3089615b2935c1ef078148be1e385b507b9478e2d98033245d45e62d991e29faf07c492b45798f8615e241bc91d106d15e62ac81f30af13f567ea85bb0b6e45e27eacfd50b663f5a934c11108f50c161d18304a4cf1f644375247873e491a932c03507b941460fe81ff20a10b7601691c505ba0c4a931c85f24c324bc416525f8aa215b40c6c18d24bb23343ffc9250ffd496e39587290b4d49660f79257819603ba92acfab202e08fc78d4235840208d28e0c2012381494e11f8feca4a30e9c1e1524f83620392926c72d0ed110fe2af80d7087d492e398846b0a5d492643388d391aa234a923c1e70771491602191f30059490e393816d0681490633287a0a47f07cc1e152218b0e488431b523d894a03dc091523b8b62083291cc5d300a20fca91bc23f041648d6038923390221f6648f87d8a46319ac34b522f83f248b614b820ea4571cbc3d052298f721d8a913c8f31025489631785850d99488e457892f0fed4886477891d11b1487e3a184a30d9948763028632a43707e4148820ea43302e40cb819d03a1485e1ee92158c6e484e43888f3922223ca908c1a101da02e23e8c7d112161b32907c6f902960c4a442c885123a21b2906c5b9007212941f0520b8d1e1a343d05209892203e409152078b76083a902c6f90296139a901c1db037615ac403892f1195480609191ff902a1fc647c87f0a3fb1fec46a8918a3f719a434b51f9838206fc1608799062947de33582c09227210449789128d371cb42974083812202e2040c0830022020231cc5590af118d631c857d0c691a5634a878b0d3547d630286368b0316042f751f3820604040e851f19862302421fc675087d47761d682be9f37157c33a84428edb0a547cd476b8ed61e1c3b64007800e000c8ee51ef8abe10fa8f6c8211103232444051eb8f0a1a2449691e9925e23ea43cc91d11091f263e48878a3cf21e448e88e49f2b181c3028f94904b247441251e590f6221a8ecc60723b1478e3a2863691531f4445451e1800e00048efc5cf07e1239e2f887cb8f96239a41dc7d1107521ee3e5887aa3bb181420451db91122444453481d903a247c41c51d991de18da413c4090faa209a8ebc885123a23ba8eac7a70d11223648f881c85770eb415d47d58faa22328e9c7ad0e21474625a91ce9037247440d51cf879e0fa28e6c0e9239723448e4c9010fcd471e0a28149005947160a3814300590f061d383c0a3871a5c2df8698a383018c11b51bf8ab6103c21f51bd873e0eda8ddc07500ee00b25f1c4fd09f613bc5f15137a26e11fc2499120a26f448c2439136a3731e343c583d107a6110a105c1f9041546de3c7878702ea0d628dad0a70cfe42928d9c05b00be07428d8c48109263e028d7c3c709360f6a8d6c295052e3e4a8d5c1e70769) (ReplayFast.packedGroup 6 0x4cda9bdc44b265d4de63df9324a6571974995537781824dd68de9373a68203929b8c0c901dd4dbe32f936aa6db09d48ee536ba68a24143435369830214c29b3c80512554d960b6872706854d8e02b8234a6c30a4c7ff530ba61615b2927d24f03214d7e2ed8234a6bb4d048de535b827e058a9acc1ed0aed4d5e2ec843aa6ab05dc298535388ca14aa9a8c16b0a7e149638f8524a69f103c298533983b64ce29a6c40f087d4d2e39091ab0cbe098c990c8fb24c2213499082b0a693240c3445347881e1dce0c087390a611a2e1a1826123b91a1634587730d094d160ec93438f6a46f29a0c7e910cd4cfe06591dc853b46f414e882b10c94cf63db91bca677194436b8762a67349b499bd25d03214cd632591faa66705ac0c8533181964c6a997c7b7237a4cb6924856ca657030c21853298b8217f2993c8ff0d114bae97586ce920b21a4482532583e215da991d31d0add1fee3fd8866a64306c41a1531f82d61c7c22b8522a63b234c481531b8cd6477298cc67523b94c5e33182b2a62b170c2ec85fca5ab4b5495d53139e3e3c5c24c8f26a623039c949d2930d114c3e454887291fb23f43a8530d8ad64c2e3a8930991f22332983d26d2396039a982c2471f654c0e47c8750a6030e9c1e152e791ba232a963c7d311954ade029805503a1003e0078808a55b16fc2fc51cd88964734936529d8376237a94dc0e50d0e4a4e3f58904a50719a422052818b724bb2938c5bf258149be3348690a4cb030c073525f9f4a16e47db52418f5248fe2a2856aa47b12347a5523b8cd60af242bc85711ad48de10092b6a43f081495642b9875a0ae290cc04324310b761d582dca40715449015217878e485a15fc201057d22c637388b0a4370eac94e5211875a4a4a7e9c2011fa5481e0ed925ea3f300cc91b51df84024b9a8d7c7af250546ae3d3927093e316cc90f49718aa64b1a49ac72b2481209e0458826926725c44f84931874a4a6a497c559250124b61cf926e87c30f1c1f04925878e4992491c7c10d2d247e0e191f8923b1efc91f49178792477a488c037240d242e2dd921a920307e491d48d5807a4842464c0392479081e0fc820687730e7c1dc42b1874a0ac2138c1fd04e109ce0fe827284df07f4137440d879610322b6c5510ad90fb61e483ec87e70f241f9430787460c1a10ec1fb0439086e0fd821a843f07ec10f42b3874a0aca204c3cb08110c261d18308867f0e8419f42af874a0aba106c1f9041908260fc8208841f07e410742cb83fe0b2a163c1ff058d23061cf91aa876b0e7c1da43b3873e0eca1d8c39f07610f761e383dc90d700e48d743d9878e0f62230c3cd08c10fbe1e483ee87e30f241f8445f879a117a292c5530a4910c62ab84308ffb21ac3fe486990d621a242bc86b10ad211e4358846906b21ac41a47eb90d61faa0ddc8d50375200e46a880291272354449485d91aa23023f4c8d50fd11fee46a87fa9033217440c47df90ba1f7a41fc85d107d003e464800e918f2324463489f9192227a455c8c9115523fe48088fe912324044484831920220c2415c901105522ce48b88b291f3249449148bf924a22fa427c925109d237649788dc8fa724bc3e948af925e22ba447c92f111d2136497884c908324bc42048e391f2242a462c8f9118922ee47c88ba90b723e442d484b91f2212a0b7c91102dd230e48888c29137244444d48899222222245cc91f1171226648f88989093247c424480d923a20323e3c91d0f8d228e48e88a28f0b24d43c248e192621e1246fc9330f09237649687848b0f237c2c348db91ba161a46cc8db0b0d203646c85869017238c2c3480991c2161a0ddc80b0375201e40481ba8ffb20340dd47d3900e06ea0b7c7fd02dd003e3e9800e8f9f1f3c00747cd8f9a003a3e3c7c7001d48b60fc85b324590cf61d0833c86830e841a0434387420d0a293c5530a4d148e2a9852289ab155426a44d38aaa134a26bc55509ad10ce2ab8432880f0f2c203440b8796102a202c3cb0809118e1e684628ad715442b545678aa2159a2b4c5510ad146c624d91b0a5bb079c96e52c587524b121f4c3cf07d11a6e2ad869a878707cc1e152ab84024aaa959c20325654a961d492a4a55f0f54957526d83ca49b2923c7b7248d49a635e9268a41b0f1c90652ff83da18e2921c3a1248548e61e49238a497156c92551f7875a47da8e8c5c323a10af61d682bc85870eb416144438abe110a142c20305090a261018288850f080c143452b8ab614aa20cc3d3083110f62af843c8877157c21d44418abe1102188c3ab06210c561d58314862f0eac18b435d87520d721abc3a906ad0d561d48354846f080411b4233840208ca11cc20104710a2e101828a88f70f5423d4231840208c21ffc3d107fd13ae2ae84ea89d3157427444e78aba139a187c3ab061d0c4e1d5831285c30814170428d84060a32200c3d108010ff61e883fc87f30f441fc43fb87a20fea23cc3d508f1138e2ae84e289cb157427243bf874e0efa1dec3a707794b9633491be8a67156c299452f8ab614ba296c55b0a5914c62ad85308aeb15642ba45738ab215ca2bbc5590aed4ac61e892e488eb0f5423a529784064a5a2d2c5a5256149d60f59274a40b1574902520f8756483a97ec66b0d314bee077805b04694be60af92f7919e1fe648b87f8a5eb098c7c942bf8462)) (q (ReplayFast.packedGroup 6 0x513c1fe943f07160d7c3e087890f460f0ca4f82a916e22eec5f7cdbb17d352446df4b7180ce4a5c1308b711ab636f43908c3902d24efc42a884d100624845f78751032218ac0ea8be896e32dc460a8bbd23e230662228c3a982b13b428084f509c62f325dec1db177236dc2a2856b1196233442688f91acd2ee60ed816b0a724cdc2b54b7196e207842808d690ade232c466884d0ffe23e45dc8bbd1a8e374c6944bbd8a8a4efc0c8816b1a4d2ee660e8c15292a30625b8cb7116ce076c2a293c51196233442687ff277e06440b58bb896e32f9c5b88bbd1ba7076c9f84d69864652da5f7c53f1b624a5c03b8075040652cc29883d50216025c8dd4bbb80ee01d41308203177635a46f28de9189a2bc439093bf0c56213449087510a7e151c6f08dd3296651349d24bbba9922eec5b78bef17e21c840ed8545261553261308dc3187a07849e288cb109a4efc6af54c7864604f43748306a51f2f449478da8a95b52b45ea4c018a6e151460054b3a52e080c299809702f60a2c2ce802c9acf359ca638cd517fe32fc38f816b0685359e6ae8d67296630eaa63c62b292a1d443908d58a61718ac98554c59f5e092c87754c3829613aaa60c53716e152fe38f930aa97b07840b154bba97636b42808bcca97713d427b8bd4a9731b9c38854b7827a4e7a087c38b2529042e087810b03a152d6020807ea96705a41a154b188ca138aa57c4fd1b4552b627d8bcaa95707bc92854a98026006c03f539f8f5e0784280939e9acf1c8438f8d66a94f4774a52c78b24a1528e0f794a18f824942a4fc38d27e952761d4817503a1526e5a88dbf0892365aa4cc177082614c2a4bc7870e661cdc8e185a689a7071c1f5843709a6115429654958f6618ac38f85370ea1524e11082c2a81b0a24336940ca92311146cb548f8cea035c220548996a252246df548d86c2522e1319364a913112c6dd54878686520c8de533d84c60d84393816d267a52161a19483909e2182a40c09110571854144429b8cbe0d84131829b105220ac9308865056206ac9a15263a4c60ac29f7c38727dd51fe0f3933ca8fb36eca3dcb51088e365aa1cc1e324ee1ed4930885f07714fc60b487270a720d0ca1c81908c0323749f845ff8bfe1624300524f83ae1fa4401924ea8f3030c0eb844724f64f12a3bc0d304560b029f9d3f301c905460f2855101ce1f848e487d311a205442b75475807a02e2a39c46509cd4b1e2a884f7027e4b1c2b754558cea5152a38c61d051551be38f8750a8db00fc03d546b82860c3aa34c13f0375518e2a081e128c5519e0a584e8a8cb23e4417546389fa51862b593090e9d517e06180c11a21517623d84c2a8b7088c9cd530b8f524c2aa2cd2e105815146a2884650f2214baa2bc3d507a614b2a2ac0d70581514e0ba81a4a8a3119429684e7082a471aa27c43f252e4c62a26c41502fe14c2a22c40f2889512e3d381d7289318ac94d544782f60742a22c7870f16510e2989441838e47baa1fd251287b1e243c59428a8774d9c0c8543990062152a1bc043010550d602180b8a86709dc8ee5431874221343e98341026e0b14189542f82d6148aa16c1c70a6150ae3e588d8a84f088415e82bb0f32509a3eac4330862173c3ea840aa8530884160942783960c52a12c4652409508e2f2806307fd1f3e23283fe86f30de43e7427584ea4c6606b9318a8431f2c437541f80ce08442f3825ca83b1e5c3b4541b89fa4b72a0cd38907714f7e1d493dea82f00fc95b802ca82b4c242b55413838e03baa08c36d2801503e3fc88630771503630f91eea81717841ff534f8e5a4d3a97bc1db09fa047497b8b76a81312e48e7532f83ce4cba9b4c289050a187c9b4540789ee04fc2b784d31166233a829c29320a5501694b8422a80722fc4665401a37a06449ffc80310cd4ff606180e4a7f74e441ef53c381864a6a9ded0e1052e3eaa9b6c7bb26b11f3e9b68275078206f40e093c282771f049354139827604e4164883b0f9d05ce0b493bc82e305c40b9802ca7f305e40e853bd86d64ef29fbc13d02c54fd60f79272a7e7472440353f191f61a1a9f7c17525314fb62b792f7a5ee059244ac0c10fd722543f580e4a7d71e243c88768a7d31eec3978768a7cf1eac1b29374a7cb098c81d53e38de21e829f0c66308614f7e39983590d6f1adc3d053dd83d61f041e053db8cc60ac29ecc5f10f9620429ebc8671013234c2b747d58faa20229eac05900f54f4e39b835aa7a31194297879109cd4f3e060865f25354f361b887ab23794f2e0eb93c9a78a4df61b5937ca78f030407253c58a8a1ea42b6536d84ea1e1c3c5835b038e4db29e1d36d27831e4c1ad53bf82d24ef63908342a7771efc2bb53b98c2a0a1a9dbc5c9239d4ed63df9358a7671eac9d753b18f821a629d7d1bd0ea24eb647c8860a757088418a81cb23ed4cd63dc9334a753098c1a153a7a5ca103c06a80d10a5a4e96236802c8d1702ec0d8868aa7471cb49d0c177269d4c8e9918686a73f15bc97b8162a6d71ed49b5539d8f764c929cdc2bb058219bc14553998b7a4e5e01d939587b24e4e1069391903221da9c7c0c104c6039493b938da4c21f829c5c3b527131fec0b15387a38a0c529c2c0c508651f9e2a287e6a7071ce429947e783b6112c936933911a206c43f353818c92169a9bfc64f0d294df60b4854503b6) (q (ReplayFast.packedGroup 6 0x20443e58e0f1c2239c270dce37006600ec3ed8e572a42380c7038e17083a383470d8e0a9c77109c1f84e1d82b2048270dc427000e47948f04e139cae548473a4e118b5617c4735870b0e0e3a147248e969beb173c2f74df180ae51b2422d1e508111f6e7478e5707560eb48f485db04a608ec11c8011009247446f88df51c7a387442281551c7601cc3ed87f1024238447218e3e9c2311f4a7c4df19be216f42db8e0f9ce237fe2108e929be30eac72b83ad23d2094c8e88df1047637fc1064df1806e21146f84dff9c26474472b83ab075a176c11c801d002247a41299521039a1e6c40b87f310ea50247008df11c3600dc1ee8e031bfe556c2748e1102b2048423e84851c1e557e35892a2aab71704724c4b3239d37fe07b80f91c9237faa04ce5723a239ac1d583ad0bb608e402495451c41384e8e883ab1cae0eb48f4823b1c2621141068e13102e21d44928e6b2812384c8e88e5707560eb42ed82390092551471554098b861b041d58e57075a47442ed8239002250241789509097e473aa04c5c30756395c1d681cd0bb608e400895210f36473c25384eb0f1e070c2bb850e9c27474472b83ab075a176c11c801123d208ec1298df1006e08344078817102a228c3f9887511c6483470185c32abe473c23e84a71c1e384c35180f924121b3429f8462a3a30eac72b83ad23d208ec12994091c6e16ec8e895611c06556c9c955619c6e00cc8e894090b76395c1d583ad23d208ec106881710ea249473851d1a81238dc2dd8e5707560eb42ed8239009200448f4823b23a2557c019820d102e1f740398e6b02b63a12aafc3ab1cae0eb48f482531c22380438495210f3e073c3c781c3088203bc31c947d1c1955763a1951aa8130eac72b83ad0bb608e4008955d0b86502474b555d9ce238dc2de83ab1cae0eb48f482532ab608ec9c9d39307b9556e01d80351be9556669583231af13b862cd828c9c9f03e4724c3a90756542417086b31dc1390e1d583ad23d2094c11d95211c8637d470e803502aa551c3ed87f11c7604842508e4e9c7703dc07c8e3b2a123922aabc03507be499c0385555aa1a082aaa9c7d110fd55461918329196154761d483ab075a0a1ca8e8284916b1f74aa34891912222d2aa7c3a90756553608282e0aa9704fca5c9549a3fa057aaa3c04f00e5551601b815504925252aa1c6b1020e12c49515537aa6e0832aa0c04f02aa01caa9fc091051954f6a9083ab075a17342e7823900ae381aa9dc79707521e7c1d583ad051e54e42c986210472006c142553987520eb41478293050e3962a9bc81710ea2492a9ac87710322402a99c3a9075a54c630f809b051954be0198900aa5b50ac2f853d98b62092c9ec552b8c1a1022422c03300623872404c809108954a62d893d9a7b22402a93d23300e55496919820aaa47155c06281ba96072c0c18e8b04aa430eac1d6951f8bca018c11c551d8b26006c11c551b8b6e083c91391f4aa1f16f401d950eaa334fec10755178b9e0fb2a8ac4d92a2701641ff551181161834205550f841e543640b887507b933be67783231735542e35886deaa130ea41d5950782221af41705505808e4742318c8f30c61540e41a8784aa030ea41d694f6a9ff333418d8cb8a9fb0ea41d693b8a9f7048497486caa9d7011ca7554f98b86473aa7bc091050953d62e794f3809e0fca8ffc037024247fc10652a789b24a9aa78c4d90bb20ffaa77c6ab01fe1182a76c5c909660fa2a75c5c9281153a610794e78d9653964718814a9c7011c8e754e18b920fa2a6fc6a50d9553762e183e8a9b71ac495754d987560eb402b8230a9af197c3434dd389f2374aa6ac3a10e422372a69c84110bd4e463da937583c64dd25a6c8690f092d169c88b451b2611245a64b45889611145a25391969e36542238db88d7700ec1ec939104150af6101820105791ade35d86b68ea31c843a854d185ae044ca67c6b105e150ce01692e12865533601b8206a99747741608279044a169aa64c78909d152de0f887bf0c7152ce0e091eea7c303149f054a7806609242dd949580e65246919820ca8c3060439c852ea7e31ea4a3053bf818e032401653a58f7615da9a0d34107710d060b4872106814cde3dd8657070a1da2985c1e5088e4ff2922c6ef02820c1a8f8c37304c64efa1e1c1ef01960f0ca534de58a8a06426e9c13f0dce13526b3c1ef0779351e40c880a9a530b1436082f299cf09247d94bbd977a211a60ec5bd07bd30565de9092980b0ddc1de4bbd9f6a092c87d48479e2642441268fa08b4b211c46b43c383de032c04885a5056e080c1e1947724a20ef43c4837707120a2c2ce80a91777471401682cf06251696160878b07820ddc1c4939a87870f0c0488203019607bc5dd83c10f0e1e2c16085a524b200f402b92ab005a164c057828b02f20b4c1ac4bbb87860244065837707124e6c1458593255649625b8c091040649121e1c1ef24a20ef404887c10712032c3c582c1044a0ddc145858b07861e362fb825e878702440f783bd07120ddc145859d019649443c582c1044608941c5835f0f821e343c387890f460e9c1e182610406527c01e91bb289e042c1fe94b316e2335c5dd8c15177a2ffa5ddccc3180a374c6734b7183de49443c380cb0f160b04111803d077a0e241bb83a70f1a0244145859d040646ec08594b3044a) (ReplayFast.packedGroup 6 0x543630a828aaa13079c3db83b924924b72a61cc3d0a7236eaa60c015239d525630a86589203092c48054918a2a3a72a10c5590aba143aa04cdb3088a3642a00c4451b554fee02885d307e14f9e3518bed24114f6e09f81e109ee1ea497c856aa787181445388a9111221cc205800307c14ebe28a87431b6d4e562e484b329c54c9ea4895468fa31f444394cf1894e0fa2268c09b0c3e1062267c03919e24832217c4d1099e10bc216929ca63b006c05c52e9a75a1d325f6d2e90d992f9e189831505a22f9611485a696d72dac5f68be50a8a2f9a5f6c5390a7e2fb2435c86b19e333c443b5269818a4f6a931c64b0d2548ae45c886ea3cb03143319262a35f1ed432e81e3089246bc1dc51e18f66112c93691d1a63a1a228d7d32710c937e643b87df1bf13b5e02b807e9bf337e4aa34ed5820e11ea23ac6b108e93b4e1ea92689bf321bc3e588770fbe21b43e485cf1bf2380402785ef00e219740ee93c29da301641fd47538f521d4a765c73903020d6a761c7ab0e3e4eba760c6a90e420b2a75fc20104ad3aee2a885410d8a46bc5d487109d6b0e0c9524c19983230c25b5cb6b29822db2756c4ad07d13a863dc922a9d3750842f74e5f821612a49514e5d80a2086a719c7930a5522ae74e883d915620f2713c7990d21389638285029c0f1cb42954e038512164c11a4e018b9e013c1f84d258b9e381a67bc5cf0be132d665a846099e31fd40904cb5898e14323b2c7910f121b643b24c1d8df2530a13dc27b02fa0d523edd30f07bd0f1e01d8c1c801f39c40078e370b7a00ec23e93fb0b7a3802135c3b504d3393c388400f9ce2397c71b87db001e38842508e8a842b0764a00400f801e085472c42178b7a00ec72e4215853e5402007ce691c42003c6788e96801f03dc2de803b078e0f5c0fd83a9075a1a949fd8911041a0a3c65a8215042e084c67b826904d6003a678ccf11c4a16f401d8e5d07ae32d417c8e2699e316f401d83d707520e9c7568e0301ee3a6c65a82f91d421d847194cb587520eac1d68d2519e2098c65a4e9b854a3a4a701c5bd00760f5c7018e9a9d3b03fc74e4eaf8b7a00ec1074ead85263a8e2de8e9f8076546274ec6ab08c5397e72f8e6c9d03548c46f4e5f9c6e397c7384e6382ae01ca72fc03b0b7a397c40b88751cc316f401d83dc9cbf083c14782912a02396272ec28f2a31395e30386369c9f21a448d480b859620fc4054e4983be0ee2721c7b10e22246c43483b89c7b1ec41dc4cc586e23312719c39d030a4a22715c8370591386e2c5859b0dbd385e28a84629c1b078c9f347db8fb638da485c81b04351f6ea8483d7121616f42dd85b71d5e3afc75d82e505ce1f6c74f8ea31c56397c11e80371c1a0a44a6688170fe6385c2458eb49c2f048c0c48eb49c27181c3194e018076083470083d69c23013411f94949c1f01ec12a490b921638847358e712a12383c2478e809c1f0f5c01d8e029c1b03c4727490b9ce20f5c01d890b121e20641068e01847a39aa485c2e32a9e166c34e82e72a1238047068e970d9a242c72e87471cc5242e4858e6c972f0c741948b96921700ec9fd890a9c1b0ea41d6953e9c0708f49ca4e019d2e12347404dff87ae08f411f8e0091db1c1c36547db87520eb430a953e87af390c4768e3707ae00ec70743d79bfe0f5c71b87db0b6239244804dff91da38dc3ed85b11bfe3b54104880f102e1f2443a8e3d08420f747564dff9c6e1f6c2d88e131bfe00cc105880f102e20443e487dd0f9637e26ffc8ed1c6e1f6c2d88e03006e37fc71e8e0b110537fe6ff8e5707560eb474e8e171c66015caa785950471380e3ed88ed1c6e16c4105881710ea0f747074df98b9e013c2f7807108920fc2476ce370fb616c472b952107560eb47218e112a6637e402b82390b2654e473e8e030c0e398475488ed1c1720641044e038fb619fc71b85b11ce937e67218e110c46386ca998e370fb616c420e8e03052639c4a9b8df89c07188c70d8e370fb616c41058e0d1c16380a708ce370fb616c472b95211c223b0c760867f0c0a39d414782932a3a398273ac2091c77489c3194e119c6e1f6c2d88e7d1d5223b440c82090c4638dca9d8e569c0f013c71d4dff9c6e1f6c2d881f91c22381c73a8045083a384c1e485cf1c86082c4078813102223cc3e58dff1d523b2c769860523ea20343a186ab1dae3b442e484ad239d37fe6ff8e069c871f6c71b8e57047609347214ea98b9e3a9633f85ee9ceb0f5c7034e3f80e24a7c2f743d787ae38fc71b4e49902e21d41ee8e709c0f381c7384e0b8fb6395ca908ea50b9e38dc2d8824d009e082c407881710221f243ee87cb07e201c42f784491d59381e7038e111c15390ea6c8dfc9c1b38dc3ed85b12a19382e71b87db0b62543471b87db0b62083a703ce111cae39c470394d9047638dc3ed85b12a6a0f72703ce111ce2395c147951d1c6e1f6c2d8952107ba21b443c8e431c0e37e41498e17083e382c706808b0c1a109c2044e4390ee20647088e370fb609344804e119c6e00ec7088e711c6e00ec71fce5708421074a9d8e0e9c2338dc019803b0fb616c472b8e111c7a220c40c8209047653642108e029c7b395c3ed8e37006654f401d80012a421084752841f1d5238ec7564e119cae1f6c71b80332a7a00ec01785b107560eb470d94d900ae08ec11c82090b12)))) (q (q (ReplayFast.packedGroup 6 0x59860ba8eb4acbf010c09a55b989ce138c0a483fcaaa30f541e884e2a9ff5544a7f5519aa3256e2a1fc20507aa1af42d3491fa87e088448f565d99ae1114668541fac2235a4a0f95b8acb70e341df4b8d8e2e33845c6497592e625d42d34a139422284c2d34a0d941628342d3565985a20c4ab2bc31d2b71595601e807eaca71c9c0b68522aca3119c288564f84060804ada4771a38e13a238bc4ff09f62e42389c7170ee21c4ab26c6c50e9d592e04a8288a447488ca5e53678e3e05ac3a79367031d592609f938aac8f084412b433f8e420cfab22c36f065224b29ebc32927ad590628796410a21590e25384eaac83119460e52fba6c64bea0c9c11d032558feaa48710ac7b0d14143563b8fd22152b1cc5012c6f1ebc2b75635859a483ab19c14b062d58c61c593dca82b07543d285450a021d4ea0a8752aa33546497c525da4ba15aab17c04f29ea54dc038562d86ee58ae17082f0ac53016421e5627837a14bab12cdbf09fe3682ae0c54506e25702b11c115098558861108256ac3f141431c561d859a3ad2b0dc1c5062d586609e9594ac2f14c4295817b25454cb63db932d118158563d79610ac271b9c26b561183c22022b07c7b30add583609e815e908321043fb4809a98e1404404560b829208e2b04c5cf2a51581e01d83dea53f013c94f8df4ac0b02a48e256038dd20c8c38a4ce189fa140467045cb8dba172a39fc73f11b9580628884650a1d57fe25584eaa3fb058c8fe8710abfb052c18a55fb80760832485c90b101d555601d95548c6318c44094e5d8ba63972ae6d5cd19c921064208306abf30764afbc371125957d645f8860832b05aca1d946e8327064c0d38194aa6700dc10541658aa254cc6f2416182ca06a40b055f3835e063aaf8c3fd01a60aeaad7d5dd00c656baaf7cd772bdb34ec18d8bd2abd705e48dd55e9868a0bc2af3c7b12715579602f823698d72dfc63e831b18d54e2e0ef938a8b970f8c2e555cb811e572aaf1c04100f5578602a84eaabbf06041ae55dd80c608d2aedcbd32bb336fc2808db8a9a71ec40ef94d2abaf077caeac3b50f9b393c38a416f82de1f32ae9c06109be0ffaa56d4af295954660189518aba314046e355cf8f5e0784280856ea63b004498e4b8f972213d45c755cd8a0213e46714ce5972633a427b8ce4ab97066c05c5217806a485a9adc4f926b5572628283f8aa77004ca9d55c799b60ca466354d3a98e534c1da4b85863a2e1277ec0311df9571641088812471570e1a5828aa7af077c9eb52f9a5f215ba9ebc50127ad570696e924911814f5e3db93d711814a7e94f8070ab7f1c9c97355bd804602e2addc221062956e63748714a4cf00d493355b780b245aa933c07124ce2492adac0cb057556ce06581e901dd54ee00d807aaa330134a8c953b00e156c602c83fcab5f19d4ac34e9b9d360f722f7c5d10bdd56b663f837317e939d604b8288961b2c34590836b1655397e2db8e7488eb11d472f554b89f2552aa19c2bd2865532e94894caa7db07849f654978f26525a963c1e1258d0b762d082dca42f16d490b48ed8b5a23b2277c53509dd56ae2d793969d4b16ac7524ebb8f4a3aeaa5fc537297d1aee2de86ba9bcb076c6f254638f52518a9b7c7b526dd4d2e1b4934aa6ef078c9bb48b189ea22c27e9d4d91fa5562624c959e97c71754ac4498f83b6263a5f0cbe117c555de0f29576ab5300dc1064e178916385a750c3a91d413aa62d58ea8aa470e94a9154af8a0252ba3f3c3730fcd4dee0f2937aa63f14f498f55a784a6566aac1c1472b0556961b693449d5b1724756434186d60d02953c4ab254d4cde3979336a79b07649e653c583b64f12497c1ef125d24761d3891c922307e448848c18f6e2302a40c2a32901536e25894daa507033494155a3ab465694539836313a556961b283711359568e5298a8906d626c2ad0c5af12494f9e24893e6ab3f16e41ef559da7360a12a0dc5352835519e37c9466ab37170496155998baa175c3d0559783f21f1c40782069d7713ec75d55958dd20c12ac9c091011a47728c1c4210d292d2e6d88b4b088e36428bfc1770a5d45ee8c1917f0a2a45eaac8c1ed0ae95636398958cab1f01841fd558d82ee11c4297558b8c2e1062ac4c60f0b7e169aac3c5dd07f9561602e81d0ab07089c18a4ce7849e339aa5cc1e9019207422afc55f019a07426eec1df02bd263e29c856a931b26344c785a695ff07640f181df15fd2bbe27a94b89187230c4534ad795ae13dc5774be397c62fac5f184f31bb956061c893f4aaff19b42d3557d881e55eea228577037a070429895798f2647baabbc0c1089649ec936541183b61edca0855758c561e9c34355738186112432e8432a88f1acc36f540381220a2a2b4c78b0f261d8a2adc55b288d13be2778971280615a2ab8c31d06362faaa5cc7af297155be46b8869248d4f9e01b93e69c2f03e470b556d91461182ab5c4c929dd55a60d18091053e50d2ab3c05700f5480601b92010419371e3d78bb896b3371c6e8844716b155060189540aacb055c5e54475895211d2ab1c1a32869387607c84851c39558624886caaa9f5394106553d91e618ba976c03b25d954be126952eaa77206c3eb553981220a22a9bc7df11054e4e01d9392a39b07948e65533900a1e128fcc04d23f1548621393faaa33174402682470435) (ReplayFast.packedGroup 6 0x49a2b63d6c706da0d8c65f56c797fe0d846104d2d864634b25c2d4ff170a2e4ab5fc38306b5590e2888d59ac86143a5b7c16b02d235625b1cb6316dd5ae6429883124d130aeb6d8c2aabab1ec4b8983b8ab8f077c19486e72ba92d8e1948b6297670c741948bb29b37098c93444f3adae366c6d184f31b5955c63cc85dd2b725b226a4c1e703be2f425d8d5711a920ca45d854afab8e2e2a9cdc1df03b22d9a526c98314990b5e17184c282bb192cb5c815c857335d4b958d7682bb188c3c594ab273a192ca5786752d7e195c16b87992c9e01dc33995b1004e35ac53c83d307aa032c3c980ad01da14ac5b682b90db6057215cc02b079e04d42888f55216643b42508a9082bb58842d0802b004e19d403387930f3a1e2c32d87992be60d7c1c1939b05c2060c15c82f1026e0454551934310c621943fc88ff02ba516cb9a42d7ad7e195ca57964f0ca24a4436980770196593c3cf87930f3a1e6404f80ed23760b5c08586bead7f52bc065964f0ca2195c325939d01b659fc210841f013e02a4b5c86750f325afc1ea83d109d635ac28790db2182433c2138a8cad7f19d411d879925221b4c67083832736088cb63802d1ad65c6c87790c121663c7c02796bead532a94b778984a95f192cb5c96a900ea192cb3e80a9013e1e6475f8bbb2e0d52b6a5694af17a15aa632580a9013e107c30796a90cee033421e825504025b7ab9cc7b507715cde8598b311f5d2a1e27494ba93072a1c19489829a4f05ac0b48d26ae6b1ed434357339a761114699523da47a3d4ab98d08d21de1c1c879572f820a04d2b96c263055d5cae2228d6ca647111499157298f664c8a4bcc329063a25e2b93c1e70f6e15bc924947eae4b23fc3415723881e10f2b90c7b50d065c7e4829342ad075b9435f5605813e58125f3d67317cd2f96b39814b2bfa59645f252a5a58a5a0c952571d99ae14045c5571b8a225c64aff84c296db5b6c0ef81d916d95c6628884690a1d148e38f816b0a7e148a5b7cc1b06362dba6a4d5711a9135ae276970c949b29344cd4c239ad60d941b88c229ad731441b18d6aac5758ac17a4d4d86fe0b825f8cbf106363532b8bc6c509f615049f85715888e35b2b89ce4f0e255c4603d8258ae1f014410e523f8f4a140491f570d8ee252ea588c1df03aa2c42b85c37f06b55c260f3856e8ca7194c2d3570784be095c02b96aaae0b23e43a5570384ae00f4ab35701822211e2b7fc389077d58ae1bf962aad470b34b518358aaab0b5417554cf8dd20c74aea4b41a87e533a59ac11505e92cc62de9554961300f403d4b0396122c0c194832316612c265a08b0906362cd2b7ec1bd0aed01961fb8064adf71a34b5c5525aa4a01caa57d4ad295e13fc6cf4d1789ee345a68ac50109f23452b7cc10709755bde0df8314adeb181c72f56f385a21afa5b1cb65063a2d8a543c983063a25ea526ca8706362932a2dd45b17a109ee1bf82cd04f557ae0be95eaade3144484656ef8a022a62b76c03b006e3dd2b75c205021a46eab74c5990b3e19dab73c7b1076959f61e8967cadcb041c09a56e386ca3082b3ec3d32cfa5b86066843c9b0f1ebc3d88d86abab1ec4aea55d78f62575ab6fc3d10f320954b6c80632d555b766bb8dbf06522f4ab6dc1e703b607845b256d9ab062eea6cdc4ff09f2366ab6bcbcb179a13c45ea56d58c320a32b69c5390a863672b68c1f10c715b3ea3394baad9b1704b3656cb8b8659b2b64c5dd07f15b1e0319586ad8b05240a596aaa83f1e64275941f07aa55fab61cbd1065236eaa5dd4bb251d0b76ac182dc8ee355443b8567f837e59fa615cbc503aa30aab60d4ad251d5afe2d79266ad7b1ec43da8dbead7713d468256b98b7e59b2b5bc5b524cd11be3c987990b421afc237802cacfb165cb3e56ab8f3e1e4c3ce878b2d555ad6047808d03a15ace02280b8ad6301741fe56af8c320a22b56c09703a15aae9548238ad5317542ef825cad4f0b149215413837a504ab52c2cd1d6a5a8e0e28312abff57fc28754afa95e36eab50c023026954661919518a8c71c841b49462a63f0ca427f931ead3f0e3493c569d826e0c5aadfc5512b7e263ab4dc53902d6480a92ec3d528c22baa6f2c54524ba3792b1cc8b710cd5526aa48714aa331e940ea84ff023a1b14b44545b888a2f22a0fd41f09d50b5e2d185a105ae0b54a2d802c90130784b1c88cf122a14043d7813d101254646b44ce18da657ca51bc32319c1260e4c18323146d5a66a1f84eaad2f27fc4fe85a6ad2b0f4c211569384020952b48c1e5088e15bab47c5950b3619dab46c38b24f15a2e0df8576a63f04740ef83710a8e24b443188670ff2200c98f5689827a1ba4b1f568786260c440a38234ad0b11544598dd29ceb0d5c73a8358ad0705f414456818f261e2c5c6567f839603bab28c54517fd507eb2884e899c30784b1c8ba90a021ebca0f4cdf88ce139a5c6c64b0ec51c5e38b8b9319c233a238bc717171a337ab3ec59d0ced59ee3c9878b0ed159e61fe8c1c88d711ac207852a9d77078475d56778c1e1962b3ac17507020b341ac56738402081418856718c3254e2af9c7930f161d9a98fd5f302bd22fe2aa931f0e3e22fc470566f8baa17e2b36c5d50bed59ae3c594aaaaff19c4abf45218a4210c2b34c2d506b1599e3d286c50e21599618d8cbaacc71e7c3ce91f30269)) (q (ReplayFast.packedGroup 6 0x5e3e03e805300b21102bc6c449272140de84890371f415e2e29d86c51f095e261ff805d23dd1f363e683b8ae7f42d4873848f1ead5cee1cd86570ed55b7e3c987870d255afe1c6965b8db61daa8dad1b5213959661cb876aac331e4c3c38696a90f045496641a786c2098c3da865f034e0ac40d581b1290d069e4179261109e217c1a181a7268557f693493e1112620ca092c5f30bea496a08fc125000a047a883c0f901ee441aaf0c38924f14f9e2dd93e6a67b079c99e48b18a6a22c2aeec6232e7556be39796be962307745884cdf8de2337a6c3c7ad1b0d56263968530a98b1ef4b2d54998de65962a28c3232c314e163319384a74f00d4ac453238e5a4d527e9c6f92bf933962f295dc90171cd4a4c442f8aae10ba0ffc1ff101524cea2b9450827304f409c479da8ae4e9a14dc0592bc105760ae829b0baa5314499429b8f163f4c14d96d1007a527c0ae8799126601fc36d8057295a4c8c672879c9fa74e747e954c58db217f29b1d6df2c1d24ce3c9878b12661d8a96bd01f047a3eca7e9d73f12674e744994ce599ca4b5a499c29b12660574a4f862319c21e643ce92a12646177c9b1866b1fa54c8e01e921a9fa74a8432d85df2b5e4d8ca33867529765314991479d8f261e743c5908d1f424244a5d92d3048240347e985df2b5e519a7fbc23d18ad24ce9ce815d19c23fdc14d949f0c1e1e64bbd92a11266143cafe920f05a2177c32885a699c31a3467055cd9b7236cc29c8c3aa71313ac2874ff789da057414d949f0f3200f47d08ff7212140de120900c9fef019c03f8057243640341208c8d16f231dc63387b103be0ee409e938899cb339412582451f1933967fb823d206d2f76192832717b92e3e67295cd171d5e1e3179785a4260f62478c62f113223c2bbed0911f424034bbe9082af075cc4384870b21f95e06730860d0116109c2044ad7802a007403f4ad195a22b5c4cc4ad1af02264c27c8ad0af03140427a898caeff5d2c24c849b1eb95df612092eaaef7005c00f807eaef3111454f577780b2561abbacfaf21de090480d577382c61fec1d8577180ae5b92ba6c7930f3213ac9c9c1c50a5d4bae2de9392a57716e401c84a525d548f6ba6923d25755dbebb78f5d093e3d2abb7c4a3094242eabb6cfab21be090480b4beb864e2faabb5c5df04654b5e96b8c76a4a731dc9298c8caed30b34962565d9e264244123900ca4a70ca45bc4c5bacba336262ac5b1009e48d2629cc5518b60c746294b7398aa2dcc1948c5a9e6b40d49298f34aecb3204644844519154c8e9699322993731dc62b836d17ed2416482934298fb079cbb24b7f993631f41948b7eaecf31ec0ec8bf8aecb076c5fa5763893e0f7aa2dd45b17a55d866bb83271b7d5cd636d8510920b2414b9a552b811654aa975d2eb07b95d7e10182a6a46748cc1034cb1864e0c84658575d84923bfa95ec0f9091e4af2badcea31e2d5d6617a972f05d95d5e2dd90feaeab090c7c356e58bbe08d292fc7c92a4144f625596e4a253497c2dd85bd2175448689084a5091e44f2890d1290922448291bc23f246d5d4e33f8f24aea3411c14990f0ae9f43cc2528f54ae9742ec859849d1e954c169828f232e963bda982d74f260a3e1aba7c24d047e407a673c84719ce3c8c1258ef6ae9b4aec24884a521615d2e12682411dfd4b4635186cc88132214204429ba5a205742ea829b0bf95d1e95a8a7898573c9477b82931e0919de11f8c2a85370a6c3c9878b0ced5cae6d08d8d088a367ab4acbd117162efc5db8b9d267a2f3ab3ed00d1e2608fc7d054099dfe3bdc11e8f12a6d743841499042a5a30a6ca4f815d0f261e2c9ce972b015a1da41af8511295a3c7c87792d1049a3eba547c5ed1b7519de36c87628537192c307815d0c461e4c6708a8f06be0e0c1cb839928064e7404f80a9083e504c298949f02ba196c9b5829b0cee527c0ae865b0f322fbcb9093232d2a30646e39408853759fc3cc86750ce25b84ad7829b062a4a84423429b98be31dc6458c57053631c29b5cf1b1f56437c1268c7719164dac5fb4ce18baa4ab2547c60f02ba188ca4f865b273a195c32880ad2be6338436d8a8f0a2252b4ba39322951f19d4338967d295a2a3aba4c24d246956d682590a505223eca33bc5dd2b5e56d433b57479e3e3ebc12690ee951f5a5c54785a6ae8b1b643698c64ae83323464484f519095c86b548d6aad2b35d46dd8db92d2a30e2991cc8d18ee322c6408c890f62079c991569583b217b4b9052d3991a32242808b78a5a331dc6418c8925a22fda547ca99151e29dc96989b2acc7323464184fb191148de026923498570134ba2415d82ba5d04b95939d04761e4c3c580ad015230ac07580ed295a598c8788f550ec643b436c8faf07d25bb4b9e90b3102e128443a83e098571e2c3c9815d0ec61b4c36c825501525cac3cf879d0f3230ac8e79695246d5abe15b96aeae8b16dc91ac033246a0832ba1c04f009a404aba0c15d273a5cfeb958510ae031af4b804ef5806e3bd2b9ec5b704195cee2da8fd4ae571e4c3c596ef8db61d8a8d6d1ad2ddd5c6e7d9904b052643ea615c7930f1630ac3b15713a07a0a4c7d257079f4e0a4c81f56c7ad8e309c66383671a9d46b68d6904d05223ed2615d6cd04bd2db65b68c2aaddf40ec85382931f4553fea7f8b88adbf1ecc8e856d7a4c2) (q (ReplayFast.packedGroup 6 0x12347668e2f1db238641f795171d8e4a9c2ca859b2a2a393470a8e65124a221420643ef8aae154c1f74e5b893e3b8a72ace871c723a642d682511ce537cea718df29c9b155c2a994032a721dcc21f8d909c9701148e74e3988423a526e5c5570aaa372a716c7c91146545c22f8ec49c4b184c2d34e23913621f270cc5ad054638641ee886d10f2103472d4e19807638e26fbc899089922e645c8908881b155c2a9808b0c1a10326f7c7bb0ae52446302981723ae18ba477c67f0aae154422688a1103254ba411c5570aa2605c226844f9132221a017c02f089e170c2e388ef0d2a19fc41148ef8b8e3a52411c5570aa615446ca8db92afa36ca3c0c01d0269152e2aa85511c49113e01785c31ca6171c77785a91d32155c2a98551008a10747748ecf0e86605c445888710f2231444c88ef0a96113c8fa818501b60a3c14980831ccd00be0178e72810b155c2a8867f118611347588897113a1f244629517043e3a9c25184951c5a4a9c759402f9d320214017440789b21fd4211840f0fc50f7e2ab8551302102162d485570aa615443f2886d10ee21bc3e4887910322264a8b844d0f02100c20384050006021404585851c72208c1ef8e7690470a3c75743df8b520f7c1288e831d0e162c26c87f50ee60a2c732849f25d617b494047f58aa615546d347e59cc20f6424f8e508f0339dc2d482511cf23a1c3f287f51fe61e0472547f580760f7c74147e58aa6155426c87e3081e369a3f1c5570aaa363a3c0c45f115221cc1ec43ef90fa1f24444886d080e000c1ee42518aaa154424c870507b248ac281402f9d3200bc74885bf04a216a44928e191bee00ec917425190e623141288e191c2a127c10f425190da1f242c685a90aae155401a83df04a2126424f84a51dc63b6471792a7300a3b1a128c873118a3a5410f8e8c805f00bc74c41b98aa63672017ce4d0b52155c2aa802f009201640dc83d910da21cc3e488c507de087c76341b9805e01640248e4d0aae155424f81b910da1f241f7981f1c8906e67308e50805f39346f781b910da48bc017807a837337bca3681b91c71087e2a98551304106e672698032fca00ec7308877103248b443988c511c61fd440d80670b521e042a981b3035a06e42a880e10fca1f843f18823108649843ff8e550562244431592eb1c46129495d85490d9a06442c186a50246047ca28800b0656087c12849119cc221dc40c89111c4539561498eae9c9b3934c0197e500ce3952987c23b25d539563c081ad03721dd434189030fd203821efc48d07bd393672a8e529bdf036c6f7804900b2155c2aa85513006113c44b87c907de39126f7c0db0b1a155c2aa8551261e1264252848d1bde600c227889711321f24437922f00020fbc7228e1f1c964a9c7264def81b616a42ab85511bde60041ee530f81b616a4c1343df87be4c3c22fc5530aaa1a8c22f4def807637bc72ac5bf1ca9609e2ab8551089e5f7c1ec4def807200bc2c8858f0a9e37bc71880ed01d647cc04f802c9187154c2aa86a30912609c461845eb04f154c2a8874309121522c12c0930059608e048802cb03f00ec2a98551303e0f8443988c51d8e60863a18548b03f127c763581d917621fac0dc08d3033024c8f758178aae154c3028404b02b01c43ef88a0aa2f155c2aa9516b027092cad458118cfe1132c07c107005960363e494f4b01715442ab8d92b01306fc27258078f7e15ca937c7bf24dd601602783eeb007155c2a88e6130035f7c22757ff88fa3a8abf2c5570aa25f92164c6ab05915ff63de83beaff7121c751440b8c0a102abfcc54506e24deabfbc7b30ad94cb60f3932ca70318fc9c057f180c65fc2bfad4b30ae95fce1cc876aa36746cc11c57f18bca0ff2bf7c6f509d15fb61ea846925c151c61a69470afd7164c2c585fca9d316eca7457e997ee01b45b346b58d721ad43d057e78de21e8435c84ea9fe7127c2468ff2afcb3984bef844cafc745ac2ec96b100c647dabf0c5db046d5f7e44d8870afbb1abc35687a0afb7075c1b9819088d71cc423557d98e3e14ec3a557d783c65f561b791bca537075c94d57d3824e04b49705317818a4c5a8f3c86310ce22cc46996132d2237d48f389168ff716fc2fb4653864a1fea321c6430ca55f4632e84490d0d5f260f197c8af9f078c06187b50cba112498857cd8dce13e438a57cb83961102be4d34101cd5f1e33487bf0d311fee03694bd0ff6491abe2c13f0dce1ec41dc88630ff222cc48a8ddd1ba612443885613827e13e4b0957c38ff65ce2bdfc7b32f7d5f063be8688af7f0794225856eaf7b0ca492348c98b7223243528becaf770114a7c52d7a1e643e424990baa06f40dc96b824b048a3e1abdcc5e10f415edeacc85f6af6b5e742ff57b38bb60952bd8d08f21261d0c84a56c9a8460b0433a96c8af5f0af401692e100ae0b02bd6c017003e01f2bd5c1e3237920b632f8687105a0acabd4c53b08ae468aa81c557074a198ca8182b2af4f4d0407254d18b4253429aec1e326ba0382a68c5a329a200b2bd2c3d3079e16742c797a38cb2108abd0d78908755e7e85790dd09423d42bcec2550bb617dabbfc5950bed5d3e32f88dcae975dfcba7974aaf371654b585799898a12f436a847aaedf5dbc85a90f9094a3d5abcbc4a121615e5639081a6af270bd417586b305c15e462c485930cb1) (ReplayFast.packedGroup 6 0x6cc135470f886e1c3c3fa489b8aa615541af837106ca310c8db8d628fcb1d3c9d696e68e1f02142a7802f0d621e24702454f88be10de01786b1010a1e2c3c3840f087610dc8f743df91361102042c551010a0f7c3f240858a9e0f7c0428551081e23d42328d9e8d5f103ca21454f92260f7e1ef85730a0a02142a9957d1b390f7eabe87f48367154c2aa8d8506522f7a042c3df010a11f401785530aaa15446ea870f0366311420b86df0b9217142078422882f1abc358917e836715542a88ddf08fa153c2a38ded036619a4bee84170dbd06ce2aa85510aa637543bd81b3035a376c6ef86c1268e35941b5943b25151c3e042802f0aa615442aa8dd50e5a11f420796170d6223d2226c92b10d246f21efd57d07bd10e62ec951287bf1fd4042c55307be36d41ef85530aa202146d844178b8a17043484085810a070431c84ed07be105a21ac3b91c9e1c3a1efc435081e02140e3934f2afa073c2a7802f2fba11f4a5686df0a2217242e285c11d660f7c77344358f3202140e5843909d613a4abe9600810b11348df844d010a5c8c26c843511e91136042855308be36d42768417805e154c5e78417089919b62e086de882f105c1948d7303e60b941e0444d8aa636d401786c10efe06b40db8775089914ce33883f508811136b1f811d26b230da20bc323241e34da042c0850ae6117a202c47d1d7a3b9c24d84811c6a4abc76e421f87a617147124085810a46fa0dcd7dd0d621ab40e684e6810b0214207821e810b00bc0dc86b10f3255443368671010a169a10fc02f0b92170420283df1d56087c75c43df87be605c7678e470cfe5f921efc87910da221c44c83df1cc2394a202c02f0b8a3a520dcc7991c12139c21a8532810b1544abe8a98805f06e420b8573005e06e422684171c5e1e246fb8e2d1d32155c2028d8c805f06e422684171c5e1e246fb8e2d010a00bc74c8557239e00440238575037e13a48b58e1f1b1937de6fb94729c5f155c2aa8d8f1c5b105cabe844c9c3f3b9424e8e309c3305ec01644059c3212642024e199cb63aca20bc5570aa2105c6c9447188e21bc4adc4e15882614aa20bc44d037200bc2a88e1507aa244c2388a992afe38641fa87310b4e105ca214e19aafe10ec220841703965fbc2d34e15889a103c47a844c8a6707140e595790a6510de0e384370a65382627284e3039637ce3cc8440889b117c2aa85531b4e37cc0dc844d1c0b139c6fbc1bf0ae937ce0dc87890ae5152e9ff83b4889b117c0dc802f1be611342b985750f121e2c0df83d50aae154c2aa8da71b222a5423384e923de0fd42a5444d88be06e474c85530ae61eec2264df3837207042ba454b8822169a0dcc54b0aa615440dc8db0971b10ec21e87991137072c27541b9913606e4488854b171a15542a884d91b512e3644d81b911e9244e2aa85511b51244621d843d0f2650b247ac52b0a5a1e4ca2048c78bb213aa44dc5570aa2152c6c9488583024e0a3f1d603122651423e6c7bb118d152e2a587f5037255ec3f1854b9d321f3401780850372141444288f50a9624442ab889a922347bc21d81c107ea15dc3df85f691eb3a640178085037214143e6854b2cda5bec33c8e791d2a16cc48887431d1922162a793a50a96070444288f5081a47ba47ac55711df154c6c848c7adfa562244dc89b1b2d1cc639887350b4d1f3604284ed0a0a4c043e648c38cd247ba3e6cda30efe06b43ba8bcb1ade0ca43e6489d8b7612243a392d090fb544ca0941b98aaa155c0dc840f1b1e06e420785571b2e06e42078085005e3a642ab889d1dd221f42a58d8c90fb0214232887d1db522760dc840f113a602a452c7b9171922760dc840f0aae14146c6854f005e221474c855711371b146cc4885a74a1eec39681c3171a5eda0dcc4ed0aa61fd422f850503722f3c98080851d32154c2268db51ae64db41948c37023a1dfc0d681b70eea55220dcc505037121f60428e991186107c7774823819a11023f2c5531b61152e774849f09463ae4a718e308a9359b42fb85d90881117e2a985511b6111366ce8db70d8a36d2206c6692cd900a600b80290269101e00996a087b3175c37885a684a31ee434b421f8cfe208a042c407010a094433f8e990aae154410f83d908fa129c76c845f1bee22921ecc085043e0944017840c843f094433f8e99005e155c2a883d911de113444e88c5043e11f425191cf008e387a1ecc02f1d320f6423e84a307d237ca1ecce990b5a094433f8743043e231446388f5121a4892042ce9904a20f6475b8e9904a20f644618eb10a92101c33f85570aa2021422685951142545440c8e052a5e39022a4ce9904a20f6433f85570aa2152c2a48ea68a97094433f802f0aae15442a583e9089a225c3e495171c1223bc722454b880e094433f8e990aae154423e84a71c5a225c2264549aa2e21f444d844c880f3a6412883d90cfe00bc2ab85511d0e113444e88bb0a9611f424a8407081b0fa470a88ef1ca1101e2a58405892a3ada1f7c047095e473a1ecc5ad07be226443787e484a33a6471c83ef1d7a094424f8eea84a316b475e82511dce0f6443687c91146545c22f8ec9080e3b721f7ce391caa39cc20f8e790aae154474c85ad07de0f644378899089a19e443988c510da21e401785531c32101420686031c9a1964732873d0a910fbe2d6849f094a))))) (q (q (q (ReplayFast.packedGroup 6 0x252460e895aa81f06f41e04abd957a25429ffc94123a2257a55eca79021e2af29fcd3f915e21ecc57b53f98f5a1ebc57651cba3964c2a9f1c3cf07aa4eb609884bc957b29e4013801901724eb498089b5079e0f4c9f18abd271e195c211538fa71e2bd255eca79004e006405c9301233e2af486e53e3a33e2af41bc92bb27f14eb69d6829f27c54fe60eb93f91c9a29a4a3c8a5aa7f3075c40087ff239223349e293fd15712af61e783d30846193c55e8aed08922ae255ec44708962af29fbc9ab183a27029f1c3d307aa515c29581c70f2647729d6c3d307aa515c29581bd0f0e0f029c7c53915d54e369be93c4a707531432c536795c229a41b59366a5774aec29f854515c14aee4e4853713894ab695685470a8a2b1a956c9bd0a822722916c131098548ae16682eca44b4ed401383cf00320f4c211864f0171488e36d84baa34f0f4c1ea8e06a33f19d41e883d301ae110a8b9c1c5037e0692835c3d107a619a42214ffba33e45cc24691a68edb41ac3b68ffaa0d70a4414b906aa3eb19a421d51e7a76a26d28e8c17728ad473e985938d24d146de9da9127816e5e92565c501159544361e883d5027a04fc7f94f9b81ae3e6a7f9ca3f183a2b0a7b1c1eb071606922d2c1e1247e1694a284f5f8712377a777d5e905e93bae1b297169dd35154ac382c09dcf5f7c2284ee58d6a11e2771c6970d3217649654edd859a0c5a76dc4451901215e42b83408133026420c4ed98cd25dda307c60f0c221e82767c501027a0c8ca5e4ecd8caa19142d34ec9856a4fe4a86466fa522169c30a91dc843f131410f84bc813b05c40f481d1013a4712141c2830cde4cfa763c111240909e613c82a69d8b126c9cc4ebd8d6211e275cc38f25293ade14482850c3a0d62137c20300b20f4401e9822801300241374e958c2a3a52759d44705d53ac601c83dc9d5f16bc2e88e9a9d571ee434c421f8d62087a634cc7b063a31a2753c091054d21ae01c80f7093605644354e998f121e6434c464d8c9a0a9a74ad50d050e02541604e918c2a0a8c32c4e8d89ea0cac09f92232c253a1e06582c09d0703344614e798c961a5a73bc6150546500a739c1e52c6d224637384f9027e112432e80c30862224426a4e6798ae2c940368b8a9ccb1be4b194e5b8e6e0d7272ac15b2a8d394e2ca858d0bed22d645a88169ca30764b9c88670fd2078c9fe4e4f86c64d12726c16906d606420cac53f0329391e33483f70881391618d93f69c8315749f14e398b2a16342fe4e3588ca5182718c7bf0c9e1a5a717c44912090cf60b4833c88db1a8c07c94fa82f705ec236852c868f0d1c1704e2da07241bc19a90809c4b094cb7d82c081d300fcc0740e381c606ac0744e1f8f5a218c432891511fe5f0438a4e19874604f43fe4e098f5605ac29f82149c0b030cbc64df786c64d140b494849bdb090c12387149bbf1f041df4ddb8e6659a26ecc3912ff9375ebc892ac9bab196c1584dcd809a16bcaab4dcbaed647a434c4dc98c561c84131874d28ca49da6d3c285012a5ab26c8c23d047e3c4a6c2d75d201935f632f8d658f665efc22591d09ac7075c9c7416182c234de0ef940e859303fc1644d2f8b620822622c79106b1310e2cc85910bed24ae49594fe97bf16f42d8912697b3041c27345f98b3216442fc4bc38b26162c2fb4bafa8ce33947e94b85875a1efc33587a092e30b3c187492b875e2e12329c50110c6245445987f90652079c20b87af2c2604fcbe68aef0ca652f42d6804f23cd244e18c82132019242e261850891eb21c44798e1291df109c2648d8e88131024730489b8b76553c96847538f521d4a3e1c0f909221dfe35184628ef71dec7b1848d1ebd1dee252848f22191dd6485820a88bf1f0434944358a8a076c9f84417af7e4924b9c426b83da06920d9c53b12e106b629e942e810b319434c402f8aae00bc04288ee805f155c04281b3260235b40d9826b010a00bc2ab81ad276a4db420b86df0b8a365c5e48d95065210d474a41ad84d602142ab845f0eea06b46184775810a155c6c6445f810a155c5e441ad805e0214360877f0aae06b40db877508be365a135c26b036602142ab85550a0a363a387c5d907f1117e194845e84d702142ab85531b2206cc2bc80850aae37bc3bd87c3037a1c3c13584651b1a36646b68d97263e2f223e1c57503651dee042855703665644618426b836637bc2bc8085005e1b043bd8557035a1dd42aa8d7d1b9a2f641b885731b961efc194826b1b911c3e29787870ae51b760bf8e188a9f00f4c12445f823a13fcb1f44058e62087c29841b3b01602160d99445010909ae21a92e92dcd06ce042845f036609ac2a987c3179e0ca46b941b38aa615446d885530aaa369c04287bf0aa636cc04287c304d600bc360877f0aa61dd40d984ed0e22246c4348d73035a1dd41dc41b3810a1f0c13581b3005e154c6b9854f0b92171421a84050dba367221ac02f0d821dfc0d687750cfe10d22a7c0850aa62a543c4955103661e2cbfa85750822070429985a6886f07c42ba426b8aa636d20d9c553086e36d42a7870f005e1b0404286b3086e1eec3e184ed0366154c135920f0feb1fd4194831d175d1fd65e183231a5d09ae042854f005e1c3c21b87c309da154c6b9877f0eea1b04388891b10d206b41dc41b38efe154c0d687750aaa37646c28dd71136) (ReplayFast.packedGroup 6 0x29e222fc7930e32262c4e889a7074a372438888dd0e1a0ca432f85e714f2117c4e64dc987a20f5437386e927ed2bc63c987190f221ea42a883d107a60f540b381c5038e13ac2218af10a8a25bc4e889a7138226e40f083a5027e1b9c5654af187a21e441ea81c509d606f43c387190d82262c56c898d14f24b741b888cf12de27444e0891506522bba4c6c35f078109a6360898d0f5215842a8898b07a20f4c1ea8545257625bc4e8888528ae14ac0f089af02ce07140e387910e321e4c1d0844309d626e44e0813f0dce2b2c4d38abd2c8a0ca41344acb8cc63a024c6c28f0f52262c013859d07a60f545658abd14f20a2423183730eda26344b78623110a07844e2856b0e3e22aa231c3cf07a60f5456c87190e421c7c38d852b14ca2b9c4e2899106ee505408b914d229e45649e184629597262c1e983d503ce0dbc96e93f1119a235c38c871f11f221a42958acb13212b964c588a72af120fe07f86c1107d29b61b792b4907f04543d4898b079e0f4c8e8883f0a6e2bc4573899103c229b41b796450652218c430891511f2108c38886230eee1d32536caf123a214dc3d48abd14f228947b181c702ea02b453293ff06d2098c6e491cf15ca41ac55a483f822a1ea44c580b713fe20fc2b581e503c202b449e483fa3a21ea446688d711f221a441f81e1159629e41c58f6302ea5a8431596690e9e0da49ee8a6c95970dbcb228f7b15cd20fe8e889910e3e1d3c1b4836f12fe29e4217c1751ec503fe23e80ff23a204c441f8acb15e23dbc1ca842e95e3474429b80b714112b2e8e887a90d82009c2ce828f159614dc573899103c22bc41948abd14f228941c58f6302ea299413182891e812bc64c583d107aa552cb448acd959e30745214acb93163dbc1c59746907f47443d486c11316009c2ce883f051e0da41b78abd14f20a247b1817514ca25fc38f853703c23d0c2b5829511575c14466483fa3a202dc217c3cf141214dc5668f7681ff1b042b0847d07aa20fc25b842f06be0b94565938f1f023d8407f8ad90e3e22ac7604ad9931610d49f881e112dd2b2e3d4898b07a20f4c1ea94570a5607143c8871909d60c4c21a89c1135625bc4e8813f0dce0c8c0f0963e885f1ea42b083d107a60f545658f6b1ed238a47b68f6f0a8a4aec4b794570a5607840b381c5038e1e4438c879309d6110c4e0842f13712b2e2b08acb271e3d5a566cea31e752b2e1e983d5110a515c29581bd0f0e2b341b28aca959b26bc1b88acb878229e24c6c37306d226ba41fc56113160f4c1ea9579107e2b3417382e9221e440c2a292bb06d222144d7498b879e0f441e983d509da263460e955109ca1e243c881bf0c7214ac5658ad9131612ec25e8af10db60ba49c78f732b0e446c89283c11f8a16f453c836f1d3d3dce565899f0a022bf2578c3d509da0f3c5658ad9275a262a56ccfe1159713b41e883d5131a13940df95510f1218e41e7899515e213fc56584bb15b21b6c57a4e2fa4ea29e256cc3d5079e13b44c683d109ca06fcaa887890c72265457884ff159612ec25e82e7022a1b041e987910a56071439e87a527c64e3c4e482e903aa0d649b34ad58cba38ba4c6c4ed0b42163c2ce85972e1e263456a93e315b213fc5614ad589da2b54b878ad30af229e42ce85970b1e16844c683cf07a60f544e08f7308fa12ec25e8ad90db60ba4173832915ba0dc488991152202446c7de87db222d3dceb8789c10b3a165c2c785a1131a00ac1e7801907aa2b0c09a811d23623ddc23f8f72ae1f261c27c8aa6adfb0f441e984452dc22a32b56cfa11662420a7f0c4fd1fc15a863a596698e421c7c5325637873e0e9455e8a26ac672b844428a68ac2f1ed434455898cba197c993cab9233e289a565cacb158d3fc606189569fc313ec4cd4fd1a4f229e27ccd19f1441262e565898a9f072a348cf8a1c95ab2a4c27b898692b72b5409d895a9eff07640b5818e9ef71c7c3d5874e9eeb09249cc48ada9060d02453d7511f5d20fe9939579051e009c2ce83cf07a60f547ba8fe11fe23fd407f86ab0a2a3f4423188ad114e20fc44482cb2a220ccc1458f989eeb3dd41ea90ed090e43927bad0ed2b120f5487287db807616f43ed4acd879e0f4c1ea8f75097a3dec7bf8f830a2a121c56647db8fb65242afdc5bd2bf520e617c82c910722234aa455e982ea0d52ac4c3d3219d561e1e08a4c9a8f07e42db86051a8e083a566c3d307aa2b148d3945723a214ac56681bd0f0e18e4956557b8f525a6aabcd3272a1e3eba993c3cf216538ee01985b71c76082a96fc7a91bc938ae55e8a1c93c714fca88445bb01a21b222ccfaf1e3e0f3c1e889e3047642cc01a90c1009e0f5487285bd211a0954aa28f5525be0bdc60e8a9308b243cc246939888b30f3c85985bd07aa43949cc820d05ce116422d880f1c5641ea96fc0210b2e28ec11c8abd06364c9a4f1c9e3211a090c80d92df157a0c944c3555787a60f543c387bd0a562baaaa7c5152a2155262e9970eaa2f294460e8adcaa2b111ca7d8a8ca7ff151429b93fea9ff53ec3e094ab298a25ac2238ac0a9f70f441e991f4a71f4aec9c789d4957b2af41e18a78a6231eb406184490cba17b49885485821e26aaa32c10f14f1510e2ab8988a8832644442897ea8770f4c1ea8a57110a2a5aa17c37724f150b6a628a78948b291460e8ad29293)) (q (ReplayFast.packedGroup 6 0x1ebc4c745979146241c968418f8176063c8d38a96831f27044d580bb0b2e1fe4431818f13a227343d88e48831f25040c787b106520ee20c7c13f0aaa063a2cbc9c1017604fc4d5855513f227540c7cabd14f20e3493c838d0f7a25042d0858f004e16742cb89c92c6e258c513816b031e201c41896ff24e6377c1448a0d037a2bb4ad7927704c629a24eac6db13160f3c1ea832913a927e64c580bb0db604fc1e783d513a227344ead6231bb927364e680ba938302ec36d84c70ac2143c4e049d186522736a4f8a7893830f3c1ea84ba88b301ec22c49af8b5a554c48b49ab81760f3c1ea86db245926961e783d30c96108a4a0c1d503ba25024cfc37b2bd1266e81c8fa10526424a4cbc3d307aa2374a6a871f2c65263609f8ddc92931ea4beb92492d2110c61bf82cd05d510be19395c0831b0f441ea86e70dd2291205dc0bb15361fdc0c689b51316008400c807b08b214140c68aaf23ce10c4098842f130e077c28ed30114f110c63d387a515ed10be8e8843107a20f4c4c681c7085e196c2218a8c885f4744218842f12a203047c1442fa3a2252421789670a3a2a9c3738a92931b07b42c7859d079e0f4c0d283952f4525ee1c09452885f0e7c1d083a5157a29e42178a1892cf15542a98ace92931c7c54b451da3a210c40f683d107a6237442f851d02ce071c94e843d131204fc559451d9ec6069453c835f237910c62ab8987154e2a8c5498951152e04fc3d286e70cba112406181dd0e3e246c46f929d116e224c6e9851d0861246e1cf83a51c5506360c68aae8fef4de43fb418d8176063454d48af87a20f4cb7047f7815e5e92231c3292bf1063e06180c1264d06360c680af244a06141e783d107a64c042118a790c464e6c55189510f560dc40ca8e05152e2444546418d830a009c00c80b926f25e9209cc3d307aa510207fc7bf0d2d02ee4c38aaf01fe02ec0c68463157a29e44c585450f52076c2b588cb109a06142a883c5031e2b9c49c8a25074a1fdc08a811b115e59a4532836b068205cc0b491f115b21a941368a0902720e243e98d670182257a457c377115e290c2d288bd858a0bba457c377107f0b3417747f7931615143d481db0ad623343ff88cf0ff20f441ea870d14ca1fdc0af93db027a2b323fbc377064648ac521470d86d622f20c7c98b0a8a1ea40ed856b119a1ffc1e783d307aa130ca2b852b022a059c0de8787131a063a231c98b0a8a1ea40ed856b119a1ffc1e783d307aa57041948ae7110a29c4a4384c2831b06341af87a91316076c0b58de4831b2cd40c6442b87a20f5451e8c1d156509a61e883d5129106363d4854502d6262c0ed818d0ad503fe05d83cf07aa03fc916896e81ff02ec1e783d501fe48b44e840ff83c22abc3d480bb0ac215444c583cf07a20f4c1ea80ff0fee1fe445788cf2b9e15ac26181311b924aec44294570a5624444d781c50f2226e4a6a84eb0856584c4e040ff81760f3c1e883d501fe3074134922d0ac2262c4e0813f297a019c287845884d32abc2c780270b3a0ca455e8a79021e269c134894129561f046b389cd06ee0e244d7828d134a1964131862b209909a64d380270032036c134845f871202e2134c98b1bbe27340c3d27f2f7d03fe07f8323290a293207fc1e1079e0f54261898b022a04c40af813d135502ee4c586c101fe267c57e87af0176061c05b80ad2f4a25aca7d96911581061e467891504d20ca4a3240bb81fe2bf44cf86c113aa1ebc0f0855113160f441ea8187157a29e451783a508be2464134832314a2307456e813f08c6232c386969b01760304062896b158246e4a55470d874a2bacaab94572956059c4b580c10fa5118e3d7898b131e573caab94ff2dfe5e9222fc7af03c2262c1e883d307aa234c4c78aeb28ae14ac4888167038a1e44560952309d604fc56e42698f5e262c1e883d504d1061e3d781e113160f441ea8329030e09a63888aef0dd2545a0c3c98b1232246c4698869131e0ed492e836314e903fe360847d13161ea407f883f04d2061c8cf8abd08be118c4b789a51b9226e419487111232234cb4880af1281118e4c583d307aa0dc4ae0854515b20ca438c871f0a56264222fc3d307aa27441b8854515b21c6438f852b15cd061e07f883f0f521b042b0898b07a60f5422f852b271e061c53c96db25ba233c46688d7122a23e4434846313a22b9c1b88f7a88c7262c231896f1b920ca4388446386e257dc7bd83291321061e1ea83d30a5611f413487a90d8215444c5846306be1c343c487c1030e266c4c8896f12ee265c38f898f06d60e9432f88cb11ba1b9c3748a6112f5061e3e0835f07aa0f4c29587a90aa2262c2d0858f0b3a165c0f0856b119627e41b5818714b6284c5168af72aee02bc4b34a5b931607842b588cf122a1e2452d8aef0e221ba451d8a6187a20f5460e96a314c1285e1e883d5142e30745114a5b8f120c8c0a78a5b14325a8c50b4a5b8f12262c1d29203017603148dc8a5b2d4628f24fcc9d1134e27144e68dc9074a1c7cba7470d84d21c34b7f89a48e1b09a4360846306be009c2ce836b2dfe0f0414489f9037a0d6a22fc6c10ac21c643c38af128ae4e3c56c835f08be25bc4bb837114f249ac49e94792aee2624a7d899688bf1b0438c8ad906be1e1c3d48551131607842b588cf1196233448a88f90e96188c22f8371077e) (q (ReplayFast.packedGroup 6 0x68c31191a315a609a45c68a8c88af1fdc40287230b42163c05d86df07a215048c2842710122a32134c4290a36115c557802f13160f441ea87a52fb224a449088d311ba1ba40c68447088a4b741348a790276256c60e8a488ef71dec39185a10b1e02ec36f83cf07a20f4c1ea91d1100a45dc8b191710a2a2ad4404d4fb224d201655386c50fef02b405b91b712d65e94a8a8af48ef716842c780bb0dbe2a9c1e783d50ef614748b8477b879e16842c780bb0dbe1dec1e983d122c6064455387e58a1610ae1e883d307aa131c5c6842b158226e4a8c89888ef71c8c2d0858f01761b7c0c88aa7005600641e883d307aa1b142488a75110a2bac22b8add171a2b0409a88088e4716842c780bb0dbe0f4c2b390d689af1ba426b4567954e14763628aae8a172a4c22b943a878b1ebc2b343b587a646320dbc6e9063a1c420d9c7910ecd06a60ae8696832302ec54883c5035206443fb83d107aa118c60e91d1154e06dc28e8721075e0d944c181b303c6077c49e41b38d8a1e944c583b50fca218c29d89151236599a0c8c191136906a60d48191154e06dc4e480bb137a06cc55e80270666167414686c50b42163c1e286df00560f3c00c83d50a1641a482d848f026a3d12285c191154e06dc4e480bb137a06cc55e89a70d8a4ab439085a10b1e0f1436f8333131600ac1e7801907a20f541319579026a142c56c8c1d066a0b843bd910883532a6c05d8a9123a22a9c0db85a10b1e02ec1e286df066600ac013859d079e0f54362854103663e140d48abd05c20a34888906d066a068c8af44d786463aea0d9c72103ce3baa0d4caa7036e1e9439083a10176262c1e883d5183a259c0d98723158e2b14561816d100a2ac40d4885510ce237c3318a21157a0d9446083270686279413094268353234c45b885d0ad6159c29281a9084e135a402c98b233e22bca7d8a2112ae2b24bdf865f25cd06ce1e883d5183a259c55381b70f4a1c842d0858f01760f1436f83a107a61b144028ad3031a2b840d9845710ba462c8c088df085a562455c94fb15d920160db8aa70d8a0f441ea8c1d05ee1e943908805159e05b445883692e2e1d3c0f38921157a21349d48a16916302ec4c585072af1201655388b1036e2a9c36280bb1316142c4c894632af1118e3fb8938836f0f145574191878a2abc05d81910a8e2a420c8c951017606440ed81d903ae2b1c53c892f12ad064623181b72886254405d8ab10e462a9c3d2819114422af41b58aa70f4a05a410a419186d61c840b483a10cc606420dbc9510e460dac55387a50e4205a41d080bb233e22bca7d8a2112ae2b240eb80c10cbe261c0db81918f0a20140c8446392a21c8c55387a50e4205a41d080bb03aa44344af8463144225bc5588987115e03044ab498793160f441e983d524062b1cabe8b8d0876259c32d929c92df155c5654463817644340ea8aa7233e2af455884630aae219c0dd80af1fe1257e4a8836b154e1e940b480bb1406257c51082151579257e88681d502d247c442a88032a465f6c55888af12ad25460c285a10b1e02ec1e286df00560f3c00c83d5026a48f21e2d1a7078924e605d898b0042006428684588e4b0ca4290c1df2e710f1629083c48e472a9c05d83d107aa261a290c3cf07a6148421143c5934a0f122f5c0bb0a2113be05d8a90878b2a8c9fc8aa70176262c2778ac515c20f1455a919f115e28940c3895e878b154448d83a113160f441ea865d088a254446e87230e4a0f144e281db02d22ddc46b85eb157a28940628991258e386456645eb93164b621e2c4450cba24e439e8e2f13165c2446b886911a223fc0f383c5237a5ca434483610bd217ac9104951888a262c4658b772e1238bc4e244ef95364fe455380bb131613bc4a888af12de197432f8ab1143e22c429a8abd08560c74a84496f817625bc54849878dce1ba47f9496fa7f213bc4a8896f088a1c9c2a983a1154e262c1e883d5116214d42b388cb11ba1ba451d8c1d152525be45783a1154e02ec4c58ab1116210ac37495bf015a26e2277c16d0e4e154c1d08aa70176262c0f2844b2f7e232c4b786e709de261a4b7c98b2f7e232c2a98aa701760f441ea896f1586307451f86e9130f237432e865f1f322ac24b7c98b2f7e232c2a9853512de261c37488dd0cba197c559919f1445261e4c597bf119607944d588dd23c21bfc20b8187157a285a4b7c98b2f7e235c46581e507a20f544b789ab11ba1b8427581370ffa030406189869357197432f89878856467c50b496f93165efc46581e50dd2237432f8a1d157a0c7420b4963863a491a48dc3d107aa1b9c3748acc9013109c404488f8f520dbc96e930928dd20261e783d11ef212347b84521804e00649b6939d0cae02e20c7c15d1d0d02ee553818f134a02ea0c7c3d107aa270460e89ab1536063c05d91a707a62e34290896301b61ebc8d3898b1012573c2b389910a7202b44b748099196223c46789150f5e262c4c38a3b151a04f419186e92c22580c6b489cd1bda00c4404962f270914863d78551168a27544a888cb03ca261c5518a97123628ec546888f027a1ba432e80c30fa6148446e49f9871a1d9a4eac98b2b9e39cc49e49d1aade5c224e6c1e125f127064d580bb079e0f5428792229357063c05d87bb15260f441ea8505301218e24b1d6fd1545063e0c789869283) (ReplayFast.packedGroup 6 0x219c42f81bb29aa04dc18086e1062e2762424c84913f5261e433885f13071dec1d282050402080c807903b20e2084c15682ab066e27d4a6a81bb12ff1b84b4e497794e614dc531496f93e60d944ed496ba4f615b2413c0b713591c762aa94688a4b14944f98967149e1dec2fc8a890402244a292c20504060d540ba89670bf21dec10085250e3a209c4b58913136125ae3bd85f9040a080c1aa81750a4a1c744b3882704260f4c1b88a7f0a7e080480e4827946a0dc44d4471d93ba0dc44d045258bf21dec413852504261c744eb4827840a080c1aa817512ce0f4c51a8a411c1226a2292c20504060d540ba83d30bf225ac292871d840a080c1aa817507a627744f389a10f56076438e45258bf20ccc1e9820504060d5c1aa8175040240040de81670f0e1dec4b789b113861eac18c83b310c6219c42f884310ba49849229317137e25dc413852492ef14dc29d89c72c3e26ea4b7c201205e08141018355037a0d5c3c383d30a8a14fc2bb8ade92d727ec5038e091345259e102820104060d5c1aa87912c3517e66b385f892c7080c8d645f98bf2256e00f8201002e383a4abc20504020c441878789127306fc1e045f992ae5eb449c818d0bf124e64ab818d24f224e44a189eb13e6256c4ed895f016e26824afc36b0a8a05a499c495b88961dec1028203133e49fc9e289a092af255c4a789e100da26124abcaab002e00943a580b9040a080c4cf8017003e01f452a877b04060da41318f0692732bcc4ab895b1416063449c495b840a080c1b9836912b524e64f4801f002e01e42fcc5f91271256e533899f138d255e4b0801f0402005c4ad895700f23c024abc96112b6007c00b895700f23bea4adc9e900da264a4abc9e9003e005c4a8c23d047e01e47944941847e3c520c6c203031924f610282011cca168c2c8859f0b322b4249cc201260924a63d9865d25264c2a493c4cb12b1246e29a8a7c91830704a5248bf86720bf417f929c91631b8418b48af8f565f5a442d37b265e11144a9484986ca27da404c80913460d8c4fb480986c20db44d6480593f62a241b48a528fef078c56a47e586ca5eaa3bdca1b0e470804101964f2476007c100801700f61c8c2c882010b3209542fd474b8b4616442cf85992d2d1c8e982825913c11c7610182a70c460652388c53f1ef517ae1cb85a18406195c15340298db649d4014459d840a0bc21e9c18107a5163e102820307064b122b5c0190756052c37c83130abe023cb75456784c6197c99086828a3b1e443c48377281e0d6228dc017003e01ea285c39505e9057e374813d0ff2210c48a815f28a21c4427bc1151a5113be2de923689af176c12992aa89071364a11447f86b20d5430e953888c713dc4c644599b7a30e429f8db0885b181c90b442b8932120c8b743d5892a124c23f917087a70814101873906b90f460ec81d712990f3e0aa81591e3d0f1657f83b0876b077cbe18ddc84d3112c9e742518f6e27420c8c29f28e1063632782a68273094c2fd40278cbe009a05dcd911b0900ae4248810804f084415940218f5215aa00cc021003200ac4da80bb1546192c01340bb93162a9c09c8a9b032250ec4a088d710d200ac05d83d107aa0634abc89ff0a0e560460e8a7912c628ea0c6c98b154e04e454d81912876250446b886900565694a164027827202ec013859d015e0634335851105122b920c6c251005500860568019827202ec4c580210032144422c413982724e74015413980560644013801914ae4cdc05c872f0f760e1cb3081ed02ea1d9c17381a480572abc01584ef0a7604e2015c3cf078a16842c780bb0dbe13bc55386c500563bb41da8269031a10b43d2855707a20f543a7892111ba1ba42318c1d147506361e89184805713bc55386c50f4a00ac13485570322262c1e983d514d258dc0c6888515c21c7c3a78927124224544cb96670cc6289c55e832913290f3e0158a9b06be3f441e784ef154e1b142d0858f01761b7c1d7898322890f3e2778aa70d8a0f441ea8c1d09de16842c780bb0dbe06441ea850b234500ae557802b078b1c7c09cc191287500ae553898b155e00ac2778541078a1ebc21583d107aa04e460e88cd11f215842d0858f01761b7c3a7874b0a0e0f3a22bc71d0e36236209ccaa709de2abc0c881391466135c4bf413993162a9c01584ef155e15041e288cf122a234c3d782690aae064422b83a30dd2135cb33831d157a146c46f871f0271146e331897688af0f541e98885148616842c780bb0dbe10ac55387af155e13bc4c5802b0a820f1446688f92fb21c7c3a783cf0ac21442215caa70a3a13ba134c4ef154e14741348a9b09de00ac0c88aa713161ebc557854108560f1446688f92fb250ea215c1912876262c553802b09de15041e288cd11f21ebc13485a10b1e02ec36f871f0e9e17ac1e7c98b2af20a5c7fc426989de2a9c13491b7085509a6277802b0b42163c05d86df03222a9c1ea8aaf0a161b148c8402b81762a442d0858f01761b7c0c88aa70e461dec1348567079e00ac21387e48057123c05d802b00320f4409a8f78879f2a9c55787a507a2159c2d0858f01761b7c1ea91810e46109c76f826903220f4c215943b151a26d4549843b0dce196c45f4269a36e1fdc40291d10e4616842c780bb0dbe2a9c1e783d107a60f5422b963715c2108c29d978b2f52)))) (q (q (ReplayFast.packedGroup 6 0x6492d499f803247124cec019238d266600c91ba805b006401645a78032169a4cbc7430c692656014838912991c76014835f0ef60e941028201072e0e541c48a4f14e6274c4b48b11151239940b480c107622b6c38e886692eb00a42d183971339168e2d185910b3e16644ba499395165de454c41ff81ee1a940ff498d8ef60aa410282010b32080c4c6499183be5dca4c6c30f2d0e07143c8835c93171e4c34c498983b64b7a3f2c7ab0fc91c461b887108857125421547db890e1f6a4bfc65f2c2d25e61b88e0888e3165423841b98aba06e24bbc72d0ec5105e0f3841685bb168c16e452588ce14924b9cdff1c6d25c606a8e46868f04341a349678f8248c24b1c5b13025255e0f19738923715645c24827828625c2404c3832ed106460488190900b00bc73f476d80320aa43bd92e088df168c237464d875e2d8a2d0c3292bad0b7637982dc8a4b1654b3c451b8652579a23ac6b108e90ede1268c5486af075491f43398636534a19ac7b12cad090e05d8f871f42090c77b42fd84060ab69b58faa82cb0e2c4fd41418b6a18ba03ecf931ffe08fc03e8f0480531dec101802906ae4f941568357005205940a0877b074a081410080b70c9619342d093eb0aa605b419a89450182079419c8a010cc6111c98593f30fc204dc930884d062e24c492182fd13e90ce6156933502810ab619a8165028249d410182ad005214941db83570ef60e9410282010406251450789fb0182197c0f187b5268640ec8078e6f10be0cdc19c87d3117e237409b88b113e90ede1ab80290ef6080c9f2402980520cd60568164831b03348f74029866a0edc28d802906c21db42a9816d031a078c3bd80c1074a0814100897314221ec419483b910ce06ec09e813f13ea3994502476d876e00a41b083350c9b05043dc8165016e192c9268a06805300a40a083350f72193453f864b249919360148335031a27ec3268a810282080c325876b0eda1b6c48d464da76a05922d0c165016e4ed4505451b80520edc0a08335040625341b0864d12890ede102820302824b1419a83b713ee192c8d643b782ca0614102820302824b14413433582ca050493a8c43066a0edc20489dc866b310c00f8201002e5c4419a8c43081227ba19acc43040a080c0a092c51d7e10244f5833513b510261009036866b05941b083350bda02dc4eb43b7803e080400b971082bf1404ae7832302be233a19ac205040641f419a904a86ab25e428d8a4a82cb0d540128017017205949ce814086af08141018141258a2952180c7bb24990ab61538657028105960b281410cae5d7c0b2c165040a080c0a092c50ef608041ab89f71346282c0b481db081214948078339055a0aac18089f5076e255c4fd43018ef60aac1568551074a22fc3db8300881308141018141258a20244fd802982820814176802905d50ede2a8877b074a081410087b728fe219c42f81bb12fe23721abc165040a080c0a092c50ef6098c533820504060504962877b04c626b41328267004a005c1ab836d14a6527c05c4357840646b41028141258a3e8c20f84210c96426c84b8a6b213a11142044301a98a27ea0b2c141004a005c0b293f506aa02e20b2c301040a080c0a092c506aa05944fd43558b420502180c20504060504962835506ae0c045294357851e009400b835701710d56101835506ce40ea1abd3f502810d564c38141076e0d84a4f89b086030a3c102820302824b140b2c80920750506012801706020a3c0a080b902ca0c043bd835526f20d5c2fcc26314a90d5e2c8859f06020a3c32c814102ca201455585f90406415c3158a6b13962a0c0b9948327990d560a0835502ca2aac180877b06ae26b42a28a6689a726c42a28a80876f080c81d41418ef60c040a0835784c6080c402903a85ff2a044a6844714f5050618085f902ca294c55587ab06aa201414785910b3e0bfc32c93b514ce0edc2a0897710c6219c52e817711661fa4056894b0ef60814100841f26ee4c2c29685310ac6296423287910f264b9421d8a5f0396134c18b814114610d5640290a282cb2624102820306ae1e1c1aa817507a62aac0b2932512ce15144b14165840a080c1aa81750602059455587ab02ce0d5c38c8805042a262c31191ac93174ecc0ef896c93130c04102820306aa05d44c3c28f130700944b7c0170171259e4e18537138d258e29f8ade85ff258c1804165840a080c1aa81750bf226c455583d314fe14fc4b38a35037a059c1ab87870e3220143bd83a5040215dc8829055205e2a0417f82ad0f520592402caab06020a3c2fc820504060dbc1b988052bd226c24a8c85f24c2219c1d280c103c624c418181ba90931eacbd593cd127d146e18d831d13310c063a5851b0601149610290708a37080412a80af0a350c062fc82050406149418089dd13f6294c424895113060cd44b78f92930708141018f9f12df08f47164951840a08041018fff066a402a424c5f913ba02bc4a8430192de02bc18085250bf2168c2c8859f0402166450a89f710921eac8078e6f1f4608f41d9886710be260c0ef897492df0c0429285f912de28544fb894510921eac0f197ab1cde261a4b7c5f912a202dcad14951803e080400b900f12a23e8a180c5250ef60e941028201040627cc4eb89db12de1eac0578943201e39bc81d90710182078c3f282ad066e) (q (ReplayFast.packedGroup 6 0x10242a684fb0be10e3e3bd865f106649dc99587b31206535c34485ab071e0e4672b91d72a210e3e0c28986870f00a43bd8abf14f60e441c9837d140226dc6b18a5881cb07943bd80c101c9079e134802912d2079c1c6894c870b119427241e784d225a44a980d90ef6215432f802906be2214a3f81e7120a219c42f88651126498447f93e124d225fc20185ab13ba24fc1c2853912965444131887923b109a642a80d90f6615443bd865f00520d7c1d2826912a60e1c442972728fe079c48285410a6e1d04276886710be25544ae88dd11261b849c283eb099652c44ac43878ef625341e8893f278a234447f91ab132a2512134c85501b21ecc3bd81e5124e09a41c3877b0a8a55da1c3c62b0ef6197c06087b3070e0e3c9a4877b018207943f5877b0182197c1c78833056649dc31286290f6615441d281f7265655cc1e5808b0736091c98595770fc214dc3a088dd0faa1bb43758a0c87371dec41992772656022c1e580c10cbe0acc2e885e70c4a18a43d98551074a07dc50e85370e821024a8887d511be221c37188e6871f07940724387805226dc53d838f14010d0e0f280c126e503963f480e481b303643bd834301822154014835f272229da06cc0d9070e00a41bd838f10aa007c00b807b0cf21dec2c88599073617ec20489f313ae4d2c4ed439b8b2208042cc85f704b10e1e01483891305036606c8029070e0e4c4d94387868603644d9873d0ef6030442a802906be4e444b2434381b22154014877b127e254c1a1896907260e1c1cd89651296251413181a72bfa1c64393840326aa25721a1c34307a300a43bd838f06f628b44a243438ef6197c014835f129a02dc4a2862b120a077c49d40d98ef60aa442a86792dd2197c012801f01b223f42fc895312c2252c1a1894508ea25a43d389fb02d21dec062855700520d7c102820107a225348de886710be548c93094d5026e0acc3708303062e251a23ac5eb12890d0e0b485590ef6197c014835f2696098c4b495fd24d21eec201882f24c2213c42f88fb0686393c3b787190e4e2534343895d074e07cc311852b0f4215e43b184db08e917e642a88fd12de075c3bd80c101ca1f8493092770ef617e43a5496f80520e2453b8927805221541af877b01824e4247ec85511fa0e143bd80c100520d7c9c8858f06ee2a221c2c1850052009400b8969070a02e247ec3d310aa00a4493837f11f9249e3bd88550cbe0304a258a2f0e9523f63d3802906be1dec4ae89450e3e14fc31588fd235521560148855141e249c4b789cb06fe299a4e5c02913960e24014837f14a5249e507892710aa00a449f896112960f4c4ae853906ee00a41af932f129928be1bf8028941f249c42a802906be1dec1d2896f141e24fc4a9896103b605a44fd8557018a2534b93947f265e219c2a285390a86224c0dd896912ba25549f09385099a1cb4201935312b1283e4b780290712283c4938a2f139626c49e58a88945f17ac4b74a0f90aa2a624fdc3af132925be012892712dd250e13196b923e1249e014838b10aa00a41af877b1286254c4b0894d0aae198c3db972728fe4cbc433885f11264f849c2840313ba25a42a0853712aa25740bb83d30a5a252c232892729a92776014877b070e0e6c991894b128a4cf44ae494380521dec4a1896513962bcc55b83870736299c50582632bfa49a4201882f2646213ca468ade93971dec014835f0f6e4dda4a8c95114712596014835f0ef629ec54483870736294c4fd82632bfa49a4201882f2646213ca458a7e92872a6453b87a900520d7c9bb877a90ab28bc4a18abb13ba2be44b289cb03ae1dec014835f10aa2b8c1e98a6b0e4205a45198a830712283c9d4963b278d28ce4b289cb03ae1dec331855700520d7c1d2820504021eac424886710be548c46e81370dc2254418b8a4690ab25944e5816b0e3e14fc42a897915052156014835f0ef60e241bb8a0f14d64ea4927885493bb250c4b28a2f1396075c55d80290ef617ac50793c70fc249849348263070629aa4a1ca2f0052250c1cb8982928708044ee8a332f5a49544a14a33945e27744c38a331289277651789dd004a005c05c8a338476080c147864f20863eacb7a90e093bb247401482012f5a260c1bf92550ef603044ed89f31c1a2772517d3b5153d28b69a5894a944f16fc32c4a2580c256124fcc7bd0db627e2511c09b0c3e0a22510c0d50059287e0da81628ecb0db499746438706190c13e87650b4d20fe1c0883e943b112c0f29306800300040058120943700ec12495272bf528662cc85910bf9285e6a094cf1b9d284e2d389350bed28462828639037e51ca506d5c52a91282635884ad254504e62ed81388f3b00c473145dd8bba5ee2337c17701661e7200cc0190cdd027600c809c940f006476646438032190a501c01928b103a600c80e8880b0064202454f8032153a398c0190e610f6600c83d88dbb006436e4085803202124ffc0192f5d05c600c8170824b006409249f780325f4a4f7c019270d27a600c938093cf0064ba249e5803258124ecc01917cd275600c8be493a30064af549cd80325b624e4c0192afd271e00c8be2938b0064a1949c380324efa4e0c019299526fe00c8bba937b00645b849bb80324a424dcc019292d26d600c9416935700648ef49a9803231924d3c019243d269600c92109343) (ReplayFast.packedGroup 6 0x6fca64496f8286044a4b6c41f1d0525a632f972c92cb573c92497bc92c33b2cb80495d90465e3a4adcc8b163632244118eda92b30f643b841f7859a0ddc0fb495597b62da44bc8bc092a7119470a427f84fe05f49e091dc92a3171c00c494f8b8617f24a6c76d0585252e02f805b03a1251e1269398928b0d440e8493f894a4e6249dcfd308ed24e60cb81d08a6b0eb41d5853507ad0df6397837d0ecd24de04b81d0886b1c841b58434926b5dfc36f445f8b6e0822072c45f01c924a622f8a248bbb117c2ee492788be284a484c45f1d91183e22f860e91fb117c772409d88be0272458c45f1b4d225622f97e69117117cbdb488788be5ad235ac45f0d69221622f97dc90ab117c8d9484988be52e2417c45f2b31200622f8ea08d6f117c35b47eb88be52723eac45f1379042e22f810a8fa3117c4da47a188be4f7a3bfc45f256d1dbe22f92188e97117c49a474188be4aa238ec45f24151bb622f91f28dc3117c3d041d188be0742343c45f0b821a5cbdb46638f4a59322a5c1d906c6152c96645fb9f760be47c645f9884e013cc0a84508bd7117c51283fc8b47117c10087550eb6190495485a68a2f16b428b86ca8b2f3ad436f455d94461dca26ac03d1dad117622e86eb09a9156602b825326bd155e913921c8aa716542c685fa8a6b34e41098d088a3b00cca9445198066384228bc8e7121113f631e869684cb09943e344db8066013411f807289a7165c70b44cf8066092444d44cd82aa133a22fd42108bd132e1498e5688eb0be4164445f8ab21574a5d8e88881711f49cc4409a98636d21e9c18501050f4626492388763102c006877e87370a5c10488151026238c47986cd0b0a45e21c9cb19162a14dc58b426d84da30fa0b2c1651b890e3e29a853b0a7a313c3258c4a870f030c32e9448868716e4976431782623d8a181c115097d0bfe27d8b7684db5b8c61341f78a3a5a8c1898787127105ce31e86470b4d059622384491ba103ee07d8b9f0a02344a07dc4fb09fa2e92072c3a70f821ad206cd4a3254101f66c78d9709f22f2203cc2570101012e2dc849f0e861f441f0402585c20b94765401785fe1dec03e839b00520804025801707120dfc5398a530f560364014835f040a08047328a5f12fa29bc09f84f900da0c949c5401780f2012c0148025002e0f444be40d9922628c203cc2ff00fa08ec00f8201002e01b403c404b804a005c02580d9030a02e203cc0792811036602582ff0ef6080410180d901ca098c7ff8f93047a40e2072c1651345036617f807d009603643bd820300ce01b4072823f25ea168a072c2011b0a3e1a06cc2ff0476007c100801701b201e477f40d985fe08ec00f801707260bfc3bd807d03c6012c11d802906be081400f8203002e08f41d8886700f23c147888263066e0e3a025c2ff0ef601f4060839b00520d7c1c48395070e012c4e989b11092219c3f480e100da25b2025c07d00520e241ca838705fe1dec06080d900960c5c0728e4d10024724070806d13010396269853f2afa29fa025c16900fa00a41c48395070e1dec1cd80d906be0a9402580e515f219a434a91fb1c62179c3d18af3042a4ddc57d8563299e0d0a025c16905fe1dec03e80c100520d7c1d281f70f562124706821510ce217c017854710061fa442687d3031603840b9834101f600c4025806d04da04843f689370f8d01f61cd802906be25a403e899506fe0e54424894b127e219c0ec88030606393203ec07d00521dec0128017128a098c4a583d1870202e203ec2ff0476007c1008203002e01f21cdc5eb07a20bfc11d80290ef6007c1008203002e163c1cc89a3073626b21e8c029004a005c0c2839701710e6e131807c872701e477b438f8ef603043f483a5040a0804109823f0b4627d40738e65005e51a4502438783c6075c4d84343862e00a41bf828f12ea0ca438e40e582d2078c3bd80c100520d7c1d282050402197c3da934510ce217c930884d126249dc0728ae90aa6490c39381bb117e237409b88b1149d0396abe8af30896039218bc02907120e5c544416580520e540b28028860703642a289610a7e55f44ae42ff92b62782134c71906b9079e27c964881cb0d0c3bd40d981b2039454f40d984d200a406c858f072e0e64545874b14aa29dc4a781e300520d7c3bd81e704c61dbc3d89269105e213c9d48169139d0366134894f01b200a41818381072a0bfc55f8a8914e6285422381e303ce2bcc3d1935885ff2a2c9da80d9129e111c17f8a0b14ce078c3d581e6860726cc555894f04d22a2c014835f06060f4c18b8867109209a453b431783ae00a41af8803062e29fc29f9332862f25e454a4303929e03643bd8663088e075c017802906be0814100839d14ee295454c87ab109205a4718886710be548c3cc94d5026e0c5c4a842698052009400b838b08bd079e014835f0ef6098c8f291bc81cb03644a7844915150366014835f0ef6215406c81e7018209a49c880e484d3079444a40e590aa09a40f3838701b24cacab980e50ef655dc0f285170a324c2c18191c911a2583a181c1e50ef603043d985510cbe0e94985892927e61f842f384cd24c2237420482b306062832072c1e710aa09a41c3932b01b207943bd80c10f66197c0728833120649dc15994d70d1217442f385ab071e54444458887030e49f446287cb0ada))) (q (ReplayFast.packedGroup 6 0x309a45dcd810636350a454c8a91a560ca45d548b98712359a446c3150bae17da2cfc59f19a12206b8390c690ff3ec4824829321ed099e23794dd08fa56dc210841d04ce12cc25382dc84cf099c11d94b513ea56dc02a897d107752ec84648218a0a25d240fc4eb0f121e443cc879b0d2e222a2cfc44719ad099e20e908904ce11bc00295b7210a421c806925f101e3e842c3c5bb2b51099e20e82668a0713449599461249654c42fb81c723ed11d621b807a88df015c12994b484cf4224adb94dd0082421484a9087211e556c256908d04ce422a230c09f1331099e213826687a3489c4cb43cd80ce4c042b9807b0f121efcac18a1284cf23bc2b189751b25086e4ce84e480fb03b404f80eb015e01d412994dd0b860104101950113322654ace89d103a22674084807d1d0e11bc4dd407daa72164c28793790bed001650082532b6e5374020807d00ea08ec23088bb08fa086c25a84af000a406c7c3900d2032404c811901d0b76132435187090ac61b2c45c8502800b12bc25a823b08fa170c2c38005211a4214847908b0ac613241e8981d0a05001625a84af01b608ec23e8267079a0014410881f1036220444f88e3101e21fc1e8952121ce3eb486685630b76106c22986cf041218ac87443cd9f4e42fc86485bb0d461b2c483883708ea282c83a4005847611f4aa482f914163e7c83c84c907a241fc2dd86a30009099e0fd83cd21823ebc87990e50ba616ec35186cb120e243c40d8837101a206472e8475041241ec1338205020a411c048802c8b0f10dc23e883b111a164c2cd859f0bee05cc05684fd0f121ee427194bb2182423487685872a920c8c2098b6a911b10dc44688d92a92430438490c891b310dc17c88d920f6282e1028105013e00b246cc709297641fc271820507b12236846908f0ac64a3c54c83d909c520ee410888110fe20ec846908507a2422a43fd0f321920f44875483b903e20ec47187091f5e43b4872889d08ea4284171907a843708ec23088bb08fa170c79e8f4d1e8e3cdc7ae81fb00a2174c1e485bb10fe10dc9bc939d125e4c94253878b0bee3d4c74385930d46086c4549549103e206c44688e3101e4b44104828f2f2223643138f5a91530c8c441c31d177d086e79b8f5d0b7607ec36582f105ea241c487881b101a206410d8a0b041121fe7a38f5d1eae21fc2538f550e12158c6dd487f9e6e3d742e98051047611f425f8f5310fe131c287487f8d4616ec1f98005910621fc40c88a9000922ee23e955b097212b421b8f551e7a3d347a38f571ea6158c2648bd107a2283443f83231176140a502cfa71f0e174c444407da9ba56dc500823b00fa11824d9c07b29760154272446188fa3eac84490bd1ea212d425c84af21b6438c86c87090b76132435186cb120e243c4518819000b1184002820c879b0f241e690be85bb4214806909303f6174c84a89b3211d01f603e8a010ac22d1400b94dd2b6e170c020807b2a76281450a82dd0c7a13f43c487b91ad626dc7aa90f1097243b43a190f285bb15845a2947b0be6005c2d3895905ba52ec8468b03088e26f41948bc8942b53742e184a70a1e0a6c3c484fd07b12816a9d804100f628042b08b45002e56dca6e85c32942377c1dd81bd09fa2814253850f07b20a6a502c5c30ac22d142f980170b4e2564a5d924b21da53145a58537136d01f600b8a012b6e53742e18041140a01f45a285f3142a52846ef83bb2a7606f427e89590b4e52ec7aa84af249643b48728b4b0832289628a90ce942b5374adb8a0100fa28545a285f304a6170c0208b45002e01eca9d8055143a0c5416e878909fa169a50ecbb11ae92856020908d1e8e4214257908b099236a4272814900f501f650095b729ba170c2f3804100ce15e42ba857312ea01eca9d81bd0f121e1c3df95830bee164c03e84af0a5e1064509908d210a422c47790869427526c5818a0f2bda0ca418e97cf1759283e6b684491aed01f6a4d8f551e8e2c0c03e8449176635da502c0171402094cadb94dd0b8601042599505094e388479e8f4d1ea607ec2e98a0500f654ec00e8a0f0bee16542eb958305e20bd4170834706fe23543bf4a0f9eae38847ae847d0be61efc2bb84fd037a169c925841905e23d3c35b83b10d1a3d6a502d505140a3d32505c28f04ce58f479f4a059b26109c20e8f4e94030204adb94b500aa25f402b94dd08fa170c210841d140210dc50284b9095e282a2c3d0c12036174c2c34a0b8bfa52ec2e68586940b280421b94b52b6e01544be94bb1ea92806a5a95b700aa25f42ff93790a1d13f633284fc93f7492c20c497da9ba170c4be85fd094e175c27549f5886e02024f9c6a52441278630d841893bb1d2431a49db967235542238d5a93af40d481687492065274e7f68feb0e923f324e7cb1b088e32024e5cb33088e34ca4ded715167926de5a98d99088e36f21c8c5b30e860e424dac7310a6126ce84383b12115161e87890e5219e406c876858721e5236e8108ff7212522267db8fa91f6a3e1c7d88fad0b0f07ec1d8c5b30c0a0f2c28a86a311b6161c44488a9076126c61d387c1105d105620a852c935b109c86749a38a8a14dc61b4995813e12fc085802c82fb05f40bc802c930f0bc417a8347073a074416989c292bb170c4c1804112b9260e334966e92fb5fbc4a744e189c2502a4bac5750ae6) (q (ReplayFast.packedGroup 6 0x23be048861f252e518420c48db80b25fc477448d9ab5a0db41b78bfc9177221435b82f2915300fc17a47d59c4611423b7c0910ede067402f87d4904f1b5417a42df85be169a3fac75b11091f862e786fc8b3b00a42ce470386e635ea37ec5af1d351a1e02685d11c7d199e6ef85f68c9b12849cb4633807a015c16cd5390122164c16c82848bf725b4bf8459f99fa2e741948d0c8b3b26e41ad452992da56da28dc741047114268f78b4485b300a4016823902f20b6423f447581220a14014803d00ea274423f82d3005911be082802c84cf023c33494130d2a0014211958b2b6e14a4ba6818126f219ac2ac9671015a199c33c826708ea11bc994815d294633741ce850908fa146c25f8fb11d4642d228dc8db1f6912fe3a18749215111d623a90432092411428d903e88eb12fc85a90f721ce120423a44bf897e124c23a90e1218e43a428dc5630992338a23ac60708e912fe85790ab0ac6338c26490b088eb16d4bc2863288df43948238faf21da43c485984870b7a23d4b034267830246b40ae821da9460e7203ed4bb114d01460299628803f26843b140058842007c133846f0b860104028800500fa087449582fb9bbe146ca50421daa76283203ec00500a2087400f826708de027ca51892b13fa209c4cc400580a2108400281152b6e53742e1804100fa12cc25382fb013e4de4287881f0b3a267217dc051003e010417d93b507210bee028807d002e010450a807a80fb5374002811505f612fc0288421043a007c23785c3008201f4a9d807b0172283417a805300aa23543f588d880fb537425f9807008201d404f807d114e52ec234859d00590bee028980708ea1084b0c841d043a007c133846f000a0454adb94dd0bce010425682fb0a5652ec4538e85040602442cf808301da03ac96794a313325674a9c8b6d13a213f40e887a313ca0424175835f0bf619348bd89ad142e35fa326c7f51bc117ee2e98bb90c99174e3fa8db48b3f10840289807008256dca6e84ad05f611d4a5d88a701221074b0c852b04ce11bc2e180ad16962834b1886db143a26dc29b8a6d137911d602884212b6e537402084752ab612b4c0382fb2976436a23ac01f08420ab40489501043a001408a804100fa0bd446a8686877727cc18a405180a2170c2fb85d70b3216542c996cb0842087400f826708de001408a94dd00820eec03a8e87015a03b404f9539133227bc49582ad11522fbc23a9325273a12cc3c782f10212261a1ddc5f70b32164c2f38067111a2c24509892b003a0ab4501953880a3007c0208051252a359c1c8d53b01710146b65846f043a1bf47438075074e170c2fb859f105e0eec2e982672602175c2cc8593084208ec00f80052b6e5374020841d2a7203ac04f89991ad603c40bd810b00a22fbc1c8850f133a13aa1c8c5d70b3227bc08a80ad06be4c041d3847d132a229c66e837705ca0e447fa85fb180232da1c8c037299a205c3f9812102460c8c6938989196d014615683912ab645f48188fe920c646241e48051006e022cacb46fd874e170c2fb859f105e0eec00f80410d0f572c3bf807a8b3f007c3c3859e8ba7007c3de97fd0b3f52ac928851baa7623521aac355150a26041918a34879b17cc0b9421d84ce020410e846f0082253c2eb921b25410876a5185fe829f167c592401f803e02bc040401f814a02bc02085c308de099c210821d141a537411d801f094e12cc276828f000a045423e95b70bce019c343807b103e0074287930114262c0c05b82f505e20dfc33c8e310f7e58641af82e10cb615dc34e81d3037a10742978a05006e533440988f3029e18d4874889b21fd053e01b802f029e459406194e90dfa038438187e12392535443297ab1a9d053e4aa814f1176146c696401f884211bc00281150b86010400f8ead015e54ec50688d906fe0bd200fc21d04ce56dc2e185e70082174c00f841d015e02041e68b45136617cc3ba8b4b21da289487247758e6214aa343c0550ba702bc03d42fb89ca138c0e687890f221e64343421d88420a3c133846f000a0454a6e847d2b6e170c020841d014a02bc4fa8a0d0ba612b410e82fb053e0baa17dc2fb006e1dd4407881711461fcc47790dd21b2524483b4775806e083c2db90e085f73fac7ec8fdf1fce3e5c7f48fb90a2a55ac8ed9510843b537420e80410b8602940578a0d0ba60b94a6e841d0082170c05280af141a174c35984ad054e1b6c87080af002e02dc052841d051e170c2f3804112fa00b4170804907521dcc13e83530b4e20bc2e687a313a600dc2db820f101e205c409881b10f21fcc47988ef243a0f2cc0b86050cf2351c31b85ff0e36275c11d8775043a0e9432f82fb23d5274e4e98feb1fbe3f9c7e68515031231224bec0af12e9174e1478115097e174c8cd8feb233a25f450045d3851e2cd414f90e10ba61af40888d4c941b005c4cf8315111a27ce3c487990d2d174e8288a0d1f163f647f78f951f72174c1e485b30e8627ca4fac41d08420a3c00294dd0966129c4fa8391a1c20e44506d0e3140300dc2db820f102623cc50090652aba417a500c5b709961d0c86e43919fd63f7c7f38f971fde14541c849f5800a5374259811512fb0a7c17a4975803a2c223f6c0f91c3a1324ab687ec920f3f4c28748efa30e38748c448d99d5a541c178488d911a015403d464d8c9a) (ReplayFast.packedGroup 6 0xd2c14791ad01225abc34b87b902761c0c45dd41304220f5c0f495b315010d2e84e8fa31e2a00cc1a580db0cf21074741909b2fe217e484c4633a1e20a5c7d7421d843a1a54210898b01d603b403b807501fe04ec014828f04ae08441eb84d713ae18cc04e841f1d065fc4b63909d1f46425c81d909b2f024262319d33104220f5c4c5813b1176274c28d44d789ae18ca45dd081110716bc5ea8883175511d67d1834ba5d6425a10ec21d04a64b3ca4080ff04760d2c23a85d39cb20a4471b44758d1a1a3c0768029013e0f3454288ba88273e84148903886ab3eac14890428697108484e8fa3201e425cafd880f0f920d2cadb841f2132548484d434b8a524a0a10ec253259e03fc1478475235903fe1aa825f06aa0d2c998828f2d26095410883d7282603fc347868d14d21adc1e640ff815a0d54a0982552d26528c2f985f506960a3cb0c899b01fe089c0d4821d06ba0b544d485a70c42104c2d7840a81ff0d5412a85f306964cc411c967f04220f5cb4985f5051e58642e9807d01fe1e6433289d88ba717cc2fa86f9241e174c49e82cd043924f60f480a712d9174e3dc874b23f628b4b4c435586960a3c1aa898b0d2a01dc03a8ebf2946192c52243558ba61a3c99285d30842528c1a593310ab217cc2fa807504760a3c056864b043a29bc53e83551fa624f42878ab19f5e4bac8594a7d9f421f8697590828ba70d2c998855900ee01d49bc899b2c32528c147807d1fa60d5452281a98f7206a22d7d55906360ca469e438f8b5e16ac85c434ba9460d2ca408679259e4de43f0825f051e0d2ca408679259e4de43f0842104460884112866b1cee1854a7e82030bea1a3c2e985a72b66143c44286b528c20e3a3f0d481044a032c0488615051e53f4101823b00ee094c0768a850842284ca8994bb0a1e43048778faf2dda1f848594a5f80723cda51ec31315321e243cc91c286971a541a592cf051e17d452f81910122088c11282032462504cad9967f0f121ee410e8281068a169c0548a3c94bf094c34a434ba9460d2a2cbc5b72ead102e5eb8bbf16ce25e45e7434b8d2a0d2c1478a23040654040489539008613f4205859713fb03b454245979d0608ec53e8ab088175414211434b8696102c147807704065404b38809129ee03b407580ff14be143a205c28f14463a0c1a580050bea52dc03b828f040608eca8080912a7253dc07680eb13fa166c1a28a5f05e252ec2cb8faf081642ca1a5c28f0476095455a8a231d060954bf885f30bea080cb3894f7156603fc1c087890a2259fc6ac834a956b0a3c5118e832fe22ac4559d6710d2d2ac6a5b80db0cf21e24b3f84e92976433c86d8f1f21823ebc01985f8955f0e0ca864aa7880e558a551c61323dd2a6eadc81cb23dd2a6651283128e7754ec12a40e5874e039444284c28c23184439d4a97812e570a53bd60109d528e64428a3886971a5c3dc839d06960d1453b4a958c42169a549ca8104a92a460f4839c929f025c145484983d2066c0538849129d2a365d08d151a392a2e06585bf19c24b0c1604237a59e176c998809126f202a476b92312cfe1e243dc92c3073a17041a282f10626036411b91c1003a35ac09a95ff21191c563d6871495131ebc3d28de6950b03ac3768998950716e42de95dd1ff928ce2e0875711151cce1ae873314652a062ed885494ff16fc3fd97910ebe1d644454a7d84aa018c958951f14e200b253dd539055929e615b825494ef0bc436a86db0846169c1ce92b31cb529d637c89cc94e71444b008e350d360e72538cec7241d290e2ec97ee8ba7290c2e9871c947718841ec45d387b21be411c828126610e3ea5d84bb06be28ec7fd838f0ba644da537c0a914862912536c12b005928f601694d1025628f2535c83d29dd29a60569481079a192c10e873306b929963c88a6494cf5c64089434d8c3a0d32532c6211449298e04f899c94c3541c2614a5f93a226740e84a5d8e72577a349c7b90d25296e3288641144929660bc81d102120d72522c09f015a00b41ce81791489295e9079422869b0d341434a5586ba0e724c5c7871315294e49483fe94a3252c118407d8a1e01f2527d51d0382592c2c98854949b28943704a4b8f220d241894a4989da5b3a523c741046d19362de864c948b0b4c1ae4a438c221ccc2d34a419c821bd42d3488f8a6e223a51fcfe925d6459a51ec2e92d0526064c08d8a947730ccb608da31b3e371c6ce4a398d6a130a51ad66b267d28ce39b85a694632d542228b568983044c260899d2d8128be268842286970d2c0cd839c945b17741fe4a258dee1bcc2d3461b8c361b8250bc6150b4d284e154877b075a0a2c4ce8a12942b0d2c04b950c94270d2c0e84a058eb21d7c3704a01a41e143a4ffc1250ed113860ae967680c3018427049fd838a274445849f599e60c6c5d2412397da048a4ebc02913a20d6a4e9c7b9137302b438149b3aa7a23a24d6d719271126566cf96d31865262659b83691685261e04780b8930334c41918bc692fb08441eb86b7061a183c2d3496d8df2052c44389be92ab027c4e6494f846e05c44cf81d0921316d4773892491eb071c0e081a48e071e843818c268f430dbc1b68c3e803300a406580190cd64cc4a0987a11ced1dbe048876f2869135e3359593007a27fc1d680291cee24240bc899f0212135c1ac87870d31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15476e92a1082514a626b93310ab2001c06c8529083e1672294c529000d167681d909d201e4264306909a843b001c33b89b92902167496780d9000e19e406d85fb043926e633b80d901fe19e406d93312b6a26e42cec67701b204ec014898b282659fc2ce49b99f463c5410e85b100663394123900e8cef036409d89b9000e135c21080d9007a03fc33c90971dae19da4d1c459214519de7d186772b69135e07680d9000e0a3ca4084d7259d264620f9099046e426a33bc677201d116622c89a3187e14e46db498d991e32242a28bf68dbb1b74296496f98fa5d9a491c2cd08fd242623b92d491e30314a8148b18a8a30ca423d01d21ba4124868860d2185113e3d4930c885f21349d44349827a2642117c6ed0269036606c80070c8e18f432583ab01fe0a3ca518847144a27942178a99062a08b4117844f069202a4522434986921b7a423c98d0dbf02b41ce442f8b4e2794a4c435d873a292c1ae434f910a1b7a06cc0ff01b210bc1a79183108e29f23edd3250a1d10be04f80eb01da00f41a780ff085e080402b94d9005a1bb408587db276219acbb847db813e00b400380ad0842107c1a7898b0c9603fc147839d148a0d140bc896f01b2420c843908f20de422c3ed8fa0885f001c210803d069e3a6407f977b085e0364bbe48a19f56405c11e9088869f001c45880ad1142001c147839d069e107c48480072cfe1a3434785bf01fe4b2c9618ee30bae3b744784909800e03fc5459480869f0a3c1ce80070d1e03fc01e80ed075201fc965877f069e20ba478c0ff01b222ee81c9089201a421c306908491631a3ca5548a18c96001e003869491332fec5f9831d17e911460d1845090931d0c51648458f12389a3eac39d06bb0b341ae46fdaa6e5482343d3611f0d19de01d85d104821bf2148c5b105211356381817505b10a460198290848f091c343445185c62952227c345152222c2217ced71141109e0be839c852b16242ca86de8523093494f4267a0ce0a448ab4237884e1144227952a81173e5c14a8fcc80fb548421387d4800f03fc33c8e39143208dc998807d008a4c542e1806f015a10749bc85fd258626a42eb8923000e022c1338f9d1f1e3f6c3068fe284cf099c04f80db085e27bc950902922561834897442f8066402482e9061047e17e2133d04d1e063cbc3068f308117466c79a906718be2fdc64482630a8a31c44008c8e800f03fc50c8e3900fa170c4d4892325864de498a9283083a02b403782370cf2036c0038f9509aa3e4c7c3888101163ea2003c2930b6e099c0198677200e400c802804f0c0a109c00385f91ada365c61888491b26140421742679e1a3c247878f0b0c0a109c61888490a8a364a03ec07d1f6a08dc4eb8267046e03fc96185c100fa211244bc32b064a35e2422c6791f263edc303884484cf01f41338fb48c1b1834045484991e21142133c0ff00fa08dc50c8e390cf23e4c4eb860704ce248c4d485c11f6e211643f85b5093e1d0cbc3408b8116109c422952084cf03fc11b89f3113259fc18a893c80fb225c11b933101fe4d7c02d805f00363394941821107ae47a42ed826700ce2864bf5828f235a504c97d884903de07c403e9467145e108a44bc267112e08dc06d89d709de4082133c2372662099c2ac8c2a84cf08dc6158899124608dc14780ff12da03b4b2a82670efd2286a5489ee913300f411b80ff1336228495086970f32486a44bc4d5046e4cc407f8a192fd619e41498897113222ec2ed91e919ca4d7c0a392830036016c10883d719ca0a3c06d91ad13ae504c44092fb109224240f781f100fa109ca339041145f29cc20c48bb8cf208dc99884d5112e226406d82931ffe275c026823f2d6d226611b8c2a912f0a4c06d85591ffe275c01d922f10da21bc3e4889908a611442b084252b6e220491c84c700f91356156823781fe2864bf5828f2a72225c91887b912ce03fc96784d52b661c0c1478237214d225e07f8a192fd60a3ca9c92cf2586170c45d92310f72259c26a95b30e0619e406d8897145e5f8c2128909046e425a517c0ff14325fac147953928064b3c96185c3012248c43c49379250602a46b58ab70a1e144471a8a2e956f03fc50c97eb051e54e496792310f72259c26a95b30e0608dc850489781fe2864bf5828f2a724b3c26a95b312ce08dc44b48bba4621ee44b380ff259e1354ad98703051e08dc84e406f80de0012450c0ff2662156401e8789243624f244bcef71e4a0a5c78a47df9f56427414b90e086970d2c45d8c1f06d230ba037d31512b9001e2138451112e228443c87df000e01ba55ac61d0dc12ace5f58bc4950b31dcb938c8894df31dc1288c8894d342047d08297212528f664c972718fd25161d5814b128a483a516cc6d18fe0c7464e49d7ae2642e210ecfa3214a3c54126821c93a73e8c852824d1e2925b672c8e93052638da49ed2a1133522ee1b0836f1849167616c80a706b10d2e1b6837306ce354a16cc2d91af60da46a742d986de0d846b0421d9f46429478a90990b6200cc94f40a78e060b4c0f480a713861faa07fc21d01fe04ec014823b04be09542fa85f305b21a3c3468019282659fca40859d069622ec4be863d147922ee14788bb2d8d0d2e210847485b3087412f825501fe04ec11d828f235a0244b5786970f720d2c49e822704420b640538702927b) (ReplayFast.packedGroup 6 0x211e065964a8c1b272421d4245848a35441b58d8a8b9703dc07c910a8a53166c58c44b99af217b46bb447f8d8a24b220ac397145909166118c2c84831d6c3aa8a4c832b1e940ca407d80fa0eac1d392a11cd501f6120808100fa03b4b2a877f032e11fc25a84b900b2105401e8ed7206e2c5c646424180fa020407696550efe065c23f847d007a001c76b85ff048a2bec928930111721e24120424597b6420a120c081000e17fcb2a803d00b23b5ca5482410a5101fe5f0909080fb01f404080070bfe03b4b2a805500b203ac06d803d1dae52a46b3930124a2066c3c4878b2e4209141bb807e848b423486d901b21de09144ad424181020f0ca4f85110a1e00f4a548ed7000e03b4b2a8059015a17fcbbd82410b96108c511860d00fe2b4c3c487910f32254c520460d8bfe38d41bb8459235a2f0487a4241883e5204423860d15b226341208af72eda3ffc8099781202914a6b908be280fb020400385ff01da595402c80db007a3b5c5da8bed0842107429485770f122bd49509091201a4214844909300fa421a294d4ed0842595402a8059007a3b5c288852908fa129c95082dc97db020400385ff15f600f476b977c976b020400396550bfe016406d803d1dae2ed4210841d086e2fb481b92d297db436c80d90ef218243c4867807d8cfe01f25dac081000e17fc57d803d1dae420c5da8bda945b195cb2d46878d0e40822acc9592f3106862ac8c6b0c5628b20cdc1a1033607425f5c3ab158e51aa532c79914c9277633f89dc97cf1aec7d04be580724a22563c109158d2f8ebba8ab097c319fc84940998846110404c4bdba06e2f1e9cc8fa0978b1cbc4174bc198ae336c2f68cd897773d2c2438f52976b42348418bb389363d1a30dd68f1109185e30b861a918310f4460843a97632b8460e4bad9da2544c338818c97432a1c52487890f22291a5cfcdef1bad2e4e3858159170129361d58a4c971b2f84751435186a23b841704b85a6324a5c7cd45598ab2314a5bfd76116fd2df66478c71191210d45fb4b77a54242325b9d093211219fc8484b718a86150461f4b698ee60e725b1cf510946438a35fc7990f261afc4e44b57838e47725aac48723412ce62e383e8966f306461c4b3586e2353a599d2d7166642cc24f90ec9667126424a90b49633163432c46778cee331a57bcaf7216d2c5ebc1973121221c1484a4b159392110257ec9bb05812bee053925295f312ac14d4af7a02209047d241e78f62079a57aced724352bce9758fa095e34bac7d74aef944a27ba576d0832a1e3e82306d0c5203e437c825860d21a52bae52d8ae982ba2812484c47d12111dbea8e876e92a31c8c4a845a38ca2168a28ec24d0a39293e1b6937483cf0ca40f344f183be13c2501c2b5149d138600384e0879b2b9c1e644cb8b6e132a0dbc7b1036d00963598024857b0af450148c9894a23224eac6f913a9270639189c0934b1c8c4d24ac3958639aa544c7ad151125760ed924092a71cd44a9441592ba00120bfc17f082909fe067827e86fb1ef41be42ff8f5e0bfa0b9cae702e528561508a1495cf001c00b413b842204ea572c4491ca111b6248846c89e313c4be2421586da08524dfd673137d2b8e254950a95c3483c116943e8c6718cc8504adf9f5e543c85944ef89de2dca56ec091053e54fc01682df82f20b7a56dcecb1da52b667d38fa91f0e3eac3068f928adb001c00b856c92274a844cd891318ad2b5e9cc9166868f0bc41a382f495a7595456b81830efd20f674e883d05912ace5598ad295332a64100830e95ab325463c832916f52ace559832506563622569cc7b192e0ca45be45258a1e14942884ad18a1e5c6460e4acf861e0c541028a2493df59cc4f74acd9b862f5c1948d7a95971ad42734ac986520c745da4a8789da2a1a16fc02905be0d6a563c10d03a12b164c68c89265a31da561c3d7047a38da560cbf7191e0dc463b4abf985a0c84608407fa9522b5c03f850f0efe0a6cb008182957b31bc631831d18e924b63d592e9125914d629a8c8895775b5400d96aa85bf09f416f8358957329841794a95933a139a455c4650a5917ee1b18d608adb26a454a41a980ee26644ce810b09d5001e057800681b31ea4455856c800f06a49bc94a3000e52bc2fd80d8956f45acadb937095232e44674832919910366a5180d8948329043704a8b84220f5c02b9413129529ce20e84c294ab40b47e6823f1e5925067d18941201d292e66b8251198d2916baa8ef694770bc41c182e0922732cc6528913198d036600380ad19ba335cb2880d893f727ec2d34a2f9f463a8c84b41a98c9606a24f2c36b197926e616692a493230d8c6624897824e04b40164741827e506233bccdd06e22ffa2fdc00709da52dc26b43b38f620eca2cec791147515666588ccd063232e2294c50f0df2590a277c4ef199a0c945c944ef864e0cac5c4442782e2109a26bd71d19b511fe01f8ad702690876108823302770f5c3a040ff9cca339460e40d9998e542466b40a7912e2efc1938bd4803316b41234007800e192c06c813b0052001c147821d09ae504cb3f8019290203fc16c80a708fd006634785bf259e176c00c40ff81b2135c0038421212e42747d180ff0cf2036c998903b13223c5406d8ce509de403a26bc007043a036409d80ff09ae4cc42ac8529015a0d2c96585d72caa)) (q (ReplayFast.packedGroup 6 0x5dc296478180221e0256dc7910f32290255cd1ed2a910bce17984c315b62ae262ac7910f321e6c5204c1b891245b24b0c9612a0d2b161b383731ac122662c2862e86330c6444c4ac19872111c6184abf95822b1218ccabf064e0c6460d4c5398ee323c6448b1b18ae25246404c4f901656342d34c37a02255248554929925207442f580d1005927fe3dc89fe926f150ca844095812a24da617d53d10250eee00a95bc8177313c12e83bb185e02ec3238c3718a530be1dd864f189e097461746778e0619da617c0bb07764c0420f864b276a313c982867918ee2b045fb8c8f12f230bc5b48c868283127c3a18140989f095462780bb07764c042df8c53a5421efc00380170c7a2894b458314989f0eec05d87bf0d1a3b8c3df841f0aee07048fb9481117527fe003801713fd312e0929228949f03045274c498db648a21ddc25501761efc2bb81bf186e31241dd92a09893090c53e4c37a60202ea5bfd1ef0c1a03541ff4b43972a599466748d991b2315a53bcbff06d632fa400d0a9214e1d0c851406582920192010c1e5004102ee40080bb04aa2bea36bc0b5137d02ee7af80ba828305041f040bb90021b5c12e80bb0a1e3f4c982892c8daf095436b868f0d1a200405d8afb25963b8c2878ddf24a253141bb85d713624a140df8a768daf095436b43db90da0f6a36bc8010dae143c7e982431259057e0f0815e90032004b2e825d000e19e48418f13201a424458d8b7900d63aba400cb430c9e2d0c5bf908d21063c4c288850f006a11f440090392106107c1ed90871176423c43684d910f2553c8454801a11239ac34785bf0d1a001c00b8615290239dc1ec8a4128aa47dc4008191029e072c6ef9081189202cc3814b4396861a52032c0d500c92d0e61b8b429893001c00b945523ee5f8cbf684ea986f0a3c5764b4384aa2d0a55ad501156a500a5a1cb4316fe001cbf5967d18ae266ca9c9455139e29ba5a1c6951ebe1f048fd8b7f211a143c263925103d6001c8418f13201a424c01a922f10da1f2491c9085263a45aa59dd6c31ae92ca65a88329160d2c066d18bcb065235ba4dec9bd1ae926265918b2906522c021b0c98906de2d0c1b08b3a985f44747949113204a00d47574c2d895612a417a4141a4260502612c53f1bc12dfe12a8c2509da193c5bf4c2589da095436b4a3b94760bd25edcafb21191b5e5ed86948da31b4436b85a6984702c405089ee97cf2f9c8414bdd990e2fdc63b8979191d2f6ec038bda9597290c2d383d915952b5656a8bdd17960cac6c14c1f910a19b2600c27d2e152fce176954d05e92f6e1988f5f15f6423496994bb0486176c19889f315ee470405a80a5137e018c4f74af7a8ce2bda15ec66b05792e7e5a38d9f088e36325c9c5c329c50f462db83d1041529163028e3a8e1f5e2438746318c62082a122cc2304890d7600e8bf286630cc41ae891399ce315a198c5ff17b6001c980835d1cce13bc789402b866200ac10643cfa51a29141e744ff963631dc64087f719150d7627f835d17b64c044898ce7191a2c5c1748afb251a2de2489cc01173d0d7627f8bdb26020d7457d909321221a54844867f19ce322a1aecbdb260217fcbf580070f7e2e4c98e92310c7254e49af8913037a06fc0f68def06b93046645862b191d2e06a8c8c8c8827104c84044ff97b62e0460c92791822339c2108afb16f232348468fa1210613fc9cc4c19800e17fa1fcd7f107f12e065ed9591170130465ed927915f629a25c9d3b50bfd2e065ed8def17b649e45c98ce711b242948508f1521021c2c0ad8b8097272e4c5ed8dd718031a3c2b94b93982230045ed927919ce23648528f4921422e4c8404c0198023046a1b91ac9803300417a85c11d6530062ff82f50b822f6c3df80290daa26a434b49cf939e32225fec669000e606ca1a4a8599362a125fdd31b26bd02ee5bf80ba97eb4df44ae4bedaeb63bda05dc0bb000e399c78f4bdb96fe02ec5698c56879f42341e78f5495a72b4c8464b7f8176135a578cfab1e360924844444f905e169a05dcaf108422bc405d8045114e024431990f117da3c7c8468ad317ea2f6c87790db0cfe2dfc087844f01712fd6210901b1f5e00cc878973d0bfe204487787cb0ba23a9486d43f99fa60fe4ac785e10629113ea4f838b19162de46448c8d191e113c5fb4bed95e2460c05d8af1211a3c7c0039315218210840278faf0c665d4487880910b6e558caa28f5495e302ec859908d15a62bc2030c31100c20c3a496c92d16f10c7e18f832b1a7924b66338323191902ee05d892c97434e6477b40bb9742566c05d4ba184864b4a57acbc72105278604989e081772fd45f694bb000e4b4cbf589730176176c57a866b1742500c15a876f1ddd2e868ee93190396016cb588ba097eb2fb400392d32fd659f45fa85bf25852fd6534899b28060244ab18eee97574b8c4fc432197560c845ea4bf38036060c4a54bed8bfe24b25f1ca2506212f861bb83c329ed29160ad81591de502ee05d8a4497b7170c9604bb5958e0b825adc6db09892c6603681dd26212bdeaf284e894db1bb4b2f46cf9dde500a364c6cf0afe1b22099c13314d92bd65d791e8889f18ac0f087af0a8a0d5c1b99415089e234438387792e492b4e78f82491f5d28b64a5935e92b714fc5ad492d99ce4b4a119cbaf0462339411981492fdd) (q (ReplayFast.packedGroup 6 0x24aca4f893508fa316c56b4d339d0a3862463c007188601f403b8075005a1b7ca5d94ad133a290c2fb85c10b8634ca1ecc0070ff60f64b8c8a4287b3310c5e185bf0ff60f644634e7f86524232737c0071d0e5b341784e6592562f9a5e3c47d178d296611d96ac8fb7420c7d0908f212a127c35d46df813e01f400386df1886266236fc0af273a07c407587db260215dc3c3878f14b21bb456386df05d524d62e089349cc7001c9ce8e5b9786289a3edc1f100fa094c1018e5901d6008c03a8e5b075a3a1c77487990f1606a43ed96d09cb702bc0038bc32a713966048899896672ccc6284e5781020cc2508c465142218e43c896268edf01ec14d84f30a1a3a1215ac2b50edd2f16019952492c3169c5e29402927724ec4b04c79aa3e31e411c4e5199b22c942258cd69c9f4bac85b4e49a5d642ea695cd8d08922d1a660c1c719810e8e1d1839f1a55391e61d8b1318621fdc6134e4199122de46468c6702bf1ebc0af4e3f9cce2f047914c6d8f761944636453d990e320c29e8bf69b27364c9348d089c5f18741444e2b9a2e14325f4c00717d21404a2d4e29987a35e46da89791b85389e6bb8c3b1b6625e46e04e23a1be3eac78d83b72179388628297008abb157452e40198062006225fc747097e43fa667d0f70e8a43e24f2c9e5199d242648482f09c3f1e24b684ba98bba0ffa38acba90e2938766e085ed1b8535165fb8c3d0bda30ea004c6070011109e2138d449c332b1c1784a939526097a70acbc12121268e33b89a2936716ac33f89b31d5134d66b78d35063a368a6a8cd511f993846b1682f495072a0c7ea4e0f883e57cc8f74d4b8402018c01644eb988213aa5aad15516aa3f326a2cac705d52eb63c7941c92833e8c84b89412731166633f95cc8a9f544c5d685990a9d2a169829765150930861369080958b3744a4a4a7794ee2b1461f8369184129de53b8cdc951f2a3c6444a6f9c1e29ba60bcd4b182e14fc6a24df7987236e46d88d751ab61c9c6fb4735a8c24a5c14587350a55383e5478251097138360e88ac7012d2a3e5478db88e7f19ec39f4e09a7323ed2660c1cb0226288213ec27d054d300e6018ceb06d6330243dc87b0fdd126e857849b21b511a60118469152937fe110945498eb0dbc9d94c51a1664e647d74c4d989a42d25d0cba11e2d31369cc8fb096cb435c87c851521d5121e24f848721d52bfe57f8b648937126c7a8424ba1be3eac1259088988f04ec11c42df80460b7c1464c01aa0e08a4a1f40e183c64d040704be1a1ce123487c4b599d660bd2039c7930a61002e3ee800b00e50e6e3a2839a870f1e9c1c34351853e2f8204bc09706a12bf63dd876695bb1c8c57e466f95ce19ba278c32909e12a262b08a888e6f1cdc6004a9f8f565f52501c1c7140511be102846e942f080c50b4a33802e001c54f49eb802e001c4f544c1802a1302281c5c10a0522fe1d088be9427080c56e497d94260a2204ec3ab013916763cc859c8fdb1d7451940e58f8203921d8c4890761121624287ec85f7001c17d4643840a25f21cdc5b307350e1e22483868b1f163c32144058b8a1012570cae11fa526e61c189b886930c6c1a44a3198ea2b5a0b2cb5902ca28c2612cc25189a314429b8c469bdb02dcb2f49f593ea33fa6f4c78b296532e62558cb89bcf57ccb3b4165889605926f2cfab1bc74bac8574de1943a2c0c22595ee825f56ec0e59492825304bc094802c984b30942a285391bc5375e0c4909c9ba3185495293b89b9f1eb494d435586aa42726e4c2211fa5371e2ca86f32d0d3156a3b822b0f3227ba620c78918a930a667392c10485304e6098c41063a30a26e2ca2513b1369e170827f047110f68f7843d0ce20ffa6c8d3e721b1362e028807a96c72d8c86e4cbd887e339465e4d89944227248f74d85a1ce3d5c24890f89b075fc421f8cc4938b271411c4d81a1c6437424490d8833f041c10d4199833e06643bf4d7fa29a4e647e74d6b944211026b4cf3725d63d2a6acc6e9027a47f26aacfb10d7642d256bcad71fd1354e0168a21303135469cc914a9a9b2694a8f4d47893e4e626a1cf371d463d2a25dc4bb1a6611ea4d2d31913490feeb6480d301ae0fea4d2c9a52fe21624af84d178a0a517268ac1c10aed2a365468d152d762e9268aca8d1a2a345a6a0c7550eb6222a699d6f9098934c60368e8c984b30946f44d2d95fe5b9a694cda3190617b46d04d27814a04ca689d0b12176122485a4cf386c63c52671d73f09165e5a670c03500723bc2664d50f21753316a1192052a3d32f621e843b01aa5b9265cc4d908ed32de59890aa99633edc59890ba934b4c64bf889a52f360aea64ec21107ad32667d590df049a3c6a64bc76d23b9325622c8b359f622cc485a45fb9f6243d41268f2084db09b42fd8b3506660dac1364c7f9aee37041b88c3a888b37046de84451b3131f658d8c8b08963222544ca890f521ecc6f54a2181a2288263dd4e50d9131e602d844083671e240d94c75a326465c24f916698db26843b34c6ba2961aec7e64c659c3e1482631cb531b8211246cc4c1b9b4a30cc29f8d9c970358e4b094b55849a3cb2215cc67191e2fdc5c08b7887ab0f5421545fb8bf635ea1eac3d516aa127c60d4b5587aa2d548ba4bcb9796320c0368b4695b71e2456d442b9ff610ac8bb848123451a162f686848a5b) (ReplayFast.packedGroup 6 0x6e40218131010650d498e808d0126108c0ca863d0c8e10140bf93010f7e54ec2bb81bf017614941718a99057d14962928afb184a3ef488989d32731149611d8dc511063ef49cc911282ff04c425a94350126108c0ca8bfd008606e4255817f011a4c74041953b0c9612d423e80bb0ea6097c1e68525057d1d4e05d8bfb08b21d4c2fd89ce880b04c425a94350126108c0ca864b06be377c33b41958262010c0418987032a56bc400840526025b1a202c131286a12dc25a8093084620041af8195002e12ac2028043130e020c1dd95af0a1e0bb45b58bab2d8d200600b84ab096e04c4a1a84b50126108c0ca84050086261c04195af02fe023498e847d022a22eca9d8800880b19440468e0f05c61012400cb4510020e346a8823b16aa49c452a48018c462db440048bb8846188c2829301274a10f40e988019c8e2dbc0c587ff10c220046bb8bd31b7e0ca46964801a68635b46bc8b3d0cba030c2248dce832b04c425a94350126108c31184ab02fe13b408a88010a0a4c0433b8e290816389c588819526860ca443383b5100606bc09f818b1869200609884b5286a024c2118e5b008604c41dd84ab286a05fc98e8083130e12d423e953b117620041af8017168a354c3c9835b14ed22ee09894350372143ca9d84b50126010c1dd84ab02fe4c74041898708fa005c4008b451aa610fc3c5879311760b8c4e9835b133d22ee907851b0486095463e480188b21d4a3cbc99d09d50afe98d82bf1d3608e23b7d63528460c4235fc54512b5147644188ba897f1c1c20444058d7e606a1d3c4072869087640084bf199d07361b08b2a8393051c18741b9839239c40dc8ac31c6e3a5c6a38e8a839307243c781c30aed07260e48511295a3a120e4c1cd0f1e070c3cd84b5095e139c31c94bb1d0906e60e481b907ae0eac1d38e6b00fa38dc7478dfd13be174428e41c983923a140dc83ab05ce0f5c10e89731cd639a46fe82f902b62dd210ec1b900f907260dc87970f1e0eb46329505043a17fa0dcc3d7042232740e48c9d037212dc2e083d704221e6c021825514da1dbc288936d2a150726144825483730ba46e68c9d005207343cf878f03921e6c73681b909ce290c33694db080a2eb2736c4f31d09373674281cd0f1e070c3cd84b109ce18e4a5d4c9dac8e0f5a536c043026a25d414480ed01d629b464e8c169b8f02b401f807b00ae541460b4d41961231e602b8c16869f17141a78d4097bf12ccbdd4bb592ea2c24288965f00aa014c0f68938971f5b342e086b113512d3606588ac928f1efc97e492192423be47e38fbf1b9a3e22490cbdf0d763cac8fc902691f7096c1984753a3323ccc7f5894722d11bfe5638bb505c20c2c44346839f8e19fc7e04567a69600bc2b344f583b6151427a87528acf18ac3d6865f06d21c8434186ff0acd1a0e39087ad29aa23ec49086830e0e1d32599c2d11b8d2b6e351956095975884b3694288e1f1ed41cf831d0dd22d344ab46b584223f4a0cacd7b1ae6065461345d3a846523c63c4535b00e107c2e985350d1e1a342df8007002e0f3431e86b515962b6c38784e29597174c346868f0a6a0f34442823b297610845994a9b95b6138a2e9c64f000e395a29ac5d31cfa1a3c0e186391d0a14d42b18e8a8ba71a3c0e186391d0a07343cb81c9074e193ca7e83cd153610842e98e6d001e192c2284a9b971e337c38b470f8bb21c3c54d8aca9d3717cc12f4e93941e176c1214e8d8b9212cc7254e898bb23a0e2e085f69d0309247624e6f892e062408f4e198bfe4b0c05d4d7f8b7600cc124820c9a6700c4126889a912333dc6fa8e0129ea2244aa34d13802e00fc4ba8d6a98e700fc89e4c6f84a601f2632c2890101310e637825118e5193628894ad1f863d94891864d227d22a6454807a948b19fc52242e1805a089c170421d8756087405d4c25800e4b0c04080ba983b52b4b7846318b6e18c25f0c6db0a19121e689848717c1305e12b807c96d70fe460e4a0f847601f467346538ca65ef24d3cbf305da0b4c1a989a6933f29dc22c8d7e87ab11f41ea497f96d630942808323182d0f5695183d48c7700fc03e956704ad113e12f8330869f1ee42e087550c761a343fa844e824b17043708125069d1556051899e8a3f220c846433b941e2cf20b7c0310b5a048e35280f70245058e0ef84f90dce0ca472140fd80fa0cc2043c3290f5a1b9c27c865f018207741d2813f0aaa1c94a1c886310ce217c3fc88b3037623740b18dd3010e147c07e833b00d201ac0b7496d86523192463cdb92a1235da456c07d01dd207e1d383ab25411b7e45693cc884f5c7c4bf43d98542525218dc00728b60ae418d9733000e516c18d8d38868f3eac9cc90ae8513027c07586df000e310c03e807700ea00b446382890a1e26741ec97190a2202bc1a395b7103e26b407687890f221e6ca55933b03a227f421343478dbe001c621807d00ee01d401688c70512143c4ce83d904a63f4c0578e5328aa1524a0685c101da34cc4b683469a6701f436f8007118e310c03b82890a22094c2878fd3133a152407685c108fa394c11d8d33068f07444fe83469a6739c435d8e36918f001c00285c3019a1522144c8c71d0a02bc0038c4300fa01dc03a802d17861b7c129823b01d603b44fe8ac71cde0a246998a7f05d534ce5f58007114e34cc2e08549211a)))) (q (q (ReplayFast.packedGroup 6 0xcc11f80710fae1f24a909041052643522dec00f01d630ac40f80cb0382071c51680c9019a036c4eb824322d65d0c2de481f81d6097c05480eb1856032406680db103e275c20e85c304aa003c06580c70382071c1008a8114ca273240fc23b0b7a013c8b588808b7b5adc93385bd1f691e7e4b1881511c61c1c25187430d911e3ea71858d254d0f5e69b8ddc839f12bc5c941b98b76002a084c10916222bfa007ce6b03723a3c00785c307ae08443cf81cf0f1e207c12a8005028a15220dcc5e707ae084412b881e801f06e4007413592ea04d246dc4d92abd22fe144807a91771c1c1278cf6915b310454a43db8f8e0f6a44ac1d91c792236bf48b1284cf099c7f646858d0a46ac62f42b38cbe0aca22dcf1321064214848845b2b4120ee288850d260220ae9078882900332f45a2460f8b4e26843078768801700dc2c391ff0016205a3fac1b913f91f865a692fa88d30054234479b8de65bca3a9c0e513fd1c8e71793688dff1eec4bb46f58f7e47ea378c04127a90ade2828a10821b0adc55d4097821a025a080c007020102e602180b90ddb06740dc89388d330a245064099838e026219bc337117d19be00d8da68ba727245bf451b942654e2260c2891119118611d8c28875b2ec47e942418b8a0902141cab927f5080e51993a32742103cabe866f1b821e4c296817b1b720a0c3d4818f08aa11941018b4f1b56110c0f283eb280e2f4a141c0ad168a4e84207879302f646fc101c0b3144107a6b81825e831f103c0c64179919a1ffc72641458d32039434b4143aafa321a085ce211da504260ea81d703b22c12080c101028a10da080c17905460404a4a818f028a53f430a8203021252ec6208ae882132abc0ae809b031a00bc86d410182f201f40a2828302f20a8c2c485c70c2a063c54b8101013e0a24101882b2a1a2664b10834505e204ac4418c1c82030a2430a884729fa080c0f781d100fa08ec03b846104ae52ac531802302160404084814309821e2c2e9802f1461063e0bc82830a36015c17a82ed007e282a0bcc3ad031e19440bc418f8546051419883ad292a1854101818f2772374416a85a72f66113a0c7c2030c2a0a8c0a28331108e03bc0df8dc503d206f41d6949527ea1384141818f044a285c6ed9297031a5fc4b6381b3150e220c88c43ad854653f410183ad292a13843ac875f15d60e0ca868e9500360c6c52343ad854605142df844e82f30a8c05694811cee107c92c87731345051605786f1028a07c4a4080cb075a0a0c10194950b8e3f5c4568e591cee02a40bc810b0dda07442618a630a191bc69ce81448aa729bc84841a989ba0fea0a2c6f10ca2520437882830cae080c05683ad019639dc0488421028a0c6c92c967f09da107c21f86f50352154c54246f5840618542929481075a0adcbf88a050a22143c61684ea828b01f407689d1133227f40e881450216242a378c2a30c2a289ca4a85c70de243d485a8fb11cc200ec43b88191202423a378ce77015a1164b00946086370c6c12f4591af3a097a292cc410a1d0a0e2e28e910b8a185410182830da6169a141c75b0eaa04ec141851b8512305a141c283079b17fc18dd7b30ff50a0e2e282a3292a4e74270875b0eaa53f42e2861504061fd452085a30a1e23ea134cafb157d06a60658adc805f149401786f907f259cca338ad108c201f2017c28300fa08ec134831b210600bc5e38510805f001c057826905720c6c5f78d8700fa01dc03a8525005e0f340d4402f800e516c0ef839f07724234431885f108600ba134c52500fa01dc1448ebf14c652ac23087890de2008c4d68770805f49840038bef28b600bc26b96a917d257646848d930cbe34e413182610dd251446ad88dd058a05f413442838a4a0a0c1f485892b6216442888723183a519c3c4851a8b230a0c1f485910082298c292428385121494141804100fa3afc53187230de35fc460b451ba9560c6a141c7892956149405786f90de21bd4056879b0f321e443c483e300820a2403e8ebf182e01d4620851b0196254499f82832dde0a04099839d01da1bfc1754723ac8613a21fec4e709ca17841fe45998956119cb154525800e516c10d85990a4a0ae22ccc5990b5f08ec03e4599800e166459b821b28b60a246b38bef0a1e52ec1918b1721de0ba41728f551f5e41ec08e896318a2203c7568837059243922ccc0070b32043c15c4599800e086c2add45b0a4b0ca45f7421b8a1e20ea0d4c007291e01f40568b3728b6032c39183ad00ee08ec1448dc9013e26644ce80ed015e06a4085855b03a21e243cc821b13a252ac2d784ed05724244842933f04c2253ca868df70c0657044d99092880b50046c743cd81960a2400388db087e424484480ad269a0f3420d908f0b32424a1e6c07d1f4208ec3f043ab97a22c1c2258bd287530ea43d787b11ae90ea66dd87b71af10976338843b0bb2179460b407980f20972179c2f11dde541a0e1c15b04922f120cad3991f5503960ca85350a220f340e1864f0842192c29a800702fe1b54346868f01ca28e426183ab075253f4233839d05e5070e1e681c30d1e1a340988421001e28e20e1c1950a2214d20cac41f276a1a3c2bb81bf0382070c29a81950a1a193c2f9868d000e47bc98e83cd07fa22520cac64f0a6a1a3c2bb81c30d1a001c1e68421147205fe25a847d002e) (ReplayFast.packedGroup 6 0x14f6a9780331169101e32885c90ed60f8c9b6939d072e101c32885c90ed60e5c2e187bb0ec61cbc2b4897707ce0f8c2c5858926da4e7438e83bb263a500c2a88c97046a40dc641853d1b091c7632885c90b864afc1f3939d002e1c744e6953b04bd1c769ce858d0b921c744ba8a3a8e3b170c12f460f9b0a122c25190ea880f101cb59400f801e183a117c00f045d0afe00782be8dc3003c5da434f801e0d3a0ccc00f0331025600780948da3003c54d4125801e049235bc00f12c11aae0078ba88d53003c54946a7801e383234dc00f183d1a1e007892886bb003c1ae4685801e2b1a0cdc00f0335185e00786168c37003c30d4681801e28122f7c00f148117ae00787ec8bbb003c52945d1801e29fa2dec00f14a11696007894a8b47003c2f5457d801e17722afc00f124d154600788fc8a83003c44544f7801e221a268c00f110912e6007885488a7003c4174429801e1ada200c00f0fa10f2e007877e878f003c38e4387801e1b820e8c00f03a10dee22597268697003c3dc872d105d0d16a39846527250c160078007002e48a43a586d0847f38e433640d9951e2a246478c8b191a0d2c11f8b1b18fa07941e381eb068a31c41bd83cb2fee233c4688387108623fc60895752fa21a143be8779190203640fb80d70d821b143838c670fd6320c09b8131117a0c121e5c37b02ea07ac2a081a50262320a1a2c23f18fa0d121e3c23f18fa2c6c1a58c8d1916323c5478a890aa235144c687e7278a232c46688f9070e31c41d0872106d61d443a786fb0e7d0e1e62b837924fe317a11fc34b191a322c6478a8f151215449698b79015a35144ae88cf11961fe448a83c318be197c1c3837703ee319c49685a50dd2474c27b823e870f323c6388b7d0df653521a5cc8f151e31dc1a592d315f657040568d44869731dc6468a8f18fa25945bc4345991a323c547834518ee0d949eb8b78868b2a3c647938d1a8a322c1a28c5f269602dc62b4345951e323c9c68d45015a2a3c58d81e51916323c1a5834518220da41c394bf19024d34643434b8bfe0de486f8a8f0696323c1e38c7086970de470e834b078f4e3405b8d448697357c2f68d5c868b17fc62b8cd7178233741a2867501ae46fc66a853723310d1666d8cd9164a334458c8b8a864f059c34d8b6e853312cc9db4291801e168a132c34b04c909c60ef8e4484cb2ffc4c889e4848f12e463b423f83aa583211bc3292dcd08063e0814483fb209c5ac41fb86fe09f20f9c1fd03e6193c669864b1b4a3c840fd8c33183615141b98d9f1e2a107c9808b6883f73c840038f1b276a367c5cf85630a6e19a478f8d9d237e103c9aa852d12220354a78898a83e7108478b81f310f221b41e38ef683e707cc20f8f191e4236940fd80ad020230cc4f18f0483f7107c78c8da11e362d1c69581fb087e54aca408f0483fb07cc6d28f1b1e4a08046d0862b03fa334c6cf80af016e34ac790957d1835080633c8f251dee16dc34a97bb1e2e0f1c43888f3046e3c1404889f32c322fb414782011b3e1bd448d84230e461342100c6952f76001c78d8561173e47ec3e08d6f1b462e841938f1283fb112c3158b47015e334a0f9cf1b03e630cc9b680ad047d07ce78d8247273a2d1c0f9820103f907ce9d281f31ade4e745a382011b421ed41329337072e33cc6ab426599a60db478a935d07060304a278d02848f003c0c28d9f047e001c05794132cfe5cac669934f0abe36744ca81ef02d650446b7423f9b3e2d1c5cf844b266a3682001c85910b6209440a8209040e15f40018270846f0a4c70942018f7e192c10096810d2d08063df8ae713ce39e20fecd8d03f711246d040c98d46124407c8cb4818f063c2078e3280e3437c2e790bc809b001c1478071108e2f0c1478071108e164c06580eb018e07040e3804d1f563ed47d9867f0b5607ec75b820101d63bdc7d980c9018e036c7c38247015200c42378f3683f7031c06580c9051e07f413080cd000e0d7c11b829904b220a463096d71921013607881f9018e032c07580c9051e01c40fe88470c06288c1428261100a033400380db009a37ec7928f231e363c6414b867f07963c541a282371e22096477f8c61192217442f792690852239447588e9106a203444f88f30d521a9c229862f0f521e12078c5b70b6243ea026c28f00e2211c2c980eb038207ec11f80f1009a080481040f181e207ea11fc28f01d6036c11f8237246e405a11fc67f018e032c064828f03fa001c11b8259191508de42385930382080612f87e083f7031c06580eb01920a3c03881fd108e164c14280cd21f60a5c852834503f6013c02690c5203e10049078a0283fb08ec701930483f7036c91a40f181b65d22038c0eb0196036c1568c2b103e08fcb8d81fb19ca220402780f1006609342d8829100e21a0433f87d71bf21f2469290d51cc210744eb40f181d630ac40f80cb03f63394440804f07920804156823f2e36001c06d8fb51f2619fc2d581fd046e3ea420e80a913ae270c01a89251a1603c4132886c83f703ac61582ad047e5c6c40f91ad000e036c982868703f6174402685bd1f6a3e4cb5b867f0b563a9430389d713da27ac12388e5008a20344e180311e6e0b8c0838f9f0d563eb22dec0db0b6248da11fc00f103e03ac61582ad019a032c0e081c701b628b4343804d0b7a2adc440841d15b2)) (q (ReplayFast.packedGroup 6 0x67e2d2899d08de00b40e8920f020e12e406b83fc825317cc09480b7033d04a60ce81970b4a001c00b80a3025211ea0cfc197033a010c0038017033e0ad4538814b0d0d0ad66a682b52a3d067e0ce81970b4a001c00b9467033e19ac25c447b9726039411d800709e65cdc1e5c28f0c9a50dc453419f8086519c11c9593033e00b216fc00729da569c271847d0aaa08ec07283cb1bbe0b7ca9d9475276a143c7e98e65110629a216fc55501ca0f2c01e82a70be6138c25495a729da001c00b85c12c32108c30f850328aa19a428d82df08f50f2e003953b0b82138c2aa866d072a17cc00b86d506fe0e244d485a71c620f2c58446ad88b235521e5c01d03ea143c1e5895303051a6e14d8b088cdb001c2af443599ba10d465f455f802e00f4a9d95cb11aa0f2c4ba802c8aab1704a768c2489c753b42e08c250a221efc2aa84e30d35155607289f30be6001c00b85c10da6157a271c66d09c619a412a80050aa919b627186690cda1ab42e0950b288e17cc11d95b92ae213cc86090e5203641ec41c908c89c719a433686ad0b82542c072823b04a65fc435b84e309e643c47d78f1f0b6e00cc106881710ea5eec91790b28d6f17043358e1b0b721554b5580112ab516e64ea850c8aab1704a23823b107629f20dac5b92ec506be048947482a3112c0f287af00da14041959363273e4fb43c181b5035e0542284d2130995104e186825486eb4c144904355988210441fe42c195822c4a15dcf170d763bda0b2cb311f69034e154877b1375000e001807d02ca02dc9b697350661000e069816505761d84056800322e6171436980170a121d543ad80170826190422989c70efd000e15d8165058202dc1aa86b7015a005c93a8185033a065c02182e703a21554001435581a6059415d85c50ec202b400b81c70382072c47a808d0c82049c6e284010d51034e0b282bb0ec202b400b8355019e034c44b88f486ab1adc0b282bb0b8a02b400b835523b9000e3b0823b0e7a24ac716903921023e8400183748827095c12f8057188d0d5636989ba8583059415d80ad24ea4db435b82c10ec2192c1aa8de108250b0616082bb015a010c00b8a5b01462732284c64114b62762160c80502ca0aec3b088f50d6e02b49b6841f06aa142400b82c11689201632582ba8d6f059415d85c50eb602dc0568017290239dc30a96610d66285c35b822504ad1c3e402870e8e7f201439f4337900a0cda300c8050c01201e40294d48ffb20149f947d3900a50c23c6c805100d06ee40281ba8f0b20143e9475d900a1ff23abc8050f091d4e40288e08d27201446f4621900a23721ccc75d0eae0e1a15dc1650db60aec310869307321d4a395c1a3235919360d186328c4302b400b839927d61934ac18829016e0e649f596a5057650a4a7b80ad02ca1b6400b917313b21cac310809301662732326c82f24ea02dc9b6878d015a24ac00b864d033a065c09380a3112e10042d282548c9b08ec326482f87321f7c1cc93eb057602dc056927526da46b45348de128525a94a7b478d82ca1b6472542c18da61b644e442bb873259ea145c28b14be3e92145c03b006e3d2a0b2d73b105e5fcc1cc95f302ca0aec056878d05160b043c6c41f08750b0612b825f00c651b20b2c2c102ca52049f74165815a0b043c682bb26da4ee4320865102620e6411d82ed02ca2154210848690ab300449d416582ca10841a3478d857602b400b87b90f1a5a04931478d81ca312a160c2bb073257cc0d99429015a005c17a82ed13ee049c09692e3058247743b382250446269c3dc88970b1a54ec3c648478cd605123fdc05528d90a2e32585d90ff5025604a828a906b192c5a248219f563d446c890e283e72f2c0f942bba6da20bc09888210cae01f415d482f87320bd2414c0a3112d209e6718bbb2e7d20860d1876a903f44d48a1867f22811fb69b685108fd71cb44fc47d18fa236f461c85471b3d1f465b888b11b491f361b789bc8eff170426885a68ef312a446d474f94ae35323a5c185023d1c762e2875b0c8215f42d342b7856e1e243c383448ce716e4acf928110de160c473460f83c65e9a071c1dd02d20d9c0718155031511ee02c8d6a885f013407744078c560dbc48242bb8a220cc2065c0cb0442588474382bb051229e21a7cad51b9234d216ec76100520d3a00fc01f080e1b6c725419184aa0cc200fc01f08fa101ca718191003e08b66c2860f1ea612247ae4191803e11f4203819108361f34b8094e305e1064600f847d080e1eec4bb85692982154200fc4210f7615dc0e082dd0e9e08b43a88407273a005c9b6969f0ed61d8c00f81910ce64c74af1842f04be08c2217c259127a096471f42dd8e3a0b721e2cd1516290b7620385f70bb2176c3dd85410e5a394c1168751273a4db4b4f83bb0842392c20e882108f6220c16e434d84aa17fa116c4070ef21d449ce801726da5a7c3dd873d0ae615dc0de81bf2c3a1dfc210876b12ee1d8c95f801f06be1c6439589d901020c5471f822d14f60d34615971b1c9605fc4468247094e1d2c57d8b6f078a19fc42f8d0b085e35723bfc7bb0aee06fc2038779273a005c3bf86411b8a17fa3bfd2bf003e176c18a4779a73a005c3dd864b0e9e4afc00f85770bb65bda3a8c6572cb11d3eb408eaa8e973d6c8748fb51a6643fa38ec7bb2d0239e2339c67323b9) (q (ReplayFast.packedGroup 6 0x234a5d805501ca08ec003867921e23ebc1e58f1f15be00cca7590f307a243b2046c08f00aa02342fa80e50be608ec0038017007e544ca5d90f120364234860809b0b0a180c30286070b4e433c823953b01d2007415e953106660b5483d82f92a92207416340e9807e11bc074907b1072439204dc0070cf243c47d783cb1cbd023e02a85f501ca08ec00380170cf2023c8788faf0796397c30186050c0e3104867904701362b7c1f780471529049601f8959115a0164074408f824a0504047801b22d60344461408f82820154046808f020e067c02c8254833f001c00b80430059023e0a085f301ca0154092814909ce1e248fd808e829307140df81cb1186168a0a0c055011a05040a4800728da09520a0c12500aa17d40728007002e13a42ce809100aa13a42fa84e5020e001c00b87990f1217cc0a08c4f026215420a0c007002e039402a84e50bea0fbc11d94ad08fa0e142588c4b286a0a3c356412580aa039400380170086024c0cf8093000e005c021899d00aa039409283f713e62f64016412580aa023e04695b704a90156092822d00aa023c05d412581ca08b44f98125041a08ec413835d273206d479b41258282001c00b8b8f095204920dac20d01ca3ed42da80551dee4af40aa8fa0828308b4072823b000e06d40a0887f1f6243dc14b90a32ad25dbc62642cba1fe0a4c827414182824c3c106414181ca083402a86791dee3ed47db80350282161402541b58cf2039402a820d05960d5477b8fb51f6e00d44cb921303690d567d882cb84762cc4106c22d01ca42e411680550bea03942f9823b0cf242d47d28f170b6e00cc1fe820d1c76082c3038813207a23cc31a8749212e0a7c165420d8476039411690b51f4a015478b803307fa16dc2fa85f3051e275c14b9097041a0b2e00395691e963e942db90b5002e19e44078813106e228c47982cb0c5e1cf457182e5104e42c483991071d3a14fc1aa42cb9e96161430185a728061acc358833320e6441c16543fd9f4a16dc003867921761d0c1e889d7052e425cab48f4b0b0e205440988e311e622644f843df80663bd21e9c3df0a1d0d7685893991f590d569008be51f490afebf880ba856b4ed4287422d856a08b4a8280550bea0394725847d094e1074022823b1e42001c33c8f571f62434487385b70c0a03e471d9201051e0f4c43f42b581ca08b487b41258bea001c00b81250f72542a116d5050bea039411d82bf07fa392c2538355056a1b0411643558bea392c253841d01ca58642958007002e0ff43608c4b0dea1164022841d01ca27cc1ae42b587fa1d0c2fa8e4b01ca0d5400380170d82312c15a84ed0bce370c6cc847b1b7a1ebc8e5969088f713b498093b50a0a35ec61f8bd71b5e0624ae34451ac62220a1aac35501ca001c00b83fd0d82312ca8285f50be610743ba8f531eb64ebc7a743fdaa0a0ff47468f5c87fb5eec15f84b3083a17cc2fa8007002e129c3ba8b65212a05545e743938aae54ca117c037045d0afe02a95051d1a0e4c15f8ef28727015479342bf81ca015420e85f51c96129c792847d0e8616cc78e8f190d46134a15acbdf01ca015415a8f25057e015415a87431e4d0afe0728007002e312c5a942b586aa54142fa80e50be6001c00b82bf2f7612cc62582b523f612cc11d8007002e10743ba83930e862d4a1c9c0070cf23d7487190d716ca00c42fc8b4b2b92432215ac0e5000e005c15f97bb0966312c1f283552a0a17d42f987890f7e10743ba82b507260d741fe874321c62d945a543fd936e20821aec0a300aa001c00b88c3087e071c0e089cd0d510afe15f8355894e5eea15fd5051d1a039411d822d9eb643a4018822c856b1afc5ae853916bd08b61168f5b21fe3ed4117c587102e1fcc40788a311361f0c29f920883f707d40e8405580aa03944f982df04a617d4003953b12ea00f434c81fb0a22143c2cc869a83f7001c2fa80e52a76094c01e869900aa0a3c16f85f304761efc37a8697000a19940fd84232602001c00b93bb2ede1f6c0de89fb1a6907ee003953b002e1b849dd8423037a27ea02ac2df000e54ec3368b0900aa014c05c82f48267420c7d09095127e3d1a081c11105e1023e04680e5000e023c0818133008607ec28780b71ebe005c44181f5029613dc53a41fb8086001c00b93010dea220c11380b7227a2dac693850c82672e2c66d94af064624746ef82e3140232ca094c17f074d040e046808f2a0a2962047c0e5000e0a3c0478a6913360244ab1408f851e0234003804302fe144441d93b52e5d02360948103011a601c003931d044e52ec7af851e811b040c0038017011a04cc23d408d8206094c0468091057e11ec0fd80910bea039404981290be6023cb0c856c811f024404785f50be6001c00b86d529320b443cd82ed037e1ccc39494a1014a0e720fdc0910bea039400380170126023c0118103025217ccaa181fb0b361af435c8a992cbe06fc62482ed2942029422841fb936a3b52081c1290bea094c0728103037e07040fd822f01220afca33920f07f22ff41718ea6845f010c0038017005a041c1fe8a9506aa230a0fdc04301ca001c00b801b00c6067e4f98770820704a402185f504a603942f98007002e067c0e281c70206023c4c3822f1a9600b41c2895903f60d720cfc043000e005c2d2819f011a024427b814b057d) (ReplayFast.packedGroup 6 0x1ec02b819509a22e4c60b44d180fa3eac11d8de2832b11f425a90af00fa08ec0ca44cd84964bac7d544bd849637920a0d08902820d1a252c399094a170485784bd21b112961cc84a521c512f67d5848f273208ec9619254894b42bc86c848f01f23c6c266908888f717641aa4399873201f485790d9091e08ec1a34399a112045423d85c1046a0b7c25485930baa175c57185ff000653141cc90dd2f3e16e46eb8c1288f716bc7d590af127e438a23bd0df10ea42bcad08f1a88e3551c85e42b18f1a20c415844698ca2005c369841f0c19119e268829088b340dc4008c9888a716fc1aa40eb933203ac342440d80ae09dc960410382060074bf0823b0bb6103457a4103888611f400a94f91e8e040c890427784ee4d7a228c5db06a9110e2ed8234886f08ec099440d8b860d52205c03b19c10ff601c80371df90fde03e8f1a87df164c2c5835487a311dc7e99506878f114c1aa43b18f621eac6f54393a1b2438c7d5822f1ea10ad689d8f67056a45221c2c8b70d250d762df825e86ab17f402a85f6858f005c0208975058d0d3614497b48003107400080df050b015419940df883a170c98a835480030d7406f8421000200142e18285069900061ae80050842170c00087870d2e5ed2000c0050b860004142c0552f39000600280012f7611f42e18421083a17f496185cd070a0cc42538284870b17fc2e185fd08a61efc21092290bae26c49618a192fd64c5406f80012f76107402280b7014a2bbc1c284a70a562f721c2c7712e824654899884923250d762e185d50bfa170c02a966c869b17fc00386970f7e273a142c88921ba432c870828521b10cce2e196cb26ae17da06fc23b00de170c961824280030d340008fb704924252000c35d069a0ccc7ae90e32f7611f420e85c301be01542fb85db0bb200047e58fe51fba3e4437e9540800300c42db973d101e205c3e487f3000244c48969521205500060aa80012a89037e1a690e30b8610742f385ff262a323400383551636273c06f9301300e31dc57d84ed2ba90d7621090fe86ab260c21d434d9e4e014620e8050866710740288f27083a5eec0288131095e5414871847d084201141a68fb721f243fc86b80330b6e083c40788a32a36087419990ea869b3edc87c828f069a1dac1aa835d235246948b085630a2a29dc38194610af236c21aec28f05260a5c82c915d22b6024404187350ac6145421b8db086ab463c14b9150869b0a3c171907f066208ec86b90ff00665cf440788a3292243aa199d49105c641fa028c045000a014445f4305aa0a005c2e180052a76104420681250872344a163c5c300de001402a8a210a910afe53582c8857b3edc75190ba84ef015403e8331016a19acac9827700aa0af43e08789211a4a84a3b89be84ef0af402a8277262a1efc3c4866b000e005cac980452e1909de02a807d06620af43df87890176176c15f91c100c60b1c13b86d6858f015415e87890f7e01f405d85db134a0afe57b94ba857b14d491842b5a28608bc7e4429f8bb208d2142c1f9076108d67418055265108b622c8fb08457193c0da4213a1fe1c1c87d40cf894a19ca04ac451012a033c12f8007002e00f40518e991399066e12b8df104bd051e5078c52819f58c457d4095816e0154b18821300fa08b405d84ef012a1e4c33586650d1a5b94b3a8287028e016c0cd409580aa58c4277821300fa08b405d85db019e08d400d814700b602541668285033616fc34786428337066c8d6409580aa01f411680bb0bb6033c11a8213028e0254003801706260bc43c484fd0efd033e02a807d045a02ec2ed8213019e1bcc3c481730d2d033e02a821300fa08b405d822b053e477406780b3137d0a7e02a8213045a0a7c1e3967528090a7e02a807d0426025411680bb0bb6001c00b87870c3a1dfc41f8ab4812b015403e822d01765fac2ed92cb0426001cb188131024e04b44d580b71cae13bc288850d0e5607b40a58945012908b62e180552586015403e8213045a0cc429a89f3184508b62e1805525863f4c15a4213821e4a82106c227039107d64fa8b9719dd07161c08922836b015434a419f86561ba4767813d042621020c1c62b18e90526080933e801716b4126800a828b01f47914141a1be093c78d40e9800e0d32072c8690ead02e6a5d8a492c162a1a04dc0530885023e02a800700f10236bf8807880bb087466e405580ba0154c03808c80cb54ec3fd946d00a602e202ec0e500aa17cc2fa808f00ba001c00b823b13e60194a5684f30dea15e43df92ff0c7256e40a281bf171e26a4274974b08e256c45d08def1ad2055c205406581ca01542f985f5011e017411d9807297611f44f99619000e005c26284bd060a108c1a286b10126169c626841100ca5c84059845880cb56c415f405d800e005c725841d300e5864a5d805d0ada166c2338cdf02921b4202ed6191c96601ca5d89f3068a001c00b8469060a0114048899d152a5c846a5802d19be12b4378805d00ca169c27e87c1013602dc14f827d03ea060c0e8409b808a005ca5d8091133a135c041819b043a26dc3ef408f811e015407285f5047643c47d785b71eaa001c33c8e4b008a107423e90cf21da181404d90f3095a0e4c8788faf0b6e3d5414797510c66020c0c282e50b96480204dc5b70b0e1d0c617408f80aa08ec558408d811e))))) (q (q (q (ReplayFast.packedGroup 6 0x185473a8286804f03046be97bf0bce009c46541218182078c3da97ab084e217c2f38027a4c2009c12d411f968a001208cc277017503e602a825e81ef31e4af140f5904600ba079cdbd2a1235ea064cdaf1b52363c4a48b488137187c4be40718f621eb4665406f8f5611347bd405d80060172015cce52ed6110200ac02f1689003616f85fe8017016404d4005802a001486f800d0016438c0388f511f5616c4037847d095a436407c824b23fd005601580711ea2005486d815707ed01be00590e3001a17241f4802b000a01c47a8801521b63c6c64c815721ba125c5bd402b80de00ac00590e329c20032037c00504bd00ae7d5801500e2002c871800d1ea212b486c80f908fa08ec00290df21b616c4844815923fd001600590e3001a01c47a8801521b642240ac802b047601540378f1b000a5374756847d1f56436407c91ff0b6e122c199406f8056015400590e3001a172403397b4805701c47a8800d00de3c6c018801506620a3c86d90891f562bc4a6688170fba395498a90bc801b01c47a8801521b600340ac9088801b3eac00590e3097a170400680711ea242bc01c80150936436c01587f1024203dc83b82e5213a39bc86e402b902a57ec11d840d1141003600a80711e36126c8578fab1eea4222005c00b00e23d4400a90db093a0d1c0388f5121123eac00a90db093a002c8578f750b5e3c6a005c00b001a08ec037824a801b01c47a88fab006e005486d908902b216ec384846d21b21b0417882c5093a39ec2c3802b23fe203c40b8815001a03d407988250fe6238c425811f0d921b2c19786df03b24f342c2869f05ee218c43382f3108606ec8218309055609ca005c0711ea2005486d8fab0d823c6c005800121bd002e0ab849d001501c608c842100e2092c0648fab21be16c400a90db029a438c38281cf20ee537c48788192a5e34bc78d82fd277a0ab403e909d01221fd4ab441cf802a436c03890df029a438c38290e1049603247d582e3213a4ef43a28c7b08bd0536a7581188193032408cc0710979032600a90db21ba12540e74071802a436c08c90d9019211f42408070819343747d5814d215e42240648f751e350326144814d215e046486c8fab2ff603249de82ad2ad24272064c0150a6a07e42e0814d019242ba0fccfab029a42bc08c90d9002a436c87186a321121c241a1414d823243647d5801521b653ac871814d0d463c6c84485bb0e12539c6bf41cfa9d6438a0a6c28900de0014182828482333eac00a90db21ba04648709089029a438c24a87090e861b244868875032a073c857419580760f820a6d0dd002a436c25885c1032a124c0a641958b8212c47d5811905d242749de8ea3029b538c8574119839e005486d90dd215e124c29a85bf01933eac9cc823b25822282038cb93215d005600a819500e2438c044c25f00aa0502038c0c90112129c0448015047604647a88fab0b0e20443e5880f0f9216ec86e84a3032a3c6c01880c908aa39ec0a690bd2f76437c038800b2c1253d47008df50d421a7c3808dd30cba0e120a6c089002a03240ca84832f76096208cc119002a065412f4119802a065402a811921c605062e097b482335414044d0af21ba127c1c940158192050423e8089002a04640a6950516c50536064814108fa022400a81190592438a08cc235047e3af41a585fe802b03240a0847d0112005408394f92f3d02260a0839901122d8c0ca8f1b21be3eac064952f102e1de400a829908ed02261cc81411ea2437c7d585b103f2065464c8f1b217a013c1e480310192115473d952f1c4614f440788171022077408c814d0f921f743e587c7112202f404487fc8733437c0a0847d0192065478d8fab193200cc84484cd215e011c3c790bd08e21c1cb044071832a3c6c86f8fab2a5e20443e588170fba203c3e485b1006607e464c80c908aa39ec85e80711c460f2467b8e011bea203444886fb0e02198430286090c010b26857849f21b905060a08f5105920e6402390df1f56422422184718532438a221c5b10192065478d8d7f0e0e205440888e30f96537c45d9077197242f2164c1411ea254141c94141832a3c6c0a08155211105060ca814115e22dea0a0cfab019206542538471215d03260ca80c90592438c259847d0282032416490e3096e12cc2528f508593065478d82c9091a3eaa164d0d90d46032440788a3059212d47a890dd1c2e107486542c9902e21d4064847d032a3c6c85780352b3d032686c82c921c6110c7a884d1101e228c06444d19f560b2487181951e3612366bf90888917106c8704443a1b20b2422190df21c63eac35181951e3642246bf881511c63604476447195e24e62221d0d90592438ca8290af091a0e4e0ca8af1068d0b2684490d9032a3eac57883931ea211c4a8290af05ce41dcafd880f106e0b2417c8443202d11c626694eb215d0e4e1c990d9091643721c9c393032a2bc21c9c3931ea253ac1a34399832a05021c9d0d901f2065478d80312112055409087ef0fe21f6440a839321be54bc7d54393832a0a7c2388f1a832b06541cc94ed09a201bca6e823b08fa129c1c990dc89a30e64a7690e31f5616ec0ca8f512112437c4b18707102a238c56d90d919e2171c870879f21b90e660ca8f51073212f20cac1950512134425a84bc89a3065414484cd215e371c5364195807e) (ReplayFast.packedGroup 6 0x38621a6c3010f760f1420c431b800e17041a64295896e1fb414a42eba7d21eec2bb850d037e13ac1e894db05d50c0e32f87ad0d110b1e12492ea857f489c10742a38ff222cc48a827782264d6c0278276853307944b542778f560e7cbe6961302c61b9c2d68df50b9e1b0c47287cb0f92203422b89170cc21d5a118c3430a46145476141e9844a51520cfcbbf0dbe2eda0b7c9cb1a7103662e1847a81731124932404199022c6c2248c8a805708c402d802a802b01046c5400ba98a005406c800b0cd20802005c0d902de00540cf80b92cee1964309800b031a2c22080cce52382508c570920481b303f4327807d0af217fc67385ff25a603648774015802a03f42bc864f0726047a00ac16f033e15e400282fb002902e60b7823b0af216242e385c50b7e191c12b81e9020252ac51a87890f1609dcbf88015017228fa13bc41f031907a62bc8124833f0e2432a864f02de08ec2bc80291ace0ef40df81c112ea07a40128e5308a60e1c5218b15058e0f540cf41e99ace07a20c9c1a3154d05be0b7864f063505be181816f06ba4e0a0b7c3ef089d04960028b172911009616e805502de114cbc885db051e0a5423e85930b8208ec21080af014a107c05a97b504ba130401284b7024a064c0cfd4bb168a2b5a012c05505ba05bc2299791015e1704bda89750bb602d426082a3014a0a942108295051e17642c9823b05d600942ac84a90f2e143c0c9d301053105be00b82892d25054e2a38192804314dc010411383be2e0471e40f3aea63c8a03dc9752a76005c03d89cd144201646f940e780aa251a071cd7906e230f2016cdbd0a0200b45a983df1172337484683231a7e0f0c0fb8d671a1e35841318351208d00b66de850101c635ec19484171b8209440b780f3187e044c01640e39b7a14040f080e31b82112cbdf815111a2235c647908d239221a41918d3f079207dc48f8c3f1ac2343c1d0816901821d740a980e681c736f4280819f04ee573c46688d10ffe472415f9631211a30fc0fb8f5f1ac2038c66e42bf9b7a28dc69f4277888e08043348d98833f36f42808c8f00da036c0408f1e82df001c5a98dbd0a021ebc2238d990cd205bc6db898f11ae21a4bde8d7b0402323c195908c82df36f40038b53088e366433487af269a103c9728d0f0876071c0e583eb02de35ec1008c8f065601b4698819f25ee36bc69f94251b4905be6de8501075e0ca4a848653005a4f446d7411387be06146bd8dbd2f7a217c426886710ba218c48a88430ff22594280832908fa1ebc0898d3f04e204f40db833528a205bc1eb4113815a0bdc09880b719ba143c263847d1af636f45558b53082e111c6e08d9904ee19a44b88db707ca044c1c08d6102da1c9c99e92431a1e0afc21f84030a4d044e0a5813111ea02cc2208d5302e21364167811287cb143c0a584d505b202cc1668a671aa50f7e6de85011cfe35ea016cda50fa202b45a98dc31b7a2f5c6bd97bd0a02218c43388b311a600b4a0d8db687931c940878d7a805b1ebc55597bf2d2237046cc92e5081e035406889110a5a0fac0599613005a11cc6d743b18b16166c309860c873353b40444393854a359a1c3c5d908a50e162eb845286db36fc1948d7686ab197c482435394b65bba1a5c0072bb509062e282410cb10066194813d066a06dc13894c7003237721a3c3231ab10d1636d8afc86874f34afa935086672af4621432785ca29820bec37f059a10c413d820d008605f462289be8613068c0148828860b48c49af430381f20cc201ac03500763bda165c2cb1f6d0bf63ad8466845f122411741518bda05420e7c01118a9004e00981ce85e71ed41d842e180760f7a11bc1df046d0ade28282b685bf186c2d342c980fa38fa15cd3ab15950ab668b84c4840b081417042ab8cfa1cfa011c0230cdd0a6e166876e850f00a4636413580b2153a093c12705c60a1c03e823b026a0a3c1c4946d041a0a6644196ac826b049c03e946d00ae305c02a85d0824f51b402b8c17024e12dc11a82dd0529049e01f946d00ae01f460b80550b7e1304a9d87fb024e0bb42df807d00aa014c30a8e2506aa0a3435385d706a615042b8851115f2143a093c017007e049c63982991be204d4a3687fb182e107c02c85bf09821914275850f2602147209acdf10532049c639803f182e51b44ba81350b7e130472d84b703660bb414d92e315fa143a14ccdf1011f023c03e4127a8da04c428881270036005c0f6819708010a1e25a8b38850b0b341874277802e103ca22846b0cd2244413b85890bb202120bdc017168a103c488817b0b120f8c211865504ee1e4c9d0852b263a1f3a13bc40f237e5e840e388aa82f7103c0bd846b1392362435783e50e62108c05a979084e709cc13b840f031e031c48887930ce2119443e853084ef001c2b084450a8a02b459b42738e5a1b6c452856104ee05740c7945b0fd60ae420a85650ac609cc4c98c5b015a0ca459b924706da218c43387f91166200c1428789050e0d142028dd308c6115418142878a1e580471a8e07064e1074b11818a850b0574b77838726761904292908c84ef1cb400b8b45288a11ac357933b139109ce0ae818f17dd099eb5288090dee1bcc2c7424b85ea010cbac423fad4e0bba072c71f01c907e604896b2839f008c048894c8117099c045829720a505665d9908c829b)) (q (ReplayFast.packedGroup 6 0x1f9442f884d028e2e746e480f9179a0b14373819f067e201c5b382610cb64d643c4812e828f498444180c102162f4c32f82b30c4208443738fd31799042e03c8afa8213023c1948afb021201e45e9410991062bec046808f01ce0ca45839635059a03e42cf8bcd0dce2f5c3d8839f0892197c5e4957d179e1c7c310885f279a22bc5b380b7295d03e6110830f062206fc3c4857681c70aa41b7865f01c5039e1948bd7130a2bec441800701962f4c2cf865f01562edcb1a82cd02fa2f34a5786e706de038c9cd81750389038e3d88329073e46f442f86210e3e15745e740ab8652001c5e9888315f6032c2cf865f0f620d94bca94af01564e6c5b391bd0dbe217c1628807241e0422047c08d1b86023c5a8888315f6032c2cf80071b7e1eac5ea81df154a02b40718c3d237a219c42f885d01ce357c166817d295e18ac118855d1b69039e42691f1019302bc66d408f811a370c04780e306de02dc66d408f95f62f5406d808d1b861eac0ef8883237a217c426808f293655f46da871f1c524d6494387890f1659d46af936502da09843e9812f0182167a047c84d24c2370c57d8883010a015407387bf276a08ac04796df0d22167c61e94af28be37548f88e2904c2357c0c087d506b5023e042805524dd023657d808d273a2ca2046c079011a036c00b936d0f76220c00f93a51bde55f40df808f0216032432086511b89032600b8883084610446e286d92cb204a4539923d1601023e90783130a1a1e441a9408d81b6526c1948bd308922f2203cc085036900a636d808d0c820b743b080290eaa1d6c042808f08d2032416f813b010a001403c90370081032628685110bde15dc06981bf0d6213aa047d39d2e6902366f7876100061d6c0428623011e30ec0468c39187a30cc6188b3709f61974b9481d307825b6a047c761005219043aa80850eb637bc32b8003011a032404782410bde220c0e840c99bde02149fa8b45295a464c8a98189074e3df2047cdef010a138408f408d8cae11a42708822810b0234042841f23e902160429807010a14d4002864f011a001c3118835029e51f44db800b162e26f40b986c1011e519ca5d821b012a2cec06484f50581023e00380050c9e021429a947d162e1b0441a800b02e626f44db87a50c4605bc18e83b310c223e43a6871f0e422d2c4ed841f0ee502163278647011e108407c807d01760214003864b011a107c8fa81a5011e13b40a380f9811e03e40038d40834b069417d80f8834b001c002808d083e47d4980808f00fa0692042c007002e1efc4a380851666372a0d2cce7139d023e02a807d084201543238e18811b023cbf8808d05b505ce10f89b6811b023c03e80072b6e0232047c1a900fa023c02a94230bca001c02c946d0c96005c0b986490c7e27a44ea839303f905ce33481a5035201f41008055011e5f1c2f295d32846001c02c946d0c8e18f40b989d52a3e353406b944f2aaa0e0450a81fa811f023c0d4c0f9070e06a467282db884202ea0d4c1a503520feca2a84df07ea4704189937f289e0b6c0b9421f8f9a053a0d2c53526fe03f41e180590a6a001c00b8ed904020e8c2f294232fe20e64be392051b06106ca36821f03490f0e29a825e874714d412b43998732018c003946d01f10e662f286470c7a2d040b9439384ae0a846a6435180aa4b0a1a6c25f08b231f219dc00d05e106ee0b481ba83a35b04283908c80e31ed40388ccc82e31db40b881d0865f16ac2c086308637170c228430184be3232175c3b310c624540db42c3a4562d0a0adc15b065d0a56021846e84db504c92b86a8848b25945e941a5a95a147a0cfc19f17ad04263738bcc81cb1cb4a2640998ae615d43c496f6811700cc91984da802707749fe400d869a2f7c00680551d1200942e0823507de394cb3685db06a2022ca4784230026106404c89c111de0b0a04cc1c703821e54297408b872608d42ed800d00aa0c6c00b83ef17be009411d85c10132042449a847d096e03941cc8dc517c6072c1729173048a1524a4d8c6b2a7e022a072c351001a015408489350a0a170472983930636026400b8e89034a55f41e287a31b862f546df8d0d1b5a220c1d18d3d1af236d432f86ef01ca14820d2c00d00aa0e4c18d80990bce365c6df8b51110646bc6bc4109801a015474485c106360d4401285eb046a176c1f786db0602005c175409986a2003402a831b002e1704b3683ef046a0d345ef8e89004a108c0498109052a07b49ac80b30f0e45fc04c8419034a15241728cc082130034012805517be108c049835107de0f0c20c81090bd60c02084c00d00aa0c6c00b834d004a2f7c002842301260fbc1e1841928c20e4c11a85db0bae13b42e086c10bce24d4136847d02120cecaea888317c6560c1728b0912810f0e006802500aa0c6c00b8bdf0846100c1c98351046a175c72983ef1d1213b42e086c10bce55f41e285490f76072c4ec810911061c4caea891910ba309c6bd93511ae50e6611a85db07de0c6c00b85c1059a2f8a1c9d30106a3001411a85d7069a003402a8e8906361704b3683d316890d3600683990b822b8c1a886b109520e5c00680551d12009418d801707260294153861f069a14421c9c00d004a108a1aec3fd1e710d4625485c115c60034012805506360d4475e85eb060258021a8c003077500365ef800d0b82) (q (ReplayFast.packedGroup 6 0x5acb5e839f08fa13b42828dab027e058c089935b08ba5f343c28069018626ba00cd3011aee023c00c8bd2811f023c0568b4e811f2f4c5508a9d1b7e4c046bb936d1b82051c0478dab0a0a564204dc0c30c1d023e0ef8e3d10c6245445987f910d24d6c036827680e7026c0478dc101d631fc039408f81c2023c396834481c3023c15b8dab06be03846e0969f003e2f4c09f8d771b7e051cb5e84f902c608dc1eb86c110c60454b4284c281c30d7c039c07301d6023c15b80e11b5503ae980808e813701cc04782b71b564db40bb8dc101360d7c18b80e19b7e1e945e981dd153a2a846bb81472f56079c431886900da0a8a04dd36d1b8236fc3d28bd32afa36540619279016e35dc0a3809b01c1023e03980db023e03ac6e08a3300e636e40478203268e30ec9c68d5c81d703ac3f58d7681d728cc0398db9011e09146df40cd882a3362047c0db011e2d12039cb4f00e635dc0758dc1273a0332039c02f2826527c0568dc100e6365461d802f24b2342c057809f19b21c8c4a18d5d0e720ddc1ad4073881e01cc0c740eb969e2f4c0568018819b00146dc834b293e35dc0468273118d023e06d846b081e51140bd89111c0e1cb42be8465011d00660ef87ab0e7a0ebc63f91bd10ce200c4698c3b02a636840668c3b12f20ebc39e8e2703be1eac63f91bd10be21344318915108622cc3fc8869153a2a8423e82b71b5636fc1b681e704ee374c27c806d08aa0064a30883d06823572066cdb906ae36fa04dc06d19b2077c54f88671006218c48a88b30ff221a41b7873d075e2a74550809b1876389c0a98da1056e36ac6df836d04ed026e0368cd9000a077c54f8863122a22cc3fc886906de0ebc54e8aa12b2236fc1b684ed04ee36ac2828da12cce1b143bb86e30dca1c4c23f86270c5a50ac7524091a1f643f43a190f480ef131426c84c280eb067c5b3402f815e00bc03e9301018a08ec0758a7c805f01f403a821b01d6001404d9083005e3e8403b823b01da15ac0488b3080eb01d4a4f80c480eb01d403e409d925a0c7c1904075800a01d404dc0f50f1600bcb70828904761094a5580c50436421484884c70b9e0fb43e488e51d52107c849407580ea01dc002802f019a0a2475f809b013a05240f7856b28462fac09a4149818a19dc10d90812c6a0e7204dc077000a00bc0668289029207bc6b394ab0f160634c0d8c172846026c6a6414980ee00140178067018a086c0ae8091819a0a2460b951f1a9a03b421f86750292024430f897d14d105761d48b8b198e336c26b8cd719ba32cc0f09509068e1d1c1a440eb80ce03ac00294ab26021e2c017841d031903ae1448005000e0314210807d01da424c8488fa1182e3afc33f821119b236fc5e98d7713360a5c19c809103ce34ec075920f1b55053e2109092829b0bdca8f412f8a120f82085c3270a210206003808100aa3502084d2d317b503e670588f681cf003405540c58196220c57d80a70b3e52bc0a3865f01ce042c5668003021203e4062808d06524e6c2138bb716ce1c2c6b1972716524e7459d40c585ee2efc61381d51a9e098c0b480c5058a0cf44288853116620c4157926904220a0c7e996131ae10316131920f041a35c409f80c51ada04bc0608b3d02ba208ca1183ff0bc20c42097c3a5056103161d280c51b3620c43c6410982162b3408480cb11060b3440483832d4a05349f5410b828e032ca5780e70f5a167c32f83a50212220c39e85670c56042c6a79635059a59d46b88c270cee1b9c0978d730e3e14fc9818752825f060452e8a230a61042e0a3862b0196039c2cf856711060234194836f26de2edcb3a8b6681cf167c0a3865f1af22f5404681df01ce101c56640e797aa35e40ef810b2d7a02340a38883000630f407395a510ce234c9ce8b3b2c1e1d9427694bb295a509420441098196220c3c887190f26167ca5781092c6a0b34397829b06260c4456681cb0422051c315812f1af22f5404681df06de0d520a3c10b2db904be3d2862b025e02341b7882d03560d52097cd710dce23c42208d6c8213167c1d294af0e32042c441810901f204bc1b683290cbe1eb46a782630ace2b343968d7326ca214c42788310ea625a437382111fa635c2097cd791b7e34340d38d5e82132efc5e981a7176d03e6b63800305b1039e5a88d0d149e30f2065cafb1106088407380cb039e2c2412a40e79106032c110873a81c7167c44182210ac2042c06580c9a8aa047a055c0850d29023e99d85d2811b02344418afb167602ac16680e70652023c59483ab088e021402a80c91791023e0738883015658d41948bcd0dce261457d82cd041a023c2cf808d1a92001c0be8bd328b652bc06680e3087a2f5c20889b881cf220c57d80ab059a083404696352976023c59d8aa501ce001c0be8dbf17de52bc066843d1446103c4048db51b8618ac44740e7859a5224a3e808500aa0326334884505365f2c18940ab811e167c0468b3b15f6220c05583291abe032403c94888193001c5f780e71b6a4cf406440e7819a5c8c0c787990f161e4c0ae95830d564e846e1920f187a0b1436f40ab811e02346a48bd5176e039c00380ab28b62f5c057815d031e5a52073c08d15f601e41d5408f811a2cec57d888301962ca422596dd287a211a046c39f1106023457d808f06521ec45eb80e7160e04245db83650e42) (ReplayFast.packedGroup 6 0x220c84694ad08fa164407b8be6819b029c04285ff00fa002c9508b7721223c4ca5692d303e217b4066402b810a470408f948f0055040633a96aa814f195405380850c8a07640058135024a040415c81c48203040481b8108838b095c1148cc50d62074a053c00b051e292484680a708425cda09ac0850b7e114c1f785db159e072c0028549034d031e057800b010a17fc01284530bb60fbc1c285bf038a04d412a89d52b060ca402880ed098a242406342959d4e0a52175cddb0e6e05c2170cbd7191e01b40a9405580aa1e04182416588160b841ae409382ca42e2003c007012503de00380f685bf001c1d540c9800e032216ec00706990b6e003948880f7001c03d4017802e0ec20c9c00703250496003812485b3005c58a4015800e0052020c007008104a60038128824f001c093411f800e047a0fcc00703f10b5e0038468835f001c0d74065800e0192164c007074d0b060039568857f001c2af419b800e066a15ac0070d350ac600383ca83e7001c0f942af800e1fea151c0170e390a760038e508537005c44b4289800e26f2007c017001d05fe003817e8507001c45441cd800e073213bc0071a8109ce00386f084db001c1644263800e2c32130c01714e9096e00b8dc4848b005c36e4241800e25d211fc0171ad508de00b8d88845f001c631422b802e288210fc017188108560038c7c8407001c1dd4201800e26220fdc007139d07c600392b883df001c98e41eb800e13fa0f3c0171499078600b8aee83b3005c51241d5800e0d820e9c017140d07460038e66838b001c58141bb802e27320dac007161106ae00b941e8353001ca9d41a7800e2d120d2c00728e9067e00394348323005c499418f802e1002041c007010506360038b0a8303001c595417d800e2c9a0bdc007164505ce0038b2082e3005c2d3416f800e2c3a0b4c007163d05760038b3c82a7001c5a94147800e2c6a09ac007160d03be0038b2481d3001c59640db800e2c72063c007167d02be0038b50815b001c5974017800e005a054c293057e132a017cf3f1e6e3d6c1498d42800f02b4003802f03de52acb49826d0f1202a44aa40ad815a02bc06240ad805e001c12f82550636420c003823b15e5001e60c8006813f500c30c8ab4809b420c7d282491e2d001e0268a0f191200140268a0f000e322c0568bf7015e00bc19884ed0f665d9404f8bb9190e5804063409f941e02bc62b80ad17ee0d7c1b98c9b27ea323a026c0db013e00bc12f831b015e00bc06d825f1cc607c4077804d260208ec06296ac81b7027c0f887e10bc600bca098b4d0b7a2a2c0f8802f2cfe13dc05489be813f036c04f847d005e59fc7e983150a1a387a06dc0af013e04d401780db1cc64e74056825b0855036e05781f1005e001c9808255085e4a842ff8e14813f00bc07480db005e096c49780a9013e4c94950878913dd036e09a8005005e001c0a3815304b6322c05788fb01b6108425984a7096a3d1c15a881f0cfe1a0c8a3822f2271036e0a3802f02a602bc47d850509da04d4003825b191632343d6939d01b60dd45bc8c8518221b9c056930111b22fdc63b81e703aa168408983b70539054e01780e8828f02bc01781470292096c0038d29212105260068190828f00bc06d8fa1201a3c4c84a85bb246d04d60178242825f0e840dd4111805e18ea07fc02f072103d602c80ed805e51b201dc03b0e86127c09740eb80f20062073c67f003103860558c8a81275d2c0f9408f810a5862039c50f0a2202142118967012601cc26c80e705ae03fa039c7c10a1e1be430b80852c8247ec20c402d9b8600b45eb4047864a4bba010c9e1084500666df80731aee1ec40108c3b003236845e981472c4a047427883d71e8e36ac09e8d3b2c6a483c6ae972f05c60b9c1b1854b008e444c24f911e80e74c040398021187636fc00c8da11b72150c0ed82ff119a1ffc5e9811d064634ec0fb8d5d02d21c349648dc106ce1ef4b7f8cd880e74c046df80191b4236e427d96f0804336fc00c8da117a6000c6e086c50042051c1918d3b07163ae40fb927919b23574a318db8804336fc00c8da117a658940018dc10d8a4234286851100e649e46bb81df1c86008437483651a7658d46ae407380322f4cb12908d0a2214340018dc11b7e0d7c01093011aed00860f684c7003236843628bd314660ecc0ef95d51c860bac42f88610bce1ddc69d926111f2198c907814b1fa614ec1088db3101605dcabe85a51b2a0fe45b593170222342c1d6817104420f9c03e845a803303ac06697fd011e038466c8021187637041b980191b721ea40398bb91b65023e0478bd281c3008461d80ed1aba03d46e0836b01c103d6a6280cc81db03341bc8d0b01d607dc69d80ed1b820ef41d280731b66008461d80191b7203340f78b4f17a6030409e808f2af503b636d837c81d70d7c070c0731b66008461d80191b722f4cae88dbe804300840018dc0804302b405b8cd9003236e45e981e100e636cc29b871f019a07ac5a78131071625ecaec8d5d00420da446593f1109a1b0411f40cd819a00646dc80731b66370429b8d771c4e02dc66c836f2bb64ad2066c003003236e46bb87b700e636cc61d95cd02d60854066408fabb2006600c8dc10f764c945a785731b7e023c61d93011aee00640a3889510c6245445987f910be2f4c0ec80731b66)))) (q (q (ReplayFast.packedGroup 6 0x83c40b8875124a3c8201cc03b006100de0038035005600c46d0803700723a8c01dc29710fe0b048514039832a012c3a18ea310e61a7414788c5255e04a428981850a9900de01a8031006e012c01d8ea30d46411414b82c1213d00de01890e71e423a8c31584cf211d00ae23e84b5095600dc015821702fd00ae01886c1216a42c43a186a30056420a01bc4ab096a11f401885b300fa08ec9cc90b521621d0c35186cd121e20640bf828f041100c604090ff006e3c940188039001a0442040c0371e4a01f411d8fb5010243ec02890b92732127c87b40818bce00dc7928111006100e601b8f2521e2020485c803904e6431a01cc0371e4a43c404090b900a243ec01c90ff0e0a00c487b8495010a43a42578da2810b0fac01b8f250062115404282af09c9021687884c9006e3c9404090b900a243ec01c90ff0e0a36b201cd0f1010200e485c40818102124c87b4081800e424c04090ff1f6a00dc79280850b82382411e8139204102167da90fb182a56aa040c4991f6a00dc79285af273100de0409093006e019c5de8031042653ac042408180ce00dc12f8bbd19190126147844e807353ac0184037a12600dc85c82c71f6900de01894eb000100c601890f11eb600dc792909302aa3ed41248039009243ec12f896302022054863884b19ca470417b832d075e032a024c0371e4a09247ad8155001a43fca5381b90922012402790e929e2431a01ccfb51e4a40840458519051e03c40a48596806300dc7ad8f25212600c485c8e811f6900c601890c7006e3d6c792909302aa036487d824f04be2de2018cf5b006e3c9484981550062013c7da95450492286c2bf857b0b52165c3ce90b9090a1f5c87487c9095a53cc26394c1141100de7ad807d006e43c401c90fb010209cc86385cf2126023c7da40819eb600dc87890b900fa08ec7628fb4807308ec0288fb51d8a42e201bc03700a2020201bc07d04763d6c87d8fb5006e54d407b8038811f00dc38593d8810b3ed497590b8810300e443b88191eb63ed4040800d21fe16bc2c340819f6a3d6c87d8963212500e685c8f5b0072483487f800d21f60e3c1ee4079801a03f2039c00d05e9001e040800680ab07340ea817306ca05ea003c00700aa01e457d809d0f824c041df8f5f00e60cc2003c055017602ac2ed800708fa420c1f782351f423a8c03c8085051e266c198817f0d9d0156003807907c60014055808f06a20f1c06f87bf048607ea003c1d3012a01e405d87bf015602149da8055000e0034bb781c4812b307404a8511000f02ec05585db00f204643c08235000d074ebdd918282b30454846815902ae053a0e7c3090251053e0a7908283973364668844901dd053e789800500fa053c02890910cfe03aa070c25f19ce03820e3cd652c1e1df438a41798a8a05e493641c580fa07ca0d5c37f05d503fe01e80fe811b0ebc04640718cf201c2089c3290225068e0428e5a82fb0a1c005413b810a174200dc01b039d04d604283d8824b0214513410b810a14a2084c5ff04d90406126853c81af076c0eb817c80531d5432886d3054600a206acdbd0896054a068c1a30251033600f800a814f4c04005402ba2523e9485d8f170d9a53946bf4017a40e06c414c400b801600ac0428e5b0056021400b80a700165e44b5880d70382071c2ee80cd04ae12e40688261007a097a053c0170056002c05382572fe2040408485c501a9042604286592cee2a8a080c017014e095ca1184dd09060ad412f40a7810a01f467380a681ab021409240cd810a005c6729037014d005e20f802b00161084042811f002e19642e2812509da0064a47800511820b74084807d024e023421b400b819a00ac042800b0ba20e1cb7d8025023e110406a8283010a0f34005c085023e0404a4780cd04ae1904328810b0eb21d7c09d800b0882079c0e381c10971002e08580cd04ae1d7c0808085023e194409a800b24a206fc0d5850e826b021408f948f0ca200ac06281352d8a086a09ac0c50356086a085c085023e0404a4780cd04ae042c3208651000600ac6f397fd0882071cb25934f25325b1c8529081215212fc85141018c82194406682572846087c0858085023e040434080630506097c066410184ae018ca1189d50201042e328802b010a1d8414882fd0d66047c33a82d7158a1d3a084ccfd02ba061c6ba40cd810a17fc0668019000a0b6c2f6909106560b7a066c085014f0854002402b814e00ac0668109010a17fc81b8215026a3902084c25504ae049c01282f4819b00ac09a80a706fe033412a82570842049c012810b05e103361c4839506fe0e5c1af802b026a029c27680850bfe40dc10a8c8d12de04241998a3d18d24f2418c402b826a00ac05380850476195432b85910842049c02b80cd05ea2b8c32b828f016a02dc20f8245192903360e281d3044a177c04286550b22015c32b8645026a0dfc1c487c5188e184408f840f0199071604286550b22015c05381270cae04d42ca823903fa0a8498c811e826b04d4053808514020b3c16881d30bbe179408f8441016a08aa09ac907014d042604285ff014e13b42a940cd887e0974bd0843b13aa547a063d3130575029e06680a7010a047c32a800b0212179c7298453070a0e1c16c81e90396290c543821b018e2874af78d7d03e90426042800b0caa033411d80a7051e) (q (ReplayFast.packedGroup 6 0xb40718acc805b00b46de9301005a36f404d80191af6054c61f808315ca3662041cc3f010e020c0a980191af6255c42f9261073e07740168dbd2afa36dc0b580ab1a1e030415980bf0f0902ae13a8c20810f020c66e80870e064202041c02d1b7a02ac04d80828157054c00c8d7b12ae217c9308867015607741ca837f187e358405e8d0f01820acc09780bf842204f409f8d3f1fa636ba05ec37f1ac20d7c0a9801912ae217c42688631086219c0ee813715ca04bc6cc94550cea37fc108868b1a7e1ddc1834083987e0d7c0a980191af6255c433880310be020c27681dd155a2aa407e8e051b32037409b811f036202f405f80c902ae056408d811707b6053a08fc39f0f0a05ac21f840f1b6d03760a9808309da03f400c8d7b12ae217c9308d0f01820acc10882bf04a9021e016809b1b79020e0a981dd0032021c0418d6101ba35ec3da89570e82218c6d787f904e258d469f40dd81063584016942f1b79020e043815303ba00b46de8019211a053c0718d7b0f6a255c0b08741023e219c6d7808310ba14146d2957d0942123cb298db6810f021c0718d7a810f03740a98069155a2aa400c87b512ae218c45989151b86059c0918daf02c6044c0438dd32f9a1a8c57289ae8247059c6d28dc30032037432f815312ae217c93089310422218c48a88430f6a03041d2806b03ba00b46de82b71fa636dc69f81b7027a514419a83d70f0a16b40b5812282cf370c00c80dd0cbe054c4ab885f24c224c41088863122a210ca1c87b50182077455684f11b5e3f4c69f81b7027a514410c870f0d8e0f5c19b860b03fd037617081531a1e038c6bd81870106037421f840f1b6e054c00c895710be1ed41cf81dd005a36f409b83d70f0a04540b3816b02da30fc6b0838104d5061e6e1801901c635ec4b685e705c2019c12f4137826e04f409f8d3f1b5e1be4add40e3805a4c046de40c9987e19dc0c5402d8ac2032401680e2819334fc6e1801902a6112c2b081871a1e0324108961517ad061e2b08187005b13b401641878032061c0a940e382a600642258dc31ce6235c43488cb24c207940719247038e35ec2f385ed191e247c68780c12c8e0aca071c1530032370c071815117ad038e0a980190896370c73988d111fe232c9308c8f01c6030415981850605038e687891f01c5026e001809b1b8506162f3964681375a340018d7b0136001208fc1df0772218c3fc8a1f2f91026e001815300060674194809b015701f41708f128137000c0ce80192b2213b408f81df06520ee443189151086061404d8d3f027a565419a81b7076a232405590828137000c0ce801915522ab404d811f03be0ca41dc885f24c206146ff8d0f010e030415986b51b5d026e001811f033a054c0418329013636620cec00317ad05a609c8169089632a2040c195006200140b9867f01023eca0cacce7032a065e210800b2602031453e419584be339c147800b260200142108aed011a31da0c9c7890375063e12a825f0bb63ec401885b71e4200cc147820b102e21d4851823521f20e6c23e97bb124a42d2003c007039505ee003855a8283001c0a04019800e0062064c00701910106003804082e7001c6454149800e164209cc00719b1047e00382f28233001cbda4109800e0a72083c0071269041600381088203001c72940f9800e091a07bc007178103ce003846081e3001c10a40e7800e07aa070c0070981037e00396cc81b3001c0d340d5800e2e8a068c0071a3d02ee0038cf88153001c68d409d800e303204ac0071a41024665b8fa6811715d46f485728107001c117403981ee022c04e80bb2122025487e8f231afe205c3f980330b76188c022841d21a6024487a80a90072546c8258f59051e020c25181550e9502ee0038ce704be322c0558004813b2c5c04e40ab8842028e33f80308117001c002808b1f6502766738300812b1084018408f9e4e1d0c790408b8842039c0184085800e17fa02ec007023d00ee2da921507c100aea828037001a017401d802b1f6e021401892f100623bdc7d2842d1f25017601b803b010a00340bf819300ba04a2042c28f01a246b201dc0372a0a0034042802b007502160038037001a0b0410e876b2a0a00147db8fa51f463ec400c80d5093e49e46d28d7b02fe02dc3d0808d15d900de00383cc80570a3c0158cc9006e09046f6407f807602dc147807f020a02146f6802b88fa00ac15e407f8086021417682c1006216dc89e848700fe0af4751807d216a40f411d874301f2132a042c005006216dc00682e9141e082440988f308ea4bac59a89dd216d020600280e10cfe393a03fc487006e0af201dc0430252028c0ce8197010200140948197033a05fc0c9803105da0194006803b00fe0382040c10508de0b9c0c785a5048600dc724403b800e4a54001829b05da16940e4800d04b2090c0d04039806e54140158031000a00e401d8f210bf643d452290d080730a3c0c98038807700c43a18005006e54142d9803b01e6038201dc033041e546c40890d30f96093433f832e80730a5c8da80e0806f00c42d980371e2e00cc85a8743007242b4054951b207a0a5c1609096807300c401b90b50e863c5c019802b0b661b04054903d0582425c3b591e3052e2054471889d216200e409492972106043c1614039820e37b201bc0310b6600dc24f8039006a) (ReplayFast.packedGroup 6 0x4742a18040802f02546818003010201fc07487af008a301c5cd8543023a005a04ac081012a011420a80a8812b0204003800b2d7e33fa040c3af015a2e940408003181e02ec0fa826719f64b6c04a40bb815a02041cb807f000e002c128965b01f502b6001807f12ca2d84074807f12ca02fc056841501f502b64b280bf01aa5c9c20b8363172e099c5cc4095882a340a03fc0e9008e317c22580ea80d701ac016404580d653145d3804718be01fc074806b298a02542258561001628dc67a8047008a317a03fd4c500d60004656406b81d201fc087806a81030004655406b8ac202b454680fb09da020467f80d100fe07940358d190a6e1c7c0c180b7195502b60408cff01a201fc0238c5f082e0dec0fa836506de33ec65582cd04f610c4106829a8103011c62f80eb010202b405480b700fd02b6225807f12ca02dc05f40a98002328a04ec04701d6317a040c10f00ff01fc6044045816a011203fc04718be03ac03f97f919f901fe0238c5f0a8a1cf42b0800b00fe02741c4808101524734033818e813b027405487e712be3282054c0d5017614045fa407f808e317c2b0837703ee017403f809d81a21f9c655407f800215840b4807f170501760fb837700165bfc15387870f1630140de81c106b20b4c02e84412a3e09bc12a40478476011a036c44100b9011e0238b9d18be01b407440478182011c1c4809c810303440568c0f19f6348c0f2844b0101027606180c10152011c03e809d1bb203340648ef2819b011c1de81bf077e1e2403e8f130ac200ac78f80fb151a51cc5d7897f1e41032678a81891e41027662f809d02de2d840a88c0e81874a5402340a981520e2402340a9808e49e40548c5f1a3a17b4042814481830004652404781d202ac62f8b9d00fa011a05fc001170502f6846802b1e8d02e632e91d481470aa4a98406fa79a219c42e880306e2151c38f806f1efe12440d6407585e20b1417a850b06fe01d2047c3cf171501fe0af8c9e80f30424525402b8056044403c802b19ce097c0b980a3000901e60158111005643d40008fb319ce01e49ca8b31216d01e601c90fd1a8e42da015c08f005603b40298241007e03d4157807900ba0034a82823f2e461bb403f85690459023e2df8127023101e603c8031001a5414003802d2f62023c9798249000232c43a18b3480f300c400695050002001c6328253055e03b4980823b03521f6c1f780b90f0211f415e8c4d0e8601e418782cd00360b8c1468a2f054e099205cc09b03320872059c0d717222e1c42b856e8147179c0ca80a281072e540418180803f000457d8085003d02ae0558c7702ba01b45df40ab80fa03e40428f2280831ecc2258016802701045bc8c810026051a04fc43519ad021e2c68148810704e46768c5d02a233aa040d3c5119a23e43ff88cb109a1514390836b06821c3494582c5022a1b041c482ee80d705dc059819080d31bec310404f83c60ee4431891511661fe427c813f26b65f340b181131ba60ed4027806b0bd20fc443d92088053030c32e87b503c60e7c433885f10ca1fa444988ff017210ccbe880690b9e18a4312952d0be21c6c47286210f921bac1f940218cbe20cc4818931030a1a2200fc0f72121003e0008104800f001c32b8001274a06fc00386510052190405380cd020a08ec12d80770fb5001e04093a5038237bc00f80070f761d441cb84150da61b643b493eb001e0084299850c8103007c6f780070f764db4094820301022f842b482f1085238aa040cdef2d3e02040068019018a2dca040c0071bde007c9b6812904061414040923d0002334a040d7011d7a0bc2003c7bb01020e5c002957d0002001a040c72d0ece00a43b4407993022b245f84077800224aa022c04507123a9a028c001027101160c996fe80030004022828f0346283c0cb4049a1661c2485d404580620004016862b00310006000808700060a3c0418001010e000c147838d00921b643698203083a07e4022801f000a08dc055899a8093000401ac039005f014405e400180060a3c0f781b500021b64079814900020a3c03c80808003021c147876b070600bc95f809f0f7653dc0608003005e0a3c00082c9035e021c3b583832806162c2c994f72ede0e340f783ff069e03cc099402f810e0a3c00180010592080c017803105165c4c43f82cb00961a7435192a3006900be147800300020b24bb78203010e00c4263802f05165c4c43f82cb07c2012c43685830d3a1a8c3e4803501ba11e407281a4805f0a3c001800105925dbc101808700620a2cb89887f059600bc025869d0d4600d423c84d901ca229c0d29565185500d67d682932089000604380310e7a0a3c23e86db2cb64afc1c18001098e012405f80c92e2621fc165803507c2012c43688730b061a943e488e30d92037403b817f05c60ac4384906e81bb30aca79888081930a3c04f94f705821eec03b80c1970a017205fc0490db600e405ec5c302310126043965b051e0afa000c0872cb60a3c15f80bf017a021c36d804900022d6ca5d82b0817f143c05ec0870db61eec3b187290dfe000c147801f097607bc10181cf055902ae0bd8288810f00a400587bb0ae602ac14780870006002c3dd8577037e02f40be81b305de1d9c2ed831504064b8a05ec28f027502ae13b8194810f049c01b8194810707e48d6402d97ae))) (q (ReplayFast.packedGroup 6 0xe438380350516033a027c27704bd013600c80af1af202340904013941e004a024c0290066008c4358034808f0aa402e400380064bca00bc0cb002d0116add80168083247c00b403f80063eca01ac0031f4900ce0018fae8053000c79b402780063ec2011c0031f3d007e0018fa28037000c77b401580063e82008c0031f6d003e0018f868017000c7d340099f52000e00a800319ce00bc02240038026005412f82550bb6000c004823505d9002600a825f005e002c00d82e90002002411d8015018d002e001802b0675002600780090022009400182ed0016001c2df8135005e00cc11d80010052081a007c00300120044012802b05e10026018801504be007c00182ed004e0aa40008023001e006c1608008804f005412f8023001e007c00a825504764bac019973d102a212c40b87dd0002009c0a68034801308ec97580332e7a203c41285b715625ab481e8009038500a640b87dd005100d655896ad0092056a014c01504aa00cc11d80030e9e009e55896ad1caa0242011c02b0035007e00a814080370054001808905e1000e00d8047006a000a00dc003001f00bc0084003808a004c00d8003003e005412a82250442008c17386b30b8200940b8800f04f25e4c081866700ed008e00d801f05ea008c001801504aa088c013827f0536067a013c003002a0954110801f010e2fca011c01f0006005412a822300a60a5200ec02b00e5006e0098011802a097a007c2d502e2034c1408b5727a5000e007801f002a000c05b83310056006a001c00f003e0054001801105ce02dc00e809b03da008c354817517e6042c10e4023801e00740f68011025a005412a841303760c2c27b401d801e004400a825f04aa176c00e823900b6017c376401d801e007c94a8011016e014409882e7005600540018001002e48ac38b90a1211a01540138a908023005412f801f00020bd4006808f002a097c00f82f5004a170412a85db001e02c4008804f012e0a9a008c30d014206ea007c001003e0054008800f2602011c00982f5048600fc0158233171a2b4a007c01f002200741738001001e092cbff803e803b004400f801b808e0bd2008c01f002a097c12a85db00361704333801500360b9c12f800d04aa176c35985c102e20094000801f005208e40118011003a081413e808e8053000411d801500360b9c0b28207102623cc12f82550bb61acc2e081710c06003401282c5059a00a45ff8031079e16dc5c48b870dbe18da014c0150082095200dc01f002a095400d80292a3e0efc3c583bd03824c040364029803e0bd4015801b014e5ff4980801504aa005c0fb8227052a000426b804d2141006e00f82f5002a097c12a85db005208e43c0847d00a608ec000801f003500a600f82f50056005412a825f0476000400b922b044e014c5418209102e21d414a80510052001c1328f15212e42849d390a880530004038802909ae08040108a9080a7005401b404f847206ac00e9792809b04e400a8263004e300a020c0b5014a010200fc2e305ca007a023c0150026339c7499328808b0004a87803e80830c340dd403f802a013200fc041007e00048418f4b02aa007a020c0012a1d00fe00a8f16803f2e2c1c4839700e9005600a8065003d005605b801480374e6401890bb073628ba00ac01f01da015c60b85af002a57841f782af035200fc033878108fa4e640a7801b0b7e0384441401b829e578444181c900360a14171828d054d00562d7801f01da004c05b878108fa4e6402c8053007e001406c807b002a11043c590832dfe220a014c4d700f1005620e8014803f09dc00f82f507de00a40058007054a0492014c01f05ea0afc2d78013000200bc00f8a830412203c40d81010482094cb1582f71fa610e40008c372ede1aea00fc005003e0364120823501be176401e823e803f16bc009800104a6019c9808007001a041c23e8ea30132220c0a74013801e4c040788004801f051c00780b7003d003e5fb8013191a2de4055800f263e320a007c00f0059004e007802d008232345bc80ab02e61c94431891506521ed400991af2f9a3204642957d0a0a00a4643401382e62de405581df00823234392886710ba01143f487b50cf6011c643957d0025011e43088f910be0e7c38f80690e210116055837101ce08c40a14041801e01046448173028e112c13440418002010405b8c58808303c40558b7912ca3232007c00316f205cc0208c8d0a02003c0c697bf11ae21a43928044801f010402394c516f2323428081730156003c20b8415126e036a023cb79191a0ca4022d4c5015501060038b7917f2000462c84151926047402094c51565010600396630179008622597bf11a6008200bc045260233f400b8b9c80530d0c201808a802f005c02280071a1d005e00b8d09005225e403540298052027407487b5073e011c03f83290e4a218c42f8865122a23fc03780410dce058c02797cd05565f42037c001194e02dc60540479a0e03a404e93cd005234341948863122a217c1b887b5073e55f402086e702c65f3415587f71a0100a604e80e903be011c681806b279a4c7c0378865145228ac68c88ff2afa3444224802880d701ac604407f800232ac05b8c0e80d7000405b8ca4808b005c6844041856e341200bc01700d500a601480b8802f000c07480951a06005c0688ba5181e) (q (ReplayFast.packedGroup 4 0x2ca01bc003010500d6001809e8063000c06b402f800603fa016c003021100a60018bfe804f000c26b402580060742011c003195d007e0018cea802f000c65d4015800633b2008c0031985003e0018b94801b000c674400b800603ba004c00319ad001e00a800301890016015823b00a1000e00180850025000e0028007000600ac00494eb1bb20a3c36d82e715da2b7c41596c080131d44002c0050006010c004802d001a002c10e400d814e114c2df8037002a220c2ed80e080170014004802d005e007c11d8025020e00c423e8749189900260cd8002800b000c174800500120044001802b00660d7c11d82e30712008c00a86a50e12002c637804d002d002e00880150e12002c01c803f006a173c24c85168013000c1748011001e000c015803305c6008c12a801505f20abc384830f1a79001600282e9000500160028003005600cc0088027092a1794a11806300860b8c1bf8389241e1d3c00a810d138a04ac69a400580060b8c1c4801500c2220a001c23b051e013c01783ef0006050400680250b8231bc002829f2d5a024c0248029006a003c00585b505ca3ac41538ea7007a21b40f087c91036220ca908e5d2bc2011c05180088007013c01782f5054a0a2c1478035002200c4bb780270006012c2c2803a80a3005401f80290022) (ReplayFast.packedGroup 3 0x24c0400340018002002c0018005000e043c00e8013005e097a001c0190002001c1c68003003e112c3d9800f002a00dc2808a370042010400b40038006001600080270065000e003800106ee0e2c014838d09da00940008005010a01f40014005800e000400c87a7002213b41bb802b05e20b141c58029005a00e40068031000a097c2f387e3001205e40114005800e00ac1208e1102020012008c50f09da3f4c37c814b003601f46378004801b000400c801112be0032012c6c10069006e000801b0032000402280210011006e012801a8007000c48940398006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36316 : (runProg 6 (evenMask 217) (s36316,get4 s36316 0) p36316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z7296,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4282,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5083,Z1817,Z1817⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z5982 u92 92),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3649,(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z192 u76 76) u100 100)⟩,⟨Z1064,Z4538,Z1064,Z1064⟩,⟨Z2138,(R (R Z5269 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2876,(R (R Z6378 u24 24) u88 88),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R Z7567 u92 92),(R u65 Z434 65)⟩,⟨Z1357,(R Z4735 u76 76),Z1357,Z1357⟩,⟨Z2261,(R (R Z5465 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3082,Z6768,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z660 79),(R Z4078 u76 76),Z7786,(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),(R (R Z4935 u76 76) u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),(R Z5730 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R Z7159 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R (R Z7318 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z948,Z4344,Z948,Z948⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z5128 u36 36) u100 100),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2750,(R (R Z6114 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u70 Z281 70),Z3696,(R (R Z7517 u24 24) u88 88),(R u70 Z281 70)⟩,⟨Z1111,(R (R Z4579 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2154,Z5315,Z2154,Z2154⟩,⟨(R u49 Z2917 49),(R Z6486 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3873,(R Z7646 u92 92),(R Z483 u26 26)⟩,⟨Z1403,Z4787,Z1403,Z1403⟩,⟨Z2315,Z5507,Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4122,Z7836,(R u70 Z711 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4962 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z5771 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R (R Z7403 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z974,Z4450,Z974,Z974⟩,⟨(R Z2028 u104 104),(R Z5176 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2787 102),(R Z6195 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,(R (R Z7534 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z4648,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2186,Z5359,Z2186,Z2186⟩,⟨Z2965,Z6570,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z3980,(R (R Z7682 u92 92) u110 110),(R u15 Z531 15)⟩,⟨Z1470,(R Z4857 u124 124),Z1470,Z1470⟩,⟨Z2360,Z5628,Z2360,Z2360⟩,⟨Z3185,Z7071,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z744 79),Z4168,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),(R Z5004 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2569 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7466,(R u65 Z129 65)⟩,⟨Z1023,Z4492,Z1023,Z1023⟩,⟨Z2107,Z5219,Z2107,Z2107⟩,⟨(R u63 Z2820 63),Z6314,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3773,(R (R (R Z7550 u24 24) u88 88) u104 104),(R (R Z374 u6 6) u24 24)⟩,⟨Z1287,Z4696,Z1287,Z1287⟩,⟨Z2235,(R Z5401 u124 124),Z2235,Z2235⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨Z589,Z4034,Z7732,Z589⟩,⟨Z1502,(R Z4906 u76 76),Z1502,Z1502⟩,⟨Z2454,(R (R Z5671 u36 36) u100 100),Z2454,Z2454⟩,⟨Z3221,(R Z7103 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4214 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1737 u38 38),(R Z5043 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),(R Z5864 u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R Z7267 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z7305,(R u1 Z8 1)⟩,⟨(R Z886 u26 26),Z4296,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1894 u38 38),(R (R Z5092 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),Z5995,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3665,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u1 Z212 1)⟩,⟨Z1072,Z4550,Z1072,Z1072⟩,⟨Z2142,(R (R Z5273 u36 36) u100 100),Z2142,Z2142⟩,⟨(R Z2884 u24 24),(R (R Z6384 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,Z7596,(R u65 Z446 65)⟩,⟨Z1367,(R (R Z4749 u76 76) u124 124),Z1367,Z1367⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5469 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3087,Z6784,Z3087,Z3087⟩⟩,⟨⟨Z690,(R Z4092 u76 76),(R Z7798 u104 104),Z690⟩,⟨(R u90 Z1537 90),(R Z4941 u76 76),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2525 113),(R Z5748 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R Z7341 u92 92),(R u65 Z31 65)⟩,⟨Z952,(R Z4361 u124 124),Z952,Z952⟩,⟨Z1980,Z5141,Z1980,Z1980⟩,⟨Z2764,Z6125,Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3703,(R (R Z7521 u24 24) u88 88),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1129,(R (R Z4585 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2165,Z5323,Z2165,Z2165⟩,⟨(R u49 Z2930 49),Z6538,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z492,Z3878,(R Z7651 u92 92),Z492⟩,⟨Z1413,(R Z4797 u124 124),Z1413,Z1413⟩,⟨Z2339,Z5597,Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R Z6818 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4138,Z7848,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4980 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R (R Z5775 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R (R (R Z7407 u24 24) u88 88) u110 110),Z88⟩,⟨Z984,Z4460,Z984,Z984⟩,⟨Z2040,Z5186,Z2040,Z2040⟩,⟨Z2792,(R Z6210 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R (R Z7538 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1259 u26 26),Z4664,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2191,Z5369,Z2191,Z2191⟩,⟨(R Z2988 u26 26),Z6595,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4000,(R Z7687 u92 92),(R u79 Z556 79)⟩,⟨Z1480,(R (R Z4862 u36 36) u100 100),Z1480,Z1480⟩,⟨(R Z2369 u38 38),(R Z5648 u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3197,(R (R Z7084 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4176,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z5825,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R (R Z7236 u82 82) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3619,Z7478,Z146⟩,⟨Z1031,Z4500,Z1031,Z1031⟩,⟨Z2113,Z5243,Z2113,Z2113⟩,⟨(R u127 Z2840 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3795,(R (R Z7555 u24 24) u88 88),(R (R Z379 u6 6) u24 24)⟩,⟨(R u90 Z1333 90),Z4706,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2240,(R Z5413 u124 124),Z2240,Z2240⟩,⟨(R u63 Z3025 63),(R Z6691 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4046,(R (R Z7750 u104 104) u110 110),(R u15 Z621 15)⟩,⟨Z1509,(R Z4913 u76 76),Z1509,Z1509⟩,⟨Z2476,(R Z5703 u124 124),Z2476,Z2476⟩,⟨(R Z3227 u110 110),Z7119,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z786 79),Z4238,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1762 u100 100),(R Z5051 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,(R Z5871 u124 124),Z2652,Z2652⟩,⟨Z3397,(R (R Z7273 u82 82) u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z7310 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z917,(R Z4306 u124 124),Z917,Z917⟩,⟨(R u102 Z1900 102),Z5116,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),Z6010,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3684,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1081,(R (R Z4564 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2146,Z5289,Z2146,Z2146⟩,⟨(R Z2906 u104 104),(R (R Z6391 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R Z7629 u110 110),(R u65 Z452 65)⟩,⟨(R Z1389 u92 92),Z4757,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5486 u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3094,(R (R Z6793 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R Z695 u6 6),(R Z4104 u76 76),(R Z7822 u104 104),(R Z695 u6 6)⟩,⟨Z1541,(R Z4948 u76 76),Z1541,Z1541⟩,⟨(R u113 Z2529 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R Z7187 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z7378 u104 104),(R u1 Z37 1)⟩,⟨Z964,Z4422,Z964,Z964⟩,⟨Z2001,(R (R Z5149 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2775,Z6159,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z290 70),Z3718,(R (R Z7525 u24 24) u88 88),(R u70 Z290 70)⟩,⟨(R Z1153 u24 24),Z4624,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2172,Z5341,Z2172,Z2172⟩,⟨(R u113 Z2946 113),Z6547,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3882,(R Z7666 u92 92),(R u90 Z504 90)⟩,⟨(R Z1420 u26 26),Z4827,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2345 u110 110),Z5607,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),Z6861,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4146,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z4987 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2545 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R Z7416 u104 104),(R u1 Z104 1)⟩,⟨(R Z995 u24 24),Z4468,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5192 u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z6219 u82 82) u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3761,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u79 Z341 79)⟩,⟨(R u90 Z1265 90),Z4678,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2204,(R (R Z5374 u36 36) u100 100),Z2204,Z2204⟩,⟨Z2997,(R Z6630 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z569,(R (R Z4012 u36 36) u100 100),Z7711,Z569⟩,⟨Z1490,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5661 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z757 79),(R Z4184 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z5847,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z7251 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3635,(R (R Z7490 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1048,(R Z4508 u124 124),Z1048,Z1048⟩,⟨Z2121,(R (R Z5248 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u127 Z2849 127),(R (R Z6362 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3811,(R (R Z7559 u24 24) u88 88),Z406⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4716 u124 124),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2245,Z5436,Z2245,Z2245⟩,⟨(R u127 Z3056 127),(R Z6731 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4056 u76 76),Z7758,(R u79 Z645 79)⟩,⟨Z1516,(R Z4920 u76 76),Z1516,Z1516⟩,⟨Z2499,(R (R Z5711 u36 36) u100 100),Z2499,Z2499⟩,⟨(R u63 Z3233 63),Z7128,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4248 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1788 u36 36),(R (R Z5056 u76 76) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z5958,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3417,(R Z7278 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R (R Z7314 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z935,Z4324,Z935,Z935⟩,⟨Z1923,Z5124,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6023,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3690,(R (R Z7513 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z4574 u36 36) u100 100),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2150,Z5309,Z2150,Z2150⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6399 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z463,Z3863,(R Z7638 u92 92),Z463⟩,⟨Z1399,Z4767,Z1399,Z1399⟩,⟨Z2304,(R Z5501 u124 124),Z2304,Z2304⟩,⟨Z3124,(R (R Z6798 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z703,(R (R Z4114 u76 76) u124 124),(R (R Z7827 u104 104) u110 110),Z703⟩,⟨(R u90 Z1545 90),(R Z4954 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z7197 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u1 Z44 1)⟩,⟨Z969,(R (R Z4430 u36 36) u100 100),Z969,Z969⟩,⟨Z2022,(R (R Z5153 u36 36) u100 100),Z2022,Z2022⟩,⟨(R Z2779 u38 38),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u70 Z294 70),Z3726,(R (R Z7529 u24 24) u88 88),(R u70 Z294 70)⟩,⟨Z1174,Z4636,Z1174,Z1174⟩,⟨Z2182,(R Z5350 u124 124),Z2182,Z2182⟩,⟨(R u113 Z2955 113),Z6559,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3954,(R Z7675 u92 92),(R u15 Z513 15)⟩,⟨Z1465,(R (R Z4839 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2352,(R (R Z5613 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z7043 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4160,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),(R Z4997 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z5783 u36 36) u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,Z7443,(R u65 Z118 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4482,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2086,Z5204,Z2086,Z2086⟩,⟨Z2801,(R (R Z6294 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z349,Z3765,(R (R (R Z7546 u24 24) u88 88) u104 104),Z349⟩,⟨Z1273,(R Z4688 u124 124),Z1273,Z1273⟩,⟨Z2217,(R (R Z5379 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u90 Z3009 90),(R Z6659 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z581,Z4026,(R Z7719 u110 110),Z581⟩,⟨Z1496,Z4886,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5667 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,(R (R Z7092 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z761 15),Z4202,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5030 u76 76),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z5856,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R (R Z7258 u82 82) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3642,(R (R Z7495 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1053,(R (R Z4516 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2134,Z5261,Z2134,Z2134⟩,⟨Z2859,(R (R Z6371 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u1 Z415 1)⟩,⟨Z1343,Z4726,Z1343,Z1343⟩,⟨Z2252,Z5451,Z2252,Z2252⟩,⟨(R u127 Z3063 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4070 u76 76),Z7768,(R u79 Z656 79)⟩,⟨Z1528,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1528,Z1528⟩,⟨(R Z2505 u104 104),(R (R (R Z5715 u36 36) u100 100) u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3238 63),Z7144,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4268,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),Z5069,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2695 u124 124),Z5970,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3434,(R Z7286 u82 82),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7298,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4288,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5084,Z1871,Z1871⟩,⟨Z2700,Z5990,Z2700,Z2700⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3651,(R (R (R Z7502 u24 24) u88 88) u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨Z1065,Z4542,Z1065,Z1065⟩,⟨Z2139,(R (R Z5270 u36 36) u100 100),Z2139,Z2139⟩,⟨(R Z2881 u24 24),(R (R Z6379 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3831,Z7583,(R u65 Z437 65)⟩,⟨Z1361,(R Z4738 u76 76),Z1361,Z1361⟩,⟨(R Z2263 u36 36),(R (R Z5466 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3084,Z6777,Z3084,Z3084⟩⟩,⟨⟨Z669,(R Z4080 u76 76),(R Z7787 u110 110),Z669⟩,⟨(R u90 Z1533 90),(R Z4937 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),(R Z5736 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3245 63),(R Z7163 u110 110),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3510,(R (R Z7319 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z949,Z4348,Z949,Z949⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5136 u124 124),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2753,(R (R Z6115 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3697,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u70 Z1112 70),(R (R Z4580 u36 36) u100 100),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2155,Z5316,Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6494,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3874,(R Z7647 u92 92),(R Z484 u26 26)⟩,⟨Z1404,Z4788,Z1404,Z1404⟩,⟨Z2318,(R Z5508 u124 124),Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4126,(R Z7839 u110 110),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4963 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3575,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z4452,Z978,Z978⟩,⟨Z2029,Z5178,Z2029,Z2029⟩,⟨Z2788,(R Z6198 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R u15 Z309 15),Z3745,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u15 Z309 15)⟩,⟨Z1181,Z4652,Z1181,Z1181⟩,⟨(R Z2187 u110 110),(R Z5361 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2966,(R Z6574 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),Z3982,(R (R Z7683 u92 92) u110 110),(R u79 Z550 79)⟩,⟨Z1471,Z4858,Z1471,Z1471⟩,⟨Z2361,(R Z5630 u124 124),Z2361,Z2361⟩,⟨Z3194,(R Z7078 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),Z4170,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5007 u76 76),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2570 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R Z7469 u104 104),(R u65 Z130 65)⟩,⟨Z1025,Z4494,Z1025,Z1025⟩,⟨Z2108,Z5235,Z2108,Z2108⟩,⟨(R u63 Z2826 63),(R Z6334 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3774,(R (R (R Z7551 u24 24) u88 88) u104 104),(R (R Z376 u6 6) u24 24)⟩,⟨(R u90 Z1320 90),Z4698,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2236,Z5404,Z2236,Z2236⟩,⟨(R u63 Z3019 63),(R Z6675 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z590,Z4036,Z7740,Z590⟩,⟨Z1503,(R Z4908 u76 76),Z1503,Z1503⟩,⟨Z2465,Z5693,Z2465,Z2465⟩,⟨(R Z3224 u110 110),Z7106,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4216 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1755 102),(R (R Z5045 u76 76) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2635 113),(R Z5868 u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3393,(R Z7270 u82 82),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R Z7307 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z887,Z4298,Z887,Z887⟩,⟨(R Z1896 u38 38),Z5097,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2718 49),Z5998,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3666,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u1 Z213 1)⟩,⟨Z1074,(R (R Z4558 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2143,(R (R Z5274 u36 36) u100 100),Z2143,Z2143⟩,⟨(R Z2885 u24 24),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,Z7618,(R u65 Z447 65)⟩,⟨Z1381,Z4751,Z1381,Z1381⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5470 u36 36) u100 100),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3091,Z6785,Z3091,Z3091⟩⟩,⟨⟨(R Z692 u6 6),(R Z4096 u76 76),Z7807,(R Z692 u6 6)⟩,⟨(R u90 Z1538 90),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2526 113),(R Z5752 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z7342 u92 92),(R u65 Z32 65)⟩,⟨Z960,(R Z4363 u124 124),Z960,Z960⟩,⟨Z1983,Z5144,Z1983,Z1983⟩,⟨Z2768,Z6130,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z287 70),Z3704,(R (R Z7522 u24 24) u88 88),(R u70 Z287 70)⟩,⟨Z1141,(R (R Z4586 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2166,(R Z5325 u124 124),Z2166,Z2166⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3879,(R Z7658 u92 92),(R u90 Z495 90)⟩,⟨Z1414,Z4798,Z1414,Z1414⟩,⟨(R Z2342 u110 110),(R (R Z5598 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6819 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4140,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z5776 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R (R Z7408 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z985,(R Z4462 u124 124),Z985,Z985⟩,⟨Z2050,Z5187,Z2050,Z2050⟩,⟨(R u102 Z2793 102),(R Z6211 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u79 Z334 79)⟩,⟨(R Z1260 u26 26),(R Z4668 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2197,Z5370,Z2197,Z2197⟩,⟨(R Z2989 u26 26),(R Z6602 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4002,(R Z7690 u104 104),(R u79 Z557 79)⟩,⟨Z1481,(R (R Z4863 u36 36) u100 100),Z1481,Z1481⟩,⟨(R Z2372 u38 38),Z5649,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3198,(R (R Z7085 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),Z4178,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R Z5826 u124 124),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3320,(R (R Z7237 u82 82) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3620,(R Z7484 u110 110),Z152⟩,⟨Z1032,Z4502,Z1032,Z1032⟩,⟨Z2115,Z5244,Z2115,Z2115⟩,⟨(R u127 Z2841 127),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3799,(R (R Z7556 u24 24) u88 88),(R u70 Z380 70)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4708,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2241,Z5414,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R Z6695 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4048,(R Z7753 u104 104),(R u15 Z622 15)⟩,⟨Z1510,(R Z4916 u76 76),Z1510,Z1510⟩,⟨Z2477,(R Z5707 u124 124),Z2477,Z2477⟩,⟨(R Z3228 u110 110),Z7120,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z787 79),Z4242,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R (R Z5052 u76 76) u124 124),Z1765,Z1765⟩,⟨Z2658,(R Z5872 u124 124),Z2658,Z2658⟩,⟨Z3399,(R (R (R Z7274 u82 82) u104 104) u110 110),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R (R Z7311 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z922,(R Z4308 u124 124),Z922,Z922⟩,⟨(R u102 Z1905 102),Z5120,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),(R Z6014 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3686,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1083,(R (R Z4568 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2147,Z5294,Z2147,Z2147⟩,⟨(R Z2907 u88 88),(R (R Z6394 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z455,Z3858,(R Z7633 u92 92),Z455⟩,⟨(R Z1390 u92 92),(R (R Z4758 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,(R Z5492 u124 124),Z2295,Z2295⟩,⟨Z3095,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3095,Z3095⟩⟩,⟨⟨(R Z696 u6 6),(R Z4106 u76 76),(R (R Z7823 u104 104) u110 110),(R Z696 u6 6)⟩,⟨Z1542,(R (R Z4950 u76 76) u124 124),Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R (R Z7379 u104 104) u110 110),(R u1 Z38 1)⟩,⟨Z965,Z4424,Z965,Z965⟩,⟨Z2002,(R (R Z5150 u36 36) u100 100),Z2002,Z2002⟩,⟨(R Z2776 u38 38),Z6162,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3719,(R (R Z7526 u24 24) u88 88),(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1154 u24 24),Z4628,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2176,(R (R Z5342 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u113 Z2947 113),Z6551,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3885,(R (R Z7668 u92 92) u104 104),(R u90 Z505 90)⟩,⟨Z1447,(R (R Z4828 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2347,(R (R Z5609 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R Z6865 u104 104) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4150 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R Z4988 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R Z7437 u104 104),(R u65 Z115 65)⟩,⟨Z1006,Z4470,Z1006,Z1006⟩,⟨(R (R Z2056 u36 36) u38 38),Z5195,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2797,(R Z6223 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R (R Z7543 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),Z4680,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2211,(R (R Z5375 u36 36) u100 100),Z2211,Z2211⟩,⟨(R u90 Z2998 90),(R (R Z6638 u104 104) u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z573,Z4018,(R Z7713 u104 104),Z573⟩,⟨Z1491,(R (R Z4867 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5662,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,(R (R Z7089 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z758,Z4186,Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5848 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R Z7252 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3637,(R (R Z7491 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z1049,Z4510,Z1049,Z1049⟩,⟨Z2122,Z5254,Z2122,Z2122⟩,⟨(R u127 Z2850 127),(R (R Z6363 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R (R Z7560 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4718,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2246,(R Z5441 u124 124),Z2246,Z2246⟩,⟨(R u127 Z3057 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4058 u76 76),(R Z7759 u110 110),(R u79 Z646 79)⟩,⟨Z1520,(R Z4921 u76 76),Z1520,Z1520⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z5712 u36 36) u100 100),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3234 63),Z7131,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4250,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1789 u36 36),Z5060,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2680,Z5959,Z2680,Z2680⟩,⟨Z3418,(R (R Z7279 u82 82) u110 110),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7315 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z940,(R (R Z4330 u36 36) u100 100),Z940,Z940⟩,⟨(R u102 Z1956 102),(R Z5125 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2743 113),Z6026,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R (R Z7514 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4576 u36 36) u100 100),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2151,(R Z5310 u124 124),Z2151,Z2151⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6402 u92 92),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z470,Z3864,(R (R Z7639 u92 92) u110 110),Z470⟩,⟨Z1400,(R (R Z4774 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2312,Z5503,Z2312,Z2312⟩,⟨(R u63 Z3125 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4116 u76 76) u124 124),(R (R Z7828 u104 104) u110 110),(R u70 Z705 70)⟩,⟨Z1546,(R Z4955 u76 76),Z1546,Z1546⟩,⟨(R u113 Z2534 113),(R (R Z5768 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R (R Z7400 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z970,(R (R Z4432 u36 36) u100 100),Z970,Z970⟩,⟨(R Z2024 u104 104),(R (R Z5154 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2781,(R Z6182 u82 82),Z2781,Z2781⟩⟩,⟨⟨Z300,Z3729,(R (R Z7530 u24 24) u88 88),Z300⟩,⟨(R Z1176 u88 88),Z4638,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2183 u110 110),Z5351,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3974 u76 76),(R Z7676 u92 92),(R u15 Z517 15)⟩,⟨Z1467,Z4848,Z1467,Z1467⟩,⟨Z2354,(R (R Z5614 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3175,(R (R Z7049 u82 82) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z741 15),Z4162,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1648,(R (R Z5000 u76 76) u124 124),Z1648,Z1648⟩,⟨(R u49 Z2550 49),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),(R Z7222 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,Z7452,(R u65 Z126 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4484,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2087,(R Z5206 u124 124),Z2087,Z2087⟩,⟨Z2806,(R (R Z6295 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3767,(R (R (R Z7547 u24 24) u88 88) u104 104),Z353⟩,⟨Z1274,Z4690,Z1274,Z1274⟩,⟨Z2218,(R (R (R Z5380 u36 36) u100 100) u124 124),Z2218,Z2218⟩,⟨(R u90 Z3010 90),Z6663,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z585,Z4028,Z7722,Z585⟩,⟨Z1497,Z4894,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5668 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R (R Z7093 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),Z4206,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5031 u76 76),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),Z5857,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,(R Z7263 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3644,(R (R Z7496 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1057,Z4522,Z1057,Z1057⟩,⟨Z2135,Z5264,Z2135,Z2135⟩,⟨Z2860,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z420 1),Z3826,(R (R Z7564 u24 24) u88 88),(R u1 Z420 1)⟩,⟨Z1350,(R Z4730 u124 124),Z1350,Z1350⟩,⟨Z2254,(R Z5452 u124 124),Z2254,Z2254⟩,⟨Z3073,(R Z6753 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z657 79),(R Z4072 u76 76),Z7771,(R u79 Z657 79)⟩,⟨Z1529,(R Z4930 u76 76),Z1529,Z1529⟩,⟨(R u49 Z2509 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z7147,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4270,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5071 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2696 u100 100),(R (R Z5973 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3437,(R (R Z7288 u82 82) u110 110),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7299,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4290,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5086 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),Z5991,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3661,(R (R (R Z7503 u24 24) u88 88) u92 92),Z194⟩,⟨Z1070,(R Z4546 u124 124),Z1070,Z1070⟩,⟨Z2140,(R (R Z5271 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2882 u24 24),(R (R Z6382 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R Z7584 u110 110),(R u65 Z440 65)⟩,⟨Z1364,(R Z4740 u76 76),Z1364,Z1364⟩,⟨Z2269,(R (R Z5467 u36 36) u100 100),Z2269,Z2269⟩,⟨Z3085,(R (R Z6779 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z671,(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7793 u110 110),Z671⟩,⟨Z1535,(R Z4939 u76 76),Z1535,Z1535⟩,⟨(R u49 Z2518 49),Z5738,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z7169 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R Z7332 u92 92),(R u65 Z29 65)⟩,⟨Z950,Z4352,Z950,Z950⟩,⟨Z1977,Z5137,Z1977,Z1977⟩,⟨Z2755,Z6118,Z2755,Z2755⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3699,(R (R Z7519 u24 24) u88 88),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u70 Z1122 70),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2156,(R (R Z5317 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u49 Z2921 49),Z6534,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3875,(R (R Z7648 u92 92) u110 110),(R Z485 u26 26)⟩,⟨Z1411,(R (R Z4789 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2319,Z5591,Z2319,Z2319⟩,⟨(R u63 Z3139 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4128,Z7842,(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4964 u76 76) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z5773 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3578,(R (R Z7405 u24 24) u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z4456,Z979,Z979⟩,⟨Z2038,Z5179,Z2038,Z2038⟩,⟨(R u102 Z2789 102),(R Z6199 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,(R (R Z7536 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1235,Z4656,Z1235,Z1235⟩,⟨(R Z2188 u110 110),Z5362,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2977,Z6579,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),Z3986,(R (R Z7684 u92 92) u110 110),(R u79 Z551 79)⟩,⟨Z1478,(R (R Z4860 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2364,Z5643,Z2364,Z2364⟩,⟨Z3195,Z7081,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4172,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,(R Z5008 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z5819,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3316 u124 124),(R (R (R Z7234 u82 82) u92 92) u110 110),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3617,(R (R Z7470 u104 104) u110 110),Z139⟩,⟨Z1026,Z4496,Z1026,Z1026⟩,⟨Z2110,Z5236,Z2110,Z2110⟩,⟨(R u127 Z2834 127),(R Z6335 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3793,(R (R Z7552 u24 24) u88 88),(R (R Z377 u6 6) u24 24)⟩,⟨(R u90 Z1321 90),Z4700,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2237,(R Z5406 u124 124),Z2237,Z2237⟩,⟨(R u63 Z3023 63),Z6679,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z591,Z4038,Z7747,Z591⟩,⟨Z1504,(R Z4910 u76 76),Z1504,Z1504⟩,⟨Z2469,Z5694,Z2469,Z2469⟩,⟨Z3225,(R Z7113 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z767 15),Z4228,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1756 102),(R Z5047 u76 76),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2636 113),(R Z5869 u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,(R Z7271 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z12 1)⟩,⟨(R Z888 u26 26),Z4300,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z5099,Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6002 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3668,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1075,(R (R Z4560 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2144,(R (R (R Z5275 u36 36) u100 100) u124 124),Z2144,Z2144⟩,⟨Z2886,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),Z3848,Z7622,(R u65 Z449 65)⟩,⟨Z1382,Z4752,Z1382,Z1382⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z5471 u36 36) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3092,(R Z6786 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z693 u6 6),(R Z4098 u76 76),(R Z7814 u110 110),(R Z693 u6 6)⟩,⟨(R u90 Z1539 90),(R Z4945 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2527 113),(R (R Z5761 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R Z7183 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7346 u104 104),(R u65 Z34 65)⟩,⟨Z961,(R Z4364 u124 124),Z961,Z961⟩,⟨Z1989,(R Z5146 u124 124),Z1989,Z1989⟩,⟨Z2771,Z6131,Z2771,Z2771⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3706,(R (R Z7523 u24 24) u88 88),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1142,(R (R Z4587 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2170,Z5326,Z2170,Z2170⟩,⟨(R u113 Z2940 113),(R Z6542 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3880,(R Z7659 u92 92),(R u90 Z502 90)⟩,⟨(R Z1415 u26 26),(R (R Z4803 u36 36) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2343 u110 110),Z5600,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6832 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4142,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4983 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R Z7409 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z986,(R Z4464 u124 124),Z986,Z986⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5188 u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2794,(R Z6215 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u79 Z335 79),Z3759,(R (R Z7540 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1262 90),Z4672,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2198,(R Z5371 u124 124),Z2198,Z2198⟩,⟨(R Z2990 u26 26),(R Z6615 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z567,Z4006,(R Z7693 u110 110),Z567⟩,⟨Z1482,(R (R Z4864 u36 36) u100 100),Z1482,Z1482⟩,⟨(R Z2373 u38 38),(R Z5652 u124 124),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3199,(R (R Z7086 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z752 79),Z4180,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z5827,Z2594,Z2594⟩,⟨Z3321,(R (R Z7241 u82 82) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3632,(R Z7485 u110 110),Z158⟩,⟨Z1037,Z4504,Z1037,Z1037⟩,⟨Z2116,Z5246,Z2116,Z2116⟩,⟨(R u127 Z2846 127),(R (R Z6358 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3800,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u70 Z390 70)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4712,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2242,(R Z5417 u124 124),Z2242,Z2242⟩,⟨(R u63 Z3031 63),(R Z6697 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4050 u76 76),Z7754,(R u15 Z634 15)⟩,⟨Z1514,(R Z4917 u76 76),Z1514,Z1514⟩,⟨Z2478,(R (R Z5709 u36 36) u100 100),Z2478,Z2478⟩,⟨(R Z3229 u110 110),Z7122,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z788 79),Z4243,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),(R Z5053 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,(R Z5939 u110 110),Z2665,Z2665⟩,⟨Z3412,(R (R Z7276 u82 82) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R (R Z7312 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z925,Z4310,Z925,Z925⟩,⟨(R u102 Z1906 102),Z5122,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),(R Z6015 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1085,(R (R Z4570 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2148,(R Z5296 u124 124),Z2148,Z2148⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6395 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z3860,(R Z7635 u92 92),Z459⟩,⟨(R Z1392 u92 92),Z4763,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2300,Z5495,Z2300,Z2300⟩,⟨Z3096,(R (R Z6795 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R Z697 u6 6),(R Z4108 u76 76),(R Z7825 u104 104),(R Z697 u6 6)⟩,⟨(R u90 Z1543 90),(R Z4951 u76 76),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2531 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z7194 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,(R Z7381 u104 104),(R u1 Z39 1)⟩,⟨Z966,Z4426,Z966,Z966⟩,⟨Z2015,(R (R Z5151 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2777 u38 38),Z6163,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3721,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1167,Z4632,Z1167,Z1167⟩,⟨Z2177,Z5345,Z2177,Z2177⟩,⟨(R u113 Z2952 113),(R Z6554 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3886,(R (R (R Z7669 u92 92) u104 104) u110 110),(R Z507 u76 76)⟩,⟨Z1452,(R Z4836 u124 124),Z1452,Z1452⟩,⟨Z2349,(R (R Z5610 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R Z6867 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4152 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R Z4990 u76 76),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R Z7440 u110 110),(R u65 Z116 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4474 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2083,Z5197,Z2083,Z2083⟩,⟨(R u102 Z2798 102),(R Z6227 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R (R Z7544 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R u90 Z1268 90),Z4684,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2212,(R (R Z5377 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u90 Z3001 90),(R Z6646 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z579,Z4022,(R Z7715 u104 104),Z579⟩,⟨Z1494,Z4876,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5664 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,(R (R Z7090 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z759 15),Z4188,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z5853,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R Z7255 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z173,Z3639,(R (R Z7492 u24 24) u88 88),Z173⟩,⟨Z1051,Z4512,Z1051,Z1051⟩,⟨Z2130,(R Z5256 u124 124),Z2130,Z2130⟩,⟨(R u127 Z2852 127),(R (R Z6366 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3814,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4720,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2248,Z5442,Z2248,Z2248⟩,⟨(R u127 Z3061 127),Z6738,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4060 u76 76),Z7762,(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),(R Z4924 u76 76),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z5713 u36 36) u100 100),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3235 63),Z7132,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4262,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1808,Z5062,Z1808,Z1808⟩,⟨Z2686,(R Z5962 u82 82),Z2686,Z2686⟩,⟨Z3420,(R (R Z7283 u82 82) u110 110),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u65 Z25 65)⟩,⟨Z941,(R (R Z4332 u36 36) u100 100),Z941,Z941⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5126,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2744 113),(R Z6102 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3692,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u70 Z275 70)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4577 u36 36) u100 100),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2152,(R Z5312 u124 124),Z2152,Z2152⟩,⟨Z2912,Z6442,Z2912,Z2912⟩⟩,⟨⟨Z472,Z3866,(R Z7640 u92 92),Z472⟩,⟨Z1401,Z4777,Z1401,Z1401⟩,⟨Z2313,(R Z5504 u124 124),Z2313,Z2313⟩,⟨(R u63 Z3126 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4118 u76 76),(R (R Z7829 u104 104) u110 110),(R u70 Z708 70)⟩,⟨Z1550,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1550,Z1550⟩,⟨(R u113 Z2535 113),(R (R Z5769 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),(R Z7200 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3560,(R (R Z7401 u24 24) u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,Z4440,Z972,Z972⟩,⟨(R Z2025 u104 104),(R (R (R Z5155 u36 36) u100 100) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2782 102),(R (R Z6186 u82 82) u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3733,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),Z4640,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2184 u110 110),Z5352,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3976 u76 76),(R Z7677 u92 92),(R u15 Z518 15)⟩,⟨Z1468,(R (R Z4849 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2355,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2355,Z2355⟩,⟨Z3177,(R (R Z7054 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),Z4164,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5001 u76 76),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2551 49),(R (R Z5785 u36 36) u100 100),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7459,(R u65 Z127 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4486,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2095,Z5207,Z2095,Z2095⟩,⟨(R u63 Z2814 63),Z6306,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z360,Z3769,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z360⟩,⟨Z1277,Z4692,Z1277,Z1277⟩,⟨Z2223,(R (R Z5381 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u90 Z3011 90),Z6667,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z587,Z4030,Z7726,Z587⟩,⟨Z1499,Z4897,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R (R Z7094 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z763 15),Z4210,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5040 u76 76) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z5858 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R Z7264 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3645,(R (R Z7498 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1058,Z4526,Z1058,Z1058⟩,⟨Z2136,Z5265,Z2136,Z2136⟩,⟨Z2870,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z424 1),Z3827,(R (R Z7565 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1355,(R Z4732 u124 124),Z1355,Z1355⟩,⟨Z2255,(R (R Z5454 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3075,(R Z6754 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z658 79),(R Z4074 u76 76),(R Z7777 u104 104),(R u79 Z658 79)⟩,⟨Z1530,(R Z4933 u76 76),Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z5726,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R Z7153 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4274 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),Z5072,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z5974 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3445,(R Z7292 u82 82),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R Z7300 u104 104),(R u1 Z7 1)⟩,⟨(R Z885 u26 26),Z4294,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1893 u38 38),Z5091,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),Z5994,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3663,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u1 Z211 1)⟩,⟨Z1071,(R Z4548 u124 124),Z1071,Z1071⟩,⟨Z2141,(R (R Z5272 u36 36) u100 100),Z2141,Z2141⟩,⟨(R Z2883 u24 24),(R (R Z6383 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,Z7591,(R u65 Z441 65)⟩,⟨Z1366,(R (R (R Z4741 u36 36) u76 76) u100 100),Z1366,Z1366⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5468 u36 36) u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3086,Z6782,Z3086,Z3086⟩⟩,⟨⟨Z677,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7797 u104 104),Z677⟩,⟨Z1536,(R Z4940 u76 76),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z5747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z7333 u92 92),(R u65 Z30 65)⟩,⟨Z951,Z4356,Z951,Z951⟩,⟨Z1978,(R (R Z5138 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2762,(R Z6122 u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u70 Z284 70),Z3701,(R (R Z7520 u24 24) u88 88),(R u70 Z284 70)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4584 u36 36) u100 100) u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2164,Z5322,Z2164,Z2164⟩,⟨(R u49 Z2927 49),Z6535,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3876,(R Z7649 u92 92),(R u90 Z491 90)⟩,⟨Z1412,Z4795,Z1412,Z1412⟩,⟨Z2321,Z5593,Z2321,Z2321⟩,⟨(R u63 Z3140 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4132,(R Z7845 u110 110),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4965 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R (R Z7406 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z980,Z4458,Z980,Z980⟩,⟨Z2039,(R Z5185 u124 124),Z2039,Z2039⟩,⟨(R u102 Z2791 102),(R Z6203 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3747,(R (R Z7537 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1257 u26 26),Z4660,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2189,(R (R Z5363 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2979,(R Z6587 u110 110),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z555 79),Z3998,(R Z7686 u92 92),(R u79 Z555 79)⟩,⟨Z1479,(R (R Z4861 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2367,Z5646,Z2367,Z2367⟩,⟨Z3196,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4174,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z5820,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,(R (R Z7235 u82 82) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3618,(R Z7472 u104 104),Z141⟩,⟨Z1027,Z4498,Z1027,Z1027⟩,⟨Z2112,(R (R Z5237 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u127 Z2837 127),Z6339,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3794,(R (R (R Z7553 u24 24) u88 88) u110 110),(R Z378 u24 24)⟩,⟨(R u90 Z1324 90),(R Z4704 u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2238,(R Z5410 u124 124),Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z6683,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4044 u124 124),(R Z7749 u104 104),Z618⟩,⟨Z1508,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1508,Z1508⟩,⟨Z2475,Z5699,Z2475,Z2475⟩,⟨(R Z3226 u110 110),(R Z7116 u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z768 15),Z4234,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1757 102),(R Z5050 u76 76),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2647,Z5870,Z2647,Z2647⟩,⟨Z3395,(R (R Z7272 u82 82) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7309 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z889 u26 26),Z4302,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1899 102),(R Z5100 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),Z6006,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3680,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1076,(R (R Z4562 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2145,(R (R Z5276 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2896,(R (R Z6390 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),Z3849,(R Z7623 u110 110),(R u65 Z450 65)⟩,⟨(R Z1388 u92 92),Z4753,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5472 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3093,(R Z6789 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z694,(R Z4100 u76 76),Z7817,Z694⟩,⟨Z1540,(R Z4946 u76 76),Z1540,Z1540⟩,⟨(R u113 Z2528 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R Z7186 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z7349 u110 110),Z35⟩,⟨Z963,Z4368,Z963,Z963⟩,⟨Z1990,Z5147,Z1990,Z1990⟩,⟨(R Z2774 u38 38),(R Z6155 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3716,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u102 (R u70 Z289 70) 102)⟩,⟨(R Z1151 u24 24),(R (R Z4588 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2171,Z5340,Z2171,Z2171⟩,⟨(R u113 Z2943 113),Z6546,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z503,Z3881,(R Z7665 u92 92),Z503⟩,⟨(R Z1418 u26 26),(R Z4811 u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2344 u110 110),Z5603,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),Z6854,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4144,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R Z4986 u76 76),Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R (R Z7410 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z990,Z4466,Z990,Z990⟩,⟨(R (R Z2052 u36 36) u38 38),Z5189,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2795 102),(R (R Z6218 u82 82) u110 110),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R (R Z7541 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1264 90),Z4676,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2203,Z5372,Z2203,Z2203⟩,⟨(R Z2991 u26 26),Z6619,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z568,(R (R Z4010 u36 36) u100 100),(R Z7708 u110 110),Z568⟩,⟨Z1483,(R (R Z4865 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2401,(R (R Z5653 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3200,(R (R Z7087 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z754 79),(R Z4182 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5833 u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R (R Z7244 u82 82) u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,(R (R (R Z7489 u24 24) u88 88) u92 92),(R Z163 u36 36)⟩,⟨Z1046,(R Z4506 u124 124),Z1046,Z1046⟩,⟨Z2119,Z5247,Z2119,Z2119⟩,⟨(R u127 Z2847 127),(R (R Z6359 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3810,(R (R Z7558 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4714 u124 124),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2243,Z5432,Z2243,Z2243⟩,⟨(R u63 Z3037 63),Z6703,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z643,(R Z4052 u76 76),(R Z7755 u110 110),Z643⟩,⟨Z1515,(R (R Z4919 u76 76) u124 124),Z1515,Z1515⟩,⟨Z2479,(R (R Z5710 u36 36) u100 100),Z2479,Z2479⟩,⟨(R u63 Z3232 63),(R Z7124 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4246 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R (R Z5054 u76 76) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z5943,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3413,(R (R Z7277 u82 82) u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z926,Z4320,Z926,Z926⟩,⟨Z1911,Z5123,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6022,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3689,(R (R Z7512 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1094,(R (R Z4572 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2149,(R Z5308 u124 124),Z2149,Z2149⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6398 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z460,Z3861,(R Z7637 u92 92),Z460⟩,⟨Z1393,Z4764,Z1393,Z1393⟩,⟨Z2303,(R Z5497 u124 124),Z2303,Z2303⟩,⟨Z3097,(R (R Z6796 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u70 Z702 70),(R Z4112 u76 76),(R Z7826 u104 104),(R u70 Z702 70)⟩,⟨(R u90 Z1544 90),(R Z4953 u76 76),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2532 113),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,Z7389,(R u1 Z43 1)⟩,⟨Z967,Z4428,Z967,Z967⟩,⟨Z2016,(R (R Z5152 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2778 u38 38),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3722,(R (R Z7528 u24 24) u88 88),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1168,Z4634,Z1168,Z1168⟩,⟨Z2178,Z5348,Z2178,Z2178⟩,⟨(R u113 Z2953 113),(R Z6555 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,(R (R Z3935 u36 36) u100 100),(R Z7673 u92 92),Z512⟩,⟨Z1464,Z4838,Z1464,Z1464⟩,⟨Z2351,(R (R Z5612 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4158,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2548 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,Z7442,(R u65 Z117 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z4476 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2084,(R (R Z5198 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u102 Z2799 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,(R (R Z7545 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1271 90),(R Z4686 u124 124),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2214,(R (R Z5378 u36 36) u100 100),Z2214,Z2214⟩,⟨Z3008,(R Z6650 u104 104),Z3008,Z3008⟩⟩,⟨⟨Z580,Z4024,(R Z7716 u104 104),Z580⟩,⟨Z1495,Z4885,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5665 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z760 15),Z4190,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z5855 u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R Z7256 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z179,Z3641,(R (R (R Z7494 u24 24) u88 88) u104 104),Z179⟩,⟨Z1052,(R (R Z4514 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2133,(R (R Z5258 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2855,(R (R Z6367 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3817,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u1 Z414 1)⟩,⟨Z1341,(R Z4724 u124 124),Z1341,Z1341⟩,⟨Z2249,Z5447,Z2249,Z2249⟩,⟨(R u127 Z3062 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4064 u76 76),(R Z7765 u110 110),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z4926 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z5714 u36 36) u100 100),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3237 63),(R Z7133 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z811,Z4266,Z811,Z811⟩,⟨Z1809,(R (R Z5063 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z5963 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3432,(R Z7284 u82 82),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R (R Z7317 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z943,Z4340,Z943,Z943⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5127,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u113 Z2745 113),(R Z6103 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3694,(R (R Z7516 u24 24) u88 88),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u70 Z1110 70),(R (R Z4578 u36 36) u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2153,Z5314,Z2153,Z2153⟩,⟨(R u49 Z2914 49),(R Z6454 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3868,(R Z7642 u92 92),(R Z482 u26 26)⟩,⟨Z1402,Z4784,Z1402,Z1402⟩,⟨Z2314,(R Z5506 u124 124),Z2314,Z2314⟩,⟨(R u63 Z3127 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,(R Z4120 u76 76),(R Z7833 u110 110),Z709⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4959 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z5770 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R (R Z7402 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z973,Z4444,Z973,Z973⟩,⟨(R Z2027 u104 104),(R (R Z5156 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2783,(R Z6194 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z305 15),Z3735,(R (R Z7533 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),Z4646,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2185 u110 110),(R (R Z5353 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z3978,(R (R Z7678 u92 92) u110 110),(R u15 Z519 15)⟩,⟨Z1469,Z4852,Z1469,Z1469⟩,⟨Z2358,(R (R Z5616 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3182,(R (R Z7068 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),Z4166,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2568 113),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3298 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7461 u104 104),(R u65 Z128 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4490,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2104,(R (R Z5212 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z371,Z3771,(R (R (R Z7549 u24 24) u88 88) u104 104),Z371⟩,⟨Z1280,Z4694,Z1280,Z1280⟩,⟨Z2224,Z5399,Z2224,Z2224⟩,⟨(R Z3012 u124 124),Z6669,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z588,Z4032,(R Z7729 u110 110),Z588⟩,⟨Z1500,Z4900,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3218,Z7101,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z764 15),Z4212,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1736 u36 36),(R Z5042 u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),Z5859,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R (R Z7265 u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3647,(R (R Z7500 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1063,Z4534,Z1063,Z1063⟩,⟨Z2137,Z5267,Z2137,Z2137⟩,⟨Z2871,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R (R Z7566 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1356,(R Z4733 u76 76),Z1356,Z1356⟩,⟨Z2258,(R Z5462 u124 124),Z2258,Z2258⟩,⟨Z3080,(R (R Z6765 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z659 79),(R Z4076 u76 76),Z7782,(R u79 Z659 79)⟩,⟨(R u90 Z1531 90),(R Z4934 u76 76),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2511 49),Z5728,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z7158,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4276 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z5078 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2698 u100 100) u124 124),Z5978,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3452,(R (R Z7293 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36316 ok36316)
