import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s25912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344088) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 6863008546213539004462) (lf 12416524425) (lf 12416524425)) (node (lf 7852433477) (lf 1044916484390510612) (lf 7852433477) (lf 7852433477)) (node (lf 8121032761) (lf 8560036929110215540756) (lf 8121032761) (lf 8121032761))) (node (node (lf 5033517067) (lf 79169132593168) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 1004410480989077554) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 8560280133385698639910) (lf 2023615) (lf 2023615))) (node (node (lf 117108525670547) (lf 100059182432280) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222010417) (lf 131956428636256) (lf 35738222010417) (lf 35738222010417)) (node (lf 133056612319426) (lf 1099000917779185732) (lf 133056612319426) (lf 133056612319426)) (node (lf 3326247) (lf 909828284765143096) (lf 3326247) (lf 3326247))) (node (node (lf 1826977) (lf 9297996768450533867548) (lf 1826977) (lf 1826977)) (node (lf 131405666967755) (lf 990866691188293640) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323209264) (lf 909801896485978120) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3490139))) (node (node (node (lf 873778601320824964) (lf 1597504) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26941189333009) (lf 138550143057966) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653364884) (lf 1004410480183771174) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 7305739396888977145876) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 1008885487811166224) (lf 13892722831) (lf 13892722831)) (node (lf 31339772715033) (lf 8265105217603160948794) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369885) (lf 882806688410271800) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 936849882931986480) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642887) (lf 136347495432216) (lf 14429642887) (lf 14429642887)) (node (lf 13222035588) (lf 9298140911126400680014) (lf 13222035588) (lf 13222035588)) (node (lf 15503777959) (lf 1044957722653294666) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 9002947957855609290808) (lf 3424567) (lf 3424567))) (node (node (lf 2214797329) (lf 7822347314543632957468) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192783) (lf 14965669900) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 8560172030501967134728) (lf 7718199347) (lf 7718199347)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 1117010368419266646) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 954865381221548084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5839167513) (lf 107764957872170) (lf 5839167513) (lf 5839167513)) (node (lf 14020102025499227619420) (lf 8117450179329202356244) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 82209907429036952849072140) (lf 9298086833846011674640) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16644513974) (lf 1080980466318344256) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232471708) (lf 1098979471933562936) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3260681) (lf 990899676335603760) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 1117009263874179096) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 9150666042126304673878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093864) (lf 1044957723861254236) (lf 136355080093864) (lf 136355080093864)) (node (lf 3547567) (lf 1099005860212703292) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553314) (lf 819747494782468136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1080987069898670224) (lf 122609103093772) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 112434676557187077582389332) (lf 101158828245004) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 85771570872336) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538930286613) (lf 16643981364) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 122608834625584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 1044926379994775590) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 963856087935844376) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 138552290541646) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714698912) (lf 134155384815676) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424537) (lf 7305739413381651562546) (lf 3424537) (lf 3424537))) (node (node (lf 87971467575444) (lf 6862972507520915324956) (lf 87971467575444) (lf 87971467575444)) (node (lf 6241787979) (lf 1004393985495842824) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 9002677715489687502856) (lf 7584211023) (lf 7584211023)) (lf 3359055)) (node (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 1004400583371014164) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 114354578489356) (lf 16712130803) (lf 16712130803)) (lf 1008913528579162128)))) (node (node (node (node (lf 90119) (lf 1116999920441557020) (lf 90119) (lf 90119)) (node (lf 10994520702000933650442) (lf 9297996778346138517550) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510330785989) (lf 1099000914557960212) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956283625) (lf 828743699055116308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1140957195) (lf 981863889644191760) (lf 1140957195) (lf 1140957195)) (node (lf 7010591510958326464662) (lf 9150666024534118629430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 1004413779524010034) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 101159096746026) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 116558702747794) (lf 123151745187864) (lf 116558702747794) (lf 116558702747794)) (node (lf 96718788228421268019740704) (lf 138554572243056) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 990900776048754758) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 7453367412465659838520) (lf 3326251) (lf 3326251))) (node (node (lf 1826971) (lf 1008892084880932892) (lf 1826971) (lf 1826971)) (node (lf 131405532717255) (lf 1098953083654496264) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194321) (lf 1098953083654111240) (lf 16175194321) (lf 16175194321)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688721) (lf 8265105211006091182126) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151175) (lf 1004417077253636134) (lf 5839151175) (lf 5839151175)) (node (lf 16980599027) (lf 8117396136133673811988) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 116557896908816) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 13825065024) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977949) (lf 909832140437930040) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952545) (lf 1098979471933243440) (lf 17248952545) (lf 17248952545))) (node (node (lf 3825410069) (lf 14362001432) (lf 3825410069) (lf 3825410069)) (node (lf 47834057990151) (lf 8043744303011894837332) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820840) (lf 990906273606893648) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277113) (lf 945863679390810172) (lf 3277113) (lf 3277113))) (node (node (lf 6509830161) (lf 8043735265026314502172) (lf 6509830161) (lf 6509830161)) (node (lf 6510223377) (lf 105015708942348) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 8560280116893024223240) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 1117015865977405536) (lf 4765048839) (lf 4765048839)) (node (lf 133603213598867) (lf 524340) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967253) (lf 111057050353706) (lf 8120967253) (lf 8120967253)) (node (lf 14020088513050675216444) (lf 9002947938064399990804) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 936836693155233928) (lf 9298113855443775946768) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 1117010363385823296) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 122608700391484) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 936859778536783920) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477261) (lf 1117010363385823256) (lf 33537319477261) (lf 33537319477261)) (node (lf 6107553867) (lf 9298276025712291807322) (lf 6107553867) (lf 6107553867)) (node (lf 7181262891) (lf 1099005860212703327) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 8117504248913009967172) (lf 3293509) (lf 3293509))) (node (node (lf 96218610196615) (lf 1080956277062271016) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618214931) (lf 122609640030220) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320661) (lf 114354578391052) (lf 136905641320661) (lf 136905641320661)) (lf 3359103))) (node (node (node (lf 9740061028098481635332) (lf 92368640737296) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716799950966136882) (lf 1008922871206674484) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003542139083) (lf 114355585286192) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 7231952430489609371686) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 92362466721816) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 131955623329876) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 909834883244310596) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 936846584397135922) (lf 3490077) (lf 3490077))) (node (node (lf 120956816408724) (lf 837755296490618908) (lf 120956816408724) (lf 120956816408724)) (node (lf 6241738765) (lf 1004400582565707784) (lf 6241738765) (lf 6241738765)) (node (lf 16175194343) (lf 7231871349203642138632) (lf 16175194343) (lf 16175194343)) (lf 3539279)) (node (node (lf 31338833174537) (lf 138549740404776) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056095482002) (lf 122605479100436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 909834881834975244) (lf 16577880279) (lf 16577880279)) (lf 13086654488)))) (node (node (node (node (lf 1106053) (lf 123158389325876) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 1135002771931004974) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 860285396503117862) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284712) (lf 990873288056373268) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3154255887) (lf 819734301314039824) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 1116994970222854202) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1044940128856637490) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 828760191729549360) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 12214255640) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 8265096221399022469198) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1098987168514957382) (lf 16040927463) (lf 16040927463)) (node (lf 3326257) (lf 8560172056890246201400) (lf 3326257) (lf 3326257))) (node (node (lf 1564815) (lf 113260167282716) (lf 1564815) (lf 1564815)) (node (lf 8191291231262545068174) (lf 122605478772748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248952529) (lf 7231952413996934955016) (lf 17248952529) (lf 17248952529)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446929) (lf 837769590141796404) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 1044940128051331110) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 891794094777925652) (lf 16846315739) (lf 16846315739))) (node (node (lf 26939175854093) (lf 131951059927056) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279119897) (lf 15033172032) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218709) (lf 1004417078461595704) (lf 139103322218709) (lf 139103322218709)) (node (lf 3219847) (lf 114354578489392) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 16643981336) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 8265123246295321624660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860028456) (lf 990907373118521426) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506491) (lf 936859778536783932) (lf 3506491) (lf 3506491))) (node (node (lf 15100813457) (lf 8265105201110486532124) (lf 15100813457) (lf 15100813457)) (node (lf 132506252353743) (lf 14965768204) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 81367887151116) (lf 16846315699) (lf 16846315699)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 819734300642705424) (lf 13355786375) (lf 13355786375)) (node (lf 133053390676114) (lf 131948912050228) (lf 133053390676114) (lf 133053390676114)) (node (lf 1549304248956272724) (lf 105015306240048) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17249050869) (lf 9003056024455457079316) (lf 17249050869) (lf 17249050869))) (node (node (lf 114359947894920) (lf 9298122862643030704144) (lf 114359947894920) (lf 114359947894920)) (node (lf 138001260109979) (lf 1135030259721961536) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 122609103093820) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 990906273405468720) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 1080987063388209176) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314800843) (lf 122606687084582) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 74770817318920) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 9002956971651933814852) (lf 3227975) (lf 3227975))) (node (node (lf 127004935774343) (lf 102265856147496) (lf 127004935774343) (lf 127004935774343)) (node (lf 102158438020455122562727954) (lf 127550328922124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105330) (lf 101159096745996) (lf 138555110105330) (lf 138555110105330)) (lf 79168327147536))) (node (node (node (lf 756683911430455428) (lf 6862972500923845558288) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339772796967) (lf 1080987063388209204) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 127550328922160) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 882796790993616934) (lf 2105567) (lf 2105567))) (node (node (lf 46731190542357) (lf 1116985074618007576) (lf 46731190542357) (lf 46731190542357)) (node (lf 11658900736126696718364) (lf 123159664394326) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 9002893911361545863218) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 1008892084880834588) (lf 221207) (lf 221207)) (node (lf 6241689613) (lf 122604673794056) (lf 6241689613) (lf 6241689613)) (node (lf 16040943791) (lf 8560036922513145774088) (lf 16040943791) (lf 16040943791)) (lf 3195219)) (node (node (lf 57728186064937) (lf 9298140890235679752232) (lf 57728186064937) (lf 57728186064937)) (node (lf 7852433491) (lf 891794096455729172) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 936859778536783884) (lf 16577650871) (lf 16577650871)) (lf 286744)))) (node (node (node (node (lf 1138823) (lf 1116999922186387510) (lf 1138823) (lf 1138823)) (node (lf 130854635823246) (lf 119858445107246) (lf 130854635823246) (lf 130854635823246)) (node (lf 134705007206549) (lf 105014501015590) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315186360) (lf 801722101559345172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301985295) (lf 102264245534736) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 1099000916571226162) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 101159096746032) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 954865381221548056) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 8855401038958056620110) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1004418179181199434) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 9002920936257845018680) (lf 3391797) (lf 3391797))) (node (node (lf 2214830105) (lf 123155772080156) (lf 2214830105) (lf 2214830105)) (node (lf 1712209) (lf 6375686156) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 936823494652952584) (lf 7852679251) (lf 7852679251)) (lf 3260771))) (node (node (node (lf 13221666949) (lf 1008922877850550356) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1080963973643681844) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 12818186282) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 1044916484390223892) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361882121) (lf 7896134284241535614992) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279021593) (lf 963883575726948416) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520916) (lf 1044940129259290680) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3350935) (lf 134148203708464) (lf 3350935) (lf 3350935))) (node (node (lf 12550643867) (lf 1008919572671741976) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 9150566962934502342742) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803241) (lf 1098993765584724050) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 945870276460675132) (lf 3408193) (lf 3408193))) (node (node (lf 417827) (lf 9298167905236374257692) (lf 417827) (lf 417827)) (node (lf 131956429430990) (lf 108858027065356) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727597867093) (lf 882796790993436684) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 1116971880478343184) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864371) (lf 14362001460) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 14965768240) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 909818389160394790) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570453523) (lf 9150666003643397701648) (lf 5570453523) (lf 5570453523)) (node (lf 137451705688218) (lf 119860592590926) (lf 137451705688218) (lf 137451705688218)) (node (lf 106390194929471084095471648) (lf 120952655151164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195157) (lf 1044956066809086000) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 92369446043676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1053955576127045770) (lf 122604673400840) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2072811) (lf 666607514862911496) (lf 2072811) (lf 2072811)) (node (lf 3162443) (lf 9003056057440805912656) (lf 3162443) (lf 3162443))) (node (node (lf 1035927981531660455) (lf 1134999473396121640) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 133605361361107) (lf 860278798225293332) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 990893079265738764) (lf 2023543) (lf 2023543)) (lf 107212047908880))) (node (node (node (lf 92368641532036) (lf 8043564121643404345360) (lf 92368641532036) (lf 92368641532036)) (node (lf 93696104730989123407855638) (lf 1116992771199598646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1004403883919212594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 8560172046994641551398) (lf 2056415) (lf 2056415))) (node (node (lf 83418980840616371656237074) (lf 11677319192) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516143) (lf 123159932829786) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1044942872669577284) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 9003001997752602951730) (lf 3211559) (lf 3211559))) (node (node (lf 1319067) (lf 837755296893321244) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465414) (lf 1004411577682149384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855513644349823500462) (lf 801715503818473480) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211609)) (node (node (lf 11342766217) (lf 95661807009838) (lf 11342766217) (lf 11342766217)) (node (lf 64327135158293) (lf 945837291984273428) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 1098992666072973324) (lf 66528306077753) (lf 66528306077753)) (lf 117660831105048))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (node (lf 15637881001) (lf 819750793988456494) (lf 15637881001) (lf 15637881001)) (node (lf 5704818709) (lf 1044957719029415956) (lf 5704818709) (lf 5704818709)) (node (lf 136905775554793) (lf 9002758786880050085908) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624270987) (lf 9664102416) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 891817741525762098) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 9003056034351061729318) (lf 1958111) (lf 1958111))) (node (node (lf 117108525670533) (lf 4295393304) (lf 117108525670533) (lf 117108525670533)) (node (lf 96718788228421268288241712) (lf 136354475212896) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 1004413780866187334) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 936849882932019256) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 10469507100) (lf 1269911) (lf 1269911)) (node (lf 114912858300559) (lf 1004423672310235144) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323012656) (lf 936823494652854280) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3277149))) (node (node (node (lf 1089541) (lf 136352529055808) (lf 1089541) (lf 1089541)) (node (lf 62125695688745) (lf 9150512897748741242926) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098995421161226388) (lf 1004411579695415334) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255332443) (lf 7453313349478921994260) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222795) (lf 1116971880478670864) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 8855419042361449857082) (lf 66524279136297) (lf 66524279136297)) (node (lf 105181121531399715726983196) (lf 891817741928415288) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050849) (lf 945857082320945200) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429905047) (lf 138546787123224) (lf 14429905047) (lf 14429905047)) (node (lf 116561454579844) (lf 9150593980134220103758) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266164902) (lf 1098989367538212938) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 9002956965054864048184) (lf 3506487) (lf 3506487))) (node (node (lf 4362346521) (lf 7896134290838605381660) (lf 4362346521) (lf 4362346521)) (node (lf 53331750412305) (lf 105015306240012) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 7674755336560062316552) (lf 16577896691) (lf 16577896691)) (lf 3260777))) (node (node (node (lf 2617368583) (lf 1135024766928781398) (lf 2617368583) (lf 2617368583)) (node (lf 102816619585683) (lf 1008908577555300404) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967255) (lf 107758515421226) (lf 8120967255) (lf 8120967255)) (node (lf 14020102025499227619388) (lf 9002893894868871446548) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 114908697059465) (lf 7896161305839299887120) (lf 114908697059465) (lf 114908697059465)) (node (lf 136351858475176) (lf 1117009263874179136) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 1099000916973879352) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1044942872669356080) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 981902372551442456) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 9298239994716249522262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880488) (lf 1098999263142862940) (lf 136355549880488) (lf 136355549880488)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821))) (node (node (lf 88859811084653856798556166) (lf 92363272126504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429430928) (lf 114355585286156) (lf 131956429430928) (lf 131956429430928)) (node (lf 112434676557187077582389300) (lf 4026925068) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 7600761199080276983824) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64325524332597) (lf 16912449588) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 111063492804656) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 1098969576328527910) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 981870486713761816) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 117661971955796) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 891820491177246788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375389) (lf 7674674294856513683506) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084564) (lf 95667980976156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436432397) (lf 105012487602184) (lf 5436432397) (lf 5436432397)) (node (lf 7584210991) (lf 747672308155727880) (lf 7584210991) (lf 7584210991)) (lf 3408207)) (node (node (lf 31339370061863) (lf 123156577386536) (lf 31339370061863) (lf 31339370061863)) (node (lf 8043744303020015894674) (lf 860288693830090772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 115454224334860) (lf 16712130791) (lf 16712130791)) (lf 1135014318145765392)))) (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (node (lf 10994736874783047434250) (lf 11677466670) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206611) (lf 105014500868134) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 81367887380500) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140957189) (lf 1008885487811067920) (lf 1140957189) (lf 1140957189)) (node (lf 9076653869361651925158) (lf 12482773050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 936853737799548978) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 107756703416362) (lf 2105473) (lf 2105473))) (node (node (lf 116558232961156) (lf 131948911951896) (lf 116558232961156) (lf 116558232961156)) (node (lf 565315) (lf 138555109113976) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 7674728341350577111096) (lf 3178801) (lf 3178801))) (node (node (lf 1237135) (lf 1080949679992602652) (lf 1237135) (lf 1237135)) (node (lf 113813078204559) (lf 1099000913752653832) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 8560090965708674318344) (lf 132507192074449) (lf 132507192074449)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 14362894422) (lf 1409392645) (lf 1409392645)) (node (lf 35737416572945) (lf 9150548926545760272430) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839052823) (lf 1004418176765280294) (lf 5839052823) (lf 5839052823)) (node (lf 16980599019) (lf 8560117993903508357140) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 117657408552976) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 14227767360) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766869) (lf 909828286174543928) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 107756703416368) (lf 3162371) (lf 3162371))) (node (node (lf 3825410057) (lf 14630469656) (lf 3825410057) (lf 3825410057)) (node (lf 12027736550504854511682) (lf 8265105231896812109908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282160193960349040680) (lf 1044949469739343952) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309881) (lf 990899676335603772) (lf 3309881) (lf 3309881))) (node (node (lf 6510092321) (lf 8265096193911231774748) (lf 6510092321) (lf 6510092321)) (node (lf 7583965201) (lf 101161445556236) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 9003056017858387312648) (lf 16577880275) (lf 16577880275)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 1135030264486920288) (lf 9597689991) (lf 9597689991)) (node (lf 102266796662930) (lf 116553870213172) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510256153) (lf 127556167467050) (lf 6510256153) (lf 6510256153)) (node (lf 14020102025498824769596) (lf 8117513229723985657876) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 114358941237384) (lf 8043744265628499492880) (lf 114358941237384) (lf 114358941237384)) (node (lf 33539064487979) (lf 1135024762163740736) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 108864469516348) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 990902974870536240) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 1008926169741606936) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302214667) (lf 9150666047623862812768) (lf 5302214667) (lf 5302214667)) (node (lf 1958123) (lf 747672307484426248) (lf 1958123) (lf 1958123)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))) (node (node (lf 127005338443943) (lf 819747495453573160) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020456222141603906) (lf 120952655151116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576213) (lf 120952453464076) (lf 139104664576213) (lf 139104664576213)) (lf 3383707))) (node (node (node (lf 9740061028098951421956) (lf 7822176171160722800656) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 93091568025198314593337364) (lf 1135023662652096564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733373595) (lf 120959097602096) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 7305739406784581795878) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 819747494782369816) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311925) (lf 136353669906516) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 1004413780731969604) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 1044932977064640562) (lf 3522845) (lf 3522845))) (node (node (lf 120957017759892) (lf 85766202359836) (lf 120957017759892) (lf 120957017759892)) (node (lf 6241787973) (lf 860288693024784392) (lf 6241787973) (lf 6241787973)) (node (lf 16175194319) (lf 7453232278088559411208) (lf 16175194319) (lf 16175194319)) (lf 3211601)) (node (node (lf 57728185999399) (lf 9298086847040151207976) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 882810540257738772) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 936856480001851404) (lf 16577880247) (lf 16577880247)) (lf 107214597963800)))) (node (node (node (node (lf 1138821) (lf 107214598045750) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 113261375242286) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 1004400584578973734) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812360888) (lf 1044916484390125588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301739535) (lf 100065222246416) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1044957721042681906) (lf 6510321749) (lf 6510321749)) (node (lf 8658067521) (lf 97860561813552) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691192343) (lf 1080963973643681816) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 9150539936938691559502) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1099000917913403462) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 9002893914660080746552) (lf 3162419) (lf 3162419))) (node (node (lf 1826959) (lf 116558702215196) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125297806) (lf 105014500835340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314385) (lf 7674674271766769500168) (lf 141303419314385) (lf 141303419314385)) (lf 3539297))) (node (node (node (lf 1122437) (lf 1008919579315667022) (lf 1122437) (lf 1122437)) (node (lf 11215908654132681310224) (lf 100059853537332) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568553951430) (lf 1098983323579875366) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 909808493555843092) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175854089) (lf 136349106503696) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953443865) (lf 16107044928) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890928797) (lf 945860937456959544) (lf 123709890928797) (lf 123709890928797)) (node (lf 3285391) (lf 115454224334896) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 16912449560) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 9150593983432754987092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 1004423677276291154) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277117) (lf 945866977925742652) (lf 3277117) (lf 3277117))) (node (node (lf 123156108116112) (lf 8265123215508996046876) (lf 123156108116112) (lf 123156108116112)) (node (lf 123709085573265) (lf 107764957872140) (lf 123709085573265) (lf 123709085573265)) (node (lf 16309182643) (lf 1098959680723648524) (lf 16309182643) (lf 16309182643)) (lf 3178869))) (node (node (node (lf 11208351879) (lf 79169132363792) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322962) (lf 136347495432244) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1549291054145634328) (lf 122607492284464) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224719069) (lf 828753594659766310) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1204243) (lf 8265123208911926280208) (lf 1204243) (lf 1204243)) (node (lf 104466155454618) (lf 1117024657037197376) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827023) (lf 114362027737148) (lf 1827023) (lf 1827023)) (node (lf 3490065) (lf 1044949469739221040) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 1117015860944044056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410416439435) (lf 12818571324) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 882780298318807048) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 9003002007648207601732) (lf 3260743) (lf 3260743))) (node (node (lf 100617059360903) (lf 11274813480) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953392339) (lf 127558314950668) (lf 120410953392339) (lf 120410953392339)) (node (lf 136355885498580) (lf 882806686598234124) (lf 136355885498580) (lf 136355885498580)) (lf 107212047810576))) (node (node (node (lf 79174032212100) (lf 783705504295010320) (lf 79174032212100) (lf 79174032212100)) (node (lf 65424767508519) (lf 12214337590) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407790235) (lf 134148203995184) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 1044926379994873894) (lf 2105535) (lf 2105535))) (node (node (lf 46732801155093) (lf 1134999473395925016) (lf 46732801155093) (lf 46732801155093)) (node (lf 532543) (lf 131955757547606) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 990899676537126980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9002902918560800620594) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 1080949679992504348) (lf 221199) (lf 221199)) (node (lf 12249052440094292082700) (lf 882810539452432392) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040911055) (lf 9002758780282980319240) (lf 16040911055) (lf 16040911055)) (lf 3277139)) (node (node (lf 57727649128457) (lf 9298167911833444024360) (lf 57727649128457) (lf 57727649128457)) (node (lf 5704933397) (lf 909808494965243924) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 945866977925742604) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1597464)))) (node (node (node (node (lf 1204359) (lf 963877535123947578) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 122606687060006) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410180968632) (lf 9002812830075578630164) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9731956875) (lf 9664200720) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558569) (lf 131953878499386) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 105015708975160) (lf 8389369941) (lf 8389369941)) (node (lf 8657969217) (lf 882806686598234160) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 524312) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 990902975072010314) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 7748569360841078079544) (lf 3424565) (lf 3424565))) (node (node (lf 2214830097) (lf 131951865233436) (lf 2214830097) (lf 2214830097)) (node (lf 6510223439) (lf 14965620748) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 1044909887320457224) (lf 7852679219) (lf 7852679219)) (lf 3309923))) (node (node (node (lf 1613957) (lf 1117009268907638868) (lf 1613957) (lf 1613957)) (node (lf 32439284441139) (lf 1116992771199516724) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 105015708942378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 1098959680723976212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26940249612301) (lf 8043708236831480463376) (lf 26940249612301) (lf 26940249612301)) (node (lf 94300641405253634983526424) (lf 981897974504865856) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1008927827197329564) (lf 1044936275599810616) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178761) (lf 891820483057057840) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 1117005965339246616) (lf 14698127515) (lf 14698127515)) (node (lf 127008023044231) (lf 8855446079352376918102) (lf 127008023044231) (lf 127008023044231)) (node (lf 136355549880550) (lf 1099000918718709842) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440961) (lf 990906273405468732) (lf 3440961) (lf 3440961))) (node (node (lf 1384581) (lf 9150666010240467468316) (lf 1384581) (lf 1384581)) (node (lf 123159329751184) (lf 122608834625548) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727597867061) (lf 936839987327189004) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 702640710196887568) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834773) (lf 14630469684) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 107764957872176) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 936839987327270950) (lf 1056891) (lf 1056891))) (node (node (lf 10134659219) (lf 756690501989793816) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 123159127523406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474257) (lf 127556167467068) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 1098999263142838320) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 8264898035527627112476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173196812426) (lf 666607518017028104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2072817) (lf 6789068426640514777096) (lf 2072817) (lf 2072817)) (lf 3244363)) (node (node (lf 1035923583082487942) (lf 113260972589096) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410819158163) (lf 105013292957716) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 1044936275599491084) (lf 8121147479) (lf 8121147479)) (lf 13087408144))) (node (node (node (lf 1138699) (lf 9150368766067990708240) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 116560447045686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 122607492366386) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 7674755353052736733222) (lf 2056383) (lf 2056383))) (node (node (lf 83418980840614172431630340) (lf 963865983540641816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564859) (lf 131956025983066) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1044957722250641476) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 9003056040948131495986) (lf 3227943) (lf 3227943))) (node (node (lf 1319063) (lf 102265050841116) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929465358) (lf 909801897895477256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 828737101985349640) (lf 1974385) (lf 1974385)) (lf 3277145)) (node (node (lf 15637749927) (lf 11677368366) (lf 15637749927) (lf 15637749927)) (node (lf 6241820741) (lf 990873288258060308) (lf 6241820741) (lf 6241820741)) (node (lf 8121131065) (lf 1098993765584617484) (lf 8121131065) (lf 8121131065)) (lf 119859854393368))))) (node (node (node (node (node (lf 286725) (lf 963877533110681628) (lf 286725) (lf 286725)) (node (lf 15637749897) (lf 8855256906177794457646) (lf 15637749897) (lf 15637749897)) (node (lf 7852433429) (lf 1098983322371915796) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 81367887331348) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624369291) (lf 954842291477315600) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 9150539923744552026166) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1004411580500721714) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 114354578391082) (lf 1958079) (lf 1958079))) (node (node (lf 85771907383428) (lf 426008) (lf 85771907383428) (lf 85771907383428)) (node (lf 96718788228421268288241696) (lf 138553498501216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 945864779774967878) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 1044936275599523896) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 954848888547180572) (lf 1269903) (lf 1269903)) (node (lf 131405666967751) (lf 1044940126038065160) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 990866690986606600) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3318163))) (node (node (node (lf 872488965) (lf 13826023502) (lf 872488965) (lf 872488965)) (node (lf 35737416622097) (lf 8855392014166615818286) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653250196) (lf 909818390569893926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8255266875) (lf 7674674278363839266836) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706443) (lf 1134986279256588304) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 9298167921729048674362) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890978005) (lf 891813887665029176) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018097) (lf 990893079265738800) (lf 17249018097) (lf 17249018097))) (node (node (lf 31337759285257) (lf 13825064984) (lf 31337759285257) (lf 31337759285257)) (node (lf 116561454579844) (lf 9150666037728258162766) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 1099000918181838922) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 891820483057057852) (lf 3522871) (lf 3522871))) (node (node (lf 6509830169) (lf 8043708243428550230044) (lf 6509830169) (lf 6509830169)) (node (lf 62127843434513) (lf 97862910623756) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 8560199052099731406856) (lf 16846332147) (lf 16846332147)) (lf 3309929))) (node (node (node (lf 2617434119) (lf 1008926176385433690) (lf 2617434119) (lf 2617434119)) (node (lf 133603213631667) (lf 1080966172666970164) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510272537) (lf 122608700391466) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658288700) (lf 9002902902068126203924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114909770817673) (lf 8265096187314162008080) (lf 114909770817673) (lf 114909770817673)) (node (lf 136351858475176) (lf 1135023662652096576) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 107764957872188) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1098986069003108400) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 1008923970718318616) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 9150593986731289870426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1099000919389798492) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 7674755369545411149892) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120682653817520134) (lf 11274715176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 122609505796108) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 107756703318028) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3506557))) (node (node (node (lf 9739988966106397196292) (lf 9297861653864642740240) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325255864341) (lf 963883575726948404) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 111057050353712) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 9002812839971183280166) (lf 1007711) (lf 1007711))) (node (node (lf 14161207443) (lf 1008892084880637976) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 119860995244116) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005126304) (lf 891820484734795844) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391773) (lf 9002839868166017318962) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 9150368772665060474908) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6241738821) (lf 105012487651336) (lf 6241738821) (lf 6241738821)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119)) (lf 3440975)) (node (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929188018558074372242) (lf 828743701672427540) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 120952453562380) (lf 16712130775) (lf 16712130775)) (lf 107212852920344)))) (node (node (node (node (lf 155659) (lf 1008913530592428078) (lf 155659) (lf 155659)) (node (lf 10994736881380117200906) (lf 954858784151830574) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330785941) (lf 105014500917286) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641238713) (lf 882786895388868628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946296333) (lf 1080943082922737680) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651925142) (lf 1008908577555349562) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 936846585403932722) (lf 8389369947) (lf 8389369947)) (node (lf 8658067577) (lf 936856480001851434) (lf 8658067577) (lf 8658067577))) (node (node (lf 954848892909928580) (lf 136347495333912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 581699) (lf 7896161339924160348238) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1044943978019749958) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 7748515317645549535288) (lf 3244337) (lf 3244337))) (node (node (lf 1564823) (lf 1116978477548437532) (lf 1564823) (lf 1564823)) (node (lf 131405532684431) (lf 105013292728332) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952553) (lf 9002812823478508863496) (lf 17248952553) (lf 17248952553)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 14631329882) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446953) (lf 9150593962542034059310) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164807) (lf 990896932522786854) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 9002839851673342902292) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638497305) (lf 14362001472) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733455517) (lf 936853738202202168) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 108856349261872) (lf 3187075) (lf 3187075))) (node (node (lf 84626873552489231146975240) (lf 15033171992) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12027664488512300269574) (lf 8855401042256591503444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 1098992671106433104) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 1098986069003108412) (lf 3359035) (lf 3359035))) (node (node (lf 10805813393) (lf 9298113862040845713436) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192721) (lf 122607894986764) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 81367081844748) (lf 16577880243) (lf 16577880243)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 1135043458626453624) (lf 10134560903) (lf 10134560903)) (node (lf 133053390700723) (lf 117653516058676) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120868889) (lf 134148203995178) (lf 8120868889) (lf 8120868889)) (node (lf 16980599029) (lf 9002956945263654748180) (lf 16980599029) (lf 16980599029))) (node (node (lf 114359947894926) (lf 8265105194513416765456) (lf 114359947894926) (lf 114359947894926)) (node (lf 33539064422427) (lf 1135026961187029056) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 122608834625596) (lf 1843423) (lf 1843423)) (node (lf 3260685) (lf 1044946171204288560) (lf 3260685) (lf 3260685))) (node (node (lf 51129237020685) (lf 1117012562409111576) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081278475) (lf 122604673818632) (lf 50033081278475) (lf 50033081278475)) (node (lf 2056427) (lf 74770012012552) (lf 2056427) (lf 2056427)) (node (lf 3162439) (lf 9002947964452679057476) (lf 3162439) (lf 3162439))) (node (node (lf 100616656707719) (lf 100066832859176) (lf 100616656707719) (lf 100616656707719)) (node (lf 102157552558725185994768402) (lf 122610311200780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 127550328537100) (lf 139104933028053) (lf 139104933028053)) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 783705503489703952) (lf 92918464454791) (lf 92918464454791)) (node (lf 11363716799950966136852) (lf 1008923970718318644) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003542139035) (lf 120952655151152) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 7674674288259443916838) (lf 2105591) (lf 2105591))) (node (node (lf 1220629) (lf 92363272028184) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 138552693194836) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 936856481008582724) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 1098976173398392882) (lf 3359007) (lf 3359007))) (node (node (lf 270363) (lf 10469408796) (lf 270363) (lf 270363)) (node (lf 5436383245) (lf 1004403881100640264) (lf 5436383245) (lf 5436383245)) (node (lf 16175194287) (lf 7674593206973476683784) (lf 16175194287) (lf 16175194287)) (lf 3342673)) (node (node (lf 57727112241161) (lf 8855392010868080934952) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241820755) (lf 882786897200971796) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 990899676335603724) (lf 16577781975) (lf 16577781975)) (lf 107214866432024)))) (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (node (lf 104465350049934) (lf 116559910174766) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206597) (lf 860288695038050342) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 1098959680723877908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301723147) (lf 8855256889685120040976) (lf 5301723147) (lf 5301723147)) (node (lf 35737953558581) (lf 117660227125306) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1098976173398417458) (lf 8389402717) (lf 8389402717)) (node (lf 8658034785) (lf 936846584397054000) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838675991) (lf 1116992771199516696) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 8043744299713359953998) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 936859779543466058) (lf 15638257863) (lf 15638257863)) (node (lf 3326259) (lf 7674755362948341383224) (lf 3326259) (lf 3326259))) (node (node (lf 8191210140627507527822) (lf 117658213859356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125265038) (lf 91265840758796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 8560117987306438590472) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 1117005970372755534) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795094032) (lf 12214255668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 999917328870719638) (lf 1098969576328912934) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 936830091722719252) (lf 16846250203) (lf 16846250203))) (node (node (lf 44533509398543) (lf 138548129792016) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524816023593) (lf 16643981376) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218653) (lf 945857083193573432) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 120952453562416) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 963883575726948376) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 9298167936022699835476) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 1044950569250971730) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 990902974870536252) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 9298140883638609985564) (lf 319523) (lf 319523)) (node (lf 132505178595473) (lf 107758515421196) (lf 132505178595473) (lf 132505178595473)) (node (lf 9224480056519836713138) (lf 91262686642188) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 9663873040) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286643) (lf 13825065012) (lf 33538930286643) (lf 33538930286643)) (node (lf 12691900407449786155032) (lf 105015708942384) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 17249050845) (lf 91263492030502) (lf 17249050845) (lf 17249050845))) (node (node (lf 3422724115) (lf 9298140877041540218896) (lf 3422724115) (lf 3422724115)) (node (lf 137451705688242) (lf 116562057658446) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 114355585286204) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1098992666072973360) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280084) (lf 1135030259721961496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212802) (lf 122609640030271) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980517099) (lf 936823494652559368) (lf 16980517099) (lf 16980517099)) (node (lf 3293511) (lf 8117504252211544850506) (lf 3293511) (lf 3293511))) (node (node (lf 127005875364007) (lf 954855485616947240) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092925651) (lf 134148203995148) (lf 133605092925651) (lf 133605092925651)) (node (lf 138554908754132) (lf 909828284765110284) (lf 138554908754132) (lf 138554908754132)) (lf 819734300642795536))) (node (node (node (lf 92368171745412) (lf 95667175669776) (lf 92368171745412) (lf 92368171745412)) (node (lf 93694038668630720082395158) (lf 954863182198341686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 134155384815664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 7453367402570055188518) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 95661001654296) (lf 46732801187861) (lf 46732801187861)) (node (lf 516155) (lf 136353804124246) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1004423676336767044) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 1134992876326256668) (lf 778267) (lf 778267)) (node (lf 1695823) (lf 882780300131205128) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 74770012258312) (lf 16040911023) (lf 16040911023)) (lf 3342675)) (node (node (lf 57728185999369) (lf 819750793317351470) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 1004413777510744084) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 990902974870536204) (lf 2039929) (lf 2039929)) (lf 113262784528408)))) (node (node (node (node (lf 1204363) (lf 1008913531397734458) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 131953073193006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 882810541465698342) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056315) (lf 828743699323617300) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 954842291477413904) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 136351925076026) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 122607895019576) (lf 6241820701) (lf 6241820701)) (node (lf 8657838145) (lf 891813885987192880) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 117653516058648) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 9298122896727891165262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1004423676739420234) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 8117504242315940200504) (lf 3359031) (lf 3359031))) (node (node (lf 4362346525) (lf 136349911810076) (lf 4362346525) (lf 4362346525)) (node (lf 7583965263) (lf 12818186252) (lf 7583965263) (lf 7583965263)) (node (lf 7986896979) (lf 1098953083654209544) (lf 7986896979) (lf 7986896979)) (lf 3342691))) (node (node (node (lf 1105927) (lf 981902379597906006) (lf 1105927) (lf 1105927)) (node (lf 63225878437907) (lf 102258876825652) (lf 63225878437907) (lf 63225878437907)) (node (lf 6510272597) (lf 12818284586) (lf 6510272597) (lf 6510272597)) (node (lf 2072701) (lf 7674728321559367811092) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398541) (lf 8265069165716397735952) (lf 44533509398541) (lf 44533509398541)) (node (lf 136901614297257) (lf 1117005965339246656) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520860) (lf 1044957721445335096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 909834881834975280) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 1135020364117164056) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 9150593984532266614870) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465768) (lf 1044956072647655516) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506497) (lf 1044949469739221052) (lf 3506497) (lf 3506497))) (node (node (lf 1376388) (lf 783718697629237288) (lf 1376388) (lf 1376388)) (node (lf 131955422773392) (lf 111063492804620) (lf 131955422773392) (lf 131955422773392)) (node (lf 66528305913909) (lf 1044926379994693644) (lf 66528305913909) (lf 66528305913909)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 6862891436130552741904) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299827) (lf 15033172020) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961290) (lf 107758515421232) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 945847186716229670) (lf 1056887) (lf 1056887))) (node (node (lf 10403094675) (lf 85766202163224) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 131955220676686) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890896033) (lf 127550328922172) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293461) (lf 1099005860212703280) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230805) (lf 9297915703657241051164) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058124478159274122) (lf 1004384089891045384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913400042) (lf 666607515668217864) (lf 16913400042) (lf 16913400042)) (lf 3342667)) (node (node (lf 1035927981128999046) (lf 116559507521576) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361377491) (lf 122605479002132) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 1098979471933243404) (lf 8121147447) (lf 8121147447)) (lf 927848735286345744))) (node (node (node (lf 2885787659) (lf 819734300642934800) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730988573316399126) (lf 117659958689846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 882810542271004722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 8560226090190170095654) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840616371454885892) (lf 1008901980485435416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564855) (lf 136354072559706) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1098986074036666436) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 882806686598266936) (lf 3260711) (lf 3260711))) (node (node (lf 1319055) (lf 8264979100320919928860) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929432590) (lf 936823495659749384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 74770817613832) (lf 62129454063665) (lf 62129454063665)) (lf 3342681)) (node (node (lf 101716168335497) (lf 954858784151732270) (lf 101716168335497) (lf 101716168335497)) (node (lf 7852499029) (lf 1004423673115541524) (lf 7852499029) (lf 7852499029)) (node (lf 8658034793) (lf 747678905225494548) (lf 8658034793) (lf 8658034793)) (lf 123158389325848))))) (node (node (node (node (node (lf 548869) (lf 1008913529384468508) (lf 548869) (lf 548869)) (node (lf 1044936279962468488) (lf 837765192497971246) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 1098959680724262932) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456441) (lf 1098959680723828756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 111061010333835) (lf 963849490866274320) (lf 111061010333835) (lf 111061010333835)) (node (lf 135801968418983) (lf 8265105215404137693238) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869909) (lf 909824987639660594) (lf 6241869909) (lf 6241869909)) (node (lf 1827007) (lf 1098976173398310954) (lf 1827007) (lf 1827007))) (node (node (lf 954848892909928580) (lf 119852807651352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96718788228421268288176160) (lf 136355548954736) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564549) (lf 1004418178912763974) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 1098979471933276216) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 981870486714056732) (lf 1564827) (lf 1564827)) (node (lf 114912858267791) (lf 1044957718224109576) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194345) (lf 1044909887320358920) (lf 16175194345) (lf 16175194345)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446959) (lf 9150539919346505515054) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 7748461254658811691028) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 113259361976336) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542185) (lf 9150666026733141884986) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218715) (lf 1004411580903374904) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018081) (lf 1044936275599491120) (lf 17249018081) (lf 17249018081))) (node (node (lf 1677893641) (lf 14227767320) (lf 1677893641) (lf 1677893641)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 945870277333106768) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178809) (lf 936856480001851452) (lf 3178809) (lf 3178809))) (node (node (lf 4362346513) (lf 8855364982673246896156) (lf 4362346513) (lf 4362346513)) (node (lf 7584096337) (lf 122607492284428) (lf 7584096337) (lf 7584096337)) (node (lf 16443662547) (lf 9002947931467330224136) (lf 16443662547) (lf 16443662547)) (lf 3342697))) (node (node (node (lf 4764917767) (lf 1117012567442522202) (lf 4764917767) (lf 4764917767)) (node (lf 133602945163411) (lf 1135009369000722484) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120885273) (lf 108864469516330) (lf 8120885273) (lf 8120885273)) (node (lf 14020102025499227422780) (lf 9002920916466635718676) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 87970662170760) (lf 8855391997673941401616) (lf 87970662170760) (lf 87970662170760)) (node (lf 16644513960) (lf 1008923970718318656) (lf 16644513960) (lf 16644513960)) (node (lf 778331) (lf 107758515421244) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 936857579513495600) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1080981565829988376) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1099005865245966440) (lf 7449960491) (lf 7449960491)) (node (lf 3260741) (lf 8117477227315245695044) (lf 3260741) (lf 3260741))) (node (node (lf 100617059377319) (lf 1008898681950601256) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834460741651) (lf 115455096930316) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028083) (lf 111055640854540) (lf 139104933028083) (lf 139104933028083)) (lf 3539325))) (node (node (node (lf 9740061023700435124228) (lf 756683905725431824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325524299797) (lf 981897974504865844) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 114362027737136) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 828753594928267302) (lf 974959) (lf 974959))) (node (node (lf 12013756563) (lf 1134992876326060056) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 123159530176596) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564843680) (lf 1004411581708681284) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440925) (lf 882803388063383602) (lf 3440925) (lf 3440925))) (node (node (lf 120957017759898) (lf 9297942725255005323292) (lf 120957017759898) (lf 120957017759898)) (node (lf 5033730061) (lf 860285394489851912) (lf 5033730061) (lf 5033730061)) (node (lf 16175194347) (lf 747672308961034248) (lf 16175194347) (lf 16175194347)) (lf 3490127)) (node (node (lf 57727649128487) (lf 136350717116456) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206032956583854226) (lf 1004403881905946644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 134148203708428) (lf 16712130743) (lf 16712130743)) (lf 107214061027352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831105076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1116988373153087534) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 122606686961702) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956185273) (lf 936830091722620948) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9887580933094851559428) (lf 1134986279256490000) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 1080966172667019322) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1004418177570586674) (lf 6241869853) (lf 6241869853)) (node (lf 8658067569) (lf 1098992666072973354) (lf 8658067569) (lf 8658067569))) (node (node (lf 116558702747780) (lf 100059853537304) (lf 116558702747780) (lf 116558702747780)) (node (lf 614467) (lf 8043735292514105196622) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1044957722384859206) (lf 6912794663) (lf 6912794663)) (node (lf 3309873) (lf 8117450199120411656248) (lf 3309873) (lf 3309873))) (node (node (lf 1826967) (lf 1134992876326354972) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125297862) (lf 81370235961356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175145169) (lf 828737102253850632) (lf 16175145169) (lf 16175145169)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 62125695639569) (lf 9150666020136072118318) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 1004423674323501094) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 882786895388966932) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 14630469696) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766813) (lf 936849883938816056) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 111055640952880) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 16107044888) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 9150548947436481200212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 1098992666073096272) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440955) (lf 909835981346619452) (lf 3440955) (lf 3440955))) (node (node (lf 15100813469) (lf 8043744272225569259548) (lf 15100813469) (lf 15100813469)) (node (lf 12396716473473078771728) (lf 12818284556) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315731) (lf 828743699054886924) (lf 16846315731) (lf 16846315731)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 79168327057424) (lf 11208302727) (lf 11208302727)) (node (lf 133053122240658) (lf 123151745286196) (lf 133053122240658) (lf 133053122240658)) (node (lf 8120967193) (lf 134155384815658) (lf 8120967193) (lf 8120967193)) (node (lf 16980599005) (lf 9003001981259928535060) (lf 16980599005) (lf 16980599005))) (node (node (lf 936836693155233928) (lf 9150548910053085855760) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550665754) (lf 1117015860944044096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 111057050353724) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 945870276460675120) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 1135026961187029016) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233317385788735498) (lf 105013293342740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925323) (lf 828737101985054728) (lf 1925323) (lf 1925323)) (node (lf 3211591) (lf 8117513256112264724548) (lf 3211591) (lf 3211591))) (node (node (lf 127005875314855) (lf 9150404808059149271080) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438002440724053245970) (lf 127556167467020) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 1098976173398310924) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 6715398548333900709904) (lf 92918464454789) (lf 92918464454789)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 127556167467056) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 8560118003799113007142) (lf 2105583) (lf 2105583))) (node (node (lf 29139004497941) (lf 11274616856) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570810909) (lf 119861129461846) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 7674728338052042227762) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 954848888547082268) (lf 778273) (lf 778273)) (node (lf 6241787917) (lf 105012487749640) (lf 6241787917) (lf 6241787917)) (node (lf 16040943823) (lf 8117315064743311228936) (lf 16040943823) (lf 16040943823)) (lf 3162451)) (node (node (lf 31339370061833) (lf 9298122875837170237480) (lf 31339370061833) (lf 31339370061833)) (node (lf 5704933445) (lf 1004410478975811604) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 909835981346619404) (lf 16577781943) (lf 16577781943)) (lf 13086752792)))) (node (node (node (node (lf 1597573) (lf 1008913531129298998) (lf 1597573) (lf 1597573)) (node (lf 130854635823270) (lf 117659421818926) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510330671253) (lf 1004403883113906214) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 6789203541226405904404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301723143) (lf 9150404794865009737744) (lf 5301723143) (lf 5301723143)) (node (lf 31339772813337) (lf 119859250413626) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 1098976173398679602) (lf 6510321693) (lf 6510321693)) (node (lf 8658034753) (lf 1098976173398310960) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838659603) (lf 12482723864) (lf 5838659603) (lf 5838659603)) (node (lf 1663171) (lf 8265105228598277226574) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1004417079669555274) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 8117477220718175928376) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 122606686879756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 882780298319200264) (lf 1990771) (lf 1990771)) (lf 3228003))) (node (node (node (lf 1220741) (lf 963886881576763476) (lf 1220741) (lf 1220741)) (node (lf 11216124835161333628944) (lf 954863182198259764) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1108007568553951382) (lf 1099000915765919782) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 990873288056471572) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175837705) (lf 7822347307946563190800) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023577) (lf 16912449600) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 990893079467360312) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326211) (lf 127550328635440) (lf 3326211) (lf 3326211))) (node (node (lf 10537361547) (lf 981897974504865816) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 8265123247394833252438) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915945) (lf 1044957723190165586) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375425) (lf 1098989367538040892) (lf 3375425) (lf 3375425))) (node (node (lf 352291) (lf 9150593952646429409308) (lf 352291) (lf 352291)) (node (lf 132506252353681) (lf 122608700391436) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 828753594659684364) (lf 2007157) (lf 2007157)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 1008885487810838544) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 14227767348) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248285167640) (lf 12818284592) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980549853) (lf 882796790993518630) (lf 16980549853) (lf 16980549853))) (node (node (lf 5570207763) (lf 9150593946049359642640) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998078618) (lf 117661569302606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321745) (lf 122609640030268) (lf 6510321745) (lf 6510321745)) (node (lf 3178773) (lf 1044950569250865200) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280076) (lf 1117024657037197336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982089117834) (lf 74773166129160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974507) (lf 1044909887320064008) (lf 1974507) (lf 1974507)) (node (lf 3342663) (lf 9002956974950468698186) (lf 3342663) (lf 3342663))) (node (node (lf 819750800968704134) (lf 1116985074618204200) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211795902611) (lf 134155384815628) (lf 118211795902611) (lf 118211795902611)) (node (lf 138555110105300) (lf 936849882931986444) (lf 138555110105300) (lf 138555110105300)) (lf 79169132453904))) (node (node (node (lf 92368641532038) (lf 7822203192758487072784) (lf 92368641532038) (lf 92368641532038)) (node (lf 93696104730989123407855654) (lf 1080963973643763766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 860288695843356722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 7674728331454972461094) (lf 2056431) (lf 2056431))) (node (node (lf 83418980732527781374738436) (lf 95661806960664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516151) (lf 138552827412566) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1044942878508122180) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 9002947954557074407474) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 100066027552796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028331806791) (lf 1004410478170505224) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 1044909887320309768) (lf 16040714415) (lf 16040714415)) (lf 3178841)) (node (node (lf 12416524455) (lf 837765192095268910) (lf 12416524455) (lf 12416524455)) (node (lf 46734814781461) (lf 936830092729516052) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131113) (lf 990906273405468684) (lf 8121131113) (lf 8121131113)) (lf 116561319460888)))) (node (node (node (node (lf 1597587) (lf 1116999922454822970) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 136351119769646) (lf 35737416622121) (lf 35737416622121)) (node (lf 990909030104334484) (lf 882796792805621798) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 7231952420594004721684) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 963849490866372624) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 882810542673657912) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 909828284765110320) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159239) (lf 123151745286168) (lf 12282159239) (lf 12282159239)) (node (lf 14228693186) (lf 9150566958536455831630) (lf 14228693186) (lf 14228693186)) (node (lf 16577781927) (lf 1044946171204460618) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 8560226100085774745656) (lf 3408183) (lf 3408183))) (node (node (lf 6509830173) (lf 138548935098396) (lf 6509830173) (lf 6509830173)) (node (lf 5436465169) (lf 6375735308) (lf 5436465169) (lf 5436465169)) (node (lf 8255332435) (lf 7674728314962298044424) (lf 8255332435) (lf 8255332435)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 1008923977362178134) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 12482723892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120885333) (lf 14965768234) (lf 8120885333) (lf 8120885333)) (node (lf 68727329235005) (lf 7748515297854340235284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44533509398537) (lf 9150512881256066826256) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416630952) (lf 1008922871206674496) (lf 12416630952) (lf 12416630952)) (node (lf 1135028616763703452) (lf 1098983324787834936) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227913) (lf 936856480001851440) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 963886874261880856) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 9298167937122211463254) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033582760) (lf 1044956066809110620) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522881) (lf 1098992666072973372) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670224) (lf 111057050353676) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329169461) (lf 114354578341900) (lf 68727329169461) (lf 68727329169461)) (lf 3219847))) (node (node (node (lf 1122313) (lf 702640711002193936) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 16107044916) (lf 64324987412501) (lf 64324987412501)) (node (lf 104575551798932480008470554) (lf 122608700391472) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056863) (lf 990883183661023270) (lf 1056863) (lf 1056863))) (node (node (lf 12013707411) (lf 10469212184) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 136353267253326) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942032) (lf 127558314950716) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326229) (lf 828760191998033970) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682645) (lf 783712100559470620) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436432453) (lf 860278797419986952) (lf 5436432453) (lf 5436432453)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999)) (lf 3391821)) (node (node (lf 1035927981531652230) (lf 117659019165736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605092909203) (lf 801722103908155412) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 108856349261836) (lf 7986667575) (lf 7986667575)) (lf 954870333050617872))) (node (node (node (lf 5033271307) (lf 837748699420852240) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 882803389875388466) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 9002947947960004640806) (lf 2023647) (lf 2023647))) (node (node (lf 83418980840616371656237060) (lf 1116988373152940056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564847) (lf 138553095848026) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1098986069003329604) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 891813885987225656) (lf 3309863) (lf 3309863))) (node (node (lf 1564833) (lf 8855274910680699322396) (lf 1564833) (lf 1564833)) (node (lf 114912858300615) (lf 1004418174752014344) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209296) (lf 882780298319101960) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3391835)) (node (node (lf 128104447402121) (lf 1080959575597154350) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241820693) (lf 1044940126843371540) (lf 6241820693) (lf 6241820693)) (node (lf 70926621024313) (lf 747678906030800916) (lf 70926621024313) (lf 70926621024313)) (lf 136352529055768))))))
set_option maxRecDepth 524288 in
private def p25912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf21e8c31107a1392e2018e4aa037133c814501785f6406a191c31306450426267810880e307e4038500f85f6403a7f1c319202d3f162908fc49f9b15247f14fb78b663f327d8c1af1f613e5617a8fb68d7b0c3435e432186260c821ecc4cf07b1043e17f810e9f030bec7ca44af895e3e0210bc2ff042d0e5e269839688eb133c23a432586260c9218fc313063d0d7618b835c86af0c5c1ab4355862e0d521c8c4d307210e3e269838e872b134c1ca428b85fa0a2a147c2fd051d0a4617e829087c30c641f0503d85f60b52169c2fb05a50fa618c83e887c70c641f14343862a0d0a21dc4d1087510e62688438886f134421b428985fa0a22146c2fd05193de60518f7886830c541a0433d862a0cf219fc315067d0d6618b835886b70c5c1ad43e786320f9a219c4d1086510d6268843489c71334271447d899e11f223cc4cf08f111de267847688f7133c23d4f6f862e3dba270c4cd09c1137e26684de89cb13342724345862a0d1280ac31920293e762688f9c9f4b0bf47d2441b8072106a81dc56d0b291b863dd86e0a073038408646ef8dde05da81bc02f063940d67ef831ca06713dc2e847218f761c827c9cf93047d40c60eb902f802206f2816c5c5063a1ede3a487b6a05715542805029828604221a2c05b0a420d12813c0a70146008218ec30b0639408e25884e29c23384475a814b1b953d9e0a08f66a0170fc420284011c7d2736811900b11de0a744e6500b8566402a812c62d095e1962811c91b14e60a844e9502185fe027c087501f833a0b7c0978154a03b067c3c981550dd71d04375501b8c5e0b52191c0350645272e28b8540921f1134224843f128923b62b485670a0123ae48789cb11da0a7c47549cb856e0a944e5490f85720a8c15a890ea033366c6ab814b1abd3d4628b853c94f3390c1f98f50922b0c2c01780fb1fbe0c72478c91511e1275e18c83130845273e6048d3b07ee3402030c93100c222ca16bc2fb05ad01c6019804f00e11c2639a8708922b2454159829d139d24564eb82a114f123c648a88f10536248280bc0e107cd405626784d107c1404e28f851b0d1108fe0dc823ea02308a450743e5863203841f2500f8c5e0b5a7d9c6a11f65403618c83e4a017244414d891aa013142c020852d00d2401e3d286c38f0a1b0a802c51703b10b6617d82d8a0070bec31782d8a00304e40b34fff8d1a16ec3224ffd835a033210dc2ff04353fee282852c9ff306dc03e82089fef085c7fac5750ae214027f9c42908ad3fc60db807d04193fbe223844516053fb6282831c9fd707dc14681de9e8f0dbc1b683631e8d294e2238a3b943e2ad411288b2921b24346bd80b91b81243605e80bf1a9d24067bb8901121a28cc15b8a3a921b0a741528a5292033ddc4868901053e240a7f4c03702093f9e33a866b0c313f960f981e51b79395e72b81ed1d850b6e17d85a50b520b6a7f1c1b7010208323a4c7850e913f8601d81bc8dbb1e1436e4fdf8e961b7e39a86de9fbb13d427b863a9eff14847bf4fdb81ea05521c9c4cd076602841c94fd98d260c1236bc0d10dad3f5e314869f0d113f5618a84d309a20d127e9c6070c1e1a2210ec21d010602ac1ac47138102082a068c7bd0e25032e068817d01953f4601b81bc819302840644fcf8a02171c2ae4fcd81d60fa213cc2f704f13f2e30d87449f9300a40128dea9f8f0c5402a80ab06893f1613f8f7e9f871f0c37247598eb21d82314c62b0c5214027e0c60d0a793efe0b980c09f7b04c423043d98c620f6423c4fb9898a06ac7dc84d91f771cf43c7c7910f1d3ee60d583089f6f189c09982ce9f6b0bec31b8fb38ace1a227d8c4cd0966138a7d7c4cf05f618e4344432180720c827d6c5cd0cb13eae2d980eb049d05ae2d185010bc6174a0b4c16902f205aa7d4c25f080e035407e46bd8a1e0124198461b8f7e1af230bc61b0cda185a7d3c6ad0e853e962f8812305193e8e00c801300e53e862c685870d113e7e2d8863904a10fe61fc80d701f93e762f88123086d1b6e3d486da9f3705dc3bf87c30ddd3e6630186090d11043e2b6821a821318b423c4079821e0054084407780f2004403b44e7899a139a7cbc0dd02093e5631b82d481bb037406d81949f271c4c3de87b284330bfc10c4f9189a615dc1cb470189a60e4a35cc6b90e011eae37f87558f0a1d523acc7cb0f551d363de87588d5b1ab43a647738e9a1ef43cf441b8626106a381c7bd0e051ace35987728f4314b4358c6b10f413e3e29684f10b813e360fd81bc8e9f1ac43a746f98f7e1be220dc41b0645085617f82149f170c4c1904f898df21efc38246f78f7a1bda383c7b90e0d3e1e286852c9f0b047409080209f07047c08d80209f0318b409d84789eff016c0ee430785e60c1a7bec0df049d3dee036806f00413de6339866f04313dde7bb8f7905620a644874f799eee29e414b89209eef0aac14a82a9122925262258449087a25227bac0df1ee716a41274f7182f6060c0b34f179ee23c3c1b38f169ee30da41b88f089edf04dc09d835a9edb3db47b78ee304ba3c827b7c26304aa3bda7b6cee91e06096479f4f6b82fa06140b34f6989ee09140ef4f678ce619ac16c4f6581be008427f82509ec73d7c7b0cb01075222c27afc3a7073a2b6a7aec05300ae065243dc227046221ea725c3ef07f6392a7adc1ab0609) (q (ReplayFast.packedGroup 6 0xa5413c87af0e3a1cda1efc4f706820f7c21d507f8b6241fa13bc5dd04760a6413b51218c42191a88fd02704314476046819b02ad446e2e58ff4a2330ecc33784e6876f06c41db9096a22f05f43805115830611f2889c78f0e6a13640b684608e4b120c30f8691033e41dc1778724a223051431c8478a21f1a7c2e68614a21b1a9c30a510b8136027401051098966441e3538fd8a20b04bc881c621059d44062f78290a1ff1a4424184d8a1fb1a9c1de84e6a1f71c843974f8f9f1e192a859c2e7216543e62278443086624a287bc447089a2caa87ac92d21e73fbc57850e3a1c624c2878c1230875239e24188e6a1df187c7d450ed81d22bd4227892881d3110c222893081cb03a40728194a1d70f6c25e49b5892a125c24089b4a1d30f4c21950e7892a125c47350e588962baa871c449124d438624a8497092626b2551c6210c3e2a8a86fc1a305d61a4c1548304a1bb0bec09c8194a1b712a427250d982720b622bbc57701560e523dbc7b70b81430e08c90c29fb70e6c1d488a69f7f04e480746e78262122c7ed46d383361b4c3748fbe83a7029c0e9821a82a70f4c21b40b3825e0bd40cd80b302a602c405b86e38dda1b8409640b38dce1b8c37086b7016604b286bc03f038943162bb90c4a1ab062c14850d382e204b2868c0ef03320552867c19f074e41da398c73102a9433608d8288826b04d408081629f2b08ec7ca50cb84760b3a334c1190cd1432606f824aa18f048c21c47259f1e1912334c4c905ea177c11d82790e4a19a27d4c6911f51072610d81c903a60b0a862c0ab0435430e2ef8278a1831e1c26c50bf80e642f600d8104a1771bc43b450b98cd619bc23d90b7830a1c02857c66d0cde42ba85ac6eb02ad1cc63748730a16704bc31087c702ad42c637586448dcb126437250ad838e085c10a867d215942be0e3821b215b062c14750ab87a63e727d9c0ab1f6542a63588744a0df06bc837508185f64202853c13b0952059a852c0df0215428e0a282d6a14306c435184e6a13f13ec2e9509d8efe1e2284dc30702ae4266374873ca12f1aa427350958cee0862849c1f9042940b6351902ca12304d409b8f7aa11f04d409b8020a11b1dfc3b1508b8272400a6e5cdcb1b8a0d946e350898d46138a843c1fb1fa142162f48688a1070d242b2837aa10318cc16b907f8b5a1a2283ec13920e53b2e765837106d23af2765cec106ce3b2a83dc55d0dab18dc16c40918122158c36a507984320614801507789321a4426c50758cd619bc16c8185043141ce10c90718cee0b62837c6a909c941b6183906b8c8e41a63d48738a0cf02847fe5065894e138a313c62706921182831c06f019541867c1828ea0bf0e6426f505d8c7211f2821d05d087503061128091060e410c06042498c6604f412482d6a08f158c1139046a0bb3eac16b5047a08e3f0e3d885828ddf3f0c37747c78c8e1bae37587c6a0b7027c7fe4fa99f5213627dfcfbf02ad416628b81daa0af06bc2735055827611ea829c5210685414630f8460a09f1cd43e2477d8dbe1df2826c1450c7211ea825c0f102a9412633e8438a08f0674822c69b060d410e369873ca08313441e984aea07f027c10c502d896a3f627ddcfbb09b140a6760836d1b951ec639f87b0a0471aac3a14ff78362138a7f6c03303793fae0d884e69fb306bc2714fbd813e3ee62b682189f6715dc10c4fad8d661d1a7d4c6471f1f1ea43c446f58e121bd27adc04b009a065253cc1770f351b5606085830daa1ec2478c56b072923ae283902c8f23187c3c847cf8ada085a3e6c0eb0b6609423e5c7a90c951f267f581da8f87140c7c747c185fe3fda10ec31704391efe8058a788f7b0bcc7dc47bb899a408a3dcc0291fd918ae3158fb285ab0bfc16a47b591d623c23d7c2f31fb11c4e2a487128f23131c7de4785805e3ea23c0c69f1f590c261798308841b06dc106420b836e082a1a7c30f069d136626284d886570c341954331861a0cc213dc2f704f507160da81c4838306d40e041c3836a070a13ec2f704f909de17b827684eb0bdc13a4209836e0822120c1b904811d061798f5a860b0bcc182430385e60c0a1e7c311079d0cb6186832c865f0c341974333861a0cca1e5c31107950f3618883cc88bf131c22f4461898e11821bdc4cb06f51176263845c8de31d04378473f8e821cfa392c7410e491b563a086d482ef1e440bb46e98f221ba23b3c7910ecd1cd63c887808da71e44369400f8e6a003a388c7350e211b4639a86d08d8b1cd436247158e6a1c5235ac7850d691b3e3c286ce8f5b1ebc3d6471b8f761c6a3d4c7c30f811dfe3e1877e8ebf1f0c3af47198f861c623ccc7cb0f311ade3e586b68ec31f2c3b0472d8f961cb238ec7cb0e391e763d487b48f071ea43c1477b8f521dea399c7a90e651ca63d487288eb71ee43ad470d8f721c32365c7b90d951de63df87788ed71efc3b547958f7a1e52355c7bd0d551dbe3de876e8cd31f3c334479b8f9a19a23ccc7c90cd113ce3cc84f28f2f1e5c27947958f2a13ca37ac79d09e51bce3cd84f282ef1bcc0bb46f18dea05da376c6f102ed1ade3768176801f1adc00746b58d6a003a357c6af001d1aae355800e8dcb067c26284d90f121f0c372812f02aa1f0431086450f0e1f2c396825f059d105e01c841706490b3e17a82ce86f3132c1bc437d8996) (ReplayFast.packedGroup 6 0x99c0a583f89967153c1ac4ca9897204ec2604ca3827611f2648c50b00820cba641c27f03b9311e28690d69877142c2964c118df21aba605c27f049d2ffe2f890f097c700641ac4bdb82820b4a5dec1c3046a1c3437d45a1833a426a1e8c0d90b420f425d4c00d04812e8e11481c2971b1a5c1844b6789f6173a35cc6b90e952d8e278823e90bb078c42e4a4785f60bf4864485d84220c0411947d78bf217123eac067200e14aa14dc6010a5908f6285852a83730a6c17e82ff047a06e21a5c029063a3f2c033423d83f640120ecc58f0a7506e689d829b182219cc0bf82fd0d020bfc894916103b20d2c64881e103ee327c5b58ca322920c2c285804118ee06e442e86ad0662109c11e854509ea13ec3ca81df0b36168400d8cbf196640348a5840b17c6186427180e9024e24b211ecc1119462dac02086ad0662109c0dc8c9f00520c2c17e82ff0fae32fc11e807b00321aac0ef80d909ee32cc8a580d517c508f665186ad065e0dd438181b90faa0d6461d8795195202047e6823d0d551f5e6088ca316d6010435683310372327c014830b0b6e166c3eb8be30f2a1f5433986810c26109c0dc8b6b1822328c0208c9f00520c2c0bf82fd05fe01ec00c801d03be13dc35580d91966403420684e3181603a4581485d80521aec5d447d78b3606e418580d5080e0c743a186ad0f2a1aac03d87d5994630ec197854906ea0d6465446f58a921bd47e6434b85fa0bfc1a590308fa307d4014874b0e8a1b143588069054a3fea1a5d12922920d2c5b38b6322a22dba1a5d14918220d2c6418c4722a2332a1a5d14903c244a40ec8a4717fe45840c8817f05fa217462880c717460d2c05b87d50fae0a543e8485d948e45840ec81e117fe06e41a5c02910ba0c745ed834a90bb142c17e87450d62338a1a5c2fd07d62174020850b00520c2c17e82ff226a40243cf81250d5a2e34197810b06ea034c00e801b0d56077c1a584f506b22ef25edc50b05fa2f6c671c85d1ff52f6e020802906161e7c3d286c30e92455c033831d024a02dc04483eb17b61aac069810a948f07648948c1119c62dcc02081f51922291c62d87a50d862ecc686c02522a5324617e82ff20612ffe17e82ff002206ec0eb4a479822338c28581f7193e07848b0852d0bf2291a5d4cca318aa2ea4020915290bb17d448041d9a2c233dc62581b7182234348948b85008200a4185819102fe336c5e78c6f018e01f405b81d900ce1aec35f86c50d561b2c3a580d3011e0c740a3814b07d62ffc01b810c83b32f3c8948b85016e336c17d817f030e07840f781d9197232448a282cb17fe05840a5885ca2c345848b291631895459617e82ff03ee40c28b1d16119724524648915119b5458617e82ff0a0a140c8188a4783ee327c6628c41148e454612a9150a25307e489446ed8e421bb28afc4f50ab945762e7915b89f61572506c231045228328acc6570b9d455e0208068a25b44b452451558bf229828a9c0b700cd454617d82cb147d453e27d85d08d8f02dc35586c7011d45362d3914b81c2104c80642538022006c08541d985f60bf417f81d703b2006c129514985f60bf417f9147849a092c27b801b03bd291e17d82fd19fa291c63e514583ee3f428a1c4f506b1094e27b8252a27700ec7c54ff185f60bf4523496b8a06097c4b54fdb86620f3c6a3c6b30ea52d162228b44986744ec2964c318c322402616c851053e214a60ec12700d125ae2cd896a983317dc4984c159fb62b6c1cf88ae98230bf417f8c0d8a42016c0ef4c0b981618042fd8d46981732e42fb8cbe97b304ac0344b938a160caa5afc051068525ae2fb84050b8913ae2a7855c853719cc17e8681053613ac606896b172600945af8201040a30544e0c6191eed25ae4b584eb05362e4c0128c1916be0c041008c1492d70bec17e8a3d12d627048648c1089d713ac4b549ff94a208944ff496b92d62e4c5ec82fb02fe061c60c8161029625a417d82fd181525ae5ec82fb05fa30644b58c0b84ce096c6198c11148f16a4126496b97262f6460c814b02fe061c0b0896b17b205fc0c382ff1832291c0b0895f0ab630341138972948f052c5c949f785be291a275c4eb18660bf417d90c918220a6c0c8817f05fe302c60c8c0d04ba0b2c51e89f70602089460a887f0402031a275c4eb05fa0bec8648c110536302c60c8c0d17260b2c03e8c1d185a106403c8147011e02dc5af8201182a09541808a3c89d70bf417d90c918221b1c36487030d6230646058b9305963fc427584ef0a8a2e4c14d81e1183a30b420c86570bae15742fa857b0a7214a46185141803a042a60ec3710836307289fc6570bad44f62d389758cae17524b4c96b12d20b844ba513b8bea0b0289cc50b00820cc289bc6730d02186289ac50b1ff544ce28a8342a25f168406c83cea25b27ec1138a5e9467104c070810a93eb28d4482829d1491270660c82cb18150a6e14d82fd05fe44b451989c1225e27d2474c0351f150a6e17e82bf05350a862d38fe2853744b460a88e905360a8448148e991d20a744e1513185fa0afa896d12d18220bf47e88bd904ae0afc60a512f843e3032896c2fb05fa092c895c015037944a617e82ff009e075a84bc3b1212d23c61da88f0a24f0bac3d7512585ea18843cc5123a24629241708a3ea2470b941758a8a8bbf0b8408c85df0476))) (q (q (ReplayFast.packedGroup 6 0x1e565dd850d0a16049c284879501da06040c4863f02c2052c5a288da8f2b142c284879519992eee292841092771344269893a96f307dc7f04b498f4a40543cb4b4583ee1e546114b2f999a0d1460d494181da104249dcc85068a304a3cbc4d109a630ac1a28d068f2b1344269833c8e9313442698b79068a2d8237ac4d109a6329c1a28c168c7f13442698bba8b8b1bdc35d445b8d8a1d5a208c411000a2e443a48417176d10460028b91179a17141b2841108362eda208c5c506ca239c33c86710cfe133c32c8bb717622f5c208863f1792184422d85f7169117168b08bc0800b458400245c188164052294d0a91ff513ce3588ffa879308445de430f803a0432003c0df020900161e48bfd1a06239c1878005000e00b420b8ceb19e22d14664852907d6106468085030b3217dc62285490dea13cc3ce85c105ca1712294cd03082e33c447386710cfe24ec3088d010bee0fc45978940861f0f245fe841711ce34842818d030cf2064c0c485290f2a33ac6788c5f168a0c3c2cc80371992021c16c8c45036e152437a879705961c1c640871301be3d941258211037a07346104795899a134c1b683670772345a294c3c90af634845fe88e70f2a0d9c01b8d031a320fd46138503037a17dc0f0852921520c723cac57b082e239c2818d0319d633c45a2830f0b3200dc62281b70a921e540de879f0bee07842944d3786ce3402690c3c917fa348449d8d249a430d9c20b893b1a0133ee67d87449a27143401f81ed0385340e206916499cf16a420c8974970f10545c34bfd97ea44ec5f74bf586ce2fd21e4c3c917f932f64ce848516050f261e48cbd06d2239c6928d030bee339a681c6710cfe1842673c4cd09a22c0c0748af4984f1344269850d0a16309c1a28d0299bf42ec1bd4b4589a2134c286850b167330841a28ce68f4b13442698c37068a344a1e4ccbd11ce34746a2807f1a6e350466f88e71a8a140c338867f082234cc30885f71a420c3c26684d1099e134c59c84291a160d1449e8c2f170606d401f81ed0a5a1e7c3d286ab0d860f245a280689673134426784d316720d2458d4d4187d634840008003005a009467a8b83082224f46998d0b0b3210a47ed4d379a3a337c01c83249a431344269850d0a16343e61783451a1532f65fe841b197a337c1b48cbd997a34725fecbfd06d22fd267dc6b10a4d337e1b38cf4997b0dc46754c938b52300e06f825097a708047f64b2f97a613342688b2f088a2cca5e9c4cd09a2113c87b4b87899a06040c484cf0836459a4aac0490a1e0cba48ecae3088a2b9a473c8e719f6458448e8d2091cf2f4c47391611a420da46a08417180623a40938b86929f01447ea494b881e405249ec4d109a6454a49dc657099a133c20c84b8882310448b249098c7a1742483c5a904a1239e26788e7099a242431e84b922c23484483841519f624761b38bd2812f004c1924095812a025c3554909899e134c8b08d211212253c1a4893c9213458469088e70cae241e48e8671099a19fc2698611120e0d2449c84431275241e26684cf12962474338867f0c222422473cd41099a133c483915111cd190e8348642929b13442679162920f06040c48167120d2426221894c920f242433c86710cb2241c48e818f09a219fc26980790b9a104c69b84291a1e0d144aa80df05220b024aac4d309a20414008833e9213337c6a084cd030206242678c0302ca053c471c8e50902238a483cc93120d239e4738909129612644a74909890a12444aa49079a82133426789090902241a649d151197a337c1308255180645a46495151830206240b350f39fbe03da5d6c7790e892e860c9818111d2031a48ec4d309a224d4267894322c22e8247dc8fb044e24725d0c3491a412e6e834864496b317d426684d1089e43ca3a4cbd30a0a45ac8b691710e9218045d69151063a1d0c37b8fd1228a08045d08b9716b22e6c286803f22df08440e1515180522d648a5c2011fa11d268b5917122de45b45e9830b0ce219fc8a887a50e921ee45ac91611fda452c1008bcd0c32195c20c85d6a2e30fac1f79165179145be8b58bd30ce219fc5eb8611080217dc1858a6122da45443d287490f722d645d88fed04c608045d6516d83c23f428b5cbd30ce219fc5c8916b17ae18442fb8a6104ce2ec28b5cb9117a6100c8b585f5005e141418e87450d6245440f08fed16b207cc5d0516b972200bc2828403063a1d2c36f831b22da45ac530516d972200bc2828403063a1d2c36f831b172245b48b8916b97622e448b7916aa2e3133426880fb089e111c536516f97221344267825b174e16a42e88657083e03ac1f4516d89a2133c06980d701aa2f245d385b307d145ae2eb85d30cae169c2d48bcd17922e9c0a780d704b603f28b2c4d1099e45928b4c0df1fd140562d39014a2cf058425d516581c20f8a8b1c3191f6d2e8e2958ba300cd2eee5dd8345172d458626784d322af153c1aa515380a20cfa8a8c50509a2134c89a8bbb068a3e1c5cb514b86ca44a61b88bc0a1e31a44325509b8c72051416c506d89d20c72765c6930c3e41b26e5cecb1b95414e02d905291cf238c47388e48daf1a9430c42418dae0902818c60103d614b2802c04903853f362fd85c49f97111452e41d98b1e157427a854d0a963f4c0ec4ce38a2a0d02366c6db0d99332e2fb845087f3) (ReplayFast.packedGroup 6 0x3a0c0f28daa8f1b027c10a457f8f1a1eb42bf4b7f8b760aac7834b7782f2061406345c5805200fc68985c500cd2db60d6816096c3166c4754b5980a20d025aac3eb0bad2d460d680c6969b00fc3a1874b0e8a1bdc36286b1174507267fa8218814f029c0e44091845202423ebc5030fad2d2624190ee96731a6c82340c1834e0302372c2e50dc9087617f821c921f100449e46b78a221ada1bbc90f06ed2cbe28290368e93097c3a443f980560fe24d7c44f21c9189e04c9082826704cc31345fd881644f208fc11f0bf925c60f68c4692d70b9c8824953835e436a4a5c1af214d25260cf90768f771a8c3dd47b986161ee2389c1b70e251d0634e87408543104c15048f1814223c2257c4cf095d24f6283831c9277118c1ad410d81ba0432471c5f1218d238628885130d1120a625688288bbb177413c48db895241ba414c3d30fe11fe634c8f8f219d1fc609d84788f7b06bc27047a58cfa19dc2da88ec8f33016419f4725830605ec0b143df803604741ef46f58aa20d7235bc54b0a0118fe28c83408c4701540ca45fd839a0a3a2cfc20100ed16761028fec8a4f41fc128442b8ff214021e7c5f521e90e8e26284c916790e8616e82df12e10dde4a489531292110459e434d847609aa198c56f0a010ca633b8700864f1a743de40e9810a11ac1ad40958d3e184201ac19f02a9001601a894b000a02545c38d32812b001403580350f2a149421484d1030206245c3841b0822058c04a88e91706049c4704095979a00ac046809511d22e0a04ac041024e0cc422d8064800b01ac01a84cd09a206040c484cf08fe0014214841b02c6025424b848f166d025626684d1099e26bc24089b0800b11fc01a894b030206242928bc9000a03b40b1814d099a133c47486f516fd00d62928411006a2d1431f80ed006a1334268809501d211fc193841f12390c9e26785a709a20fa400a8129024e011c5b640e9812a03a42e08127170503a604a806b06ee18fc282802f063a1d1435887430ede1ab426684d1024e2dfc21480d715e206941938795098619fc87c8127088a149c5bf8b4d06560f3c2b083a10d3216742cf879921810256035852506ee18fc282802f063a1d2c36f8743006a19c426684d10cfe133c2698929124e24ac492892d0fe20ca42fe83a3012a034c06b80d5191e03a42d48c0b0c310256194830d01ee0254355819f02620d34261842b08522d547cd845e8747133449684d3124a133c495892709a224a4017831d0e961b1436f85b70b82169c1f48b8301a603a4032891501ee17341d18725126517f607684d1099e11fc242841f01ee169c06983e886ef01ac26684d1099e2eec31f837716ee049c4948927125624b421480e919e217342e08933090633d21bbcb45006905de2d485d0808f07dc0de403580d619c426684d10cfe14940238c21082218fc01a8b61024e24b44938929085203a4615840f0c21011e29284110a4a236c282806b16a20c343ca84cd09a2130c269863f063a1d0c3a587470e8a1ab43b786df0f3a1dec35888e3185e24f43d28c2b08520f3c1e6882915ae2bc4198859d0c460254023893b01ee3fcc2fe8131033e05dc35b879b0f0e0ddc26c47a589a2133c18c8fb70b821e9249ec4d1099e035c06a8c2b22c6304a49dc06b0f2a133426884d30a4a2d64293857b12762b5c57883a1077230a249dc671099a19fc2148fef1856170430848e3899a134426788e315de120457848e38a4a236c03585050c7e0c743a586df09a2133c2148c2b06323edc60980d508fe03b4266818103122e5c0b1814d1332111407b48db805e10423d2cc1312d630da37ac12711c500d601a863f01da19c426684d10302062433f84cf0a4a1bd46178b9702c605344c989951332265c2218483197a267c2e686108deb01ac33884d10cfe14943cb86110dea2bac57a8409085230aa3cbc41506491d2606a859b1f2625aa37ac5f7186d18fe31f86f50806101468046f587e618fc1f59015080633c231fc3eb063d01ae2928b490dea141459c803b064a1bd428187a50a0a2ce42928411127a1d2426884d3082a343c09380270f2e1b647f0861b03c218fc03580b717f91bd637a87a50a4a104449e87490ce219fc09388da8deb24ec60b83eb127a1d242928411004e1e5426884d3082a049c59783451a161e5c36c86b11fc207840fb852d0c021bd2597c93d0e9214942088c171276049c20a83eb004e30bc3cb86d90c363f84611893d0e9214942088127004e134426981e100d200f419f47978f2e03dc0a78b2e92772ce41858c1707d624f43a487b90e8e1e74292841101da30643d284230a4a104426884cf06323edc4b5893a983316dc59c830b182e0fac49e87490f721d14358874b0dbe14942088797004e1e5426684d1099e134c0938929124a24b4495891501ee03a422185cd0a4e24cc1d08724982f149460b8b499692104260bc525082224f43a48c0f824e249a5fec4d109a631841a28c0e967313442698b388f2f035c06a8c170f2e16cc49d4b2f89a2134c5974b4987d610141f98b48927b24f45fe4c1789a2133c06980d707d21e5a4a7c26522a91e56284850d0a161e543a4894f0a1a142c3ca874917fb308c5a2c1f91fd91e5628585090f2a07840f9902f1faa31823cac50b0a1a19c433f85250f2a1bd430c812b0c0224c246dc6111831)) (q (ReplayFast.packedGroup 6 0xa7440c44b5906201b42b5863f0cfa23b4876908d135d0bd68cb854b102623fc0d882f514564394848855d096a059a17ac81311fe0bd4100854b0cee19f468c91050af2146c4a8828b0306046c16c825085eb23fc51582f51026242c2a585790a1201b431f9181015e078433b82c112fe25cc7338e891dfe08440248bbc85eb0bd447f881300da46042a5805f0cee19bc160890112fe15744b28a8f148644b4113898b85c62a2a4b2ce671d120844521912d141603bc51442f591fe204c515805f0cee24044b28a89022625fc17a496594c223fc409806d145618fc02f8677120225944c5897f141e0b8c1748a9091ff23fc615497f85b240f448980e712fd1b8e32b915c8d0b1a1434180e31a1d0bd653089bb145e2a9c59282f5025e066407784cb01321b8a547c44d22ce3fda51cc5bb04d1244e0a08912941f0664337867d1452283c55e8a9105f2132c04c812f0dc6044408a8439159128ae0d880a107660332514c199144e1cec39e86e10dd23fdc096847f18c1289e34d830492a308040fc828e91ff254447f8a271855254659d844f12a1289e47f8b4b16fe34ca4c4c697060923f64c48a8d05ce2b42409c81311f7162406548138a9619bc33e88131fee3fac1d991050af2157428c84a7096236ac5134813a1da032c871854b0cfa255c21c8519070a45da13ac11304e9110e22188fb1452204c47e48fb88862d2c51c88fe888728ac51488fd088623ea514c44f088e28a2515cb4b11fe1114515498b94c223fc077896487b70f6c23e497392e6294454782e313150f6e23d83db098123760d5819f034a23728cbc951125d4656226844715c53a0e4938929087e24c2513d197233623fc7418a27088246528d5cb03160a16ec52e51a991c643b28d3cff70771469628c833c97931f3420f495782f62f2247fc8ff12ad017600c8011039a3e0c02e4a279586089c5134a7d84b63b924c6cf071c3a097c76f496592ca263247fc921044e23fa521d19d1305254648d822711f123f64a8891f044e23f24c0c115022629f24bec2dd05d20bac4c040cf82f6033a1d0c3a1154a25f41778a42a347247c0cc8988a1eb10e4876d0ed21e92cce48d8ab5089e2ac21bbc37718522cca8d0c2b7055624128bcc5a922f145de33e863f067a016c21b820722ee0b02515ca2b044e2b2259dd187156128a659d8a28a30f461c580519f8d2e1a6c583519d9336089c4b1519ba32a10fc8cccae9044e28528cbcaad156a10fc555519595e6089c50b415b85d2446484c815aa3272acc1d38ab0a3233db4530518f943e089c5834b7f844e287a4b2c965044e26ea522c2eb16fd25fe27f824e92e725fc4b982df148925fe17482dd12fd439627c90e4a31b0ba41758966a3031a1433b86830cde46028c5c55106b1462605083b896972d2c56782271459461e1138a1a96772cec1138ac6815b004400980aca30b01541a051838476430a8c0d01303bd45fe221842aa2fb107c212917b8b4e17428bcd0bb084526be4d78b02a2ef42ec148517580be032a87bc17b21ed45ce2b4856b0cfa113422387db11521bac45547a587ba1e928b8c6eb142d0f3e22785690ad619f422683cf024220bc573916b87aa23b20aac61f092204c40aa5167896228524a3c44d1555204e22189468fdf1fbc15288128dcf0ba437351658cfa047c7d281230c7e42ec21d51518a2214fa88cc19d05d20c12882c4f709f615e2375d0cf11d905560aa86eb1ffd43e60bd8436819f062c06750f783160332878c3d5086d407624f901ca1df060c08450e589fa15e24b5c7cd1f391cc64b582e7025e1cc2871c5110a750cc62b98330a1b7048c5ff85b30521433e1ea8121886e10cc0908340a18f0c6418a8432a183048c1488f9d21770c642d98500a14f169c2e9508d87aa10ca6a0c1ab05d235026d5c4391b5610ca841cb0b15da16f4531507782664234313506f88fa060c21d504798522b9c2268b02a06f187c098901d8c8a405637581549e630d2479850058b7e29824fec5bb0b7227f27f9c39b12493fbe24d85bf0c953f6e39082789fab1a3486f82eb0b761f2a7e3c44d11393eee34e81a3092a3eec86f4fb781e205627c9c01d003602b27c7c1230521252634a85bb093225241778f8e9f13407426c445b808244e422d80669ef71ea48784bfd97fa32f27b2c17908f13a0e583844d15d130ae6158b009cdf12c42124dab823a0f9a6cac1130bb91abe033861b0d5d359623d8475027e40326a0c4971a81351634e8d419f761d025ddc041177608f2699c44f156934861d98fea9a3306c488c4d0f81ce06523e5c7cb0e71342e28783329a0f051409e83e69a071e7c37b8cbc99e3048c1474ccd803601ca65ec50f2009329e0ce8c2185da1eba0b6c0c71842032a0acc15902da056a642c39909cd31860b8815498bf16ec0778e3a8dcb1a443724345868a3f1c10a4a39888a2d02489c13d1ef5242e4898a6114720a94485491398be0ac414c891298bf2a2414b8956988f311c6ca81e71ac9311e0f981e51cdd31164e288ef01de2562617c05b03b530ae2278b06985326bc8714c27960e2c04227892e96670f3c5994c2394ba113c4824c2183620ee260cc66f0cfa186260bc6b9165d304e7c481c297fb1bfc3aa86bc9793062c0634bbba00e019a5d1c0e507d12e5e337867d0c212e0e0288ce28f5b) (ReplayFast.packedGroup 6 0x4016841900514ae16ec57550058b7240128a8d15106b116ae2d785ab0d11459e2f486890b5e10ea8b2ccb322a3028c10c512588120c7a890cce30a2a461402d810ea1e316942d18688a1cb178c2f08500a1b7156428050a38962137a846c5e50c2141be0c58394a0ab0ec42b586a90b29413e2e680949db7171c04a4ec58bca10e2506cedb07f63b1243bca0d10ed0c0e2b08302a0970cf48d28a9f8a3a1a22544c8e10a7523668918a9e896b12d446c49ff93fe2a22823c6a709c541160109027009e086a54fcab705ba2a7a80dc4f70a75405627b9184a0230d0c02a870097370bac3498b9b21bd402e2a9835482e31cec39b87210e5a05c413c4ff392d63e927e9c66b0cea18427e3c5330c51001600288e69f871a9c27343038d363f0c1814f5f8a7203fe352859481f303fc00180f89e2b145429f4eff89ea15347e9853c9d9b05f40874e8982e60dea47ec14d02a2382a1d0c3a111f93a0e7618dcd06ce3b3273ec1e303e239f2272c6a309c937c62f490f09b2b0a946ca4dab8be2436a6a0c5e921190f7e2f483de921f00a44874cf18be233c2617c521185d337e2658cde9a330e1431f4d0f8b0e4542685c37106d6375a630c5fb0c023b72512c44f22fd28765128401080638524ddc55106a91efe3df900b08060fbc72642239376088c50e821f1565088e111822d1415317e0c1847898530d946f84b31891e125c5984bbd86de0dc475f476b9d4e35ec72981ed11951b263b586c896c306745174581813e031a184c581061128be51783088aff1a642bf84d895eb35ec75381ed1ca52a5e6ab81eb1a951ec628c83850af116063d88580951f17dc5b04a2f8f62160a516d01b1965171610881ed0b89289676284051c1926ee4df89d3044e27924bfcaf1088224b2472cf1f1cda07b46c948d587362b72465c9e713c6113c47744e589621392447c9e713ba11244f148598b6621623ecc7d9111d2326583829f150122961ce8626914704c40978a96911f23748d1488781ca0f8a43fce83232a2bac2208af490473d7c58047e38346067446f451b8fc6146a3f7cc29208e24b2184c69b06111f8e41182b70fdd160e34d85828b031a6c2c047dd8f6241123ecc8dd0346067447247d381d6108a1e7c48d079d191e310812f202a191a3e5c319002e0c4c00f87af820a107a2dac0e10b691e960a984bc87b704fc1ed451b8a361ffa375ca49044a27ea135c2eb04d64462373c3671e29176e2a8838106a90bd62ee817182e20b3a0aac15512fe0bd43378a8e8b7b12a47ec43cf8d260b84099904f224105560aa855b12fd0bd62ed85bd079e176c17a88a31375176e17a885505ea25fc8b98a24879f0f3c4bf426b89421f2a0aac15504d616f647c82b1844a246a135c2f510aa05560aa82f510c2260c112896282ab0bd44bf856904d605543758a2c84db375c05b8d9284d728b40aa897f044a11342b48447145d0556516897f0ad615a42b382f50cfa16f40aa87d90a02111c44f90cf1f8d055663082b102aa005c00f84ff0fa604142e88c5e82ab19f42b385690ad6113437384cb03321ebc39b873b0e3614040aa826b0b7603bc136426b8d1a15ac2b4855f0cfa221443f90cf224a176c44341558ad2159c28081990f5e1cec38d844d0ad619dc33e87a50b7603bc2238bbd04d6055486782392146232a3d2c5690ace14042b5867d110a433c22388868dcf1f7445b84470a02433c45c45bd85ea31841588a2d033225fc2b585690ace19f445287e3111e262407784470e761cf4468871b0dd2140486785d70b7a232413586e704721e9446a4c6190ca30b645282ef110128b65168a24977b01e42eb8e3a969701240e24ad38e761c6c1364ac9893e412a437c4b10cb108a6114886e954f0b8c172898e952312a482a4a8f8b12415a4ddc9bb11ad29de177815482b703bc0ad4a2585ea22ca506ca0d158208945124731833203bc398487790ee2272529cf1f0bee3c8243bc8c7044e21da508c54b0ab9281e50889f905ca281a507c44f10a928163d48640845308a41188a0492cb1a746a048a3941e34ca44ac9651235216607583e690170b7444c42b19016216445182b110a5216615482ab10b1202e5308881056e213a114c22914ed1bae2b5867d14a6113440586ea91230124685486f912221bc44a4897912e30b415b82a51121225e4518859053a225a114c229140516f62dd85bd1191219643282eb05da216a432c86505d2223a405c80b044a2082502c225140921be113886e95132a2443649ff93fe08c411489f89513223411388808dd72aac3758aac945f15ac33e880b22e22852516ca1f044a2ad24bfca2d096b25fc25a4a2d85ea236644d88d9116128a62c390e2941f089450f49bb945a089456748d9844e21d243dc8d910f62b4c1128a2e90f721ec80848d991b221ec45149af884610941e984bc92ff08c41148a0a92e7038420e496585622922409ca1b044a22ba25aca1d044a2aca17ac2f5076e12d440982f521da01b42b5863f00de41240c1811d12ca042c5b649658cfa10cc863916a896b0bd41db84b4921719dc33e906e91ff3c8471282671e0512d640982f5096a15ac2b385690402459487644b5920212d2411c7ef053e1faa25ac2f5096a24c42b5892d11be246c34a8ff31a822412398c23b0e6112d617a83cf102612d417a451b9046)))) (q (q (ReplayFast.packedGroup 6 0x10bc2328a110d1116e641483ab164e16e45924829918216e445f423587320f54011834f0cda20a411a86a30d4e025c26591c715a920a6252815302f613821c9c4f7066a0ca211ac0230d521a8c2758399046a0f541a7866f00461a9c3549117071e129419a831f0a762cb21a7c023099613241a788290cde1a9c35486a316362d041d588cf09d60e4a414c4cb09922b5c01183d50732137c25284c915c6008c1cc84e702fa0f5426f84a5094e025c18f88290e02230e2b7856b0ab90d3e01183d5012e132c2648399118623442dc834f09be139c253817d163a00e4380434f812e23442dc88c300460f5426584c90d521a8c58e834f072600e601c882891a30e6401183d5099613244688b0d094a137c27086a903622c641d588b891a3008c1ea839911a2129466584df21721aa427548d189922b8a461c5f500460f5404b84c9073219bc26f8feb094e12948e1856b11860d3e2fa85b911a20eac5a1403987d60c9401c83fd069e118c20283f117f104fe09f80208c5710cc2f2862b127120a620083fd07e233cc2318cee8c5711345914023899613140118ada86a70f742f4812080470f5404b84c3098a0e640118319237e0f4c1ee8ae706620ca421683350c6214041a887010322028434488af06a610c61d58b0086a7130c262862b0d4a2c142dc8b0286530cc41c7839506a2062c8bb850080471324262802315e1033e0c1818b065211f2011c3d5073224dc011867d0cee0e2488a843680470e6449b8335062a0f5431883d507322aec0c5870106a6047449b8337062a08d404b84311a6a2c5c3bb86b30e8e033c11a809719f2141c18e8023004110c61cc8937157610c4261818d0d12062c3808335062a025c26288290a763f5c27548298d4a1a848d540cf898a24b418f832111d220a40678999115e02345c7812716ad2aee1cc8937066a0c541ea84370cea17a41c58701134b0d44280438b830a0e2c23e43d5898e13141ea8af8926f10d4219818b0cfa0e521eac3d51f8d10be7e185e521f10f56217839907aa025c33284cb098e05bc32f902b086e05ec2708fc308fe41bc25990991576269449b8b1f16420adc176906ba0d60c1284cd02b07320f5421b817b09ce1aa4337818b085e13ac380506f898e46c2815c42f073219b433e85e509be3fac82b84e708fe05f48378701205541be1ea83990cda139c0bd8435062a17b42f48236a057132c263817502de197c55d89a5117624dc58f8b21056e0bb488e8f6fa1320c12217c39907aa025c2638ccb0d463fac273817b1f8e10bc21b83150bd217b48158f6e9f8f131c2648aee99971a8c851442f8996131c217817b02fa10e4762867d072a2c3c58f844d126d10be7e184e70cda19bc351843920de332a1eac42f2392472c18c84cb098e13241cc8fc70cde1aa47b78aef15b20f541c98395066a08da7e3c42f23920e6426f8feb20ae428c23f8aff8996131c0ba865f15b22abc57f8997115a0bb404685a1044a3ecc50c442fa392025c2638399239e415c21784bf09bd10be2638399012e47248e5842f1ede473c273817f0632132c26184c915de2b648e685e5237615ac7e38688a39b131c5728afd089a24aa7b7d1cd15f510be2618feb036219bc33986a70d4613840728ccb097e0f8c1f38393072a13ec2178f6f0329473e35386a32361472e1cc817d09ce1aa48e54ccb8996131c6658b0ea397132c26391cb15b202848e6c3ab1159472e2638afaa393131c2628af8962f0fac58b50b7831610ea23bc47508ee19dc85b505d828a41728e1c4cb0992470a596cd1f06be33e2461c8c307562cb2665c4cb098e332a8e3cadf0b722b828e2c90b071d18c631886350a01470e5868b1b0b722c728e0cd470659301e2838c06a37f13242628af091a323442dc88cea37b02141ad51b195ca2bfc2dc8afc861f004c18751af8a2617a42804ccb963e16e45904b179a6a0c7c1fa8cf896270ff46794421864210823b6c4cb0992131458d8b170d931a9c26f4235a27608d21d7c5f716250d3e2028bfa846f153c2804235846a025c1b6836b06be08dc5e5834f178e0fd43bb87710ef2332a1a7c50308c610048d891af005e10345c7423786da2efa040c4cb098e02042a4834e846b2ed411a8bed0056132c2628c5d1886331c2be80bd00fa052c1d786c9011d08d626584c5006e331c62e8c430afa02f41d7876d0e2206f40f08235046e08441808c1f228a3282006c00d011d46ee352908ca3731a9c8464ccb8992131466547bd89521ef28dbc0d3020d46c626484c5080217dc18e8bad08a146be2638ae49fc710347f14c0787ea301a7d6cfad0639301e18e8fad0eef131c26485990795025e04b91af19fd025e8d88c0711d22e242048d39012e2f52204c4c9098a049c1f98453236a1dbc3bb409786c60dbc6918d430a9e102404b893a983b009c01f8c1c9727132c2648b92a36b131c26480d7079946ce020832ca3632f548d78cff06de105c6a151af86da2f528d6c2dd10e53fe616582111ff1469601280668fa3143401f87430fa21bdc86b4d45835635128d1c5c70661466e17e85e70d1109ee2ec867d04f606fc10d51958aae14028c2c56d1ebd45fe02d917ea22f445c27051818a6614027aecf5d03bd45fe2908340a2ef17b421c51738b7624cc2238af6a2e313d42a0516ba0fe0932841c8e310fd) (q (ReplayFast.packedGroup 6 0x1aae0dc820104062dcc6898cf68ca73e8c65946438372084462045b98346069c42b414f91fa36b40a78dc28adf06dc03e86aa89df44ec67a91611a3a0d9c5e644c3885244e2257cc1304150bd62778703041509a614c823b0c4216ec17a871704d10bd638e872d05e911e62f284328863172428043d585fe15d43444393835a059a1c5c8ed0b290d4e28a833c865316e427084df02f21a9c23c85a7081e173a01cc415063d008e01c84cb098e2b641cc83930f7a00e40118665099605d40b7865f09920ca427b843113220e641c985b90072008c2db8665099605d40b7865f06a60f4c56a8ae1155215bc492435387320e4c2dc8039004616dc33284cb02ea05bc32f84c915722c7449a82ed0ade2c34252876d056e12ba194c39907261ef42dc803900461994265817502de197c26483290b4a169c1a98ab913460f54252838a87ab2c7458685b70c850d4e01c835286530e64264865f02de05d42658665004600e41c9843106320f540bc85b90c62140426184a5065116e635184a709bd130e1cc84c90cbe05bc0ba84cb0cca008c01c839307aa05fc2db84c30b9e1a9c2dc854b0d1217945868ab9163a190e2b789348b730e4c35381af036205fc01c84cb098613244d188630bca0eac3448567134d10c61ea81af02f216dc2188479094a173c2178b0d15722c7449a856f134511e623c866b09bd10c6253810887ab139c2708fc30ca612942e7413f828604fa1c9c4c5099600e456d438d89f61752194c631046e11ea067d0b50c8900e601c866d0b72431c1cc83d5071a033c33784c507260ca428083510e0202842184329873200e433685b9218e0e341c980cf0cde19ac011864307a6269419446438d4a1a842e745b987aa46fa257c64313110f561c680390d461aa41cc83d5094a42e41a8855c87ab00e435186a7095d0e3626384c515f2008c06780390d460e342fa85d0871b472401c84c70d4e2bf20abc64520d22622067c039019e1a8c354915a819f131406784c715f1033e01185a7007219ac33684c9098a033c23c87f102f2060c0ab838d086e2cac4d8849d1a620fcc1f78bfb083633ca1c6c039073219ac01185a7019e0e2e23c817909c1055e1cc84e10046172c26484c51be22cfc4d88a6d09420bbc66c40cf8072008c23f8653019e129420a84ad0b92055c85580230ca6131458280230b6e197c2628901156226641358a5c82af19940ba816f0992131459f89b114da2cf41778fff0f8a1ba40ab836d198d0d3e834830686530e3c1c58700819f00e4011865309fe13ec27b85d70d4a3f3a01cc023073200e41a783290b4e168c1c691c9019e10da1c6c0230652169c1a784c3073208d41c4893686530e641a7838d07aa130c19443d586320c5c18a91c486530cc41c983290c6214041a8870103220f5434444778c6214041a8847a869f46fc01cc34f015e417c23f839920ae00e42528ccb15fd00e61cc9057069e417c23f8039098e264c5728aab094e1f1a1a7d05f098e0e641a784a51fd622b21a7c03907323fac4544039869e0e6401c84770b72131c264844d09be129c4a147df8b4a169c3f8447788ee16e61a785f507d612be2eb802288ef00e41cc8023069e17d432b84c7098a132459b862d107e0fac261847706a212bc4d8849d19b216e48888aa105c629b22dcc3eb214d12be316813b095e169c8a68501066205940be817f153e0e5223bcd650b4e11da1d1c1450c720b5a1a7c5b9007213242628945007216e41d184c7098a132459b8023069e26c453680f3117e2cfc257914d169e1f7a45fc4c90b72131401c8a6d117e0bac56348bf8c7a008c1f585d51186130c5a990f0869f1324262834f158d1f7e26484c5107e131c59b84c30c5a468c8cd8689150e181414b8be4869f03c40a384c9098a20fc2638b3707d61994261817502de197c1a78b3f0c5a468c536807905522d3c5f286050d11056e154815a869f16dc1a782ef05da29322dcc039071a0e644a980230b6e19940ba816f0cbe132426f84a7155a26544948af70adf0bb41a743918a2a2d7a1c6cfc700730e3426384c515f200e40be8c84871b00e40c884c300460e34878839907220f541c78317065110c621888ae87ab19d4216838a872306440c584c307321a241c88315066a18c21c8c43b08de0e3a1c6c039031619f41c68438869f127c8588ac8812f15cc19a83948073008c26384c5073200e41a7867d012e169c21b817b09ce2be21a7c02309860e643808395046a0cd411bc317046d08d687885a7069d00e601c8399072a0cd43808351062e008c26182350a0223041a7c5a3031a10da11ac3170b4e140201cc023073200e42d380978cfa431c19840398cfa24dc21b8389019d008e1cc809707aa008c1a7823509ce05ec0be85b90fbe00e438083910cfa15cc2b78315086e0f7428047df8b72008c1cc823509ce05fc0be817b07aa137c2528feb069e130c45f87df0726230433e833107ba10da460c6310d121c042f489a4917f008c1cc823507aa137c25284a708fe415c4c98aab0f8f2bb433281750cbe0bb43e3911c8b73008c1ea8399046a137c25284cb15aa16e404b83d500460e6411a84df094e132c8e38023073208d4273817f07aa137c1a784c30bca10bc8dd84651f4116e60118399046a139c0bf83d509be129c7f5834f012e132c26185b90bca) (ReplayFast.packedGroup 6 0x298416b881f047609e43918735026509f67c887ff062a0c645ff90c7086a060c33a82a30aca09ec26a84ff003e093c3f482d70fda08ec134827d100212dc3f2456584f615946ef839b88960e6a2b2c27b1f22135427f84fd09f22054406883681430ee41e180a1072d09ee34a86630aca09ec41f8f2f0dd91a56331801f06260c6425b86571fd2108a13dc6630aca0c5418b831917fe431c21a8f91054619d433e8183031621243fe82a508fa0e5c422883304f60d2442584b7100e1ff400f8017062e204408280ef0582388a13dc63d0cc6159418a90c70cfa0c5c18c843503160e5c4198675030611f44228f9110922ffc1f584ff003e12f41a4814704f6204412785d10b763bd22b2c565094a12c4259847f09fe007c27e84f9002e04144eb85b70ba23e442158843107a203c81a88208cc7198c2b286951f2220aa34ac8270d2a417c4204695889a1fca331c839102a20fc7c88849089a1ff22c2c69b044e16122b2c6630f1612941f583b71ff220b440188250fb60d2404685648cc71e2c258871c8acb0c5418b83191bde10a46f944499e1220e21cdc4490ffd09ee18a90c70cfa0c5c18c843503160e5c0c1867508fa0a8c17b81110bb23e4423f86630ffa1f943fb87ff0ff61fd47f58695096e0e6c1a488010c3e444c391879b0aca1f9c410829f04f5198e18a8319086a060c8638675054608e4331844f102208ec16b881c8cc70c54863867d062e0c6421a818b072e060c33a847d1f222ffc41d88491012211c41a81a5096e198c42687930e7e24dc4104803904e12cc4014f37834a1a4423f8317063203bc81b883d20ba191c40d4f3386ce3cda797c84b1022378e17588208f233e54403478b8fe6110441346ed8dda1e443c54815902a20e46efcf090fed205621e84410ff92036225842a8fc31bb43c8c36706260c5418c8f2908523c92048c3ab01211e2e18a83191bbe10a46f1478790561d8622287f28ddb0c5418b83191e5e10a479946638896069478484b7109a0e6c87f427d88fe051c13e437986921e42151c31506322ffc40a427d84fa0c5418c843503160c5c863867d072e060c33a847d17fe113c4038817108a20cc0cc813105ee131c376809301321f8481f880c84fb0c5418c843503160c5c863867d072e060c33a847d022217647c88bff084e1fec3f587ff0fea1f943fe839b033e04c434a834909b211843c587870cc61c843b085dd04fa189c1bc82a317f9417e3f98f91089a20c2322c61f0d26191281ac61f173540c60c48688a057179c145500b8c2e29824bec13905a525a64b4897c8e0b179c3824fff9f4e0c725a5c50f16953fe618a83170ad60ec41c74ff18b6e275a7f5c4cb0fe93f1e33e82169f8713fc18983190ba210727cac4450fc93e462f290c69f1f08147e84f7b8ad60e3a784c44f088a3c2441d85e5106d3c2622290c7106d27de0558f9092d30bb44b4497d92d225f44fb4edf8caa193c3444c23984629823d2c7a5098137ee1bf8cb287cf16ac1f34b5f93a608944df49d18b2a14542a049a9851e14742f88b5e8927256437289d08903120424b84931351375e05083b50199365635386189a3b06c47e14c21893230841768f7b0e71344e2a5854d0d1126f64e18867044a26f2528c5f121812236689888c9393169c2ea488d94a227244464d139a26220411789c29a2708b41188866959708b444e49359f3a42ec49a492395a2248c2228aca99fb1934327842499ef194432a842499eb179c8874cc5a18a462c10b4c9f964e03ac7ce4c858d4e415a63ec11d1659316e2e38500958319b421b49ed836203324e4c22b1391231e4638ac113d931066208e2f080238ea620c403080a3cb2560c22b15812756117823113a9304e33b821698233c341f88f1297d7390c1fe8e4097cb43ac26043db87b612f25ecc4fb0f812f360f38e6c9767169c11b4ba98ada05525b9c66d0cfa16525a9c2cb175208325a7c65709d52d2632b855c96871a9c2f2861896833b542008ebe967f027c10d4b3d806601ca596c5e5086d2cae81a80f8964f17c47c74b2585ca08ec7ca90fb21852c8e2869030963b00fc0f48bd8949b102c5264b1b884e0fa258cc55308d20d6a58bc37f22fd2c36041838306ad2bfe2548078959311a48054abb8062013c0ff807495730dfc7c580110026450c1a04aa7808210a48e083cc949b169c23183e68ddb044c3768d948123066c046809094030a741138a2e92f315ac19b839492d325a44be8aa712f1269e2c7855c934b118c150495384763b7a4a2c4d12109250e24a8fa8927337c43f7493794c224048934935824617c47d28291038e0b1a378c2f702261bc247ec3a716912346349813109221682230c48106921182467c5eb0cc30b1c147446189b2427423042cf8cc20b3a461d17f11c52306282834a84d30b9413447598eb2189a45fc5e70c31218e2a7835a90af14dc28047f19d56370c1b68eb08f8f19d421d46e78dce374c6eb835f1ba91b9e3738f0b06c63c22373c36d0dcd1db61f784011bf51c7627e855c8e2f13d429d47058a721a9415e86188df3179c14646aba11e05820e1cc110385190e6628c5b02fe061c17f8c410c862ecc3558c7d1fe2291c67e8beb02c2099c0a5895e8d572ecc0dc82fb02fe061c17e82ff05963fe4500870504e21be464f86ab1fa22fac0b0814b12c1))) (q (q (ReplayFast.packedGroup 6 0x31ec1388b710302064c0638bb1045202dc29c88969383063c149867f138206fc14786710c2a3dda4e0c9ad138209941318be9210e306a4e0c9ad186e421c604826119c126b6208826504c226b40028ce0935b0a4c33f818f037e0a3c33889c0918f04a448a44298852231c6a3912e92f30f047b18cb0855b25e415682a7123525e647782a913a52596018810492a3145c29f4937960a244e42b893291db20cc4a048d1805e2caa463c4290d7921ae0938b7090af111457b484da2ae3342425d16110ae212c26684d30772345c1b78bc0909721ac34186710b2a215c26984cf109a0d5426688c7109633aa463c85709a6133c4268355225101ae01f804100d521ae42b84d3099e21341aa8bc10b1e0dbc68b485786ca0da41b08bb7099a134c4258bc4909b13d427d881090972e841dd48498bc617844084847871614d440843798262131c0498f9b06f10c0e1ce8302908b0694077849921a64342421c693094202340ad4831892a35123e1c831023a10d23cec7470e8a1e7435887c29083179430a483f8dee1ac44b8826f1865188e1e9843480b3016431146d3811a1b4a41ec1bf2026145c002483b8152008241cc3a712c920de1e98153095643ba41ac54f0a2a3e2c008801306820d0c1ad8389104218c47d086890a761a7c275483384063f42418c43311c617a4127482f8002002c07d482d881a0f92298c4a509c605ec0a9452f8a6213a429747ab8a322a7a199c50f0092084419987ab1979005e00b8c5a9057005c5ec4827802e215a218c0170861209600b90da88ef005c23b4631802e18c2410c017235d04fe00b813e8d57005c355438b802e0e2a40fc0172089207600b908e9037005c8724819802e418240bc0172345205600b91809023005c8ca480f802e244a406c0172121017600b805c8663005c19846b7802e1ada404c0172235201e00b911e900b005c88541c9802e0722401c0171fe9200600b88ec8f83005c3e047ff802e3f5a3fec0171f9d05ae00b816a8c53005c31447fb802e3e0a3fcc0171f09008600b80208a03005c280464185da329c8348648820f12342b0868f0c3e041c3e2864084f31cec39b87210e5a09e23fbc5af08ca0fa23fac6770b29061e0c39030859f0bb41674379891a0de22c2c5630b091fce17688d08fa307a43e8423589a208d239fc5e10e7d1fb62f4873e8fd702a44bc45b9835616e23f4c5e11db51f9e0118bf68fcb008c63447e1804633b23edc02316f91f2e0118d2a8f5f008c694479b804632323c9c023195d1e460118bc28f17008c68a47898046349a3c3c0231a5d1dae00b90268c8f081c3b542e785ce191a135c69304d51d860cf8f888eb313dc8bc415b8346056a39fc4f7219d1cd624a87f88e5f127459843459f660d12391c2dd052a254a38fc6a91f611c760118cd48e333a541658e848ddb18b432c42cf8922191213cc2cf04f11a560d887ba8c97192c1f783f31c3d192e71384031e191926325865b0c91198e2c4859121e1177658284a1133117662f185228b0700bc06b90f3063915965728a9315da2b8c5928a7a8a3729741938a4889ff005c31986372301053e0a78e1089fb15ac07f44f9833e06740cd88a08893112417582e91359112653582ed12dd10ae46389d5159621aa1f6c0170b9207221cdc219030a0b4a1a6c5630eb2160a18cc5e712a10c562f3828e86273c5c6ec42a583160e5a099c2ad05722982083c7670e6a0e741a48e8920a1007e5028788802f007c1898017063204cc152834d1bbe107c0768105063204cc18982a5020e0d346ef841f1f220c547e1434d854a041c7c8839a862b041c7c8831506322ffc09984ff003e0c4c00b810b049e10747df85b712020c5418c8107086a431c08885d91f222ffc1f6881914c2207c11d834d04f10fb615283150632041c21a811117fe113c3f587e908561fb2152c3150632041c21a817b0266431c33684e302223e445ff801f0626005c3fe8849102e11341528449083a107c2db80ed1eea0fb4425810510223efc40e842b847617741a6c71f0e320d3416e882087db04cc18c8313020e0c5421a817b218e19b427187fd1f2221242268449083a13fc48443179fb61cba13ece4b1c820fcc7a74107826613fc27e84f90f0e09f4215883f020e40b48838fc31082113441b41078266007c189801706321ebc3c3827d100a13f427c84ff085604cc00f8313002e0c6441b810701e2392c72082a387da38fa13ec13304fa1f2c3c5427d82660a8c417902d1f8609f2151c133220e20ba13ec831087e209a13dcc1108020fbc791413389fe13f427c827b026628942b2827b09aa09f415184450f221fa425b86ed1bc62002151c133105509f613e883109fe007c1278017037a159415e8cf5028e04cc2b2827b003e3fa44eb85b70ec213fc27e84f9101e10ac42182ef1e6d09f613e813304f6405c1518843088a2002151c27b0aca04cc1518147003e0bbc3f984451fd23fc479b42a3901e11143f4427d84f6067c0a381330aca11fc27f801f09fa13e413e8fe913ae16dc2e682a308561fa43f6880105c604bc34886210fc2033a151c13304f61114407881b10860b8c79b427d82662104530881f05c61bb2099c27b08fe13fc00f8315062e0c645ff90c7086a3e4415185d90cea19f40888183031611f428d839704fa113c4128847049e) (ReplayFast.packedGroup 6 0x2a66286850b1cd529de0778a76949f293c2dd8ace94ff2a6453f8bc114b90a1e14389ac97cf0af48d44be182fe064406347f58cd61fd25eec7950ba12f660d68162850f0a1c14182068d8f13bc363481f8aea10521edc019103d086e1ed802083bb0bfc20a821b0aea147c0ee4bd78ada0bfc352881b08291f0e7d587c2879f0f3c4564bc58a9a2f0e3198500928b10741bb481f8022207a427cb05109e2c2a43ec9450bda1402427c44f12650a76440884f053a21f25e0c26916052ede48b82691221214e0d288529763092416b86370a012e9e201840507fe3d4a2f5c7ab068115d62f785eb0a0115c62ba857108622e5a2a9c55308292e8e302860b082906260c48ab0974329cc14b891a96e32dc430085fb1e812e465b78c3d0b8a336a3ccc7f90f312e2e40782d8970f00a42828bba96fb206c3094b719e0e17dc7824b6996ee2db25a6cb4d1bc12d760428cb2969b02f405b8d98969706fc0dc867f050e2144280481f8036207a0adc69d02b50efe7d983be9663037c4d6452f921e17dc29787449657206c2694b258d3e185257bc6510f291e762fb84010f3a243a507ca0f11652b2e00a89ac8fab00fc28687d4953f441435b4895912a2ad2549c81b0dad2a2606f8020819f04c430f80ce94b318c423a4a25862a0a3c289853a940b088411589f893af22ac1128aac93ab1fe421a49cf8ef611424e0c43103fd21d643a889b043e21a24d6c67f049d25fe17d84ff082925e63e6904d22c5254e0a0894d827a0082297c6b10a5d2506207831e9233371475f83631d7923b615e90ac91cf0a5c4a948e1828241ca229c3fb08a5227e351906488cf10b42328467082a001468c405780ae014c0ca489d81d616cc6054887808207d444348978a063e1a443c125004e01a23c2d10102360fa22d1c4070f0a3f7c49e4593806210f22c5c413139101662e780590b4616942c585930829016680d85ce800b001402c47ab800a1eaa41ac0051069198e002866290d700148b54851800a344a1f3c00507cd21360028ede87ab00141ea484b800a221a3ffc00522cd149e00285268f2f001454445ab800a16aa3cac00521e11bce002904a8d8f00147ae46b5800a3bfa344c00523350436002810c8d07001447041d9800a076233fc00520fd19e600290dc81cb00140724671800a42022e0c0051eb513be002901289a700143ff44d1800a3e62267c0051f4113360028fb4887b00147cb40dd800a037220ac0050d11065600281948823067416f8f6f203d0c4600285ab174507fe40d86148327013c0ff9058831f13dc29f418192fe10f42258928800b00140c0890483132ab4222891a8303001426684d11f96296203fc1e70d0501ae60b8b4a8077105419140058326212c277818f000a17044a68c98800b063c0c08193109613bc01d8c99191e2f4c5b4806b11ce001403f8b87190101fe0f68795030223b40c98be1004e14141fb87b9169a314a035c1810326080c7f08c81174e133c269915706ce322201dc18f030219e40c484cf09a60b6401d82031fc206f4009801504a2241c27d8bd71a020d741b38d24807719e40c482d90cfe063c42584ef099e134c47384110d6a1b1c035803b22ae1e5c692807f171501ae208802b0d8e239c0c088ed0ce234ec6278b8b1a02273c18880d7036e01f403590230f711b1e5e981808d6b19e40c482d9031e2f5c338c181109613bc2d486708d072d343dc407f829600ac03f8d3b01ae0c440c0806b0d0607dc61b8c75036a1b1a341cfe11a6d19fe0c78ce10b52060442584ef0cf2062416c8671920e093400a81bd057a195c2e8418f831e10441338bb1099e13440c088ed0ce2458c0c7841104ce335c06b85990622239c2818795005630fc0db807d0cfe1bcc35a806b17a62dc233fc4cf09a615244264671832631ec1338be0831f06041018fe1031e099c6648bb1099e134c8ab836719a1063e0c0820311da3f8426784d317de2e448ab8bf48303064c0c08679031e062433f8c790ce2330c64e826717ce1044843828f05b24322338c181032631e42d4867f031e19c400281bf051e1a0c12646718302064c63c86710d0719e40c482d88ce316a40c7867f120e093400a8f8d051d064e0c0884b09de064c26684d109a619c412e825b0d0621445f384191fa210442ce837700f214e45a889788d073024341894090a320f420846718472060442584ef0cf20624338825f193a0b5c67085c117a6335c5b88027107a239c002879503da00fc43583f300d21aec36286f70e96435c3dc823b1992105448c483d8c1a080c1634687802242f2341c833198519c60c08c9d17d220cc2084181909613bc4e081810ce2314c6738bdd04c23162338c18104aa31620c0c181052626b42ce8193031e19fc44b889f018e19c4146868316ba2e4444e812b016e0a54428468384ae31ea338c9c1135a1a1c3418679032619c44ea883d03f606f4008821903b527564e085a9030226b42ce8193018e063c14986830cfe0a3c10d8f77049e00540de85390969227e44b89ad0b3a0984180889d96ba06040c984cd09a22e4406380b71142227c2228852912f06044e089ad0b3a212c2778193099a134401b8419214a225c12a830116d2031c5d380b7113a228421e889e912f00dc843884b09de106485281930d06086c149867f031e0a3c7e8859d1836)) (q (ReplayFast.packedGroup 6 0x28241d081d308c2033487b8b7310390ad60ee8f551bee0d9c7a441dd856a2fd20e9c1d301960ed434e41d383a60ed45c191a90199074e0e983a1019a416c163879883a7155c87b8461019a074c0c98c3e83a716341d0858713a2155c2ad90f711d2033417e81d32042027c0ea81dd0a0216942d786310ffe12f44a2481d858e0a3240ac91b01de260a3fbd18d043e0c9a3d2c01903b51a7606687a511ba2fba230c557019a0bf423083b50ad61a74352867f102a165234ec3a108c223c41da90f7019a155c2ba82c7051e3ecc6174461819a155c23087f715261a723fbc5570aea0bf42c3858d0b1e19fc87b88110a2e0a3a34ec461019a155c2ba83a11fda255c46e828e826704cc2eec2ad1389118606685570aea0bf43d28461102a16c42674461819a1e94352827f20420a4c2ab85750ab60e8417e8c6901962ddc47d83990cfe1a2430e87f718ee426c7f08fd116da1f6447986110b6e11842ee87d91436007c61e8ab688c320744ad8461136a007a230c9d913e225744f5869d026211824c2cac505de261263bd12b04a131a61d08fec8f4b0b1c1d0c7a504020e82527cf9d21d91e962ad80cd07420af417e80cb11f616445ee8a4f0506105489d87a50fdd1fde6599157003a3e7a3d2c95716ee31a4212842316da03ac3d287f6949f032c06683a1057a28261da8c788d1b293c56841578d1a055a31cc1cf10310e8606683a103f218e246ed17f235118e62ab83a10aea01bc17e828f051620640c1817b0316046c87b80871bae16442c49157082a18e429347998aae064c2c790f70cf715d414743a18aae032c4ab88fb0aea1644629828f039e2d2a170c2a9126103362ad80cd19ea033410282e086df323c504836f1ba505062d58436819b3ef417088dd1a26033410380cb17c2255c47d8c0d0b22155c1d040cd85c2033406180c50b2216241da8d1503f20b8468988dd120223a42ab90ed184605044818d4110210506037806d16b213dc2f685d118ee19ec0a0842508da164a0a0c67b028206543cc8ac9010d31de20a8b8b197e326c1ef825d18ed0336170806f11d2345487b8b731a2643b46f88437019a054c2e883d7035a12f47f484249a2b1fbc689c8dd05c214e44b04d0b93ea0a5415489109a03336c4dc849b13550b862ad82e096d7039c0ca4b65837207a40f18b64959706e462a81e516d5207640e89e31a8a274a170c2e1159633d62c780ca988f37441b68efc95971674170cfed01962ddc17082fb11f616441698acb03792bd64ac89e905da274a4bbc6a50c2525862ab8a9292273c1474c81f31b1d1ed632388ca85c33fb4065859111f6155c1cc895717c223744bb87b51fa23ef45b482e08c8f311c57a42e191960b847bf83a1854e43b2170c64719ea0b841d08913092a2ada170c96105c133d67338e9903ce3c125e6cf1f179a3a82676cea119d73a6c670c36d1b8128266478f0e92ef155c46e8a9292cf25dc4b64961843e0bb416f8a0885c3087c4b082e112cd336e24e84a116690916122903c92ef25dc4ce4cd1833a27ca53fc2eb13e50f7e12583df049927ce349906a91bb156c46e8203057d237616086a51092184466889f30b6e0edc46e8293165927ce5bb8be1019606b45b6816708322b3a066d0f716e6033421b83d71009271e53f8b0492b7271c4f982ef12b5286e5588a1b13c6087c6e54b2d960a266455884a10c8123762ad88dc8ff31fe421b48dd91ba0b02489c4d5166625a46a248dd857e14e435288490c2233440658be116ee255c47d83990cc62e8c2ea861d19b6338446e8b2d1f560b4a46ec2bf11ba14e4352884912261842670c1ad16d210648004cdb99a223ec15f85390d4a21243088be11746187406586630baa255c5bb85570c76054c66b88dd0a721a94424861101960e64489c5b71986007c4894cd7835a12b40b34cd59a66246a668c201057d25de4bd899f04d225da664c96d14920bb45314c3d83560c9c00f821f144115962b28a568d2303941f3401f8d22007c26c4bf5987a3d1c5fa4cc3a1ce125442b4cb190021052657c0c50186065243ec87d08291a16342824a994f206c8274c9d90362fdc3268414993302141ab44ef837213ba61ecf491e8e37b24f7ce6903da3642122c245057d20764f489e309322562236c16702d200c440e414189ee05042368021027a3f72490c183010e1fea0a1c2d9027a26b481e41418286050431d48f3876e12f22e7c01d19650d864f788f3088a27ca15ac36f06c20dac6f442af8f2a173a153c7ff22ee1402099c133056a0a9c1578920856b0ad453049038bda148a15cc11d18790ad615c82b51205323e6858f1d06da3762646c2fb03291f560f687d48b431a5c2d04c89a1da2f0c2a04c7b8d4a18443408c7a9903278c477844513bd31ee3528611237619d437948c391862c9a63cd0ed235245fc5934c759d6e35f40f68e548bbb26d42ee435f92320db41af8dc698d300dc8b48c5b820231664028b5095bf2a7450f8afd20ee2b7a090c12103161c02629c5750519313e86a810e987f15d41484c3d87ae10d261bc6831f810b5e5e282d698672e9c7274c1b8f2a16ac2114c178cfa19bc30a4bc38a2a45da266c2fb082a13345e14c118d02063421c4c099e1617e47a64bf7903618425fac35f1be92fbe67890ec97d3038c4d64bc18bc6077a567c6630ba9) (ReplayFast.packedGroup 6 0x1fdc499499f95d22aac4c9856316c10b9617282eb05ba2a92397c4810e5d2166336899e8b5f426c42c903d05a616bc6834487890e12744d9499f8cea19f443e496190b2426c3e649599b620d9c71948098ab2202463046b58d6a1572490ce711e4a3b9c2148f28923b19d433e868110f923962a791bc91b32c9412744bb8f5614020eec8630976077246bc8d7011a26da14fc63108f90a6614c829f05560a545424299853e29d414c8ac2912b2dbc62b80b7175d0a7e5308a4b053e28da43ac87504ca096470c48759c76095c776485f805e00a46ae4857969a02f405f8d508fdb370c75880b91af919c633889aa8237037c29340978236155c549811b040e04cc04b433d867a0cfc27a8be28d373a6c304cdc106e23a9204bc0970c12046c10380cd0c8e21a42c483b10aae1aa454989e7121a1fb434d881109c60c4c481851d02f605fc21684368d37276c7d884a512b2455c4f0808d06923752304c11b040e0334304826d10d118264cf860906da239208dc0970d52161c08d85390a6a1a6c2ab8811120211ec2ba85b105151a6e04b858f0d5203342ad826d0d36415c42b469b988e3c0a08dc5870d36217c2ab881b0235217e099869b8b1e0334676826d0d3621a208dc539139a0bf481583150236217a432c9f51a162e8242fc6a510ea149a170c89523420b84530469b8d36217c1b6891c90bf353c0f28db690af2194616885e90430a8c664401f892a007a144c28b051215d40c5854f12411ed60c5892089df148c26644d384ba099c70b4097812e258435285390b0e14cc2ab88111036270430a84d3046a13bc6404097a1da33c44808097040e1ed204bd0ed19e21fbc2c785870b1a025c29a85570ab6211c61188211be208d4266885711b2311c7b640978b1e16342c390ed0fde45c42a089d1191220840c590e9012e0d543734337866e0082534cf051dfa14bc6c741d383a629a24f7c7bb13dd279e4f388ef088e277a0a0cbc30a0220840a04a6996be21a2531c101100d24766c981e51cd91a6e74d8d9103ca39a20c0c18112390d4e808835281231a6c048442d87a610b45b249ef894a3f72486c9dd11de11344f343bb819a0eea136c90d04da3a824e7c6830a0126ae36a85008c13182454b81f503d236f24cfc9ef1e2126162ba828a8e9300a40178d5a8c13376c6a781ed1b6d180e3a385f7139d134e304860309a61e542ea460b96d609421b7c36f191e3c2a224cf3d1c6a3cfc3a48ee8869b11244c28a4a85470d3455b82ef130509f6725827d07fe0a8a1d0c60b0f2a29a21b0c36107410d3617582e9133d0b9654682e515a10ad689188d914c50ace52d8a4913f6297c1a68a5483bb077415a8c2905651cbe39789aa94d318ec5d14519843614644ae4969949629045358a6912de25a4310849919a131a6796840107e23ca2630c6510c9a11ea614c3711851117e098845e91bb060c46e4bb18a9e03a209ec13d176130f617e8b6b219930ce7058eb904be3a4a610ce0f04ce3b525b5c0e316d5168e7058eab1d72168c7494bf58ad2148a5f7c0dd02151ff632681c30ff92fae35386a30bad22fe35388be97d30b1c15f86a70bce18425d3c70d046529de34086730c250c4e78b831314ee0d946ea4b8383aa17625b2c55106a92cb67b985a9164b039c0718c8d04992b2e34f8612958b249c52b80ef1325154e40d87fd164915462a88552923b24744934247848e0a421f1c46307c5248e491802f005a36b22eed14f0ab90ace6f583691e890ab62ee82ad056629221c6c38d0ab92a7e2e6861690071fa4401895c8613158c18447d381be1f4a53dc4b7083918163058604854f41241534a779e2e374a50dc497133d28364ec855c94131a7c5be4a0195d2249c50a8a7b0fee2aaa4f8c8510ab9207e34f86588c6b05f41cb447b85fa207a10dc7e9104904fe09f847b010e086a1abd18b06b20d5c31a8ba28fb31f646dd83671cf527ae58c841493b313d429f411d887210cc08e8a4c936b3aa470484071d3525fe74d8e0907ee3a8a1fec3fd1419257634f8c9c87fb10041fe8ec092b71dcc89a494598c23a9c2fb8ea8924737140158e0c923315d440c48fb884a108c25283e891e709fc33f846091e3141467d831c8c0b1814428843091c33a7c6e083671d3523760bd816090eb1a944bf458387ee160a1a6c39d06991fde0d187f683bb0e640ee4857831a2fa240ec587153d168e01785a28eb313ec3ac44ef96ca2b2a051c0a311c1070e0df84ee836b06d40e1434d844e0d323fbc563140105b6066816c833f067c61046b58a961ad23ecce771cea0d8c6dc44619022200429143b7a1c2336c4d5435f86be246476483671b910ed67d281d521750d861fd836087432e9c5f54361880230ca193c423084a12b41f44221819a01da0e9c875044208ac50540cd876e03320c9c19914ed03362ad8c69019a0e847e88b68819b074c0c980cd0bce1a9430885b708c231a44ab86f905260e8446e8399076a1624344861d052245fc40e81d51d8a2cb43ec88f11986007c491836110ae0c9c10f87f711e923c63ec8cc31f523514491481d91ba03340e985e70d4a064c40e48dd98d2032a40ec2fd1022198c30841938b1e43dc2c780cb03a603342f3846105223ef40c942b3856624123ffd02f20b11a764b4869c8f331fec146469da2462ada0e9c461019a))))) (q (q (q (ReplayFast.packedGroup 6 0x43d2221c64d0ca21e5a0c7c973084903ae221863d007a0f0c11782030a863c540c78951043617d4306860f1d8e396c75f8d831daa2d048128029121e1edc3a185990b361ab47678e950d7a03ac58d4449830a0e5a221c03d077e150c687853f078608bc10d860f0c0e319c341884d0c5a3b44224883319f90efe101803c8427451c43582130d090c0e4f4849313c50ae6227899c85671dac10a425f83ce07cc6b9422f9ec20eac1d388ae83bb004c0de409d8b7609aa04acab71612089c510403d813a025401e915b0a3217542e89109077d02763b687850376025401e915f22b6157427587c10a9a0ae40d7894b21b20c0c05780c7019628ac0ee8b69013a026c7b583990682300c7f182b513aa208c15982b5045e097c15e8a00860712d415a8822857302543c2855d0a9a456c3e084eb22be06ec01e8293112a02bc0d880c7019628ac5bb809d100a0e641a082d910420c0c41188211006235440b82b90fa6129423f882110060a4c12f82bd1266110c4c1891b15161cc453944438fc627cc551861f044e286212fc47f11ea2b7c416825f088523d65428f2c84bf17dc12f8eea905b20b44909173150923564c98aab142a2ce457448958f0a02548ad87c109d612d441088239b863aac1b38eae902f109420e80e11fd10c0e52a8a5f149227ec113830290070fac03c8c408fd31a9c5fb47858f0a06fc0dc80950a311e160fb876d97d200f22d1c4db13e108be3b68c68845b431459f83bc8437168c11788b1045a226a04ac095007a1a8c16382bf17d2086c17e86570c9a2e8c2b98a2d09bd0a465558ae9046222a2123c4f722c61e1204ac03d205a15640fb8247194e1eec25882c102f205ec04a857520062f241484247807a091c81686a300f21fa406584df0cae200a3f4c1f7007a1a8c2ac881704361fa440d8bf712ea193451684e30ae605fc20a48178582202653a887e900712d450e8090848f156417f8803048d07765bb81dd16d91f260818a628e5f208c1d388d48d73456c8af823714220e5a2dac2311501168e43489d3046227922b8ca5f149208c44414519a2b6457c5b2838c890f28fc52482df12d912068298f9d1819112624084870e5d110e7028e2f1c7235742e28dfe845f08bc1158ab2876f3ecc8bf87c1202a08521bbc1f71f890dae01b90a4812b15d404a427f896e05a20c0cc211d6104fe09f90291da104fe5de8dc506d6372206dc6b912e102568b48fe901b60a4201ec03d012a0e34224809516ee00f409f8b6906ee3f4c16c869d1882130427583b71bca3cd41b38f2a827f00dc03c810b072603844e084b8807b11245f080950a3215c4211844916d2109404a84bd07a62ddc2ae86d50a9a2f9427583eb12ae2f8405781810f9a1a742d184430bea09fc0f081bb03ee201409f803d0b6a1f246ce8f4111823cb23e4c7c91d16365c7388ee7024e084412f88f48f9300bc283893d06961d146b38b4d1b3516d671d8e2f1c723574281834a84ff0afc2f3827f0521168e4918eb918663adc7558a8f1d2515c62248b7717c2025401b8c5b0a320414070841d138212f21bbc2c7058207dc1bb4519a2be456c5b24475856a168a224c181012a13ac1e184b506bd0efe5b081b90c86315c44a8b908737453c61f82c084ff06f40088423113a0a148af87c8830302540c08a11207d060604a8475073611241c684750526091c7e98b97042e08640fb8185057e0b6413f81808737025423a83bf073611268ad81c9085706140b0c17d02c10efe17f8247085615c40fb8b248737025423a84230366091c215857103ee22741cd82bf0d3a09bc7d983bf182a1122123c2c7058206ec0fb8fc7048d11d68a28a11042d10ae2b8821683bb04040818c5883031a74620842b186625a20a7c2170f82085433e86770ed6037c2da40958ab202540ee81f7037611d4160869f0fd22fdc4ba87c1030205a40a78be10196257440b83b8829f274425a814f1332112c46f41818216038463e818088eb02542ac8ca7058110b60418cb283bb0afc04ac09503ee0af40dd81dd06ef29d41bb43e1946e042c3fd80df0521091e3e082150316091c3b541dd8ab215d40ee83e116ee255c80182910f9a10b42118657083d10b63e68c9314f6001a1f0c57505fa0f8467b8cfd082a0f0c0aa8aa521da46a41af842d1f390f861e184b5154a31e4876835f000e41041aa41dd8ab215d4404821503161dac3e98290812b15642ba82fd1fa20b1c34f904f012a1fa428c895d037a195c326881711c6004c0b483e1145a0d6423a81dc877f16041df49aba1362f6c1ad428185020a0c4d5818703292d9630285d096c30bec34e4b5f95662c24176899a969b1ac444b4b258c0a0afc2908b8290770bf45938dab070a19fa052c0a510751ec642887b108290e261c4915695a30b744bd4ac38662173a552d0ed23520cd45284a2da34e0ef2481ca2d22ad173e19a890287c30f8480685cf1ac92a5e0e18824951b247421b476d8eda0fbc20083671ead2a167998de68f6f24f428387b682bb057c0ae81949507297c1d5888294eb2c9c4b08f9c946f004c8a049f58a2621324cfc99f142927465748a01075622a2048c99315562ba450a8091115127068af84eb053d26de341853c8fef24144fd8a5f14921fdc51a49b3a1923df42d890d893570654168860a92672adc5108b091506) (q (ReplayFast.packedGroup 6 0x419c11741879fda0596816855b02ca0f0c1178137029e00f42ac908b04ca0e2423981871fa205a21c4c2290266086c75042658ab600f42ac820704520b84781826d1136202c44142298d3e1ff45044187a05a156c09b814f007a12dc416888e82cb40b40d680c6829f293c2ad902d0ab2053c32b86510c9a09941e1822f026e26bc1c4853b14521e5c28983d518c2061c0bf82fb037232b40b28c9318ce322c13882288713171c41342658b3a3dac5a8414fa05a053c0d6859d018d053e52781bb205a156c11783c30ab2293c7c589af0cf614dc31484b707123db485d81fb040a09946768f0b11fe3c8478d814f124109962e18f3f1d623c9c79c826507ea38d40a788768b87098c1308ed51d1e39fc4c78e4904220c040a78872871319ec52785370c52156440d863d0ab640b41e1822f1f1626bc2fa88270b2e2954426869f204a07ec1c48215029e10aa1c4c81d13fe0dd475f8e5b1daa141c2e187b30d5a0d7c1c489551d8d295617f8d2d195a334c13189ff18cd19ee7c589af205a156c11783c30ab214ec514901b0a26145c52a908b14c63db412880e30cf60932531c9ff18ce213409f4a5585fe07244268f6a949f3f44527865702d1293e5278a550cfa1a042f1895894ab04dc34f8a53935e185209bc137063d293e2ad854293cb3f4446cc20313c90176160805d058d109626e842485030a0446c4a378c2e45524e7c657055d1a86350864d0aaa161c57b89ce8927078410d90c52242043c0c58a370926150251bc0cd0d52139c76681d292d725ac59344e189c2138c35483bc87770ee438f83bc87730eec1dc4a2f8ac20e745174a179fda032a3eec8e90079161611387dd0b0928166ee8f1306ce3c62500cc1712b1143e2878049130112be28784ae8aa70334434453d8a9e269c2c7853d007a154a4f8cb2b0a7503960728a4c8a6312941e9853109c619d47b249e583f6081404b49d7a06614ea4e2c2ff03a526be2ad803c91f7306c47d444993561124169498b866a10e213fc27f1316288411288b48f8f275c50b42b191f20ac442a419b93062abc554819b156d0bde4fb8397030a05f40c587c70d8d0bce17b82f314e526b62b98630879f229c44c889b079e22d24c3c98703e6079c6b347f7819a1fda4cec067200e30ea272c1b109c9262e250848d132d26068b78211174e1bea494c7ef135e43b23f9c99d156a2bf43f98b0a923f2acc4cd8afb0fe62c22488c99d132a111c46f46afa276033401e42b991be0ae44cc430d861a010435744af8422012425741b5861a084402481b48233260449481191221071628681c49143150c4ec8d0f141a206c426485190364432422c821201e121a373c7ab0685121e243885105d22b42216c42d0dcd11ce5e68e7d1da607ac72d4085872e02142398186905b195c422481f9c2620b46ac447388e60d6a314c629103d10ee48e843a90cf16a44b446cd8d9a03da428c98b130511ae2358c98819303341cc80c90e5d0c0e18189c4818f03340659189018d16e62dc88508ff316e43fc81a11141087e433821e87d312b40b4431186223e4c1f448e383da3b723fcc5b910a2247a048c09103e6079c6b743d7803a0f5c3fc47c391c61f0a429c1c7218921460d488528d6b1ad44d644bb90a212ea05ccd7f017237124eac1ed1cb927466a681ed1b6927061d182831f5d26f675f84031c1d0b9e25082e6933f17241c5498f9b4e37e405b8ed483bf070c0ef498d9fc200f203fc50500fd261e6cd81e51ce525361698bdb12990b1616280968a5714242954523882a148c3184977928a122c5304867940a26f210fc8671102087c43649759dfa37441b38f0092e7206c4bb49598ab22caa3f6c6570719090e12187ec861f0c3c81c810910c5231e4ac8e2e90df172c3268651152d21162ac865516f901fe014807e8c671a8c43745cf8276335a2b9c5730b9d0a1e336828685df0bbc42242458c660912067c491019d01fe286807e86f3100c463419b83360de21dac3b519e125c65e290d88203040c0808020851b1ed41464969849e093407390028ddb1a8c25386ec8ed71dac0e447198e323ac248ec66d123924ce4998a5291cb426c4729002926717ec3008f588fc72f1416c448b8fc6122a490c3f510ed23566048f4a912b298443ac8751319205e74c8ea904ba3a423f1c7e31c2a098475c47e384c60994705448b9d323aa41338e088823122c208427f902e1f8c4c74137864209fa043c137010d20b60f68dfc902f123c2508acc900744ec01e47ed9ece00823f1c48d130d1ede18f803c8f0b293c160476d9d5a395475984291d251cc600a8c0b09ee320a38bc4b323511af600a8ccc8d6b0bec125468580a2346201ec03d1fda080401e41fd83fa3fb2307c6a31fed14fe04f8fb302d90efe1db8c0c84930774431418f883a063c1f440eb8f82092415940919b520794740403d812200f41018a0c812303ac81680eb0d4600f41df853f1a1e144c0488ff717c22132048c03d01d60efc4a8854304361834687860f106639bc10b80908c1f20cc50e40bf817e02f46a9460790ae1fb228cc7170ab903ae01e83bf01d60afc17e86b481d700f407583bf0a322d445f08f6b0c9e1954341853e8a3303ac065839917c20efc01e82930a86343c4a8860d0c0e2cfc426822307fa20cc4cf842519ee33f461b44938a26) (ReplayFast.packedGroup 6 0x2884893873d0ece14e42af86770ad2159c2b58a13012610c44098843073e258c1bd834706922a4450c4431889618442188a14885f15ac1dc442187520e9c44180cd14bd10762b58417819a30521f3cf690a02073c12743e38a9615e21efc09f03910f2621b84350a3a0d021e3ca270e822c02186cb3d040d034e1bf8b5880870f2489d803d1b66034c71680431ac244ec72183c9180a0db41b383711c92391c72784eb0c9e19541ef86830a79034e0218d611c2a38b40f7913b1c8600a47288db31c0e02dc0db807d0b8a0f9c701836706e2391c7278b171c8a010422d830d1182109c06983c707d60f8c72643d987b211da1fec1f50c0204ac80443e780be0f2472480cb0afa22c21e4ce150792010c6b081f307f90f266d980431ac215ec70a80b707ce380c01f80831ca214341e48e0687cf010c6b08e15016e03341f3886887fb020c72843e78086358470a80b71c2a03340fb8e3b1c5a0c0444d41b58a0a07cc64887730479061e1bf8ac90725010e70a8fed040207e47168e031c0e38ec108830100861e3450540439c2a3fb41008e2d03c207e47018e3b0602381c1088db300fa1674728850d006644ec7218043030e39140da80d30566282a1efc1fb1c2a36cc7038e031c7602dc03e82f487bb15cc8dc83b8879f153c231893b0bb600741f386550b2213aa1c8c90b19460e5c33a90b6871f0e3c250849513310e3e50d8b04871726b443e4357945214ec4fa915e86a7265c4b1899120ee25ea197cd551b3e0d9c6d142f39f4a2d2c67842599d263ae412c8e9885b71d0c41f8744859b25344be8686858b098c805429b902e09541318000850329dc48042738ce60bf43408c30849313c427681f5053508d653880cd111508a6350844284431aa481d420b827226cc16942098cfe0a020e0cc1912b906464a99002831b08a42ae417f8cda0a0c35a4119a12a0b5205ac91303e207bc6cd402380461aa4273817f02f2415c041855b0aae1fa440d80b5097e06342178118831b169c2328cb08233156c25f80cd0aae206c0418a930232105423e856b10020d5c7d182db0d3a181c45488ab0882215208cc0830fe902d601180830aae1fa4354899e80471aa4273817f02f6415c06680230ab6155c546891d054e449405a84bf1be22044423852100ee198416240b587ba119425d402390fe129423f86a9010616542b4802309ce05e43f1402381061aa443f8ccb09ce05ec0cb9057019a1a7448880230b2a2ea42b583cf011a370a011c0cd2076074c2ca838b0ad215ac4dd8023119e076c0088f8b06bd008e34e82f3023224441e788a3016a0ac43e38023088e2b7a05ac08d033616843f94023804602d4377911c828322a41d48ae68107045c04141218842107208bd13b11b102f642c8432810702f42c7858d0b0e155c09086750106145440886310b56092408b4083a27602f42ab81210282163c0c6858f0b0e0e541c78083163204fa0c6c35f159204fa0a0c58f0b1a03340e9814109ce05260be8fb88283163c2ad8221019a074c2bb8141017a155c09084ff0a6618c41e782b510ad050606681d31396124c46541218b1a133c341881b0a8102f689d80cd0242163c2c6817f09ce064417f8587017a0e5460a81d318cd02f605e81b9037e0e448998097002211ca05ec55b019a04842c7858d02fe139c0c686810b0e30445e18437102208d46f883dd017a12e44e28c6718d60ff426b8ae6824314d429c858f0b1a05fc2738587102223640c68681017a43d208bc51506a604840a040bd8a2a3e2c18f801119c60d0c6f8818b031a20d438040bb94a20afa058c1fb12a1022e30b894e8113048c1df40498a86272c04b40458bce2b2a000cdcf1dda325420b8d8d0b3a3bec00080af1fda07840fc8e971cca02f405d80b10a1a022c04488e91de20d9c743821100863bcc65e804917fa12bc0da86ff0df6045c2a387550e0e0cbc10482cd19bd010e0288b3c8003105c6c6859d1df60f7c772800103e23a5a000c4171b1a167477d8eed07be3b94000804303f23a5c73283010a1a26047434043882e3fb46c640019d2e000400484171b1a167477d8eed07be3b9464b8c951d0e3fb40fc8e6510ba0844286804500861c2c387871122761c0c37b86cf0f4e3bc410582090382023c7fd86250a8e0b3413981490bfe29e220bceed07be3b9474b8e87016e07bc180807d0aa606ec17a8e6503f63bec20b80411de6414c7d283be882f01f401291a50d761afc36286cb0e96023c0a3815102963be470d84171de20c2c3dc856f07d646da17ac30103de00fc42e821113020bd4385455387be3b947e88e1b04c2270a269c1fb0ffd12de89d809687bf44ec74b8bd31b1a12dc77d81f31b9e009405b8ef10a0a134c0fb8e6507be1f52269c553007912de6e782031fc23bc401e858f06da3bda239c203037911b6093840311a10fd606687dc87bf15ec01e439390fa1b9a12fc25f0f590e263e68bff07bd061e017802d1b6505960fb82c6826f21d42698a7d1c59026e7b88314809f04dc0a7902d0ab600f40b28187009e0f0c0d6806d08da12dc41687ee809f026c816855b030e09940b281370ab206ec7d1803d00e6012c0278919212612d44328ea0813740b42ad818704ca059409b814f007a1564406906300da3ff41c98b6d01362d244168a8912664642132c3990e5e))) (q (q (ReplayFast.packedGroup 6 0x190c17e8681173a0b9c1b8836706da31ac6318c670a9e163c1e189a7169230e401e910d09620bbc62a8a1d05310d1e62b82f985fe007a177ca4703720bec17e8c6f18ae314417782cb18aa09c412a8a3085df080c89842e78b3a2f82140c2fd050232e2158c6830c310a9e2fc81f51875087e7f089ae81ef06f400a890680cb00d44c0400d96d210ac446810f043d00260938403001a0194004800b0d9a023a006c6c10d7e1b6c365800d01ed0a8e55589dd045622a2120cdeb02963c9a07ec19d171900ae0a5802b01aa166c165824101f90a1e04180fe850721a41cf89da84ff01044ce4265810600f211ec59b16a5089e113814f016244ec01e8265003e08f2132d0c5042a0ef4216423d9d3223844728486844f053c2ce80b122761e345bb803d003e400c2438e98844b0f6c03a4223824e160a109c0831525074e5238b308357141411e41a980522c720d2c01507ad05fe33e817e833717b44c541998ff213542dc419382ee0e6a0b3c28311e5056633e8286828730441534111a292084a083cf81135502661d5839f15b9007e01a801f019a088c559810314562aa45248111155e06c404c89830326013c0b38ab70966041c2df8aaa8133007c06680350222282c5598aaf020628ac55488a50ec61dfc3b48349073a0264263856305f2246c0cc8131091e337c378845f022a29cc1e28f9d1559044600f80350206044455b8a49019a2acc347891b2136252c5458983102a066417341118362227a081c01f006a246c0668b3b02062adc088862d08962aac2558781166504d640a8a48822300d400f80cd02062adc0278983155e04c459d848515661a640888a49090e20548c987608223007c0668223006a040c55b8111025b05e480141118c5e2e2c0634103803e033401a82230c7a04445458103032641ea081c0351492007c48d80cd1676260c2278ab5093218f415181a51566282c2b191930e6a15fc2db81028223007c01a80cd1676464c31e82c9056a00d4524801f123606940668ab30dca112c4c18aab0b9e23f455741038a4a1abc30b4035803e0334896801f019a0564096918f006a113c59d4035803e033401a8095025a463c0cd810309364662081c01f019a04b48c78035012a066c0d881590286437c39d86e1056e068c1118ff70ce612848ce819317b204d40768103100a04445a8419b819a3f540ac414388fe3f5201ac01f019a04b48c78159009e46740cd8143225a00d42269187096246620cdc47f003e0334027919d092e183c8c34143825a007c06681590c1e2cec615844f16fd04b600f80cd02b2050c09691870d2a40b48cc919d093a03c40cd912d00f20ba432b8e368337007c0668143025a461c34a869f0ab20c7c40d8a52825b050c00f80cd009e467424b801f019a0564896803589aa068c06682e9055203bc1e38d450e761cf41cc86e10dd2032c01a805f21a5044602f8195022204b20c9c80d16ed050e00f80cd02862cec04a8159225a3eec15490df07320e9c132873b0e7a266c37086e922ea0bba0a1c01f019a02540a182eb2259050e0a1801f019a056489d912d055213ac4ba4143803e03340a182030445050e00f86af0285056647c8227125d050e30b801f019a28ac0ac83e3012a16dc1c6801f019a44b435381b11f62347427188bf1fce44dc1cc847f094a21940a1826b06a50566066915e819f1a9c30c88bf1781007e25a801f019e0564112844282b312d4067844082af020c2ca401f896a055c00f815882af12d466a8ab102ae05662ad8ab6819f033c00f81571665007e067889b02ae2ac40d4837b03a612d435288490a7218441a382b108962aac2e48801108e0e6400f861d0c42105417d8a8a82af033c505889b06f618f40e984b502b22abc30f848d02ae1c141588a7310ca044c0c9856b07623d7a0c9c1a1155e0be4554819b073e189c1a491090eca1d8c55586e10ebe1dfc079812d08ba02dc1f7837282af12d40678159155e0dec3548a3b0562064c4c18fb1128d033e1bd84b50356204c35480cf068e055c112827f142a286424d861f17360ac20abc0cf1152055c51d844d0561055e0e984b50356204c06788a906f61aa41a382eb0e0a0ac443290df01e62b4a067c4b50356204c354837b05d61a4c7d8834702ae08940d3827f12c6286404680ce868f074c25a85b70b7628ec42485390c21055e0d58813096a1aa47d881d302ae218445984a10e0a2194320415986f618f40e984b50d52226c1a388490a7211cc1518983102a128404681590dd21f1430885b70c9111ce25a86a90b790d1e25a8a3b0d520ac422387c7089a14c4555427f844a27ec11284b50d5209fc50f8849068d09fe11284b504fe110e2ad8a2084ff12d411286a90b7616f44b182ab04d5055e1bd85bb05d60aac0d5881302ae1f1c22382b082af18f425a86a91f6214c443088ad04fe067430f8156835706ac51d844f056106ae1bd84b50d4a21240d58347868e0ac20d5c4b5035611062ad88b483570dec0d584b503a614e435284d5088216542b58c151f760ac2220c2eb0d4a0e642c488310d1210c614a8892835712d40e98539035618743fa855b073222d4175894286f71bac44143478552069c11281d3096a156c51082eb0d26449c39c87a9068e3d7c1cc884310623fbc4b18813221228521a3c1a70552089425a81d30ab6) (ReplayFast.packedGroup 6 0x13140a5812908aa1df407c40758a9e132c26484c5007a26bc0ec85890b2201d41ed8a6d0762299203ac4c7098a2b24234905514dd003e5ea80751a461e1c89d8cff06e2350c0078d11005737ec1bf801907722b2426d83aa801f44ec67f83711a860c2c03a8d2300562e240128041092a1d5c3688c4d036e01f400780d318e634e405b80d701b2023c0218001028e45a2069c02b17121e1c26383cf081a118c0218127125501d61b384968057078c02887870d0a132c01984990b3a2f4c03a8c731a46352466081f90a9e00ac1bf80d3186a087462683dd0422180451141e39a222f4c6608b4518e6132c2648c3503c60ccc626449991d233fc1b38bd4892f44ec67f4495899613248d942f797fe0bda249cc170a96005c508448587be2fda1ebc55507ad11f65d4815688eb16ec077804283cf185c0f3809f039211ce27d8411819a1572158c2e114c2295c4b68a5b147e2924482869701e210420dcc1b905610f3e0dc83ce871706e41c5446783722fba086c1b9021907060dc81c0845306e4114435783720d5a1c9c1b90725117e0dc89ce88bb06e435040bd837202f222dc1b913e108260dc820881cb06e40724443837223ea17bc1b905ed11060dc88a0862306e418842af83720aba21fc1b912b110f60dc89b6885f06e42d1415d83720572216c1b90f61046e0dc811a874306e41d044178372182a20ac1b90aa1101e0dc869082cf06e40b343f9837218121f1c1b9195d0f7e0dc8ace87b706e443e43d7837225721e3c1b918350f160dc8bdc82b306e40ac43ab837217aa1d3c1b90d8d0e6e0dc8ba2871b06e457b437b8372119a02bc1b900ad0dce0dc859280b306e402c4005837200121a9c1b90f550d2e0dc8662869306e443543478372213217fc1b910950bf60dc852685f706e42d542f983721e5216bc1b90de50b4e0dc868283b306e40ec42cd837219fa161c1b90b810ade0dc84d0856706e421e40dd83720372140c1b9082906560dc819484bf2b541cf88a882a7054c1e98c5e844b00cc1124103820611d2111c4170e5d079600981e4843f0adc4c441ed8aae15b410c87cf030a072c28084cd0b5a0b5a0f5c1b9109214e4352856d0c261e5440881cb0f9d07a60fb81bb01d5079e2e383de83cb007415941ab810640ea0bfc2c7012d03de2ab86a501062fda048c1b90d06070c103402b86fe0cf2006c25914c100260f08fed037200ac00681f10c8e079c0d5800902fe0c6c0f0803d037a155c009836d1ada16442c4836706e235ac0488dfb10c62c64291847b10360b0a006c00902fe06ac18d802b03c235c40f18647130e3f4401e8d5f20321f3c6bb8211001a099c12d825f01ee362a006c00d12bd03de0de8013063600f42ab80f721360d6c1b38da4801306ac0bf802b03e6079405b916d1c0200b44c3814b001106ae01581e1035607cc0f28fe11cf106ae01581e10356079c7f08d68835707847f08da082ff05fc01581ab03ce352a0d5cd5702ff3f94015c17f005607840f486471fc231d410f81bd00263a0c431909b056905fe0f0817f1fa2207a0bfc02b03da36d411181ab005607847f08e5703d61ee43a586df03da0d9c1b88e591cbe153c0de8c7500260fe449d817e844700ac0f08fe11cae14140f689d10502397463a814b04450a0601581e113a23f8472b81ed06e217f472f41eba2da100c40f41e983ea07a4730417f93aa3b5a015c1b91b0e07846b181eb0c8e00ac6c481bd13a2004c7f08d7f043e00f41b6836706e2360c6c08d850b22162458c8ba317b900ae0dc8d8722da207c14089d1002a004c0f08d6303d6191c7f08d7f080e00f463a8d7504ce00ac6bc817f06da0d9c1b88d831b0236142c8858913d50a060f081bc835736244718e62830f06e40418b490cae28448af854d09a214ea032cebf00ca3c9c7468f0b006e0c0404d8eef059609541668a3c81373f4401b85a91eea037c3b5809b0032047c0e689190bce15642e8409b99ce037c7ba85a918063f4401b895303221b540bb83e7013645a2032cfd1006e2f4c0238d9f007a39dc01f88331e9614340f08deb1d1a1f3c05b806480e307ec7a8405f80be35744748e2f030e0a0402f8d5d11d201c44d78e1d0cae010c0d58e0b1c7220b42fc82d31c6a15f458342d380be3574474807105f20b4c46342f98372017c6ae88e900e226bc41686571c3a010c71c85f9112a156432a864f0356382c426847b10fa19fc2f9851f045b08b400f42d38bb60e0425383b88357156c038c05f1aba23a47178071030f38dc1b88db080e306e41408e3900be35744748e2f1c1636c4463836d0a9e13ac71a857b019a16242c880711c0a37fc0f38211035638c402881868357340c0d5428180be16746ae405fa27638bc02f885f1c1638146d888c7016e0db41b88e351c6e0b4c1778e390a0a17146ff8b171c620104140845a85df06e42a7858f09d60d5c450803d169214dc50042d39c1607cc169858f1c710b4e70581ef03ca38746ff8b7900790466169818502310b9e30690e28537007c74c425985360962140c34b087e09fa139c42f078506e689d82f9050231540dc852504e50a0617c82fb135e0ad462b41b98c8606e417d82ff068e0b9c6378bcf06e234f46258211050200f45e980cd170a02dc43691ad10e10a060dc821105f60bfc65c8301140e195c14042e785f2)) (q (ReplayFast.packedGroup 6 0xe07c8003177201645c78791028e057c06e802916ae1a143e4801f173d037602c8b8f01ba2f2c03a831b03e22f441b289e5029e13ac5df415f81ba2f2c0698bc700ea003c26384c9098a1d0c3a3876f0ef61e0c1e584510946165c2fa890881f3000c5dc80dd179601d407c40dd80ea000c5dc8059171e1e4400784cb098e131420c803700f2042c0af80dd070e2c442548b0e81a7003c02c8b8f006e28ca03ac075001d000e007800300eb0fac1fd83ef01a62f2a001c0750d5a1d0c3a986b300b22e3c00784c7099200dc5198bc707960f342768003063901d602c8b8f00ea12545c98b9516ae2aec5e8418780b22e3c2ce908710662d5c5ca81a91755016602c818717a101660f18bbf0a9e01641f5821d0e861dbc8da8bc703a62ed43c880d717720dfc6fd835500320f4c19f4187843a1d1c3bd81871796074c5da879109921314116421d830e2f2c0e98bb5005e01641f587910992131410e877b03e22f44116c58f08a600f40948baa843b078c5df8753030e074c5da802f00b20fac076800f099613240f8841f17a2169c18e84e9065608dc28a8bb8830f074c5da802f00b20fac0c3800e83e3141418e41e383a62ed4017805907d6003c0f18bcb030f061c2058bd1178e14147d691b483c7074c1b28bb483a70164007840f178e23a42048b5681f31e4426581d280b301645e5879109960ffc18f8bb501f22f4406b8bb903a72b541b2837f177d03e62ce805917960ffc6078b5680b3003c02c8039176901662018791001e01fc5da80f916ae074c5dc865700b2035c5e840598b1e284402c40d781ae2cba0e9c7910d0a1e4400784cb0992131432b805915aa2b8c57384db09ba425c01e8b43055d01662c780590aba06de2a682b681f3003c20480d3a27a2f1a03fc039001d01f6874866d0a6101d626584c91121003e89d807500fa1e443f083670f16153c00787cb0236020c0f18356801f01f40db87910fc2003c1b3878b00ea1e4c26385250bf2046c03f825d0f1101fe11e82630e3901f603a81b701a6003c0e9807d043a00b41b3807f1a3e32ac66781f10bf2098c047c507127a23ac3a284f10f4101fe11a821d03a6003c0db802d00fa01d426484c50a9e023c03f8cdd0bf211445d6893c811f32ec07c8ca506fe0d542318c07196901fe11a800f036e074c10e850700fa034c180826300fe023c69a87770b321dbc3d98fcc811f098c1e7840d011e300203fc235001e06dc10e807d00ea034c26381f10bf201fc116823d1a0a0976231861715f908f63bb85990ede1ecc3eb422d86fe185c1164235843a074c069800f06ce0dc403e807519b234fc65b8d1b060207c42fc854f00fe34241bf822d141225cc2ae422d89962af210ec00f00ea3284663826300fa28dc67c407d81a6163c03e8a290a76145c116407d80fa163c03a81e38aba1a7c0ff407d81a6163c2a789d900fa33a462180810eba1c24389821103f6307a03ec58f01a627642a781d300ea0d9c6558c4900fa08140fd8ccf16f6309405b82f483a7003c5da81d30b1e078c2a789d9177e2e64040874d0e86243c1028b5683c7074c2c7807503c6145429d8c1708b615720f1c0d3036e074c2c780751772078c42884cb0992150c29d81e10a2e2e541998b9883c7131c26484c515f22b9c57881d9923a43a20e9cbb517a201d45d580d3001e17e45e88bab03e201fc5dc81b5876e007a03fc95b172501d60db80d3001e00f42bd855700ea046c2c4858f0b22074c5da8bcb17a20d945df807f17a62d5a03fc4cb036a01fc5dc8b171729074e2bd81d303b202dc5e98b7483b3033426584c5115e415445341d38a0e0dc40168d3f180e24f4698874517a60bec3588b810a0207cc295411b8f221ebc1b887e080eb00f42ab800f00ea1e443f08367005a1e2c08d8463180e1e2208dc4c7098a0d542b581570d522be203ac47f007a155c4d78293036e003c33284c702de1324262858f0b2201d408d81d3046a29ba0e9c4cb098e415410e8a668237163c5e885910b12003c265811b20aa1fa425283ae8237132426283b915e20f6c1c584690c6211940f1407581a606dc01e85570b12163c2c881d3135e0a4c007811b06ce02dc04681d900ea2f4c5bd41d988fe003c33284c702de132426281d9043a08d65a38b3714fe4234346421d801e132c26390550fd22c842dd8b1e83b3132c0ec9055094a12a44d041d988fe0334332816f098a076459a8a7f157d076600784c9098a12b44dc89b10b76423446b41d3819a132c26484c503a6076446288cd117a0f4c1ed838b08d218c40f1c52105ed07660669055094a22da0e9c0cd0996131c26288d320aa22ea08dc03d019a16442c785890af6131c67c8503198e2f4c6218b7503e6009405b8bbb19ca0edc0ec825d04ce31fc5f681d306ee046c4e08c1f042221e20ecc0cd0af6131c2628885046a129444441b7801e034c20087e103b200f4066858f0aae26bc0db8bb507d6132c2628cc717a62dd405b81e30972222c84d82e483c7033482a87e9105107660078401194206dc0ec83f119dd076662183eb198e098c3f083cf19d202042a4875d0e121c5411e896118fd06de00784011625034e00780d3173d03e649e80d79f4e2e4a069c0d318da0dc489d8c5c81a71f9426484c522763174016840106ce31941778c710c0624f2047c5fb0992) (ReplayFast.packedGroup 6 0xc018836701b300e4018840317e5020626384c515f2020400184c5011a036406688ae81b301d41dc808101b2000c018836700722fcc0a58cce81b3036400783511691020604084c51331036604084c513320364018800306e2336206cc0390006052c0a88bfa810300e40b484c7098a2be40078075095a1fb402cc65707bd00e603a80590772020402c803900fa003c32b8ca9098203648df85fd053e0cd41c840818072020400740d9898e131457c80598072003c02c8081883201f6018800306ce0dc468d4059807200c4001836706e2346c6678075001e195c01c8ce7190e03b4264805907621574371842f1f0231242f282cb152900ee298866d007500e6040807d00ea003c2a780f901b2104c0868039151a02f40bd837f09c60ee201cc4c9098a2bc406680750006132c26483b11fb200e2086c00f00ea153c07c80310636131c264855d007a1934481838118c20f6c57784c9098a444408481790f7629b45438aa10e462b1a06cc00f00ea153c07c808101b2169c1f282a108de11c41ed83811002462c5088013009e0c3a06cc00f00ea153c06c80f98ca216442ae40d980ea003c040810d070203648df854f01f219341ed40f980ea003c2a780f8821b153c48180f987be157206cc54f00ea003c1d8855d0d4619340b58280810301d4007808101b20ec45a740d989921314578807501020dfc1c0800f134a106408e84790cda117a040c00f134a106406c80f901021314265862b1621020600789a501f201d406c84350316020207cc0f9077201d207cc07508d62b2426e84db000b00141d540d98996132456b407d80ea003c7ba8c9301f201f400789a50996132406c8f9d15ad036600789a5098e1324262837f17fe2bbc57f8af080fb01d40078f751926131c26480d92222043403e8aee81b3003c7ba8c9301b203e600784c70992106420980f8821b132c26384c91f3a2c5206cc0d90026429206cc5a91eea0f942f8812301b20dfc21c40d987720d645f5841480fb0dfc5ff4075801e01f43f38075083244fc264810d0f12131c08d800f00fa1f9c03a8ce70f3603641e687710ef213142fa845082370fbc018407d80fa1e24086c0310636046c018800f000601fc1b3878a80ff153c49d801d149901f60018031005a003c1fb91b50d661d1c03a865706ce1e2c275808303e21f2a03ac0310636046a01dc66b02a500e64d1808d117100c601d80310006132c26384c9098a00e45778af115ae0ecc455808d132a12a409d81af02c500e6018803917da00ec001800f0996131c26484c500fa01fc679814d132226644cb83b307620da4674835109d61944316807480ff01f4018803917da00ec00184cb00fe137426d80dd021a348456a899101e22492086c4cb098e053c0468991132e04344c9414f8996131c45688a9114e04361f9810d06f633ba06ec4cb098e12944cb8ad907660234456407f80fa131401c803117da000c4cc814b198d01f6018803917da00ec26584c7098a01f403f80dd15f22b6c2568ae7021b003c1f98cef0b4e118c8ac8331054a3b1206ec4c7095212cc4958ae501e6296a03fc4cb098e01fc26e84db095212cc56c8ae5070a0e1c1f9840719dd01fe00784cb098e131457c8adb095a0e1419a892d0fde04a4318839b194101f601c803b0006132c2628cf300fa037403f8ada81bb00e4679803b0062000c26584c7035e058c09d8ad900ff0dfc1b48ce880fb00ec01884cb098e01f481681af02c6061409d8ad907621ae203ec0310e4a003c26584c7098a2be456d87df0276066c23b4039807600c400784cb098e1324262807d007211fc03f80dd15f22b6c57887df027611dc1988163066a18d206ec07d0e4a06bc0b1813b001e131c2648aef063e25045608fb080ff01f423f8725001e131c2648ab900fe06bc0b1813b15de250421a407f957201f423f8725098e1324262831f15f2188c57840398062003c01c807e81a702f423c8b6680ff2fec00788e91702250403f407d8006003c47484c7099200e418f8f8b12820fac00a807d01a62d6c5fd8bf901ba2f7c2d48907049e03e68888f9d15dd037626584c701b22a9c5f88ab906d22fca069c14d170201fe2048d3080fb003c01c84cb098e13242628991133226544cb807d066a2ae452c403b8062000c00784c7098a1f843f3803b00fe1ebc0a689990652265a01dc7e7001e034c3d7803b0fb610242fe8788807700ec00740d388fe05a2040c037083213742334059801e16dc33284cb098e05d40b7865f098a2b6456d8ad50952129c4c88ae1203a0bb455440318006003c018841b076e007c62e4031801e00c420d8ce48063003c018841b0fc100c602c803080cf153c2758b490c9a19441698bb3046e240c1c0838c80b301640338f8f16e9019e02c8025008212543ab86c518ba02dc8b680668063016467c8b930ea61e0c3ab86c5010233a40188b7500823f440f08d0d18b902063a8875b0102310a018c00f00620d2c2ad8b450ba2212423040318a9e00c400784c7099213142758b490c7a19343288cf3198e054425183eb00ea030c062804f021901d61e183bd205a0e041ed899480b3106c0074003801e01645c7800308362ed2001c00301a62f1c03a8059171e131c26484c522d22e941e887750ee21acc36287790e8e061c2288bd10c021ee45d5914b16ad)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac829842708ad00a606f80371d7e149401480471cb6002428680d104de3dcc06d8ed4807301a470780371d7e360c3dc850500d63a847e8804703c200e472d406b80d2383c75f8d830f721d0c3b785050a4a00a407287d11cb601ac52b808f1daa104c76783fd225e3b1c213905280d70954758406981da035475f8d830f721d2c36286df0a4a00a40358ea101ca0494034882f04c23ac2035cebf0f721d2c362852500d63b1c1bb8e5b00123072035c7b90e861ab403584c31d9d01ae2928fab113a09bc72d800900d503567078d83024e383c74a80d51d7e141448a825b1d61022e75085b70a4a022a047c5f9011d036e2db8ebf168207c42fb852881a3036c3dc40279b0604940948e5b1d2a095c06a81e103f63b4c013860105761c9c39480d10f46092411f40278252396c0fd80f11da6360c09280271d2a095c06a826f063e0fac07d86d90c36221c7638c0d0252396c0138e9501aa049412b83eb01f61b6430d88871d8e14843bc860108ae109c1a240f19da63a5412b80d501e23afa094ce9504ae03540f082710252360c0138125007e05d435d8068825308147698525052606fc1038e9504e2095c0f081b70252180415d87270e561bdc36e882f038906de1f580ed064626f20cfcb23215207c20aac8b510c222bc441889b116616ec0cf413781f204dc32a8657120215640ff41378ab2156c327865508f603e432b813714120b8209bcc1706ad011606680f9009e195432b855903fe0d5c09b8347008a24048568155128a298412c9169091504de2ba890081f303e402781b7105a156432b81db09621bb4850887f03a602f43e180790b5e04da0edc04f036e20b42ad865716660ae461182e916e22c1c41c8b02836b01e405280e9158903e607c81b7105a156c32b81b5045e24cc0ea8ea0836b03e40db882d0ab2195432b84b109ce0c7c43f817b03c606d40a140f9836e20b42ad864f0cae0ef407c831f03b6078e75489451d36100457541db9f66007a0eac8b3160e08c455a4137826e0ac20dbc6550c9e0b4c0db818683a7156432a864f03a60ee41c283db21d9074e327865506a6209425881d30ab6195432783b70859074e2f4887e836f195c60b843e800b001480d85c722b5022604490528077129401d41a989ea061a02fc07900bd06960d3858480630e1c0184045826601144e6419b87c20b020c3c541022e14ea0bac6f701a22d8c86b416f82be0b1a0b5c56d022e08940af913b0091058e3e9887e82bf020c2b6815f0016058c1fc80f682c715b407f86a509ea178c1ea821302c63ecc1dc84dd13de07b415f81d50f9d058e35280cd09ea2fdc2b680ff1f660ee4270817d07d9057e2ab814f87ae03fc352848481e314141bc40a5829e03c471280a50b1e36bc1b38e23044e13aa052ce2b1c12058c0528d5b1b5e057c0f983671c46153c5a480430aba18f43ce41639b5e02946ad80f11c4a0c6c2bd80971c1202dc0f98367170e388c58b8e2082bf44ec6d78e2906e2387a078c0f1029f44ec70f40a5829e389405280c31fda38240a8d093003d053e4748e1f01e30db46d740a59f46029447480f11c3e38246d7837106ce38a4711854f1276218c32584a5052102964748e1f1f4601dc6d7836d06e20d9c7128e291c4616442c48cb316320ec41408849014905360f28cc4823b42ec62940f1878608bc7124085830a0212074c0e901e2237a08dccf1039e0bca086c2e1021a13ec1498212821b0a4c40884f5042503e631983c281e303c407a890481d303c4079896c81cb3b4c0fa8d8281bb11742e840d781ae19bc33e80cd21c61abc30a40d78a220334173849321c5034e0fb8c2e8043147419d81a5004102963f790ed0376155c48e81a5014a0ee406b8ba9100e007a052c1bb1f66029400f80d6814b15ac87687ef0aae24740d280d3020a02941bf8433087210347b840a5814a0e5c043833681af045c3fa855b227604fc1af854f01d20b6415a87f081a7155c2ad913b0fde43b41dc8591078e0f14280892911ba066a02cc117019a016418640b3872a062c21c408187c6030c062880f082d01f60e181da80eb1934328845d0879000e00180b280cf2a243cc405980a2081a01cc50d05b500c61e4833e805b0fbc759400f856a25f4410400b8aae084a002c0050d6e002a002d15f0009002e114864d056d001635b853b036e1402001c00f000a034c0018031005a132c26384c907de00e41e683cb001613b47ff832c807300c400280d3001e0fbc001802d099613243b886b30e9e1d1c836832a801f0014007807500b2019c04084dd01ae00e4018807d17f1001603a805900ce020426e84db06fe11ac564800481af118c58680e481a700c401c8bf100fb100c040807500ce136c00184c700fa2b947d880dc80fb02040338059001e132425284a708c6034c5714067800600c401c806706e22fea033c07d00b2020403a8031001e132c033854f01f2043469f80d71a120dfc19e91570a622b52086c03106e2000a033c05900ea003c041806681b33ecc8b2407d807200c420183fb17f5016603e803100060d9c04080d900b212942658ad5010201642538075001e036401c8bf3094a00c418d84c90762457401e842f19561794094893e80b301d4040800f098e1324086865702362ca402c915d0bca10ba08dc00300ea020425980dc821b) (ReplayFast.packedGroup 6 0xac01880471006156c149803d004a008c20e828722fa0b0425e90ab21d900f608b80cd1042007c0d5918504421a2c0aa838f007a13e40478a5d149210846a2408f811e2ad45588ab707522522047c3050e7a1e3c04783a909b1023e582809d160500f64c1899907523512018c0a7003e008c1f58031100603dc1fc8509227617d42ad857b007a248c47888211d5500c605388030b121644011855b019a011c08b8031078a023c1609055118644ec8be84250846129405f40ad808e200c08b80f707f216242ec85570ab60e8434e80ad07720dfc89d80d4815b200c2ad8047022e415401d91530169029e4018557008e057c01882c10aea071c6274031900616242c88047022e0b3440880ad03da029c0e5810f06921f340c5803102cd02b6160913b100603342c48591059a156c0478023008e0f1408b905502ce0304408833b084a0824056807301a7208401540c1867e006c89d8442811f44ec40185910ab616241e289288047008c04780c11006156c1ef80e9200a010a060c803004616242ab8047022e053a047c803004616242ab8047022e053c40180230b220e642ad8293011e2bb44c98aab200a09aa047c8030ab60d340668047052629845258a6b110a25bc34b80db094202340608641216627f40f68a408047200c0668023008e045c06990550442007c12f80248047200c0238117063e156c04791851ebe2e5c4e4801f004a09f4011841c811f200c18f855b008e023c07f86a908fa287207fc4c106c1034e401855b02b213040668141069a3cea05dc56b03b5023e09f85d680fb13dc0e78ac2808f2634041807d0176023c0fe855b1042011c2ad8fe1005502ee03e80090ab61abc0478af5008e01dc05ad13b0055023e02383b10d5e0eec81683df17d1011e023898c810b162401240479fc21abc05d81bd00260ee47d98fd104e60afc04780d3008e049c042408f8d5e02ec0de80130aae023c1ad859104e60afc23d857500220ee47d98fd1016a002407f8245099a2b0c64040ff8b220ee42ab855b0c763f7407f883b0685023e05d85910d5e155c13982bf08f615d40de801500263f442ad80b5011e3ebc7cf8085001230fc46e8302810b16442ab827308f615d41dc8fb301a60a1404280ff07062c640ca8169036503fe2ad839708561a7406ac01f104502ee03e80b58106200a047c2230d5e08bc1cc856b050e0b1a016c4d702b500ae0158221003e1fc2015c58920aa1aa42ab808f19662d748ab9165003a426c00f82fd1b863aac1b88eb515921374015846308f600b41d3876c811f1624354857b1046007c3e7815f078a23d41708165016a29a203ecb7300fa1b5c03e8fed0ab60334047913b026609b44898855116622d444d82ed089e1134676836f10c222bc25982a2811f01ac465407d817603fc2b6807d011d02ee05d8f8b0022035407fc0ff058d02ee2ab87f5017630bc7bf90530a422f5c49a40bb9fda025c2ab87f502fe1a9427e835301760b5a0bfcfed02fd023e7f685570fea44ec04b808f17ae0b1a047cfed012e023c16384fd03ba32ca047cf7b011e3fb4066913b050626fc434835f0fb20cbc10880b71b7d023e004807d858e1fd4352828700fa023c0088f8b003e0d7a0f1c6a903b7088c01241d3985e3dfc82983b51f390716432829a800b045c00241b9803e009201ed13b007a020c7618dcd06360dc41b68025007a26bc2ab858f069616247418ed90a021744015839b0bb22c642348013003200741d08c0b129900b60168eaa836f144c0c3419f819a309a023c04700221cc20c0c4a10da505d607c865882b3438468040fb81f6278a0a5c15f003d009e1718026827f156c3db412b8bc606e2094c1a3043d01a60668068824f3e0422440bf85f60c4205cc0bf017104962ab859d12e503ee4f3803b13c103c62f2883681db0f0c01240e58f1a007a06ec8830862226a06dc19d034e216a06ac56b0c7d03462258b008137178c2998bf4811f15b42b4856b0f4a462a045c957062901ee2f3881880d71aa401184de80d315b42b58f9280cf033401e8044805f1a4c1a786448053245c2278a9c804f04bc8654025a27600942ce8026804b009c0128e0f1d7e00bc4de8ed30a0a2f4c750819f168a396a013c025137a009c0148ed2804f019c76a8027022e04fc5a7835e804f019c76a80271d2a16a403482ad1d4101a6306820301ba150a013c02704ca3a82013c239004a383c013813f01061102033d13b004a383c2028ebf005e019c019859d1da617dc0f887450d62022c0238e5b0012225a033cebf0a0e00942db8d831b9206040128e0f08da052c7584025804a167401288331d42360c0958eb100ce3b541318904804b019c76a8ed30bee3ac401282c51d4100966e48fd103c2019c76a914517a6396c6c1850d004a44ec06d406788363afc03380691da601ac5e989af0052162c1f78ece80d73ac4750809b1d2a1c6412a8a3f14c23f9c81e40699fa23ac401b883303f63a8404d8e5b05123a5413882551469019e2fa80671da6020c11489d680cf17d420d86011d422f4c4d78b55005100e604180048053360c75f85250f721d0c38180691c1e00dc01c8e9501be00a475087d11cb601ac76a8fd10b523dd464981590ed6073403382c907ce3a1403d8545041901ae3dc87d11cb61d1435887470ef6141415385f91d8e)) (q (ReplayFast.packedGroup 6 0x28940328b770fc6011a004c00701ae40fc00f80cd12a244ec011801100920e6404587f71fa2122c0318026800f01141568023001214fc0034009808a00440048fd100ca31140524007808a00440298065005623bc4f18c45014a111401b8687000e277c7d281d68057008c5bb8011122600ac410404580ce008c29f801100ca44ec00f8e991042011402e4067804614fc008820716ee255c02980cd10ca0b840e7818d0df21f8c2a5854f0f9a12040504065835a014c01180c680c703344e6822680a7018c00883b3004601940368067040e05b402980cf05c1019e03681b1019a0014034835700ce138a034c069221901b60d880cd026627348238441117d019689d806500c6007c00888e080cb018c00f801107660334659854f22ae004c7c5805d16921294231827b00c901a62f3886480cb0334574892715aa2aac0d18a2e80c706c40118580807f01a401280111e1600fc6f58e8d1e4e0c04031888113f202dc1088d9f168a39da01fc3b7007d018e13182611e9a019471e403f8372004403480251e1600fc6f580631b3e07bc05b886880c73fb401fcf0b041e3d0c0f0806d03f6081473b90ad1b3e00fc65e86ff0df61b0c3868069004a37ac7e480b700c608cc154829c80db3d0c107806d1c7a06ec0f08f0b004a37ac03781f91cee03ac65e86fd0e663c9c120830122460984178406f9e1601a40128d9f040e02dc0e380dc80db3d2c28581e1004a01946f588d51e9a140c296879f0dee32f473b81f91b3e3f2405b827e80d302bc01280111e16032c87b8a171d1a3c9c0fc81e1060239dc3c6850f042223dc7a189f913520a5c50140678d521a8c28c40239fda030c0a880670046167435789450c2e29840348f7680cf1abc89d80cd0d36238403384ea80d3008c2ce86af128a185c53080c3018a2d142458069009e0dca034cfed019a01bc06180c5082200448ad854d187a0a245c58250808f1a740e240238b3a0044011804703ce007a011c0cd00461772023c0cd004613ac4748fed00da01bc06180c5008e2cb403485d50aba153481e8dcb08321aac34e882280d3008c2394047819a008c2758fed002201bc2f387b5051a16a404040238046171c32680110d3e04ac41240238046172c06180c51fda01bc0368191082e004409b8f8b008e21bc144890080473fb40378325213e004489f85d30b522d14011804680bb011c189836f0d3601741de83810706086400f405d8d360c4c1b7858901b2007a023c0470d35016e07d890c808f00c429f801e806300c47d9801f0d3500c6018836f062632cc1dc805b008e3a6a02dccb30c12011e00f8f791fed00c618980310ca500f64cd88610462260a018c03d06de0c4c0188609003e2d140a6403d86de0c4c1c1803d1d362d14087801e807b0e0c5a2810f003e1822018c65307060e041e1854f0aba1a8c2718fa302f20d6c08482fb0392007c74d402ba006121a013c0051419008e4c2890080432acc1d2889a803304bc154819d05d2044c11d8279060a196c32e8317004d004600c88030046013c0238117004200f415e815f01ee004402d87f5190a00ac018405b819a0eec1ef403d804200644018023019a00f41dd9083058100f600c88030046011c01e81e303ee01563e7801e807b415c01e40218032200c011804f008e045c06680210d4a31ec00883ab0b4a1fd41dd85d480430b0400c917f1006008c02381bb00220d0419f84f7193e29d4461871f04a2090c01e40199006008c2ab8047022e15ac0108037002200642c881f700aa0dfc1c38393010e19d4080814f0335015602381f7218a200c08b905517ce00c2010c0470376200c00c85910ad600842ab801107261874011816908fe0e64023811720aa013c14986ab032e015415e815f029e03dc60683f90ae6062400f893714fe146a02ac80300463e2c00c85910ad6011c08b9055009e0f1416087ef07d20f1c211881103ee15cc12340218042200c2ab80230ad600642c88047022e004c0b4842b072e218c58c83e908f6053c16040219006008c2b58047022e41547c5842b072e008415e815f03ee00c2010c80300321644023811720aa15ac011804f028e0f14160885302ce041c08140198032015440180211022011c2b58287022e4154091893880ab200c023856b050e045c82a90ec8043011c00c88030ad60a1c08b905500fa43b200cc8030ad60a1c16040118022006416088030046013c0238117109203dc0af801f00420f7c1a583f903a21182010c8030d4a008c64280bb02ad006600888030046016c02a810f05821a9407b801902ae007c0428c8508390066011804f100603341ef83bb06720fe2008c803008e008c5e9855700223e2c15e81cd00ba00643fd8c3f009e064c03c802100d2202203cc803004600646fd88631966236c3f590ec80d3006c3ac881106760c9a010c05500360064008810b02ba04844bc80212175017600d801100ba3dac2158717021500c64018047022e0b04352884901ee118417c841d003e0212011c04703ee008c40180cd006e00c40d982b3011e04140348287077202ac1c3804710921a9403c811709de02b2047c031004600dc08280e10f0900f61dc822308fa0092018c0471006008c01b8117019a0c842ad90bf01a5008e89d80228057461435282bd03bd008e02382011006156c02381171042) (ReplayFast.packedGroup 6 0xcc00c82930002006c75e854f103601cc08f8864803700046e28363007d000e00c800300023aec761803f0036032c05c88b0803735fc0fa804100361d5c3628dc50172469200dcd7f073a324200cc00100223a6a001c0010022043474d40018002001c00f809f019627b45a290c50446008a000c003000200a40b7801e8007000402a80030032006c50780010052000c00d88cb04562cca00cc00100520064457401b8296000200cc9e304562ac2001c001003e057c00f800100521aa426a8077026605ac2ad9055000645fc0a484e308fe006443489d3121a016c0d38fb10c3e2bd44f940198d5205ac2ab855b1f72244c0c5814310fe3ec44104003800200a44f48ab7045622d2000c01b000629cc00081d5003e009c2b880210436000c00080270ae2240400f804f00ca006401e4021956e09a454583b7088e2ab43e181188003086c00081f700360084545800314e6226c0138113005600f42b88865008900ae00d804f00562ac4001800100422a2c0d786a7004e29cc2b882b50222239a015c01b00422a2c0278ab70c42226c01381a100560eb489189428043007c10d80010396000c00d801110ca008409a80a5006e041406f813c804304e483e820b02c10006008821b000215c400d801f218a2aa4010800314e6081c0dd80eb151608ec01a83c110ca1af41258ee2806b000400f882b10363652000c01f1056086c413801b218a000c5398571006a00dc0758a8b219208ec000886500362aa401083bd1dc5000600d800314e608ec0158aa90ac2086c149883d00ce000455b85bf0d1e188414886690e7e2ab201ac571003e20ac10d88270056006c8628aa90ac2000c5398047052620f40338027156e1a3c021881501e600d41488a8b0e7e18843348aac8087006c55b8571003e431402185bf05221cfc5568445156243f40be8214808f000c00d804710ca04d40524047803e20ac10d882700364314015804f006a2adc545868f0c4215c4015801b155215840018a73004e2194052866901e62ab439f82908007086c00f81c71056000c2f382bd2056047c857830d104e16a40ff40038036007c10d81c7000600d401381d5088e25ac5564003803e086c0e388530036226c01e80471516009c243813505c2000c08a8aad164e0edc1c44047803e086c0f490ac806b304c86c402b9566006e01385710056011c10d801b006a012447680dd00ca22d4893873b0e42224c02982390231014e1db90c304ea22ac0df821503163b12024c02b008e22c400d85710436078401a820f11320b747d988ed114e224c06e85610476289c39d873d0e421d9c8c18027022609d413c8bfd02e6014a023c1a3004d00ae2b8802b00920b7411881a70036086c0f08035041e3ecc4768add1502024c14a823b00c6266c0278b090c42449c2ef873b0e7a05c439087670cce009c13a8bfd073e0df2015c231003615c410d803500d223b418080468037086c01a801b038e00ac10a8217030a41c2015c02b006a086c00d81c704620754013844712d62bca00dc02b0462069c2b881d50556086c0f08035041e2a04036804905ba08ec134898916121cec02780670e4200f413b918300362ff41db8ee080db00ac118857103aa0aac10d803500d2011e03282eb161100ae01a802b023200d410d802b03d207540238571006a086c155802b00ca22d40bb8a4480cb019c037402b83aa011c2b882ab0056013c03240478ae2086c01a80472159006e11888c91502467c01a85711f560ba488c80690e760124126824b0e42460c27b84fb0036038c7d98af3068210ea034c21b0462069c01a83b700f200f403488ed150201b457d81450746400c2b88fab04722c2414a8693060a1cec39090c308f22bca036c03502321164118803504363ecc56e80a300fa0b640c282190dea01b203ed0750cee0b4410b81cb0ce101e611880351f662b7486c909b014618dc1ae8afb00db0ef404c8f3080d308c452f919f03aa00d41db821b04620aac88c873b0e721c843d48069215a2a040368b0900df41e4317866f05aa219c0ba406d855616ec1678afb074608e43e190c315e501a610d81e90069011e00f821b1136011c0f48898808f0a4c01a82dd0436071c15e81d5004e04a439d87370e361cb40348047025e21840278a39116901a611c8b27088e22aa023d103008e22d2033c04f0052007c0f4829300cb00f4031c019004d014e1ce837c803300640248045022616d45394049951608c454d40199126226c00c8898808f0044170913b01f20172014c01f0ada045c2ad8011215a07ac4808047005600a4354822120aa0f148b2804907760ad44808967011a3742024c011200a0c7c5024047803e41d40f64029803e15b42ad8011215a07ac0248557033243b448e8029109e011c33581ed224501267d98222808f007c00890ad0ada00a4427861d0cd607b44a189c68053007c42790ed008e012401489c6809324c45db8904808f08640c2818b076e410a014c90121da213c15a8029008e3514227847f09061fbc0a98afc808f292453982691569011607782e3000500ae44988b31106226413488b4804f246c497823110a9008e0048007004a2d1407240098196001e00380d7001240fc0088023019a134c4ab8a25004e156422d85371202089a013c0cd22be001c06680d7207e134c008802312ae))) (q (q (ReplayFast.packedGroup 5 0x5dc75183eb08523a42001c003002e44ec000859f05c233b2001c01700ee0814019807300a244ec00080250b3e3e8c5a2807b00062194670401b908a3a62003c01b1336297c4978ab3000e007c5844007800e2ba481680d0803f068c0038ae90b7e0bac2258b01000e2ba4000894b205a2bec5848489005d006e52f801b05d22aca00dc00715d2297c07a814700bd001e000800700330024009c22f01d9001e00d8b090962006c58486a309be0064559801315f6007c4cd848f160e000400d8b0905c203f439e86e90262001c458911d05be1eec0968a9a80372acc00f899b00262bec00084910035007e559892f00262bec8168b090c3e0064583848d14be16ec5cd401980262bec00091091336006423f84b116122acc00dc19d05da3b2a00cd109125e2acc00c801f161100663538013002217348878841227617840c740138026129400c8b090c5a1a8c00d9047199600440bc8a2d02560f6200dc013125e00ec00d8af2803324bc009803b15e60064884801a803324bc00f8ab28027006458083a9015e004a00cc8b1000e2acc00c8b0909ca008200cc8b1125e008c00c80070f7a06b40118017019100864978b01033e11140788af2803f00044cd801903461a4c31e8b5f060e1cf40118181116100660d18693000218f45af83070e7a1ba44cd801900422ba400f8b01005a297a010c49f1f6d007e00080190c7a247c1cc803b094a2bcc364801b888e2c1a00cc3991336023445880170195002600480178046000489d83f519d6001c7f690f710ca0c641704013800203b2002c64d0ca20014169801700e9002e0058399003200440418b730dae006c2b590550025006e00d82230015006e005839900d5004e05990ec8017156c008800b0036164400880210ad60064009839713ee163c066857b078a009c89d801f05c23a6c7538ea91af62514030852e804f008405480cd1679004e2a7801104260b84008854f019a084c010801b076200643f790ed03b202f443180131f463e2c013840d00b9009e010801b0002163c1ba8019002235ec74d8ea71d3a1d242828c910d5a1d0c18e805d136a01fc4bf4021821a44ec01085570036004404b85890b220ee40008e9b0c1213744708bb122a22b2402b847b03bd008600d85890b222d140148011019a155c019802712020082014c0190022026c09282f91021009e7d189188043000447480cd0022194c470401b8002009200cc01100320164041801b16e6155c00890530a4202241df811d086d006e00c80110b12164402c905302360efa00ccfed0aae00440e984b68007000c7f681f900320a4c00d90f7062a219200dc0031fda) (ReplayFast.packedGroup 4 0x7c45f800302ee005489d80171fe6058c12840178006002c8af855d002a008400f8011117e05dc4b886d522d206144bb81c9002d0056001800b22b5000e0088021003e22fc8169169000616cc7ce913b0eb221fa001c6a30022000c010801f117e004441285ef002a094431790030122070c0c18660802b17bc00a801d0c7206f2010c02112d200442d685a9221a16c401086a31f5644ec319817505320dac3df40218016456c005824f049a039c83d401f8022007c2f380392219007e0058011030e06dc0d48517051e05ec2ae83572111006600580010031005e8cb8a43012a44b423a8016801300245414017801221ea009c0091105000e00080170016004c01080170b3e00cc7d18b45000601ec0008073009601440268ec510ca007c88481af063e094c16186790276159417f897e803f2d1400b859f00663e8c001807b10ca01cc0288077040a00047538a990bea078400f913b0e8a13cc74d4021802e167c0198fa3168a000c03d8077040a013c4328a9f0369000e00b800b0002000c009401f802e167c0008077040a3a9c35e8965036a44ec05283eb165e3a6a001c8e9002e167c1708b45006601cc0288077040a00047538a991d3a394c001800b03c23a6c1de837512aa1ab43cf8ffb128a007c02781b5096200c200fd17b0bae)) (q (ReplayFast.packedGroup 2 0x56006800b00e2000429280030022406c0db87c1051644b40038a49120227ec00981a70611000600880050006000412c400d800a000c00880010c2e25140064005802a156400880050382006400186570ca2138c0bd8c53120205e402780010035005600584eb000644ec000800f1045000e00c80110042) (ReplayFast.packedGroup 1 0x19000a004400a800d001602c40008525000644342f085e30f8220940038a4913f6004c004800f0349))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25912 : (runProg 6 (evenMask 217) (s25912,get4 s25912 0) p25912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4120 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1010 82),Z5431,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u44 Z2150 44),Z6159,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3091 44),Z7065,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4815 u90 90) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,(R (R Z5614 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u38 Z2350 38),Z6412,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3259 127),Z7392,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z492,(R (R Z4966 u76 76) u90 90),Z492,Z492⟩,⟨Z1617,(R (R Z5783 u36 36) u100 100),Z1617,Z1617⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6568,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3506,(R Z7635 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z746 79),Z5137,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2006,Z6015,Z2006,Z2006⟩,⟨(R Z2881 u54 54),(R Z6798 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3739⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z4516 u36 36) u96 96) u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1188,(R (R Z5472 u36 36) u100 100),Z1188,Z1188⟩,⟨(R Z2185 u108 108),Z6256,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3128 63),Z7109,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4855 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1402,Z5694,Z1402,Z1402⟩,⟨(R u38 Z2368 38),Z6455,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3292 127),(R Z7505 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5010 u76 76) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5831,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2636 113),Z6620,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,Z7672,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z763 15),Z5165,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2038,(R (R Z6048 u70 70) u88 88),Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z6845,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1260,(R Z5525 u90 90),Z1260,Z1260⟩,⟨(R u44 Z2246 44),(R Z6310 u85 85),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3198 u54 54),Z7133,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z377,Z4882,Z377,Z377⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5735 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),Z6491,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3355,(R Z7527 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z658 79),(R Z5040 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),Z5860,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6692,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3620,(R Z7731 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z939,(R Z5222 u90 90),Z939,Z939⟩,⟨(R Z2081 u100 100),(R Z6072 u70 70),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2986,(R (R Z6947 u70 70) u88 88),Z2986,Z2986⟩,Z3874⟩⟩,⟨⟨⟨Z158,(R (R Z4758 u36 36) u100 100),Z158,Z158⟩,⟨Z1300,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1300,Z1300⟩,⟨Z2319,(R Z6368 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z7317 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4915 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,(R (R Z5767 u36 36) u100 100),Z1504,Z1504⟩,⟨(R Z2502 u108 108),(R Z6532 u94 94),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3434,Z7569,Z3434,Z3434⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5090,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u38 Z1926 38),Z5968,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),Z6747,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩,⟨⟨Z970,(R (R Z5272 u36 36) u100 100),Z970,Z970⟩,⟨Z2130,Z6120,Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R (R Z6985 u70 70) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4184,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1044 u22 22),Z5453,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2167,Z6168,Z2167,Z2167⟩,⟨Z3108,(R Z7083 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u38 Z251 38),(R Z4821 u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1388,Z5650,Z1388,Z1388⟩,⟨Z2354,Z6420,Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R (R Z7423 u85 85) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4975 u76 76) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1631,(R (R Z5787 u36 36) u100 100),Z1631,Z1631⟩,⟨Z2594,Z6587,Z2594,Z2594⟩,⟨Z3525,Z7644,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z750 79),(R Z5144 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2015,Z6027,Z2015,Z2015⟩,⟨(R u118 Z2888 118),(R Z6805 u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4565 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1192,Z5495,Z1192,Z1192⟩,⟨(R u44 Z2191 44),Z6268,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3151 127),Z7114,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4861 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1406,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1406,Z1406⟩,⟨Z2378,Z6462,Z2378,Z2378⟩,⟨(R u127 Z3298 127),(R Z7511 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1783,Z5838,Z1783,Z1783⟩,⟨Z2669,Z6639,Z2669,Z2669⟩,⟨Z3585,(R Z7691 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z767 15),Z5173,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2045 38),(R Z6054 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2947 113),Z6878,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1280,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),Z1280,Z1280⟩,⟨(R u44 Z2254 44),(R Z6319 u85 85),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3202 u54 54),Z7157,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R Z401 u70 70),Z4888,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1447,(R Z5741 u96 96),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6496 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3373,(R Z7539 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z685,(R Z5045 u76 76),Z685,Z685⟩,⟨(R u38 Z1873 38),Z5868,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2719 49),Z6707,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7750,Z3639,Z3639⟩⟩,⟨⟨Z949,(R Z5232 u90 90),Z949,Z949⟩,⟨Z2096,(R Z6080 u70 70),Z2096,Z2096⟩,⟨Z2994,(R (R Z6952 u70 70) u88 88),Z2994,Z2994⟩,Z3880⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4774 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1310 u18 18),(R Z5568 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2329,(R Z6375 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3247 63),Z7333,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4923 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,(R (R Z5771 u36 36) u100 100),Z1512,Z1512⟩,⟨(R u49 Z2509 49),Z6539,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z7581 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5103 u90 90),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u38 Z1933 38),Z5980,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2837 127),Z6769,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3688⟩,⟨⟨Z978,(R (R Z5276 u36 36) u100 100),Z978,Z978⟩,⟨Z2135,(R Z6128 u94 94),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6993 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4408 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1130,(R Z5463 u96 96),Z1130,Z1130⟩,⟨Z2171,Z6242,Z2171,Z2171⟩,⟨(R Z3118 u108 108),(R Z7091 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4827 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z5661 u96 96),Z1393,Z1393⟩,⟨Z2358,Z6438,Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R Z7489 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,(R (R (R Z4981 u36 36) u76 76) u100 100),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5819,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6599,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3551,Z7649,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5149 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2025,(R Z6032 u70 70),Z2025,Z2025⟩,⟨(R u118 Z2899 118),Z6819,(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4584 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1202,(R Z5509 u90 90),Z1202,Z1202⟩,⟨Z2235,Z6282,Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R Z7119 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z356,(R (R Z4865 u36 36) u100 100),Z356,Z356⟩,⟨Z1410,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1410,Z1410⟩,⟨Z2386,Z6468,Z2386,Z2386⟩,⟨Z3320,(R (R Z7515 u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2673 u36 36),Z6659,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3595,(R Z7705 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z793 79),Z5179,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2064,(R (R Z6060 u70 70) u94 94),Z2064,Z2064⟩,⟨(R u113 Z2956 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4738 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5539 u90 90) u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6350 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u118 Z3214 118),Z7171,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4893,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1492,(R Z5749 u96 96),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6504 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R Z7548 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z691,(R Z5051 u76 76),Z691,Z691⟩,⟨Z1911,Z5890,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7758,Z3645,Z3645⟩⟩,⟨⟨Z953,(R (R Z5248 u36 36) u100 100),Z953,Z953⟩,⟨Z2108,(R Z6091 u70 70),Z2108,Z2108⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z6971 u70 70) u94 94),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,(R Z3993 u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4801,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1343,(R Z5581 u90 90),Z1343,Z1343⟩,⟨Z2339,(R Z6391 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7343 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z472,(R Z4935 u76 76),Z472,Z472⟩,⟨(R Z1526 u22 22),(R (R Z5775 u36 36) u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,Z7596,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R Z5111 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1942 38),(R Z5988 u94 94),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2847 127),Z6776,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3699⟩,⟨⟨Z988,Z5306,Z988,Z988⟩,⟨(R u44 Z2139 44),Z6135,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3063 127),(R Z7009 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4081 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1179 u85 85) u88 88),(R (R Z5468 u36 36) u100 100),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2181,(R Z6250 u94 94),Z2181,Z2181⟩,⟨(R Z3122 u108 108),(R Z7096 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4839 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1398,(R (R Z5668 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2364,Z6448,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4995 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5825,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3564,Z7666,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5153 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2030,(R (R Z6043 u70 70) u85 85),Z2030,Z2030⟩,⟨(R u49 Z2920 49),(R Z6832 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4660,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z5518 u90 90),Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R (R Z6294 u85 85) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7125 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z366,Z4877,Z366,Z366⟩,⟨Z1414,(R Z5726 u96 96),Z1414,Z1414⟩,⟨(R Z2395 u102 102),Z6482,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3328,(R (R Z7521 u88 88) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z647 79),(R Z5032 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,Z5855,Z1810,Z1810⟩,⟨Z2691,Z6671,Z2691,Z2691⟩,⟨Z3615,(R Z7712 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5189,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6067 u70 70),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2977,(R Z6922 u70 70),Z2977,Z2977⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4749 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1292,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1292,Z1292⟩,⟨Z2295,(R (R Z6360 u88 88) u94 94),Z2295,Z2295⟩,⟨(R Z3226 u94 94),(R Z7312 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z426 1),Z4901,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5763 u36 36) u100 100),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2478,(R Z6519 u94 94),Z2478,Z2478⟩,⟨Z3413,(R Z7561 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z696,(R (R Z5063 u36 36) u100 100),Z696,Z696⟩,⟨(R Z1920 u102 102),(R Z5956 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6734 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3661,Z7831,Z3661,Z3661⟩⟩,⟨⟨(R Z965 u81 81),(R Z5267 u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2115,Z6106,Z2115,Z2115⟩,⟨Z3018,(R Z6978 u70 70),Z3018,Z3018⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4808,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1364,(R Z5606 u96 96),Z1364,Z1364⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨(R u127 Z3255 127),Z7359,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z482,(R (R (R Z4956 u36 36) u76 76) u100 100),Z482,Z482⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5779 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6559,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,Z7629,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z742 79),(R Z5127 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1998,Z5996,Z1998,Z1998⟩,⟨Z2855,(R Z6793 u88 88),Z2855,Z2855⟩,Z3726⟩,⟨⟨(R u82 Z999 82),(R (R Z5420 u90 90) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2146,Z6147,Z2146,Z2146⟩,⟨Z3086,(R Z7021 u70 70),Z3086,Z3086⟩,(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4152 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1011 82),(R Z5432 u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u44 Z2151 44),Z6160,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3099,Z7067,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,(R (R Z5616 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2351,Z6414,Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z7396,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z503,(R (R (R Z4968 u76 76) u90 90) u96 96),Z503,Z503⟩,⟨Z1628,(R (R Z5784 u36 36) u100 100),Z1628,Z1628⟩,⟨(R u49 Z2543 49),Z6572,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R Z7636 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2007,Z6016,Z2007,Z2007⟩,⟨(R Z2883 u54 54),(R Z6799 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3746⟩⟩,⟨⟨⟨Z35,(R Z4548 u96 96),Z35,Z35⟩,⟨Z1189,Z5486,Z1189,Z1189⟩,⟨(R Z2186 u108 108),Z6260,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3136 63),Z7110,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4857 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,Z5699,Z1403,Z1403⟩,⟨Z2371,Z6458,Z2371,Z2371⟩,⟨(R u127 Z3293 127),(R Z7506 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5011 u76 76) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5833,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2645,Z6627,Z2645,Z2645⟩,⟨Z3578,Z7677,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z764 15),Z5166,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2039,(R Z6050 u70 70),Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z6856,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4692,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1273,(R Z5528 u90 90),Z1273,Z1273⟩,⟨(R u44 Z2248 44),(R Z6311 u85 85),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3199 u54 54),Z7136,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z386,Z4883,Z386,Z386⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5736 u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3357,(R Z7528 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R Z5042 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),Z5861,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u100 100) u114 114),Z6699,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3632,Z7734,Z3632,Z3632⟩⟩,⟨⟨Z940,(R (R Z5224 u90 90) u96 96),Z940,Z940⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6075 u70 70),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2987,(R (R (R Z6948 u70 70) u88 88) u94 94),Z2987,Z2987⟩,Z3875⟩⟩,⟨⟨⟨Z162,Z4760,Z162,Z162⟩,⟨Z1301,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1301,Z1301⟩,⟨Z2326,(R Z6370 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z7319 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4916 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,(R (R Z5768 u36 36) u100 100),Z1506,Z1506⟩,⟨(R Z2503 u108 108),Z6534,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3451,Z7571,Z3451,Z3451⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5092 u36 36) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z1928 38),(R Z5970 u85 85),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2815 63),(R Z6765 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3682⟩,⟨⟨Z975,(R (R Z5273 u36 36) u100 100),Z975,Z975⟩,⟨Z2131,Z6122,Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4332 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2168,(R Z6234 u85 85),Z2168,Z2168⟩,⟨Z3110,(R (R Z7084 u88 88) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u38 Z260 38),(R Z4822 u90 90),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1389,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1389,Z1389⟩,⟨Z2355,Z6422,Z2355,Z2355⟩,⟨Z3264,(R (R Z7434 u85 85) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4976 u76 76) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5788 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3545,Z7645,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z751 79),(R Z5145 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2016,Z6028,Z2016,Z2016⟩,⟨Z2891,Z6815,Z2891,Z2891⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4568 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1199,Z5497,Z1199,Z1199⟩,⟨(R u44 Z2198 44),Z6272,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3152 127),Z7115,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4862 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,(R (R (R Z5710 u36 36) u96 96) u100 100),Z1407,Z1407⟩,⟨Z2380,Z6463,Z2380,Z2380⟩,⟨Z3317,(R (R Z7512 u88 88) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1786 u36 36),Z5839,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2670 u36 36),Z6643,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3586,(R Z7693 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z768 15),Z5174,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z2046 38),(R Z6055 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2952 113),Z6882,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4720,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5535 u90 90) u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2255 44),(R Z6338 u85 85),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3203 u54 54),Z7159,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4889,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1452,(R Z5742 u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6498 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,(R Z7542 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z688,(R Z5047 u76 76),Z688,Z688⟩,⟨(R u38 Z1875 38),Z5869,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6715 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3641,Z7751,Z3641,Z3641⟩⟩,⟨⟨Z950,(R Z5236 u96 96),Z950,Z950⟩,⟨Z2104,(R Z6087 u70 70),Z2104,Z2104⟩,⟨Z2997,(R (R Z6955 u70 70) u88 88),Z2997,Z2997⟩,Z3881⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4777,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1311,(R Z5571 u90 90),Z1311,Z1311⟩,⟨Z2330,(R Z6386 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3248 127),Z7334,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4924 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1513,(R (R Z5772 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u49 Z2510 49),Z6540,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,(R Z7585 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5104 u90 90) u96 96),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u38 Z1935 38),Z5982,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2840 127),Z6771,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3690⟩,⟨⟨Z979,Z5291,Z979,Z979⟩,⟨Z2136,Z6130,Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R Z6994 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4428 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,(R (R Z5465 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2172,Z6244,Z2172,Z2172⟩,⟨Z3119,(R Z7092 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4828 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R (R Z5665 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u38 Z2359 38),Z6440,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3268 63),(R (R Z7490 u88 88) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4988 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5821,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6600,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,Z7651,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5150 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2027,(R Z6038 u70 70),Z2027,Z2027⟩,⟨Z2902,Z6822,Z2902,Z2902⟩,Z3764⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4636,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1203 u22 22),(R (R Z5510 u90 90) u96 96),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2236 u108 108),Z6290,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7120 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z359,(R (R Z4866 u36 36) u100 100),Z359,Z359⟩,⟨Z1411,(R (R (R Z5714 u36 36) u96 96) u100 100),Z1411,Z1411⟩,⟨Z2387,Z6470,Z2387,Z2387⟩,⟨Z3324,(R (R Z7516 u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,Z5848,Z1791,Z1791⟩,⟨Z2678,Z6660,Z2678,Z2678⟩,⟨Z3602,(R Z7706 u94 94),Z3602,Z3602⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5183,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2065,(R Z6062 u70 70),Z2065,Z2065⟩,⟨(R u113 Z2958 113),(R Z6900 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4740 u76 76) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1287 u81 81),(R (R Z5540 u90 90) u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6352 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3215,(R Z7308 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z406,Z4894,Z406,Z406⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5750 u96 96),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6506 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3397,(R Z7549 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z692,(R Z5052 u76 76),Z692,Z692⟩,⟨Z1912,(R Z5911 u94 94),Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R Z6721 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,Z7765,Z3647,Z3647⟩⟩,⟨⟨Z960,(R (R (R Z5258 u36 36) u96 96) u100 100),Z960,Z960⟩,⟨Z2110,(R Z6092 u70 70),Z2110,Z2110⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6972 u70 70),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4802 u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1350,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1350,Z1350⟩,⟨Z2341,(R Z6399 u88 88),Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R Z7350 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z475,(R Z4936 u76 76),Z475,Z475⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5776 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6555,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7604,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R Z5112 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1946 38),Z5990,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2849 127),Z6778,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3703⟩,⟨⟨Z989,Z5309,Z989,Z989⟩,⟨(R u44 Z2140 44),Z6139,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3068,(R Z7010 u70 70),Z3068,Z3068⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),(R (R Z5469 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,(R Z6252 u94 94),Z2182,Z2182⟩,⟨(R Z3123 u108 108),Z7106,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1399,(R (R Z5669 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u38 Z2365 38),(R Z6450 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3273 63),(R Z7502 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6615,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,Z7667,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5154 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2032 38),(R (R Z6044 u70 70) u85 85),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2921 49),(R Z6836 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4668,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1236,(R Z5519 u90 90),Z1236,Z1236⟩,⟨Z2241,(R Z6302 u85 85),Z2241,Z2241⟩,⟨Z3175,(R Z7127 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z367,Z4878,Z367,Z367⟩,⟨Z1418,(R Z5727 u96 96),Z1418,Z1418⟩,⟨(R Z2396 u102 102),Z6483,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3351,(R Z7522 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),(R Z5034 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1811,Z5857,Z1811,Z1811⟩,⟨(R (R Z2694 u100 100) u114 114),Z6672,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3616,(R Z7714 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5190,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6068 u70 70),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2978,(R Z6925 u70 70),Z2978,Z2978⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4754 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1294,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1294,Z1294⟩,⟨Z2300,(R Z6362 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7313 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4904 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1499 u85 85),(R (R Z5764 u36 36) u100 100),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2494,(R Z6522 u94 94),Z2494,Z2494⟩,⟨Z3417,(R Z7563 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z697,Z5069,Z697,Z697⟩,⟨(R Z1922 u102 102),Z5959,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6736,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3665⟩,⟨⟨(R Z966 u81 81),(R (R Z5269 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2116,(R Z6114 u88 88),Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R Z6979 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z4811,Z194,Z194⟩,⟨Z1366,(R (R Z5610 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2345,(R Z6408 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z7370,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z483,(R Z4960 u76 76),Z483,Z483⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5780 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6560,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,Z7631,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5128 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2001,Z5999,Z2001,Z2001⟩,⟨Z2859,(R Z6794 u88 88),Z2859,Z2859⟩,Z3729⟩,⟨⟨(R u82 Z1000 82),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u44 Z2147 44),Z6155,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3087 44),(R Z7026 u70 70),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4168,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1012 82),Z5440,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u44 Z2152 44),Z6166,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3101,(R (R Z7071 u85 85) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z238 65),(R Z4819 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,Z5636,Z1375,Z1375⟩,⟨Z2352,Z6416,Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R (R Z7404 u85 85) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1629,(R (R Z5785 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z6579,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,(R Z7640 u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),(R Z5141 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2009,Z6018,Z2009,Z2009⟩,⟨Z2884,(R Z6802 u88 88),Z2884,Z2884⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4560 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,Z5491,Z1190,Z1190⟩,⟨(R Z2188 u108 108),Z6263,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3139 63),Z7111,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4858 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,Z5704,Z1404,Z1404⟩,⟨Z2375,Z6459,Z2375,Z2375⟩,⟨(R u127 Z3295 127),(R Z7508 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z579,(R (R (R Z5013 u36 36) u76 76) u100 100),Z579,Z579⟩,⟨(R (R Z1763 u102 102) u114 114),Z5835,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2647,Z6628,Z2647,Z2647⟩,⟨Z3579,(R Z7688 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z765 15),Z5167,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2040,(R Z6051 u70 70),Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z6860,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4696,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1274,(R Z5529 u90 90),Z1274,Z1274⟩,⟨(R u44 Z2249 44),(R Z6312 u85 85),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨Z397,Z4885,Z397,Z397⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5737 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6494 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R Z7530 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z5043 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z5864,Z1817,Z1817⟩,⟨Z2700,Z6700,Z2700,Z2700⟩,⟨Z3633,Z7741,Z3633,Z3633⟩⟩,⟨⟨Z941,(R (R (R Z5225 u36 36) u90 90) u100 100),Z941,Z941⟩,⟨Z2083,(R Z6076 u70 70),Z2083,Z2083⟩,⟨Z2989,(R (R Z6949 u70 70) u88 88),Z2989,Z2989⟩,Z3878⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4767,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1304,(R Z5560 u90 90),Z1304,Z1304⟩,⟨Z2327,(R Z6371 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z7331,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4917 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R (R Z5769 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2504,Z6535,Z2504,Z2504⟩,⟨Z3452,Z7577,Z3452,Z3452⟩⟩,⟨⟨(R Z720 u94 94),Z5100,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u38 Z1929 38),(R Z5974 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3683⟩,⟨⟨Z976,(R (R Z5274 u36 36) u100 100),Z976,Z976⟩,⟨Z2133,Z6123,Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4356,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R Z5457 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2169,(R Z6238 u88 88),Z2169,Z2169⟩,⟨Z3112,(R Z7085 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u38 Z262 38),(R Z4823 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1390,(R Z5659 u96 96),Z1390,Z1390⟩,⟨(R u38 Z2356 38),Z6423,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3265 63),(R Z7446 u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4977 u76 76) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5817,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6590,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3547,Z7646,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z752 79),(R Z5146 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2022,(R Z6030 u70 70),Z2022,Z2022⟩,⟨(R u118 Z2896 118),Z6817,(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4572 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,Z5504,Z1200,Z1200⟩,⟨Z2229,Z6278,Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z7117,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,(R (R Z4863 u36 36) u100 100),Z349,Z349⟩,⟨Z1408,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1408,Z1408⟩,⟨Z2381,Z6466,Z2381,Z2381⟩,⟨Z3318,(R (R Z7513 u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z586,(R (R (R Z5017 u36 36) u76 76) u100 100),Z586,Z586⟩,⟨(R Z1787 u36 36),Z5840,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),Z6650,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,(R Z7696 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z786 79),Z5177,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2050,(R Z6056 u70 70),Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R (R Z6887 u70 70) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5536 u90 90) u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2258 44),(R Z6347 u85 85),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u118 Z3208 118),Z7162,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4890,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1455,(R Z5746 u96 96),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6500 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3376,(R Z7543 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z689,(R Z5049 u76 76),Z689,Z689⟩,⟨Z1886,Z5874,Z1886,Z1886⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6717 u70 70) u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3642,Z7753,Z3642,Z3642⟩⟩,⟨⟨Z951,(R (R Z5237 u36 36) u100 100),Z951,Z951⟩,⟨Z2105,(R Z6088 u70 70),Z2105,Z2105⟩,⟨Z3003,(R (R Z6956 u70 70) u88 88),Z3003,Z3003⟩,Z3885⟩⟩,⟨⟨⟨Z173,(R Z4799 u90 90),Z173,Z173⟩,⟨(R Z1314 u18 18),(R Z5573 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2331,(R Z6387 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3249 127),Z7336,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z459,(R (R Z4926 u76 76) u96 96),Z459,Z459⟩,⟨Z1516,(R (R Z5773 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6543,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7587 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1937 38),Z5984,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2841 127),Z6772,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3696⟩,⟨⟨Z980,Z5295,Z980,Z980⟩,⟨(R u44 Z2137 44),Z6131,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3061 127),(R Z6997 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4432 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1176 u85 85) u88 88),(R (R Z5466 u36 36) u100 100),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2179,Z6246,Z2179,Z2179⟩,⟨(R Z3120 u108 108),(R Z7094 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4835,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1395,(R (R Z5666 u36 36) u100 100),Z1395,Z1395⟩,⟨(R u38 Z2362 38),Z6445,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3270 63),(R Z7494 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4989 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6603,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3561,Z7660,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5151 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2028,(R Z6039 u70 70),Z2028,Z2028⟩,⟨(R Z2910 u88 88),Z6826,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1205 u22 22),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2237 u108 108),Z6291,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7121 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z363,(R (R Z4867 u36 36) u100 100),Z363,Z363⟩,⟨Z1412,(R (R (R Z5715 u36 36) u96 96) u100 100),Z1412,Z1412⟩,⟨Z2390,Z6471,Z2390,Z2390⟩,⟨Z3325,(R (R Z7518 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z5030 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5849,Z1808,Z1808⟩,⟨Z2680,Z6663,Z2680,Z2680⟩,⟨Z3613,(R Z7708 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5186,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2066,(R Z6063 u70 70),Z2066,Z2066⟩,⟨Z2961,(R (R Z6918 u70 70) u88 88),Z2961,Z2961⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1289,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1289,Z1289⟩,⟨(R u44 Z2265 44),(R Z6354 u88 88),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u118 Z3217 118),(R (R Z7309 u88 88) u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4897,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5761 u36 36) u100 100),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2454,(R Z6507 u94 94),Z2454,Z2454⟩,⟨Z3399,(R Z7551 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z694,(R Z5053 u76 76),Z694,Z694⟩,⟨(R Z1918 u102 102),Z5930,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 Z2781 118),(R Z6724 u70 70),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3649,Z7799,Z3649,Z3649⟩⟩,⟨⟨Z961,(R Z5261 u96 96),Z961,Z961⟩,⟨Z2112,(R Z6099 u70 70),Z2112,Z2112⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6974 u70 70),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,Z3997⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4803 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1362,(R Z5601 u96 96),Z1362,Z1362⟩,⟨Z2342,(R Z6400 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3253 127),Z7354,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z478,(R (R Z4952 u76 76) u90 90),Z478,Z478⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5777 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6556,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R Z5114 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1977,Z5991,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z6779 u85 85) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩,⟨⟨Z990,(R Z5418 u90 90),Z990,Z990⟩,⟨Z2144,Z6140,Z2144,Z2144⟩,⟨Z3071,(R Z7012 u70 70),Z3071,Z3071⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1181 u85 85),(R (R Z5470 u36 36) u100 100),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2183 u108 108),Z6254,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3124,(R Z7107 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R Z4852 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,(R (R Z5670 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u38 Z2366 38),(R Z6452 u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3274 63),(R Z7503 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5006 u76 76) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u36 36),Z5827,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),Z6616,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7669,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5155 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2033 38),(R (R Z6046 u70 70) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2926 49),(R Z6838 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3774⟩⟩,⟨⟨⟨Z88,Z4676,Z88,Z88⟩,⟨Z1254,(R (R Z5521 u90 90) u96 96),Z1254,Z1254⟩,⟨(R u44 Z2243 44),(R (R Z6306 u85 85) u94 94),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3177,Z7130,Z3177,Z3177⟩⟩,⟨⟨Z369,Z4879,Z369,Z369⟩,⟨Z1429,(R Z5730 u96 96),Z1429,Z1429⟩,⟨(R Z2398 u102 102),Z6484,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3352,(R Z7523 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),(R Z5035 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),Z5858,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2695 u114 114),Z6690,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3618,(R Z7715 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5208 u90 90),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6070 u70 70),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2981,(R Z6929 u70 70),Z2981,Z2981⟩,Z3866⟩⟩,⟨⟨⟨Z139,Z4756,Z139,Z139⟩,⟨Z1295,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1295,Z1295⟩,⟨Z2316,(R Z6363 u88 88),Z2316,Z2316⟩,⟨(R u63 Z3233 63),(R Z7314 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4910 u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,(R (R Z5765 u36 36) u100 100),Z1501,Z1501⟩,⟨Z2495,(R Z6523 u94 94),Z2495,Z2495⟩,⟨Z3418,(R Z7565 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z704,Z5072,Z704,Z704⟩,⟨Z1923,Z5960,Z1923,Z1923⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z6737 u94 94),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3670⟩,⟨⟨(R Z967 u81 81),(R (R Z5270 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2121,(R Z6116 u88 88),Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6981 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4813 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1367,(R (R Z5611 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2347,Z6410,Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z7380,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z484,(R Z4962 u76 76),Z484,Z484⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5781 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6566,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3503,(R Z7633 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z744 79),Z5134,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2002,Z6003,Z2002,Z2002⟩,⟨Z2878,(R (R Z6795 u88 88) u94 94),Z2878,Z2878⟩,Z3732⟩,⟨⟨Z1004,(R Z5424 u90 90),Z1004,Z1004⟩,⟨(R u44 Z2148 44),Z6156,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3088 44),(R Z7054 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4176,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1021 u88 88),(R Z5443 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2156,Z6167,Z2156,Z2156⟩,⟨Z3106,(R Z7081 u85 85),Z3106,Z3106⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4820 u90 90),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1382,Z5639,Z1382,Z1382⟩,⟨(R u38 Z2353 38),Z6419,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3262 127),(R Z7422 u85 85),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4974 u76 76) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1630,(R (R Z5786 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u49 Z2549 49),Z6580,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R Z7642 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R Z5143 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2010,Z6020,Z2010,Z2010⟩,⟨(R u118 Z2886 118),(R Z6803 u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4564 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1191,Z5492,Z1191,Z1191⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z7112,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4860 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1405,Z5705,Z1405,Z1405⟩,⟨Z2377,Z6460,Z2377,Z2377⟩,⟨(R u127 Z3296 127),(R Z7509 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z6631,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3581,(R Z7690 u94 94),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z766 15),Z5169,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z2044 38),(R Z6052 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2946 113),Z6868,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4704,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1277,(R Z5531 u90 90),Z1277,Z1277⟩,⟨(R u44 Z2252 44),(R Z6314 u85 85),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3201 u54 54),Z7151,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4886,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5739 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R Z7532 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z671,(R Z5044 u76 76),Z671,Z671⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u49 Z2713 49),Z6706,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3637,Z7744,Z3637,Z3637⟩⟩,⟨⟨Z948,(R Z5231 u90 90),Z948,Z948⟩,⟨Z2087,(R Z6079 u70 70),Z2087,Z2087⟩,⟨Z2992,(R (R Z6951 u70 70) u88 88),Z2992,Z2992⟩,Z3879⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4770 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1307,(R Z5561 u90 90),Z1307,Z1307⟩,⟨Z2328,(R Z6374 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R Z7332 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4920 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R (R Z5770 u36 36) u100 100),Z1510,Z1510⟩,⟨(R Z2505 u108 108),Z6536,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3454,(R Z7578 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5101,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u38 Z1931 38),Z5978,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2834 127),(R Z6768 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3686⟩,⟨⟨Z977,(R (R Z5275 u36 36) u100 100),Z977,Z977⟩,⟨Z2134,Z6124,Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4400 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z5462 u96 96),Z1129,Z1129⟩,⟨Z2170,(R Z6240 u88 88),Z2170,Z2170⟩,⟨Z3115,(R Z7088 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z268 u22 22),(R Z4825 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R Z5660 u96 96),Z1392,Z1392⟩,⟨(R u38 Z2357 38),Z6428,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3266 63),(R Z7473 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4980 u76 76) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5818,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6592,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3550,Z7648,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z753 79),(R Z5147 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2024,(R Z6031 u70 70),Z2024,Z2024⟩,⟨(R u118 Z2897 118),(R Z6818 u94 94),(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4576 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,Z5506,Z1201,Z1201⟩,⟨Z2230,Z6280,Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z7118 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,(R (R Z4864 u36 36) u100 100),Z353,Z353⟩,⟨Z1409,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1409,Z1409⟩,⟨Z2384,Z6467,Z2384,Z2384⟩,⟨Z3319,(R (R Z7514 u88 88) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),Z5841,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2672 u36 36),Z6651,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3593,(R Z7697 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z788 79),Z5178,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2055 u36 36),(R (R Z6058 u70 70) u94 94),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2955 113),(R Z6889 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4737 u76 76) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5538 u90 90) u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2261 44),(R Z6348 u85 85),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u118 Z3211 118),Z7169,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z404 u88 88),Z4892,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1470,(R Z5748 u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6503 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R Z7546 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z690,(R Z5050 u76 76),Z690,Z690⟩,⟨Z1897,Z5883,Z1897,Z1897⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6719 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3644,Z7755,Z3644,Z3644⟩⟩,⟨⟨Z952,Z5245,Z952,Z952⟩,⟨Z2107,(R Z6090 u70 70),Z2107,Z2107⟩,⟨(R Z3012 u114 114),(R Z6970 u70 70),(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z3886⟩⟩,⟨⟨⟨Z179,Z4800,Z179,Z179⟩,⟨Z1341,(R Z5577 u90 90),Z1341,Z1341⟩,⟨Z2338,(R Z6390 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3250 127),Z7340,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z471,(R (R (R Z4927 u36 36) u76 76) u100 100),Z471,Z471⟩,⟨Z1519,(R (R Z5774 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z7590,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),(R Z5108 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1939 38),(R Z5986 u94 94),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2846 127),Z6775,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3697⟩,⟨⟨Z987,Z5302,Z987,Z987⟩,⟨(R u44 Z2138 44),Z6132,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3062 127),(R Z7001 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1177 u85 85) u88 88),(R (R Z5467 u36 36) u100 100),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2180,Z6248,Z2180,Z2180⟩,⟨(R Z3121 u108 108),Z7095,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4836,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1397,(R (R Z5667 u36 36) u100 100),Z1397,Z1397⟩,⟨(R u38 Z2363 38),Z6447,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3271 63),(R Z7500 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5824,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6604,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3563,Z7663,Z3563,Z3563⟩⟩,⟨⟨Z758,(R (R Z5152 u36 36) u100 100),Z758,Z758⟩,⟨Z2029,(R Z6040 u70 70),Z2029,Z2029⟩,⟨Z2912,(R Z6829 u94 94),Z2912,Z2912⟩,Z3769⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4652,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1208 u22 22),(R Z5514 u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2238 u108 108),Z6292,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7124 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z365,Z4876,Z365,Z365⟩,⟨Z1413,(R (R (R Z5716 u36 36) u96 96) u100 100),Z1413,Z1413⟩,⟨Z2393,Z6479,Z2393,Z2393⟩,⟨Z3327,(R (R Z7519 u88 88) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z646 79),(R Z5031 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z5853,Z1809,Z1809⟩,⟨Z2682,Z6664,Z2682,Z2682⟩,⟨Z3614,(R Z7711 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5188,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2076,(R Z6064 u70 70),Z2076,Z2076⟩,⟨Z2965,(R Z6920 u70 70),Z2965,Z2965⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4747 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1291,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1291,Z1291⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6358 u88 88) u94 94),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u118 Z3220 118),(R Z7310 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4899,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1496 u94 94),(R (R Z5762 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2465 44),(R Z6512 u94 94),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3412,(R Z7554 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z695,(R Z5054 u76 76),Z695,Z695⟩,⟨(R Z1919 u102 102),(R Z5955 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6728 u70 70),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3651,Z7807,Z3651,Z3651⟩⟩,⟨⟨(R Z964 u81 81),(R Z5266 u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2113,(R Z6100 u70 70),Z2113,Z2113⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6975 u70 70),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩,(R Z4005 u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4806,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1363,(R Z5605 u96 96),Z1363,Z1363⟩,⟨Z2343,Z6402,Z2343,Z2343⟩,⟨(R u127 Z3254 127),Z7355,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z481,(R (R Z4955 u76 76) u96 96),Z481,Z481⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6558,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,Z7617,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5117 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1983,Z5992,Z1983,Z1983⟩,⟨(R u127 Z2852 127),(R Z6790 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3725⟩,⟨⟨(R u82 Z998 82),(R Z5419 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2145,Z6143,Z2145,Z2145⟩,⟨(R u44 Z3085 44),(R Z7018 u70 70),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,(R (R Z5471 u36 36) u100 100),Z1187,Z1187⟩,⟨(R Z2184 u108 108),Z6255,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3127 63),Z7108,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4853 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,(R (R Z5671 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2367,Z6454,Z2367,Z2367⟩,⟨(R u127 Z3291 127),(R Z7504 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5008 u76 76) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5830,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2635 113),Z6619,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,Z7670,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5156 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2034 38),(R (R Z6047 u70 70) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2929 49),Z6841,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1259,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1259,Z1259⟩,⟨(R u44 Z2245 44),(R (R Z6308 u85 85) u94 94),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3196,Z7131,Z3196,Z3196⟩⟩,⟨⟨Z372,Z4881,Z372,Z372⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5734 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),Z6490,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3353,(R Z7524 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),(R Z5036 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),Z5859,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6691,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3619,(R Z7717 u94 94),Z3619,Z3619⟩⟩,⟨⟨Z917,(R (R Z5212 u36 36) u100 100),Z917,Z917⟩,⟨(R Z2080 u102 102),(R Z6071 u70 70),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2984,(R (R Z6939 u70 70) u85 85),Z2984,Z2984⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4757 u96 96),Z141,Z141⟩,⟨Z1298,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1298,Z1298⟩,⟨Z2317,(R Z6364 u88 88),Z2317,Z2317⟩,⟨(R u63 Z3235 63),(R Z7316 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R (R Z5766 u36 36) u100 100),Z1503,Z1503⟩,⟨(R Z2501 u108 108),(R Z6524 u94 94),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3420,(R Z7567 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z710,(R Z5088 u90 90),Z710,Z710⟩,⟨(R u38 Z1925 38),Z5966,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2806,Z6745,Z2806,Z2806⟩,Z3672⟩,⟨⟨(R Z969 u81 81),(R (R Z5271 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2125,Z6119,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R (R Z6983 u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4814 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,(R (R Z5613 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2348,Z6411,Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z7382,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z485,(R Z4964 u76 76),Z485,Z485⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6567,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R Z7634 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),Z5135,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2004,Z6008,Z2004,Z2004⟩,⟨(R Z2880 u54 54),(R Z6796 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3735⟩,⟨⟨Z1006,(R Z5428 u90 90),Z1006,Z1006⟩,⟨(R u44 Z2149 44),Z6158,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3089,(R Z7057 u94 94),Z3089,Z3089⟩,(R Z4116 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25912 ok25912)
