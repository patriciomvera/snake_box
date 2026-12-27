import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28633 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 100066027552796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 12348547128) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 134152767569976) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812294115606660) (lf 3227975) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 11342766245) (lf 14630469676) (lf 11342766245) (lf 11342766245)) (node (lf 1495254456089526284) (lf 14764728412) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 7584194661)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 7583670313) (lf 136353669906516) (lf 7583670313) (lf 7583670313)) (node (lf 134705007206549) (lf 8560172032700990390284) (lf 134705007206549) (lf 134705007206549)) (lf 9298276040563618513108)) (node (node (lf 10537361547) (lf 1597552) (lf 10537361547) (lf 10537361547)) (node (lf 9076653869361651925158) (lf 909832138022010900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9298167940976811344028) (lf 8560172045895129923620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067245789))) (node (node (node (lf 1335435) (lf 3359007) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 1116978477548830748) (lf 352291) (lf 352291)) (node (lf 47834057990151) (lf 1004423675799896124) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 120958896275516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3490127) (lf 13624369291) (lf 13624369291)) (node (lf 129205167055019) (lf 119854284357676) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101141137) (lf 1099008059235991647) (lf 15101141137) (lf 15101141137)) (lf 16040943823)) (node (node (lf 117108257235091) (lf 954852740864573456) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308986035) (lf 8265123239698251857992) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553951382) (lf 8707854071681992327180) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528440393833)) (node (node (lf 85837127537679366701088780) (lf 900799095143497744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416524441) (lf 1004410480049553444) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088922144) (lf 8707628905994274553894) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 9445872513900345000124))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 113260972589096) (lf 1368103) (lf 1368103)) (node (lf 180326886875204) (lf 1044942878508122180) (lf 180326886875204) (lf 180326886875204)) (node (lf 136904835899593) (lf 120959433146436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 85771370446980) (lf 3440987) (lf 85771370446980) (lf 85771370446980)) (node (lf 59927477723179) (lf 136351119769646) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092925651) (lf 8707601870102859120652) (lf 133605092925651) (lf 133605092925651)) (lf 16846332147)) (node (node (lf 5838675991) (lf 360483) (lf 5838675991) (lf 5838675991)) (node (lf 12685090965) (lf 1564767) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956382669815962) (lf 8117513229723985657876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445854497302812360888)) (node (node (lf 121506572181645) (lf 9298122862643030704144) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 1098983323445657636) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 101166478721066) (lf 1876163) (lf 1876163)) (lf 2056415))) (node (node (node (lf 10268844167) (lf 3522871) (lf 10268844167) (lf 10268844167)) (node (lf 8486322024707362447522) (lf 11677319212) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314768011) (lf 14966931530) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266859) (lf 8707854105766852788298) (lf 8255266859) (lf 8255266859))) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 138550948364346) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158341) (lf 101164465455116) (lf 64327135158341) (lf 64327135158341)) (lf 13724936103172250566740)) (node (node (lf 1261025489527685140) (lf 13087752250) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 31339772796967) (lf 14966423564) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 93469494558756) (lf 8389369941) (lf 8389369941)) (lf 16846250203)) (node (node (lf 778263) (lf 123155503644696) (lf 778263) (lf 778263)) (node (lf 16980091037) (lf 1044940128319766570) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 103366441533496) (lf 7047258149) (lf 7047258149)) (lf 17249050849)))) (node (node (node (node (lf 155659) (lf 3375385) (lf 155659) (lf 155659)) (node (lf 2214797329) (lf 116558702215196) (lf 2214797329) (lf 2214797329)) (node (lf 125908377215173) (lf 990896933730746424) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 7305793462074738245692) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3375433) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 16912449580) (lf 12416524453) (lf 12416524453)) (node (lf 12322920488879339945998) (lf 15571083368) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389500973)) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 11216124825265393434640) (lf 138552827412566) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1098999269653364884) (lf 8707754992490189996044) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7986667575)) (node (node (lf 14698111123) (lf 954876381639639118) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 12819005460) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 8707755005684329529380) (lf 794719) (lf 794719)) (lf 141304224719085))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 900812289283031080) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 1062952873400983612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 8707854098070271393852) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740152582149) (lf 3277139) (lf 24740152582149) (lf 24740152582149)) (node (lf 1053944579064422562) (lf 136347495825452) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15034073232) (lf 6936642381429482881036) (lf 15034073232) (lf 15034073232)) (lf 16040714415)) (node (node (lf 10537345173) (lf 10939990040) (lf 10537345173) (lf 10537345173)) (node (lf 8929061901273685835922) (lf 8265123246295321624660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072629275) (lf 101165002326036) (lf 67626072629275) (lf 67626072629275)) (lf 70926621122617)) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1116994424628641944) (lf 1004413778584485924) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 843877) (lf 8560118003799113007142) (lf 843877) (lf 843877)) (lf 1056887))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 56628540137479) (lf 11275206696) (lf 56628540137479) (lf 56628540137479)) (node (lf 1646791) (lf 1099000917779185732) (lf 1646791) (lf 1646791)) (node (lf 1117020816129425608) (lf 8560280149878373056580) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3154239495) (lf 3375457) (lf 3154239495) (lf 3154239495)) (node (lf 7315234853) (lf 109963377180726) (lf 7315234853) (lf 7315234853)) (node (lf 133605361377491) (lf 8560036924712169029644) (lf 133605361377491) (lf 133605361377491)) (lf 16577880243)) (node (node (lf 12282175639) (lf 113260637044780) (lf 12282175639) (lf 12282175639)) (node (lf 16443187349) (lf 1004392886252634124) (lf 16443187349) (lf 16443187349)) (node (lf 53332555816989) (lf 129752305074196) (lf 53332555816989) (lf 53332555816989)) (lf 1153058410180968632)) (node (node (lf 8117288054694580748428) (lf 92369177608216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 11140849702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 8560136020396645777450) (lf 1892547) (lf 1892547)) (lf 2023615))) (node (node (node (lf 13490266247) (lf 3506491) (lf 13490266247) (lf 13490266247)) (node (lf 1384489) (lf 1116988373152940076) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 1062972121162809418) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 134154512400466) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187983) (lf 3482023) (lf 1187983) (lf 1187983)) (node (lf 855780147877691534) (lf 119860189937736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 9002839847275296391180) (lf 51132995510293) (lf 51132995510293)) (lf 139104664576213)) (node (node (lf 1261038684137005076) (lf 13423370312) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 93696104730989123407757334) (lf 1098983321835044876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890978005) (lf 101166076067876) (lf 123709890978005) (lf 123709890978005)) (lf 68727732084845)) (node (node (lf 1319055) (lf 8043708241229526974488) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 882810542271004722) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 107764488110136) (lf 7852564549) (lf 7852564549)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 1062972119954849848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8707746011679214305340) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3539273) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 1008919572671741996) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 16376127604) (lf 13893197967) (lf 13893197967)) (lf 15906717924)) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289668611578869858322) (lf 15033303136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1761367) (lf 8560199054298754662412) (lf 1761367) (lf 1761367)) (lf 16712130743)) (node (node (lf 8043618171440365453450) (lf 8043465042451602014224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 1004423673115541524) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 120957285662756) (lf 1843423) (lf 1843423)) (lf 141304224653501))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923201055662114) (lf 1008898681950535720) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8486466157489772093634) (lf 891820491177246788) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129453998121) (lf 8560181070686570725444) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020136461) (lf 3424597) (lf 3020136461) (lf 3020136461)) (node (lf 3020251173) (lf 102266258800686) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 6272631652368769122316) (lf 50033618231379) (lf 50033618231379)) (lf 13577380161132323242088)) (node (node (lf 14295441557) (lf 954852741669879836) (lf 14295441557) (lf 14295441557)) (node (lf 16443187379) (lf 1008923971792142422) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139091) (lf 8707709960891962720276) (lf 138003542139091) (lf 138003542139091)) (lf 13872496543863466164280)) (node (node (lf 121506572230797) (lf 116557896908816) (lf 121506572230797) (lf 121506572230797)) (node (lf 32439015923739) (lf 12819136548) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 103365233573926) (lf 942183) (lf 942183)) (lf 115457138689183988937637950))) (node (node (node (lf 1237127) (lf 3195187) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 7822347321140702724136) (lf 100617059377319) (lf 100617059377319)) (node (lf 1908937) (lf 1004423676470984774) (lf 1908937) (lf 1908937)) (node (lf 1117020816129196200) (lf 7748542346939895201862) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11745239183) (lf 3514795) (lf 11745239183) (lf 11745239183)) (node (lf 33538124849165) (lf 12214730806) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 93467883945996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9224480056519836713138)) (node (node (lf 12282159239) (lf 10939662380) (lf 12282159239) (lf 12282159239)) (node (lf 16443023509) (lf 860290892316508172) (lf 16443023509) (lf 16443023509)) (node (lf 6241869853) (lf 8707908119275567382548) (lf 6241869853) (lf 6241869853)) (lf 8389615675)) (node (node (lf 8117414157133615890572) (lf 1116976278525018136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064438813) (lf 860290894329774122) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 127554758180906) (lf 1925283) (lf 1925283)) (lf 2105473))) (node (node (node (lf 11342651525) (lf 3547567) (lf 11342651525) (lf 11342651525)) (node (lf 3825541159) (lf 1116992771199516716) (lf 3825541159) (lf 3825541159)) (node (lf 5033730061) (lf 14966997074) (lf 5033730061) (lf 5033730061)) (node (lf 16846250187) (lf 129757136912476) (lf 16846250187) (lf 16846250187))) (node (node (lf 1319057) (lf 3309941) (lf 1319057) (lf 1319057)) (node (lf 8781505959233624260750) (lf 138551887888456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785989) (lf 103363488743436) (lf 121510330785989) (lf 121510330785989)) (lf 139104933028053)) (node (node (lf 12416393365) (lf 14362632278) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 1004393986301149204) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 7453331372673524531236) (lf 121510733455517) (lf 121510733455517)) (lf 68727329366077)) (node (node (lf 1269903) (lf 1134990677303492632) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 11946156082) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 108863999754296) (lf 16443580645) (lf 16443580645)) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 9298113862040845713436) (lf 15100813457) (lf 15100813457)) (node (lf 56630151028807) (lf 1004413780195098684) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 111063291478076) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3359055) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 1117009263874179116) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 1099000919389798492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1957999)) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 16912449648) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164759) (lf 127552744914956) (lf 135804116164759) (lf 135804116164759)) (lf 16577781943)) (node (node (lf 33537050976269) (lf 92368640737296) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622839) (lf 1098983322371915796) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8707854084876131860516) (lf 1843297) (lf 1843297)) (lf 139104664395965))) (node (node (node (lf 1351813) (lf 3260711) (lf 1351813) (lf 1351813)) (node (lf 11342749829) (lf 783718701655769128) (lf 11342749829) (lf 11342749829)) (node (lf 8486466157489704943750) (lf 13154902084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 8560199085085080240196) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 702640716170477700) (lf 3473751) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124898341) (lf 116559910174766) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 7305649320498383061004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7852679219)) (node (node (lf 1237015) (lf 819747502097350696) (lf 1237015) (lf 1237015)) (node (lf 12013838485) (lf 1135026961187209306) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675210) (lf 8707745989688981749780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905775554745)) (node (node (lf 121506840682645) (lf 9664593936) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550600218) (lf 990882084351082532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 111061815083046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105567))) (node (node (node (lf 13355835527) (lf 3326259) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 9150539916047970631720) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107521035) (lf 945866978798223434) (lf 6107521035) (lf 6107521035)) (node (lf 7315742795) (lf 8707908146763358076998) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3342691) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 6936777489418304241676) (lf 1744981) (lf 1744981)) (lf 68727597867093)) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 1098979476094877844) (lf 909832137485139980) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 53332555767837) (lf 8560036937906308562980) (lf 53332555767837) (lf 53332555767837)) (lf 16980599003)) (node (node (lf 778273) (lf 109961363914776) (lf 778273) (lf 778273)) (node (lf 11658900734477227884572) (lf 945860936517435434) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1876069) (lf 8707709977384637136946) (lf 1876069) (lf 1876069)) (lf 8658034801))) (node (node (node (lf 13490266257) (lf 3293509) (lf 13490266257) (lf 13490266257)) (node (lf 7046766629) (lf 13422362668) (lf 7046766629) (lf 7046766629)) (node (lf 7315628101) (lf 1062964973599031378) (lf 7315628101) (lf 7315628101)) (node (lf 1941613) (lf 134156257230956) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (node (lf 3154452497) (lf 136353267253326) (lf 3154452497) (lf 3154452497)) (node (lf 117112149942421) (lf 7305793435686459179020) (lf 117112149942421) (lf 117112149942421)) (lf 139104664461525)) (node (node (lf 3959660571) (lf 15033983072) (lf 3959660571) (lf 3959660571)) (node (lf 135801968418983) (lf 882810540257738772) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 9002857874867945439268) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672658288700)) (node (node (lf 1564823) (lf 10469343260) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 860290895269298232) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 115461069619256) (lf 15906676933) (lf 15906676933)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 102265050841116) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 12819300408) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 8707854095871248138296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900812294652477572) (lf 3260743) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 128104447402149) (lf 15033172012) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495254456089477132) (lf 14967079004) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 8389533805)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 7583670289) (lf 138552693194836) (lf 7583670289) (lf 7583670289)) (node (lf 134704470204565) (lf 8707745985290935238668) (lf 134704470204565) (lf 134704470204565)) (lf 2023543)) (node (node (lf 12550643867) (lf 16644333688) (lf 12550643867) (lf 12550643867)) (node (lf 9076653869361651925142) (lf 909808494965243924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 8707745998485074772004) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139105067245757))) (node (node (node (lf 1597579) (lf 3408159) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 783718697226567720) (lf 417827) (lf 417827)) (node (lf 56630687883271) (lf 1044940129527726140) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 127555966140476) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3539279) (lf 13624500363) (lf 13624500363)) (node (lf 129204361715851) (lf 1135026961187029036) (lf 129204361715851) (lf 129204361715851)) (node (lf 15034073288) (lf 1099008066416705644) (lf 15034073288) (lf 15034073288)) (lf 16040943791)) (node (node (lf 10537312403) (lf 756694357796782104) (lf 10537312403) (lf 10537312403)) (node (lf 16308920467) (lf 1117002666804641864) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553853078) (lf 8707908114877520871436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 66528440393785)) (node (node (lf 85837127663781805736280084) (lf 79172353753104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622825) (lf 891817740586237988) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 97867675353126) (lf 17248821469) (lf 17248821469)) (lf 9445872513899808129212))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 116559507521576) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 1062957277017636932) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 127556503011396) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85771571798148) (lf 3490139) (lf 85771571798148) (lf 85771571798148)) (node (lf 59926403964941) (lf 138550143057966) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211795902611) (lf 9002749775282748817420) (lf 118211795902611) (lf 118211795902611)) (lf 16443662547)) (node (node (lf 5838921751) (lf 1335340) (lf 5838921751) (lf 5838921751)) (node (lf 16443220153) (lf 860268902083624972) (lf 16443220153) (lf 16443220153)) (node (lf 1810525) (lf 9002956945263654748180) (lf 1810525) (lf 1810525)) (lf 1153058410315284664)) (node (node (lf 121508719730837) (lf 85772107743256) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260109995) (lf 1099000915631702052) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 8707691958588081111082) (lf 1876131) (lf 1876131)) (lf 2056383))) (node (node (node (lf 11342585991) (lf 3277113) (lf 11342585991) (lf 11342585991)) (node (lf 8486285992611741450374) (lf 900815587817930796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 990902981514461258) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 120960372670546) (lf 7181262891) (lf 7181262891))) (node (node (lf 1224996691971784716) (lf 3285391) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 96218744414351) (lf 113263120072776) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 8117396131735627300876) (lf 46734814781461) (lf 46734814781461)) (lf 139104933028083)) (node (node (lf 10330428900450345598996) (lf 927843788759089210) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 65424767508519) (lf 990896930777956364) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 8707628904894762926116) (lf 6241820701) (lf 6241820701)) (lf 16846250171)) (node (node (lf 86441664369572614215221262) (lf 10201464856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150198940) (lf 1062954526829281322) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852630117) (lf 8560136028093227171896) (lf 7852630117) (lf 7852630117)) (lf 17249018081)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 117658213859356) (lf 6509830169) (lf 6509830169)) (node (lf 1026937276696404162) (lf 1004423675531460664) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986798631) (lf 7453367414664683094076) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 15637749925) (lf 109958679560236) (lf 15637749925) (lf 15637749925)) (node (lf 12322920488879339913230) (lf 15839256684) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 110016824881924623630630956)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 1369155862459121680) (lf 123159932829786) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 1098995421161226388) (lf 7748542315054057996300) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712130803)) (node (node (lf 12550627467) (lf 963883580894396494) (lf 12550627467) (lf 12550627467)) (node (lf 31339772715033) (lf 9932890132) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 7748542328248197529636) (lf 778331) (lf 778331)) (lf 141304224719069))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 927833887449907240) (lf 1466531) (lf 1466531)) (node (lf 118211393167559) (lf 1062972120223285308) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 8707908141265799938108) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 24740957921293) (lf 3293523) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 138546787516460) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123159128375440) (lf 81373255860236) (lf 123159128375440) (lf 123159128375440)) (lf 1076488969238724782)) (node (node (lf 117108525703317) (lf 13087473688) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685090995) (lf 1117009263874408532) (lf 12685090995) (lf 12685090995)) (node (lf 104576584825608357357961242) (lf 8560117993903508357140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 66528306077753)) (node (node (lf 86322065875085) (lf 102264245534736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 945860936114782244) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 8707691956389057855526) (lf 876645) (lf 876645)) (lf 1056879))) (node (node (node (lf 2617368583) (lf 3211569) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 136350717116456) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15638012103) (lf 13289119814) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425576) (lf 8707854102468317904964) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301985295) (lf 3408225) (lf 5301985295) (lf 5301985295)) (node (lf 4094009357) (lf 113261912113206) (lf 4094009357) (lf 4094009357)) (node (lf 120410953375891) (lf 8707610877302113878028) (lf 120410953375891) (lf 120410953375891)) (lf 16846315731)) (node (node (lf 14429659287) (lf 113262784528428) (lf 14429659287) (lf 14429659287)) (node (lf 12684927125) (lf 860280996711710732) (lf 12684927125) (lf 12684927125)) (node (lf 6241869909) (lf 134150351650836) (lf 6241869909) (lf 6241869909)) (lf 8389615731)) (node (node (lf 8117414157133615939732) (lf 10200907800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 14966636582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 8707709972986590625834) (lf 1892515) (lf 1892515)) (lf 1958111))) (node (node (node (lf 10268844165) (lf 3522875) (lf 10268844165) (lf 10268844165)) (node (lf 2751782949) (lf 12214255660) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 1098989372571549770) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 9003002015344788996178) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805715085) (lf 3506545) (lf 10805715085) (lf 10805715085)) (node (lf 1071961176664260774) (lf 123158724870216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 7231970430594467725324) (lf 64327672045589) (lf 64327672045589)) (lf 16980549875)) (node (node (lf 10268893333) (lf 13825761358) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 860277698713649172) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218715) (lf 8560118002699601379364) (lf 139103322218715) (lf 139103322218715)) (lf 68727732084829)) (node (node (lf 1564833) (lf 8043735262827291246616) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 891817741525762098) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 8117450199120411656248) (lf 7852564517) (lf 7852564517)) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 138548935098396) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276495052932) (lf 1098983324787834936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 9002893916859104002108) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3244363) (lf 9597722763) (lf 9597722763)) (node (lf 32438747504683) (lf 113257214492716) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 16375513183) (lf 16040714439) (lf 16040714439)) (lf 16913375466)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 11289920815357227327522) (lf 136354475212896) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12618104422856248672278) (lf 8707773006888699510796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577880279)) (node (node (lf 1286173) (lf 85771570872336) (lf 1286173) (lf 1286173)) (node (lf 1405189058262908968) (lf 1044940126843371540) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827035) (lf 127554355527716) (lf 1827035) (lf 1827035)) (lf 141304224522429))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 92366493286440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 909834889686761540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 8707755023276515573828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 9297996778346138517550) (lf 4094009387) (lf 4094009387)) (node (lf 50033618214931) (lf 6789140486433576091660) (lf 50033618214931) (lf 50033618214931)) (lf 1990771)) (node (node (lf 10537312389) (lf 963859940924637212) (lf 10537312389) (lf 10537312389)) (node (lf 12685041829) (lf 9298167937122211463254) (lf 12685041829) (lf 12685041829)) (node (lf 138003542139083) (lf 7748515297854340235284) (lf 138003542139083) (lf 138003542139083)) (lf 13872528070710259417144)) (node (node (lf 121508719730843) (lf 117657408552976) (lf 121508719730843) (lf 121508719730843)) (node (lf 67623924949035) (lf 11006631972) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 8560136018197622521894) (lf 942187) (lf 942187)) (lf 2105595))) (node (node (node (lf 1368199) (lf 3227955) (lf 1368199) (lf 1368199)) (node (lf 96218610196615) (lf 7896134297435675148328) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 1062958370958917695) (lf 1663051) (lf 1663051)) (node (lf 1117020815994978472) (lf 127556637229126) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13892722831) (lf 3539297) (lf 13892722831) (lf 13892722831)) (node (lf 59927477723173) (lf 136351656640566) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 8117333081340843999244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007157)) (node (node (lf 14429642887) (lf 7516741676) (lf 14429642887) (lf 14429642887)) (node (lf 846777896962130068) (lf 846753702135431180) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 68725718605853) (lf 6789149506826970382372) (lf 68725718605853) (lf 68725718605853)) (lf 8255135803)) (node (node (lf 270363) (lf 1134990677302935576) (lf 270363) (lf 270363)) (node (lf 68723570860077) (lf 1004406082405629994) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 129753781469226) (lf 1990851) (lf 1990851)) (lf 8658067577))) (node (node (node (lf 13490266245) (lf 3178821) (lf 13490266245) (lf 13490266245)) (node (lf 7046766631) (lf 12482723884) (lf 7046766631) (lf 7046766631)) (node (lf 7315628107) (lf 990907373118521426) (lf 7315628107) (lf 7315628107)) (node (lf 16846250155) (lf 134155183489116) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3342709) (lf 1204243) (lf 1204243)) (node (lf 3154485289) (lf 116562057658446) (lf 3154485289) (lf 3154485289)) (node (lf 134705007206611) (lf 8560136003903971360780) (lf 134705007206611) (lf 134705007206611)) (lf 16980582645)) (node (node (lf 12416458905) (lf 14362894422) (lf 12416458905) (lf 12416458905)) (node (lf 135802102669479) (lf 860280997248581652) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 103365099356196) (lf 139103053766813) (lf 139103053766813)) (lf 68727329235005)) (node (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 14966734898) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 111063023042616) (lf 15638241477) (lf 15638241477)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 1335431) (lf 1335431)) (node (lf 1008894837687255184) (lf 963856089681149980) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 43435608825863) (lf 1004418178241675324) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781959) (lf 8560199080687033729084) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3408207) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 981902372551442476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101190345) (lf 1062977068226936936) (lf 15101190345) (lf 15101190345)) (lf 7584211023)) (node (node (lf 10182981046451145187332) (lf 10939924496) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12282388627) (lf 138555109113976) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 129751768203276) (lf 135804116066455) (lf 135804116066455)) (lf 16577650871)) (node (node (lf 51129237020685) (lf 756683909751963664) (lf 51129237020685) (lf 51129237020685)) (node (lf 101717107875993) (lf 860280998322323492) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585337444088922204) (lf 8707908128071660404772) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 139104127525053))) (node (node (node (lf 1613957) (lf 3309863) (lf 1613957) (lf 1613957)) (node (lf 15369314469) (lf 100066832859176) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 13154115652) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 115461874925636) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 702640716170477700) (lf 3539287) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 24741897609229) (lf 119858445107246) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 7453223273088327909388) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8255332403)) (node (node (lf 1677910035) (lf 11275624488) (lf 1677910035) (lf 1677910035)) (node (lf 16443138213) (lf 1135030259722092640) (lf 16443138213) (lf 16443138213)) (node (lf 8191345281055680184474) (lf 9002893894868871446548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141303956283625)) (node (node (lf 103914654638221) (lf 136349106503696) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648939) (lf 1004423674189283364) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 127554489745446) (lf 1892581) (lf 1892581)) (lf 2105535))) (node (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 1116985074618597416) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 1004418179181199434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 120959835799626) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 6936804511016068513804) (lf 51132995625029) (lf 51132995625029)) (lf 66528306045013)) (node (node (lf 31337759301653) (lf 12215148598) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098981675118133396) (lf 945860934504169484) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8389402717) (lf 8707610890496253411364) (lf 8389402717) (lf 8389402717)) (lf 16980598971)) (node (node (lf 221207) (lf 113259898847256) (lf 221207) (lf 221207)) (node (lf 12685107357) (lf 12819185706) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 8707746006181656166450) (lf 7315726437) (lf 7315726437)) (lf 8658034785))) (node (node (node (lf 13490266265) (lf 3342661) (lf 13490266265) (lf 13490266265)) (node (lf 57728185999397) (lf 13825065004) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241689613) (lf 1062972121699680338) (lf 6241689613) (lf 6241689613)) (node (lf 7584194667) (lf 8707908158857985982556) (lf 7584194667) (lf 7584194667))) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 7583686697) (lf 138552290541646) (lf 7583686697) (lf 7583686697)) (node (lf 134704470319253) (lf 7453367388276404027404) (lf 134704470319253) (lf 134704470319253)) (lf 16980549861)) (node (node (lf 6107144219) (lf 917539) (lf 6107144219) (lf 6107144219)) (node (lf 135801968418967) (lf 891817739512496148) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053717661) (lf 7453367401470543560740) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672121417788)) (node (node (lf 1826967) (lf 1008892084880769052) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 882810542673657912) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 120958627840056) (lf 15906676901) (lf 15906676901)) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 109961632350236) (lf 2214830097) (lf 2214830097)) (node (lf 5704851525) (lf 12348809272) (lf 5704851525) (lf 5704851525)) (node (lf 1892455) (lf 8707908139066776682552) (lf 1892455) (lf 1892455))) (node (node (lf 900812294652559494) (lf 3293511) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 12416524455) (lf 917548) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 15570821224) (lf 1695823) (lf 1695823)) (lf 68727060930605)) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 7583637521) (lf 14362214486) (lf 7583637521) (lf 7583637521)) (node (lf 1098999269653364932) (lf 108861046964236) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121147479)) (node (node (lf 14698127515) (lf 16644595832) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651826838) (lf 1004413777510744084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763703452) (lf 108862657576996) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180253))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 819747494782402600) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768226848834) (lf 1062952873400721468) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 129754989428796) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3162451) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 123152819290156) (lf 129205167022219) (lf 129205167022219)) (node (lf 123159128375440) (lf 6272559594774731063308) (lf 123159128375440) (lf 123159128375440)) (lf 16040911055)) (node (node (lf 14295408787) (lf 89620398571544) (lf 14295408787) (lf 14295408787)) (node (lf 133603213631667) (lf 9298122896727891165262) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 90169885884436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440295481)) (node (node (lf 85837127663781805736280076) (lf 95667175669776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711622809) (lf 909832139095752740) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 6936804525309719674918) (lf 15101304993) (lf 15101304993)) (lf 9335178535360133824700))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 117659019165736) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512069) (lf 1062972120760156228) (lf 13490512069) (lf 13490512069)) (node (lf 128108474212521) (lf 129755526299716) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 4094009381) (lf 102266795671606) (lf 4094009381) (lf 4094009381)) (node (lf 133605361361107) (lf 6936723446222775697420) (lf 133605361361107) (lf 133605361361107)) (lf 16443662515)) (node (node (lf 10268893331) (lf 548908) (lf 10268893331) (lf 10268893331)) (node (lf 12416491669) (lf 1004384090159480844) (lf 12416491669) (lf 12416491669)) (node (lf 53332555817045) (lf 120956211920916) (lf 53332555817045) (lf 53332555817045)) (lf 1121531563521933496)) (node (node (lf 121508719730829) (lf 8043483061248158040088) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001260044443) (lf 882796792805621798) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 7231970447087142141994) (lf 1925351) (lf 1925351)) (lf 2023663))) (node (node (node (lf 13490069639) (lf 3359035) (lf 13490069639) (lf 13490069639)) (node (lf 8486322021408760414342) (lf 954858784151683116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 990902975072010314) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 127557442535506) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956877) (lf 3441009) (lf 9731956877) (lf 9731956877)) (node (lf 131403384971431) (lf 116561655005256) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 8560117989505461846028) (lf 64327135158293) (lf 64327135158293)) (lf 136905641320661)) (node (node (lf 1261038683667218452) (lf 963872585778118714) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 65424633258023) (lf 1044940126306500620) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556701) (lf 8707664933691781955620) (lf 68725718556701) (lf 68725718556701)) (lf 16846119099)) (node (node (lf 1319067) (lf 136349643374616) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 1098983323848310826) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 8707709980683172020280) (lf 7315693637) (lf 7315693637)) (lf 141304157634784)))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 123155772080156) (lf 6509830161) (lf 6509830161)) (node (lf 954873085387358340) (lf 1044940129259290680) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 107764756545596) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 15637881001) (lf 1117002666804314156) (lf 15637881001) (lf 15637881001)) (node (lf 13893198023) (lf 15838576735) (lf 13893198023) (lf 13893198023)) (lf 138554371817700)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 14630649946) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 111060070252556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130791)) (node (node (lf 14698111115) (lf 117658683834454) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136297) (lf 14966489108) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 8117477209723059650596) (lf 778327) (lf 778327)) (lf 141304224719037))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 963862685005742120) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1098983325056270396) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 9003074060844199149628) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1946296333) (lf 3342675) (lf 1946296333) (lf 1946296333)) (node (lf 1053944578863022218) (lf 100067235512366) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034024080) (lf 8707529812508821061644) (lf 15034024080) (lf 15034024080)) (lf 7584194665)) (node (node (lf 10268876933) (lf 13087506460) (lf 10268876933) (lf 10268876933)) (node (lf 12416606373) (lf 8265123247394833252438) (lf 12416606373) (lf 12416606373)) (node (lf 104576584825608357357895706) (lf 8707691946493453205524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 13872528070710259515496)) (node (node (lf 121506572230805) (lf 109960827043856) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064487979) (lf 945846088077295652) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 7231970444888118886438) (lf 942181) (lf 942181)) (lf 1056863))) (node (node (node (lf 4765048839) (lf 3244337) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 138549740404776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 13288333382) (lf 1646789) (lf 1646789)) (node (lf 1049465172316979368) (lf 9003002007648207601732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956875) (lf 3440993) (lf 9731956875) (lf 9731956875)) (node (lf 7315365933) (lf 116560447045686) (lf 7315365933) (lf 7315365933)) (node (lf 133605361344659) (lf 6789167508031340363788) (lf 133605361344659) (lf 133605361344659)) (lf 16846315699)) (node (node (lf 12282159251) (lf 117660831105068) (lf 12282159251) (lf 12282159251)) (node (lf 16443220133) (lf 860285394758287372) (lf 16443220133) (lf 16443220133)) (node (lf 51133398294557) (lf 8707854076080038838292) (lf 51133398294557) (lf 51133398294557)) (lf 8389615723)) (node (node (lf 8117414157133615939724) (lf 900803493190008856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 860285396771553322) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 8560172049193664806954) (lf 1990891) (lf 1990891)) (lf 1958079))) (node (node (node (lf 11342585989) (lf 3277117) (lf 11342585989) (lf 11342585989)) (node (lf 31338833174565) (lf 954863182198259756) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241738821) (lf 14094426194) (lf 6241738821) (lf 6241738821)) (node (lf 16040943819) (lf 9003074072938827055186) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187981) (lf 3178869) (lf 1187981) (lf 1187981)) (node (lf 1071961176664260750) (lf 13422690376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 7305757406889440149516) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 12416393367) (lf 13826023502) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957927) (lf 738671709124853780) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 8707691955289546227748) (lf 123709890977949) (lf 123709890977949)) (lf 70926889558125)) (node (node (lf 1826977) (lf 8265123213309972791320) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 1004418177570586674) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 8560172056890246201400) (lf 6778560549) (lf 6778560549)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1597573) (lf 1597573)) (node (lf 10805780625) (lf 8043735265026314502172) (lf 10805780625) (lf 10805780625)) (node (lf 1630279) (lf 882810542942093372) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 108864268189756) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3391821) (lf 10403029131) (lf 10403029131)) (node (lf 32438747488267) (lf 1135020364117164076) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893165199) (lf 16376389748) (lf 13893165199) (lf 13893165199)) (lf 138554371817700)) (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (node (lf 11289920813158002606098) (lf 138553498501216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248573974) (lf 115458116829196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16577880247)) (node (node (lf 15944730714125) (lf 756683905188560912) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639145) (lf 1062954525352886292) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 129753378816036) (lf 1827031) (lf 1827031)) (lf 139104664527069))) (node (node (node (lf 1155205) (lf 3162407) (lf 1155205) (lf 1155205)) (node (lf 10773348921001831055364) (lf 1116985074618040360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 909834883244310596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 111063828348996) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 86321394720907) (lf 3408215) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251149) (lf 109962840309806) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020456222141603906) (lf 6936714439023520940044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8255348851)) (node (node (lf 14295474325) (lf 92369915838504) (lf 14295474325) (lf 14295474325)) (node (lf 12685041813) (lf 9150593986731289870426) (lf 12685041813) (lf 12685041813)) (node (lf 121510733373595) (lf 107762072190996) (lf 121510733373595) (lf 121510733373595)) (lf 13872528070710125199416)) (node (node (lf 88521223348365) (lf 119856431841296) (lf 88521223348365) (lf 88521223348365)) (node (lf 67623924949019) (lf 14966620196) (lf 67623924949019) (lf 67623924949019)) (node (lf 942147) (lf 8707709970787567370278) (lf 942147) (lf 942147)) (lf 2105591))) (node (node (node (lf 1630343) (lf 3277107) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 8043708250025619996712) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 1062958376529264710) (lf 6107553867) (lf 6107553867)) (node (lf 1925227) (lf 129755660517446) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3162467) (lf 11745222795) (lf 11745222795)) (node (lf 59926403915789) (lf 138550679928886) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 8560054939110678544396) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66528306159701)) (node (node (lf 14429905047) (lf 13087146028) (lf 14429905047) (lf 14429905047)) (node (lf 1098981675520901284) (lf 882810539720867852) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6510321749) (lf 6936723459416915230756) (lf 6510321749) (lf 6510321749)) (lf 16980599027)) (node (node (lf 270359) (lf 95667712540696) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 882810541734133802) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 101167015591986) (lf 1990819) (lf 1990819)) (lf 8658067569))) (node (node (node (lf 11342651537) (lf 3195205) (lf 11342651537) (lf 11342651537)) (node (lf 57728185999399) (lf 954865381221548076) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241738765) (lf 1004423677276291154) (lf 6241738765) (lf 6241738765)) (node (lf 15772246187) (lf 129757942218856) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 3154485265) (lf 123159127523406) (lf 3154485265) (lf 3154485265)) (node (lf 121510330785941) (lf 8707709956493916209164) (lf 121510330785941) (lf 121510330785941)) (lf 16712114405)) (node (node (lf 828750302635278484) (lf 14631329882) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135802102669463) (lf 860285395295158292) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103322218709) (lf 8560136017098110894116) (lf 139103322218709) (lf 139103322218709)) (lf 68726792364093)) (node (node (lf 1826971) (lf 819740897712635932) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 1044940128856637490) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 8117477220718175928376) (lf 15638241445) (lf 15638241445)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 9298122869240100470812) (lf 303139) (lf 303139)) (node (lf 47833655336967) (lf 12819333180) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 8707773033276978577468) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3440975) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 117655261069356) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893181585) (lf 1099005865245966440) (lf 13893181585) (lf 13893181585)) (lf 7584210991)) (node (node (lf 86321931657363) (lf 13087408144) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308953267) (lf 954873079682203720) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 134149814779916) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9150697582724241866934)) (node (node (lf 51131384569877) (lf 783705503087034384) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297257) (lf 860285396368900132) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585320401457348640) (lf 9003074047650059616292) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 9445872513900345131228))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 102265856147496) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 14966882372) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 8117513256112264724548) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 79174300680324) (lf 3359067) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926403964965) (lf 123156980039726) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222074355730) (lf 90169349013516) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 7718199347)) (node (node (lf 1677910023) (lf 13087604776) (lf 1677910023) (lf 1677910023)) (node (lf 16443138197) (lf 1135043453861691504) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675162) (lf 8707773011286746021908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956283577)) (node (node (lf 121506840682637) (lf 138548129792016) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399583387) (lf 1044940127917113380) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 129753513033766) (lf 1925349) (lf 1925349)) (lf 2056439))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 1134999473396514856) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 13557555274) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960491) (lf 127556905664586) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892968591) (lf 3211625) (lf 13892968591) (lf 13892968591)) (node (lf 3154436111) (lf 12483166266) (lf 3154436111) (lf 3154436111)) (node (lf 64327672045651) (lf 7231952416195958210572) (lf 64327672045651) (lf 64327672045651)) (lf 13724918087124272316500)) (node (node (lf 31338296188949) (lf 927841589735833654) (lf 31338296188949) (lf 31338296188949)) (node (lf 1098981675520786580) (lf 12818939916) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510321693) (lf 6789167521225479897124) (lf 6510321693) (lf 6510321693)) (lf 16846315739)) (node (node (lf 221199) (lf 116558433779736) (lf 221199) (lf 221199)) (node (lf 16980091067) (lf 11409285162) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 127555295051826) (lf 7852597349) (lf 7852597349)) (lf 8657969249))) (node (node (node (lf 756688309946728580) (lf 3162439) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 7046897705) (lf 14227767340) (lf 7046897705) (lf 7046897705)) (node (lf 7315431437) (lf 1098993770618060882) (lf 7315431437) (lf 7315431437)) (node (lf 8389501035) (lf 9003074078436385194076) (lf 8389501035) (lf 8389501035))) (node (node (lf 5570453523) (lf 3506553) (lf 5570453523) (lf 5570453523)) (node (lf 7583686673) (lf 123159530176596) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206597) (lf 107761535320076) (lf 134705007206597) (lf 134705007206597)) (lf 16980549845)) (node (node (lf 6107389979) (lf 1335408) (lf 6107389979) (lf 6107389979)) (node (lf 135801968320663) (lf 891794096455729172) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520916) (lf 107763145932836) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852675792886373586534460)) (node (node (lf 1564815) (lf 6862972507520915324956) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 909832140437930040) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 127555697705016) (lf 16443547845) (lf 16443547845)) (lf 3293453))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 155655) (lf 155655)) (node (lf 6509830173) (lf 113260167282716) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115941660810297348) (lf 14966784056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 9003074058645175894072) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812294652559492) (lf 3342663) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 15637749927) (lf 16643981356) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879339946054) (lf 15570108511) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7584194605)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 1369119578441187344) (lf 136353804124246) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 990909030104334484) (lf 8560181039900245147660) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121147447)) (node (node (lf 12550627475) (lf 16913031292) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 945837291984273428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232471708) (lf 8560181053094384680996) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067180221))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 11274649640) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1062954528037240892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 134153036005436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3195219) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 1117015860944044076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13826064528) (lf 6789068428839538032652) (lf 13826064528) (lf 13826064528)) (lf 16040911023)) (node (node (lf 86321931657349) (lf 107212584615960) (lf 86321931657349) (lf 86321931657349)) (node (lf 133603213598867) (lf 1117005965339525198) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 8117333085738890510356) (lf 1794139) (lf 1794139)) (lf 70926621122665)) (node (node (lf 85837127663780156267462668) (lf 783705507516235792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136901614182553) (lf 909817291058266148) (lf 136901614182553) (lf 136901614182553)) (node (lf 1153045214564941984) (lf 101166210285606) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445872510601273245884))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 123156577386536) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 1098986074036666436) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 134153572876356) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5301739535) (lf 3318163) (lf 5301739535) (lf 5301739535)) (node (lf 3020201997) (lf 7822257256844736544822) (lf 3020201997) (lf 3020201997)) (node (lf 120410819158163) (lf 91268860657676) (lf 120410819158163) (lf 120410819158163)) (lf 16577880275)) (node (node (lf 10268893319) (lf 1597484) (lf 10268893319) (lf 10268893319)) (node (lf 16443187365) (lf 860277698176778252) (lf 16443187365) (lf 16443187365)) (node (lf 6510321755) (lf 127553281785876) (lf 6510321755) (lf 6510321755)) (lf 1153058410315186360)) (node (node (lf 6936696433977169445004) (lf 756688303235072024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 12819152934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 103365502009386) (lf 1990887) (lf 1990887)) (lf 2023647))) (node (node (node (lf 11342651527) (lf 3440955) (lf 11342651527) (lf 11342651527)) (node (lf 8486322024707295297670) (lf 95665028186156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 1062960575552520266) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 129756465823826) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956877) (lf 3457393) (lf 9731956877) (lf 9731956877)) (node (lf 131403384971407) (lf 117661166649416) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 8707691942095406694412) (lf 64327672045637) (lf 64327672045637)) (lf 16712114419)) (node (node (lf 1261038684137005078) (lf 13423108168) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 93696104730989123407855638) (lf 1062954524816015372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 6936804524210208047140) (lf 8389369885) (lf 8389369885)) (lf 2072701)) (node (node (lf 1319063) (lf 138548666662936) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 860288695843356722) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 7453367412465659838520) (lf 7315693605) (lf 7315693605)) (lf 3162371)))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 1138821) (lf 1138821)) (node (lf 10805813401) (lf 10469900316) (lf 10805813401) (lf 10805813401)) (node (lf 1026930679425286276) (lf 1062954527768805432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 8560172059089269456956) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033385995) (lf 3490121) (lf 5033385995) (lf 5033385995)) (node (lf 1044936279962468516) (lf 963883575726948396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714443) (lf 15839518828) (lf 16040714443) (lf 16040714443)) (lf 138554371817700)) (node (node (lf 14161436819) (lf 3383707) (lf 14161436819) (lf 14161436819)) (node (lf 32439284424723) (lf 136354072559706) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098999269653250196) (lf 8117477196528920117260) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712130775)) (node (node (lf 14698373275) (lf 83572547584016) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136281) (lf 990896931314827284) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 8707773020082839044132) (lf 778319) (lf 778319)) (lf 141304224653533))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 981877083783659560) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023109831) (lf 1099000917242314812) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 108864805060676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3020038157) (lf 3391829) (lf 3020038157) (lf 3020038157)) (node (lf 8633913991695749628042) (lf 7822239238048180518958) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 6125057699778824273932) (lf 1728595) (lf 1728595)) (lf 8657969261)) (node (node (lf 117108257235077) (lf 927831143905607708) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416606357) (lf 981902374027870294) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439179) (lf 103364025614356) (lf 121510733439179) (lf 121510733439179)) (lf 13872528070710259515448)) (node (node (lf 103914386186381) (lf 113259361976336) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064487963) (lf 1004418176631062564) (lf 33539064487963) (lf 33539064487963)) (node (lf 876647) (lf 7453331373773036159014) (lf 876647) (lf 876647)) (lf 974943))) (node (node (node (lf 1171591) (lf 3162419) (lf 1171591) (lf 1171591)) (node (lf 88859811120682653817520134) (lf 7822320299542938452008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 14966898758) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 8707908145663846449220) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956871) (lf 3473761) (lf 9731956871) (lf 9731956871)) (node (lf 7315234829) (lf 123157516910646) (lf 7315234829) (lf 7315234829)) (node (lf 8929206034056162730178) (lf 6936741460621285212172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16309182643)) (node (node (lf 14429642899) (lf 119857706909740) (lf 14429642899) (lf 14429642899)) (node (lf 16443220117) (lf 860288693293219852) (lf 16443220117) (lf 16443220117)) (node (lf 8389369947) (lf 9003001981259928535060) (lf 8389369947) (lf 8389369947)) (lf 8389615707)) (node (node (lf 8117414155484147122316) (lf 83570400264216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 860288695306485802) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 7748542331546732412970) (lf 1925315) (lf 1925315)) (lf 9445859000902036996286))) (node (node (node (lf 13490069637) (lf 3350935) (lf 13490069637) (lf 13490069637)) (node (lf 57727112241189) (lf 100063074762796) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480645) (lf 14093639762) (lf 7315480645) (lf 7315480645)) (node (lf 16040943787) (lf 127558113624156) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805715085) (lf 3277173) (lf 10805715085) (lf 10805715085)) (node (lf 1071961176664227982) (lf 136352864600136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879316) (lf 7453331359479384997900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104933028069)) (node (node (lf 10805780629) (lf 14228676692) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957911) (lf 747678908379611156) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 7231970443788607258660) (lf 139103053766869) (lf 139103053766869)) (lf 68727329366109)) (node (node (lf 1269911) (lf 981868289167409176) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 12819251250) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 8707746009480191049784) (lf 15906709733) (lf 15906709733)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 8265096193911231774748) (lf 15100813465) (lf 15100813465)) (node (lf 47834058006599) (lf 1004411581171810364) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 8707755018878469062716) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3457357) (lf 11476770955) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 116555749425196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714383) (lf 1062972122370768988) (lf 16040714383) (lf 16040714383)) (lf 16913375460)) (node (node (lf 10182981044251920580612) (lf 3506559) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11289920815357025861650) (lf 16643981424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 120955675049996) (lf 118211661586583) (lf 118211661586583)) (lf 16577781975)) (node (node (lf 18143888187405) (lf 6420223621556246741008) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639129) (lf 1062972117538930708) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 134151425392676) (lf 1827023) (lf 1827023)) (lf 139104664527037))) (node (node (node (lf 1220741) (lf 3211559) (lf 1220741) (lf 1220741)) (node (lf 10773348923200854310916) (lf 95668786282536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 945863686705791044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820840) (lf 8117477227315245695044) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234859) (lf 113261375242286) (lf 7315234859) (lf 7315234859)) (node (lf 102157552558725185994768402) (lf 7231862344203410636812) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 7852679251)) (node (node (lf 7822122132367603810436) (lf 107213658357800) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16443220147) (lf 1117012562409291866) (lf 16443220147) (lf 16443220147)) (node (lf 120410684874907) (lf 8117450179329202356244) (lf 120410684874907) (lf 120410684874907)) (lf 136905775554793)) (node (node (lf 103914654638229) (lf 123154966773776) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550665754) (lf 990896932388569124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942115) (lf 7748542329347709157414) (lf 942115) (lf 942115)) (lf 2105583))) (node (node (node (lf 11208351879) (lf 3309875) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 954855487496159272) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181393995) (lf 1062972120894373958) (lf 7181393995) (lf 7181393995)) (node (lf 8255283307) (lf 8707854103567829532742) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706443) (lf 3228003) (lf 13892706443) (lf 13892706443)) (node (lf 59927477723149) (lf 8265123229802647207990) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 8707628891700623392780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727597867109)) (node (node (lf 7896026202252887867526) (lf 11678277678) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098981675520901268) (lf 909804095509356556) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725987057749) (lf 91270471270436) (lf 68725987057749) (lf 68725987057749)) (lf 16980599019)) (node (node (lf 270351) (lf 100065759117336) (lf 270351) (lf 270351)) (node (lf 68723570745373) (lf 882798991828877354) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 7231970451485188653106) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067553))) (node (node (node (lf 13490135185) (lf 3260741) (lf 13490135185) (lf 13490135185)) (node (lf 3825541157) (lf 102262098051116) (lf 3825541157) (lf 3825541157)) (node (lf 7315480589) (lf 1044950575089516626) (lf 7315480589) (lf 7315480589)) (node (lf 9224444023324234301610) (lf 134155988795496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3375481) (lf 3422724115) (lf 3422724115)) (node (lf 7583686701) (lf 13825343566) (lf 7583686701) (lf 7583686701)) (node (lf 134704470319301) (lf 9002857861673805905932) (lf 134704470319301) (lf 134704470319301)) (lf 16712114389)) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 828743701672427540) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890928797) (lf 8707709969688055742500) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419804)) (node (node (lf 1237135) (lf 837755296490553372) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 1062954527366152242) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 8707773031077955321912) (lf 16443613413) (lf 16443613413)) (lf 3326211)))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 8265123215508996046876) (lf 319523) (lf 319523)) (node (lf 56630687948871) (lf 14966816828) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 9002920938456868274236) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3457359) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 1008926169741606956) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190289) (lf 1099008064269221996) (lf 15101190289) (lf 15101190289)) (lf 7449731119)) (node (node (lf 10268876947) (lf 927831143100301328) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 9150539933640156676168) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 8560280119092047478796) (lf 999917328870719638) (lf 999917328870719638)) (lf 2039929)) (node (node (lf 51131384569869) (lf 9664036880) (lf 51131384569869) (lf 51131384569869)) (node (lf 136901614297241) (lf 882810541331480612) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 6936741474914936373286) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9445872513900345131196))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 1026913085091496068) (lf 109962437656616) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 180326886875206) (lf 1004423676336767044) (lf 180326886875206) (lf 180326886875206)) (node (lf 136904835915945) (lf 9002956971651933814852) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 85771571798154) (lf 3391835) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538124898317) (lf 11677859886) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953392339) (lf 8560027917512914272268) (lf 120410953392339) (lf 120410953392339)) (lf 16577896691)) (node (node (lf 3691192343) (lf 107214597963820) (lf 3691192343) (lf 3691192343)) (node (lf 12685090981) (lf 1826879) (lf 12685090981) (lf 12685090981)) (node (lf 9224371956933029609626) (lf 115458653700116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153058410315284712)) (node (node (lf 103914386137229) (lf 963849492611383312) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393259) (lf 1062954526426628132) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 6936804527508742930474) (lf 1990885) (lf 1990885)) (lf 2056431))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 837765192095219756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 13556768842) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255266891) (lf 129755928952906) (lf 8255266891) (lf 8255266891))) (node (node (lf 7600842263877932630150) (lf 3228009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (node (lf 51132995624981) (lf 7453313345080875483148) (lf 51132995624981) (lf 51132995624981)) (lf 13724936101522781798484)) (node (node (lf 10330428900450345598996) (lf 954863187500105782) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1499191) (lf 9396019212) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 6936741473815424745508) (lf 68725987057693) (lf 68725987057693)) (lf 16846315707)) (node (node (lf 188431) (lf 117657945423896) (lf 188431) (lf 188431)) (node (lf 139100906021021) (lf 14966669354) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 8707908135768241799218) (lf 7047258181) (lf 7047258181)) (lf 17249050873))) (node (node (node (lf 900803498022584452) (lf 3211591) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 101716168335525) (lf 14362001452) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315628045) (lf 14765514844) (lf 7315628045) (lf 7315628045)) (node (lf 7315742765) (lf 9003074085033454960744) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 3020234769) (lf 14227996756) (lf 3020234769) (lf 3020234769)) (node (lf 121510330671253) (lf 8117450174931155845132) (lf 121510330671253) (lf 121510330671253)) (lf 16443547861)) (node (node (lf 10537361555) (lf 917571) (lf 10537361555) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 1004411578487455764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 8117450188125295378468) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139105067245805)) (node (node (lf 1826959) (lf 95667980976156) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 1004418177973239864) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 129754720993336) (lf 16443547813) (lf 16443547813)) (lf 3457297))))))
set_option maxRecDepth 524288 in
private def p28633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5bc18480e1089a01fa78bcf011ad208747758e01000a170c2e08ecf1bd200ec01381031baa1ae407985d90bf237fc786887d10521fa40828df91df2235426c83f90cb616e43038f159be211142064eaf8b8616f415e8eae90fb08746018c071dce338411882d310fa3782786cf0104f235a2773c21d00563b9a77cc3f9105220bc3f487f3114a23bc25d86df1df6149c3b3876f1bc237ec27f81c30b093b3e7758e010b8216f477c88290fd222947868035006e3384694847108f613b46f98dfb1d9e11a2786cef910621fd443c882f0fe6200c7808d6900660fcc0028eeb1c0217642e185c10b76009c0798f0d1a5213b42038117087610f40ac8df100fe10d4076848d1e273384788c4711be53c3607988310fea21e441487e9114a0fcc7758e010bb2040c0828dd51bf21ae427084b9080e14447864ef99e0235a4019821d0bb23be2787c21d057208da780c5fb1bfe18046f48f011e0d3c362e085bb087610f421b8df09e0300e47844efd841e05d275ac4791bf53abe1568dc090fb3c140df8ebb01ca02e2002c87d0d1637fc0028de11d5e18046f48031069634a2757c87d0d1637fc0028de10b8616f46018c071ad200ac6708eaf1b823c041564eaf90fa35a40298da704de1a2c6ff821f00aa37c4303804905b63abc75a468b8bf617e46b480331bd1001602480531b4e01546f88607003221f43458dc1000a35a43008de9005a33840068f08800b0b0432d8001043e3bac70085d90b8616fc137823110521fa441a883d109e093c14e800506be0eac1948dd48d1721f40298da7043e17643458d6904de00cc6f485f91bfe3bf416982308d1721f40298da700aa37c4028804f001a3bac70085c30b7a300c60386010bf637a46ff843d005a00c46708d2905560b643458f0b817206ac0da82008d170384139868a9e030144027800d1e0a0ef4100487d90fa014c6d38f031bd23c046b485fb1bfe003423e8ce11e1303b405e4f0788fa3382782c1bb01d602e2780c0531b4e087c2ec8f009e07087c2ec86011ad23c06137823490fb01546f88049003221f46f48f010c0235a2780c04900aa37c441487e9106a014c6d3821f0c0e09bc1268efd1dff0b6c6e0487d90621fd443c88290fd221f430383f51dd638042ec85c10b7e10f421384070a22136427084d31bf13bf62de85c300aa37c430380531b4e20a43f488350092087c137824d05b20aaa77dc7710dbd3bde1648dfe9dd73bdc2ff8d690bfa37a4019821d0bee37fc2ec8eeb1df309e411a4ef78bfa37a42fb8ef31bfd3bd613c82329de711bc23e8ef19be602646704eeb8bfa37a47758d2908f211f46fd8ce1038200f4777c0ed01753bae41887f510f217f46f48eeb1ddb11bc6f94eeb8bfa37a42e085bd1dda3bac2344eed8bfe35a42fe8de900660fcc2f88dfd0bb217042dd8407087610f46f8848d00aa10d2775c4e309d23baa774cee909d61394775cdfb0a5e37e2774c8a911de3b3c36f876f1bf53b9e16a82369dcb1c6c0aa83829dc737e429784d49dc337c424684349dbf18046b4802b046d3b7615e82d51b82025c67047f98bf237fc3fc847719c11fe63008d690ff234a46018c071d9b025476d47f98bf237fc32c83f70bfa38042ec8089001e08741fd802f1dba338404b8dc1081a0af426c8ed5105220bc3f487f30fce20f440188ef053a11cc6fd84f11d9a37e40bc86b701f21b7c3b887f89dbb17e423b8dfe9db7005c007809301da01fc76cc16f02d608023fcc119022e002c101813d034a205c3fc880b02cd3b5e27280f902313b562f582369da71c6c0aa85209da3081c0f1859f1042243c4644ecf8a4e14bc6fc83f90d6e03e425d4ecd843a13642788df901f208dc765c119180320bc0cac8e310050326015821d09b23004602819b032e06546fd84fd09e238046fc83f90d6e03e411b8829105e1fa43f987e7107a229440188ef00160a6c25d81170dbe04f4064874f0a5a3b260f188bf120e208a39bc7370e761f3a763c041081d3b160a087051d87059c760c7331d7f204446888fc9d7b0fa409f870706d21ccc42d890f11ed23863ac853c810f025c05c4085810e003404248df87fe19d405184668fdf1d8c1e3468b8d5a176c16687710612212c42687ed0fde238446f868b0b5e18e275dc10101fe080275ac2b71d693ae61f882ec8f4f165c35484988f4b1e943d987a6910b231c442487f8fd221f2002c005000621fa44bc8e9112d3aa61fd8ea89d6f23fc41e4eb5800a000432d829a9d67052c1004eb18fe622a246ec7ed11b921fe1d686b9062d21563f9885490a31fb443f4837906e24044284eaf907e0932756c901106d3aae2fa86010bf6393a754c5fd0a06104a174c3f105d120fe41b8901107d3a9e47f88349d4b214c420c8f510813a8e46787ff91d21ffa34bc14f02a6009a349c6970b7a1a4a750c151029a009a74fc147028a009a74ec759030a14f274dc05f04c93a66432890f12053a5e031806d004d3a5616482c70562335a749cd95059e32f2661cd9d059e330a748c2cf056a372a747c1e703de0732746ce8d1bd611c46fa4e8d88ea11ec6f34e8b830206142344e899d1237dc23e8de69d1311dc2388dee9c1711f47054e8783d207c40e64233843a08ca742c7bb0f723a0e02b805b04013a0602084129ce33a0468d847b1ce13a0623e84791a2d) (ReplayFast.packedGroup 6 0x16242d04f5f9c86351c2748e6e9ebb0fbc0a4837e9eb7081c2ac85890fb6167c7acc72d1eaf233447cc8fb11f13c0e2c482070ab2167a4ebc9d713920e3c51d49d787220e344eb4e6b8c023c0a726cd4f1c9a138c7354f558f6a1ef43ce4f0d87e600c408b8f0d080d134e36784d29e933d244f24f539e6a2842216c5950e2e10b429144d3821e134a7a8c3ff0cea175a79acf35150d3d3e2c882170fc2169a1e4c3ed07913d3601c805300f93d2e10b85a6908b196c04585b90536236443788449e93292c1c58ad29e8f011c2094f45820a13527a1cf371e753d0600c807c9e7f0ca4013829f03160f2a79ec7b70cca1e8a79dc05304c93ce62c98595099d3cde30e86190f9d0c5611183149e6b0f4456f4f33880204142694f318eb60f22797c40109a53cb62fd80c29e57175c332879e9e53089c30a826087970fb41e54f2787da1d6c1e54f2583060732791c67501460ab2790c57909590bbe1f882ee999f335c66782b719e9335e16682b319ad3a461658e909e3f177c31d4f1d8442022c14b4f1b85d63c6635386a30bad343e6878f1919fe11bc6904f199a1e3c642368d029e3311cc687cd131a1e11e467d4f178f7a1ecc3a34f1582961482725c47508e2392a454c22101220a7243cc8c710f120164638804846b17ac10e88a9114a238c47f882f11da08d4789c3910db93c3643d880790de201a781c04701853a6e30f8e9a9e03179c32d822101163b9c14d8eb710513be676d87df0f9d3bde1fe85970b2a10e2779c0910535213e47f884e9de3043c26b436787d20d9a775c5f501853ba61fe805901ba10e2771c36d1d353b8601f80c29dbf02642324847921e211a76ec8cb102f241c40b4edb8eae1d542eb423f8cda1aaa061c225047d02fe05f800f0185098e11382629d9f02642334e9b844e3a6a757c67108ce118c010875d0bad37563ac85730f4521fe0bd852c907b026423448358bde19a434847f9807a3aec01347f58ea605f41db47f38b2215dc2d347ed8b260fb43b287ce83a3011420741cf839e07940e847e989da03dc08c44278bc208d2064c60d009a109a002c5d9000a37f42fa85f31ad237a410e8033019208dc0028dfd0bea35a42f78ef68e930b4c11b40c9800a37f42f98de90bde37fc23e8ce101921d246f040c9905e1fcc47780051bfa17c470085f31bd217bc6ff85d90b8216f42378ef308f237cc6fd80c908d23bec29786b71bf11d2623c8dfb038a3bcc0028dfd0be637a42f78dff08fa33843a2c0351ddd1a2e10e8829046916d63a487b50e89121610e8234875722cc4878808819313b427384e11a5237ec6fc8105106900160028de90c0217e46b480c91bfd001600283ab1d5e37ea1d5ceeb1c021fb435b8df9000a007c2e085bf075637cc04c88350a5e338426b802d0a223bac70086b71bf214bc2da85b10bb217042de8463090a12346f8843d080e10942dbc87f10e50eae7758e010fda1ae46ea86b71bf216dc2da85b3000a022400f800f0bb2170c2df8c03180e11c46708095012e37042378dff0bf61a2c0768d690ff23b3c6f08f0f105220c43f487f5107a21e414e83ab06523b741ae840708763b6a76ec095003e17042df8c03180e136427684d31a52055438d8edb0892148a767c1c501851fe615c80c3038a37823f6c0050fda37fc2fc8de91d5e37ec3fc8dc1012e028c7894eaf88f611b477847f98bb21fb46ff868b0bf635a43fc88310fea21e42fc8de907e6001400f80171dd638042e085bb1d5e37cc41a8407087610f47704eaf8bb21fb46ff868b0bf635a43fc88290fd2235441e82b10bf237a41f9821d000a022400b85c30b8216ec6018c0708e2198c67085b90536025404980ed0c0e182416c8df11b4e099c224843702aa08042d284ac906b17042df84d909c23b8a401c79b0d251fe613c82b104651fb600280c91ad218047798de8861317042dd84490869032633c80051dd6188c1168603019211343fc40c9800a37cc04c8ce10056028c6e0865b0c4619e4775822d0c063b7410e8089001e17642e08edf105e1fcc401847f1bf6113420684d909e213fc6fc8d2901f2032408c40059dd638042ec85c30b8216f40028f011ad208747678de90bf200ec6ff8027061234a40178eaf0fda369c3048f03105220bc3f487f311aa20d41fb86590b711fb67758e01000a170c2e08f011ad23b3c6f4803b004e3abc13c87ec906b20d46f94eaf8d6e1ae46fc810f1ba921f63b784eb0dbd1fb67808d69061234a40178eeb1c02001410e85d9046a20a43f488d5107a20bc3f985c30b823b3c6f4803b004e17e46ff85bb180e1fb46e0865b057a21f46f983f7012216e414d860705b237c41338445086e10342618ed290fb17642e085bd106b3ba423447ed800a3c046b48ecf1bd20c24694802f043a176411a88290fd2213c2e185c10076009c07985c30b7a0ab41d58317063e3752184c0050b8617047758e011e0235a47678de90076009c07985f91bfe08742ec85bd0206375435c8f0d10fa20a441587e90fda213c425831707563abc78b8dc1055e20d41848da6906b16f47758e01000a3c046b485c30b823b3c6f4803b004e040c6ea80f3043a1ae42ec85f91bfe3c3443e88290fd2213c18b83ab1e2e370415782d9020a37e477c883509b21824126804d1e290c2616c803b1806301c1718ebb0d5a)) (q (ReplayFast.packedGroup 6 0x9a7fcc18704013fde0a585229fb30f547ec4ff5827e059a44dc8bf11353fce0c18f269fe316847f7cf8302d13fb63da87bd0f453fae38987ce9fd311547f3c69f09111b2636487ce8c7718ec7f2c8dd10553f8e4668fe1911610fa7efc55f0fae167a7eec7bf07953f6e0bc8fd98ea20ee27ebc66b05513f562fe84109d671654759488d911a233a08ec127023a009a7e9c8b70a293f462d08f8302cd3f3e17482ef0d460ab27e6c83310f53f2e2b585a69f931d4c22a852c9f8f032c2454fc58eca15027e1c5410a7e12fc2c34fc1882e1c247dfc1430a293ef60a483829f7700f405d4fb98ebe061c19383cc9f6f04546a449098d061f542b3817b0e9e11543bd89090a593ed640c880d02c5242e3bd881f903e242a7d9c17d0a593ec60a483849f5f014c1314f1b9e36167a7d6c61504c53eae2fc840a9f53061429f4fa78d3612227d2c61f086d242644789089f47083c09581c89f43204c4624f9f81a23ae27cec5791f193e6e0a481749f3305e40d24f97813203027cac1a51dba167a7c9c81d03493e4634d841709153e3e10c85a69f1b084c2d34f8b882e10fa7bfcf0101013dbe0bd874f096214aa7b3c6a91d713d8e06880809e93185479d4f438be6102a79fceb110ed3c6e3bd8f0f91de232a785c14102c53c163fb88c89e03013c02882009de7078c46c4ed5802e01f2768c5e91efd3af61158f3e9d5f17a43454e4b8a9a3d9a66bc03d1e152116110884493af162476842ed844e0bb248cc3f11e35245e1138f42922b3dac72349138596335a43ec5e310f9243e2f58efa920f0e3c75e49058b223dba480c58b1ec523fe23b8e4a88270ffc20948fb93ae3d2247ac2d51e0123a63318ef290ff162c43f48d1805e3b52463c5eb1e1d109e10e8426918700d4782487187fe3aba3f4c0310fd10c461118310845f0874117429984420a6214ec22105390a6e110829a88b70fdc22d442587ea10921b4c3e906d1093e10f824e8497087c125424d843e09321b5c3e906d50b861f582e084630874118429784420a5a11bc21d046d0c5e11183168627088c18944b987f212e2214c3f5085112d61fc84b4897b0fe425e44b787f212da296c58b0a5912262c78488904321c4410486b90e221aa430c87110c1204e438881283c723440f1481d91a22072450c8d11141223e46888c290df2344447481191a22042005c86f001520ce437883290b321bc42c47fd918e1ff2455c8c71155239e47488e6913f23a444f488d91d22232458c8fb116122de47d88b6911723ec44548ef920e241245fc907117d22be48388ae912b241c44a48d5921e23523fbc90f0fed22f648788bc9167243c4594899921e2262432c90f10c9216e487885a91c7238c477486d91c621b2431c8e310c5224e47a8892909b23d442647fb91ea1fea425c9011095209e47f88268fcf23fc3f348a591fe22923d8c9150f61244648c87b0921b24443d848d9922e1ec246bc9130f61235648687b08b73235c2dc482791aa16e2412c8d90b71078e41281e29043209c0f147f79042078a005c7f700151fc63f8800a8fd71fac00547e78fce002a3a4c21d0bc61d227c4c04509fe3e1a1dbc3e7076d0ee61f383b88a57162c29545138b1a144a28ac58d0a29121e2c784868917163c24544bb87f212ea2cfc5890b3d166e2c4859a8b3b16242ce4f7787f63dda7b4c2811ed13d861f68f6091c3164c4704f4d85023d327a5c5911e953cf63df8f3c9e77089c79d4e8187f63a027a3c3fb1e8d3c562ca8f149ea308a47a84f3187da3cc27a2c4011e893b8e30f8ee29153198c4544edf87fe3b7a778c6cf1de120f61ff883c9dcf179c77347f384261fca184c05506111fd61f387f49d9f0ffc76740c987ea03220e8c3fb03a13b1e1fd8ec68fdf0fb43f74e9d8ae63a72175c3f105d50bc61f882f08933165c24c42a784520a9a155c22905550aa611482a888230fec208440f87f6103a29cc5930a7110361fd840c9f0f0fec209440b87f6102a235c3ff08d511961ff846488c70ffc231438187de0e021c2c3ef07090e1e1f78386899f100426743cd87da0f321e3c3ed078d0996113826484c3089c1304267844e099a156c2290559135e20084d689a31004268425f844e097a21bc3fd086d14962ca85248a47165429145218b2a14821bfc3ef06fd0e0e1f78382865308ac19442af84520aba21ac3fd086910c61fe843088670ff4219446787fe119a234c3ff08d1135620084d48a3b165428e451f8b2a147a2d3c5910b4d15062c985408a7b164c29e453b8b2614ea29fc5930a7d3a2e1ff8e8a88730ff421c4f71873e3dc2770c5fb1dc13ce62008f389e4708a47914ed38b2a3b4a772c3ef1dc93aa60228ea89f0b058c7c1c8cd101b23ec40642ed84be099430c82ec9047208c0f14f818062101a42ec8fb10b93dfe36e840710f223c27bec0f71e193dee40288f09ef3187430a87409eef17e4209443980be187c21c4f7584561d6c3aa83289ee7036406a8026880f0fcc2034f7187de1c440a483829edf15d42d34f6d85fe0c044dc4f6b9ed613942708d349ed734fc2768e3a89a710042694f69844a00e479d85bb018538f62728e3c9ecf05e42c68f63096222f445f890f120e205445a81a303aa144a7b2c7db0ab23c0c10388d30346207e438881e9ec705f43a984b10a553d863ad83c68b43) (ReplayFast.packedGroup 6 0x29aa5dec281212d088e86f8223177a17842ef8b9e977b31042f68bbc98ef17143464c558de61a4a5fbd0cf1e3d2fd61ae8bb706a92fae5ea82b91829088e5e390df04460fbc1f8805304ce2fa62dd8bbf8b8a1a425dbc3ed07de2eae08183289747050482e8b9d9d7e058a5cdc2fd15712dae3b986de96cb19a476746d589da3df2111c2230daa31045cf8c4321a630c43039097050a09a45fd82c90d5a1cac1188fe50c6d1b5611190d9190a1b545df8033212e0a141348c0f090a1cac41588dd214d1b566428bb117361b525a3cfcd09091b56019821d087a181c1f984851d5e20c4415887911ba101c85386390daa19ec413422384462d945d18053173a0fbc1f8825f04ce09a43028b47173e310c5fa90e304612d1e1f683ef07e2099c2e383290206097c13490b3168e2efc63c8b950066109c2718fcc968f0fb41f783f104ce171c19481030c0a097c13490b3168e2eac5b584e30062101c8708874973b434c1f783f117d22fac5ce8bf70066014c12f8269084e09a430390e297472edc8698bf5087a2e8c1648c5497eb311c5cf8c4317d20b4c19b8c14976f2edc5c98c42976f434c21e8c5517271ab45424b6587da0fbc6208bbd193a326c5fa803321661b14194833d18ee0cdc00880f3003e2e4c61184e305a608dc4188805023211f40c98eef16c9088e1118c84974b025c1574223844630e46458b47173709a484b4b4780662d1c86982c9046620ac46e86ad0c7210f46254b4787de0fc430290dc8447434c1f783f1173e2e8c5e08bbf087a425c029860704d2099c35685c70c72236c111846f1749088e1f9822321ce2e6c32d88270d7a2eac1f783f108f211f45db8b4709e614bc04c84d508d200642e28266a1cf0fb41f890e58cea028c15750e39056438646e86ad0c71437e5e390d707e20fbc2dd90dd80a6099a345c7e70d15436e2e284668c77178431d8426a1b3434c62550d78076113420750d58b1e032c0f150d387de0fc4868c61f00be099a867cc0319221cac642483d8cd220f2866c7c30f761d9c3ce86df0bf213647c350cb80fe432600b80baa18f3f3411b44258c0e1092862c52f1079430e02a8436a1831e6c0e283e2a17f064c1f150bd83261d9c1f150b58bfa42d285dc3ef07e22ab41c789d4a1730f844fc50b78d861c0285ac4fd1d0142ce1f683ef2163043c36783289d4b19a434640038076103a000c00100060a747528316a15f2c5c856c38f15a142ae1f683f121553dee1f683f11fad3c4e35c80f71ef60c5442b884f100a23b478981169ef70e2c1c681171ef61b723fdc7fb105942ae04b82a6a15317f42054f4380f63d0a600c02f022e300424250a7887a181c78f50a58c2610da851c6bd01fa12e2850c7bb0f921d0a84fc2370dba4276471882e889f00ec227840ea1371b0c7a25099826205d284bc3ef07e24256029825ea1270f9c3a888d48d9b08a411382ea8d931b3436450918ea21dea191c32302221b0c1ac508f805e08ba763c5fd1d8d1be637486f91e31423610b814b0b4e1ed4291472d8e0a1cb2845c66b0d193f9e0658fe6a11311f469a5025841a031c81285a08f57031c45c88b3113e232424587ab20f5421e0c787650a7942163f18742a10703340678026a10306040bf907f80d60184013507d82f21d441db4e858f6e3a14177507b841a168283cc3d705263f6a83bc1410e0a144a83ac8331049242e18686d306b5234e1ea890a90c31684835886111a541ce34b85228ff3025c11487f8a0e3025c060506f840e05ec2a48f948ca3081c328506d871e4162835c38f027e1c1c1b44cbf859e0b2465f5069859e0b246594e7199ce0b1c6b64d0f9b360b1c69148ff9a1e23fc7388e34833f06740cf8caaa0cf3c8c1148541013e062415685cf004d3a4e749906585920b1c68d50638d0a1df2830c1550a49417e1058166a0bb1c14397505b882e394a82cc13f2085415e0bf81c6821b04340848200a0ab397c68d84711c89414e318843ea0a3113401d808293a7274c34189ce93e31a2434389f0a09f12fc28e504d826a071a825ce711c8141262269002a08f3ef40a4833502e94116228825aa0871f6c7e8c20b1fa141060068017018140fe0c183db038d40f61f68183040140ee0c183caa02f0944178500f8286405a7f9c0970cd60aaa1efc3df1fe5194e3a98fb28ca305e43a985490772403c0d2425b8ca216ec329412f81b2096c1774121824204bc0135039806a02e281bc4bf0a413c162c481411e0a168280cc6a9203140d617481f7070d40ce33982ac9fbf081c7ef50318e9e1dea817c1671022217a7dacfb5035140b680781a2a05700dc03f5029829a0dfa813cf0100fd40962449023913e233a80fc5570416407a810c1550a45407e2cf8f0f0ef1244643089109e371f5c78d501d9ee60bba80dc40107fe14ea80cc0dd05dd405e38483669fa73f4c44e48a39042228a80ac1430e123bca809c7b50f6e4032808c81f0349403e40e8868921705e43a8890b0349402e12882eb05d21f14805500d84a20bbc805c1f707093d9e06e8f66a01301047bb5007806e3c0401350059e1e167a801c03b0819400630d84369fdf081c08a8fef1e053ffe0c783c89ffb04540d04fcd9f9a101a7cec8b3119216823f8c7e11f3904f60bf81811d2d04ee09e813b062a21543f84fd982f23f627fdc17f0302))) (q (q (ReplayFast.packedGroup 6 0xf3c2f6803304460a541648236852b1ae407b83f3043e20a4418882f109e201447187e90dbe19f44138609052a0d92345cb8f08f22e52121c24318710ede427882884970edc41484850b5a16a418a883704950ede753884f076d0a5e01785eb0d161212121c2971762046c1218b5c90cf0d0c5b4464f88de2d9a121c2430c9e13a45c4464f84862e2463f84ed19220ec60e283ed0f320f8a121d0ab04862dcc8558bcd01ee17b4019822307622f3c1a18be50d72193c345c3ed106220bc40288e3023242f436f43b184460fbc1b08acc86cb1ae418a83170dbe1b741b083651fb61db439988f910cd090e1218bee861f03b460442958d7203dc4148831105e213c40288e3062a0c5c3f481170dbe1b741b083650762080c2b387d3034a1ccc47c881884870ac442c822307da0fc453a8a65061e0a542f6803307e6087c12182450d1521661f683ef07e22b1c557829314d91ad63cb8858855f03f435e84ba852f307414b8b5c8533088c10f83ed07e2091c12288250fce195404482ae852f2ec408d8c3917de00cc2f68c371052213c75b86b5052e0ae48558b72852f0a5c5b990e717f62e042378b94852f0eb44878299052e16cc0048316921f0b6c11148598bee3a9235ac0330bda30dc414884f1d6e088c07b82df05720eb418b85b30c6f0b6c14c42dfa1562f6a046c31710b22092025c22307ca0b7416f8ef28017087c046804b001516c61f683ef15890ede12585b10629046e08d8bb10c6e0ccc1db833b0f7619e43e1879f16ba42ac35a8bd10ee20b3454446b584460fc415b890e8c6f0ccc19d8b69185a42ac22b8be4876f0cec08d86b516b60edc5b38333184e42ac22b8be2876f0edc31b8b4a96a33a9c1264b4b86662d447bd8457169518de7bd86d321660fb43dd87c91dc20ce4199832d0c6e2dcc5ec8bcf17a200c45cf8ed705161d045f0872b1e692e7e35b84ed100a23c436f87670d2518de11183f1173e18dc5fc4b9f9dc2115c11182db0da61eec3e483f105161d04611872b15812d6e6218f7b17aa0ccc60a845784460fc431b43b78236088c1f883b70bd2178c5cf8c4306663dec60a863717a90ede08d83b70bca115c35ac22307e22f0464f83331ef630b45f286378566243a22bc33b17610ede5cf833b188d046e08d85ed1871046e859822307da0fbc31b8c3900661ad408d8b5b168603e427183b716d21b14198832918d62d3a1dbcc390c6e115c35a811b168642cc5ad84e301f200cc1f683ef0d6e2f1c2428ba5106220bc40288e3022e046436e86df04060eda08dc11b171131ae008801904da1214418880510f2045c2038159087601fa61bcbc70909046e08d84e309da31e4618c01f002202f208dc033178e1214418880510f2101c21d80bf0326046c0ac803500fe303600b80bc981300d48654bfd8022007c05d46b581da2d72286c0f318f90ede1c783b707aa2b121dbc6d321660c341f683ef071e2b1456681790a1a150c0d2881510ca0edc83e86b50dbd2e965d2848497ef17bc3244bc784d6088a5d2c6b709ca03e44148831105e229440288e309723b5c08b86dd0dbe080c3e98ec496ab139435b8efa8c6f115c5db85cd066a18dc5aa8c15174a2f5415c8ba517aa088c1f8890f85b6298231bc223006618dc47988330c9f09ac242463796ba0cd41978bb70b7e17342e38103067a42cc186822b0c6e243c38f8ba5178e2f6c60e86b30dbe1c7c01e80330ba616fc2e38223043e231c3b982b9105220c475b8879080e10ec16d8bf711d230346048bfd0c9e070404c8e9701752fde11183f105b642ec0988ab8978f00cc1118c9d178e09b4242883110f2101c21d8648974b0fb41f88ba4921f42cc19e8637176e1acc36e8c908c6f32442708c6c88af08b4859822304de18dc0198457067a2edc359832f084e20bc41588e311ba30c411186090c46243c5fb4c3196b62da46188b4e921f10f421d862304460904147890e986313845bcc72b0db9243e0768037010201546254457971218dc01983f30446182413790b3043e109c4148831105e2014471890f09da31b445280f90d6e3b5c08b8827097212ec36e86df0406050422b874f0aa221fc3958fa102cd243e019822304de109c4188879100a188c11690b304820fb41f7890f16b62da407c84e30d8a101c08b832908760564008801906622de2487c033044609bc2138831100a243c8558c3098670cc41474c31a1660fb41f78bd917ca03e427186c502320ca40c98bea921f00cc111826f084e42cc6368831100a088c30483ed07de03e427181190326243c1948beb8022007c7774b79851e020a487c6b30d8a0fcc111821f1052229441384bb0cb6198c2938c9f107a31aa31bcb55044609bc31b8427046200bc5bc90ab066a2faa31bcb55105220bc4158eb71d4e238c46e8c3118861ab462182230c1209bc311822d048218dc4878c4706620a3c5244c3197f62f54111860904de087c15882db049a23a4076804d186630c42468449094d2fee1f683f10cd62e92487d0b3186e1cac35b8bfb06560cbc60a8b7909ca243a7bec2d504653ca617a8abe9d7f181c31c4c1385fa27525f3c6c31e5d2f1e609833d17cd088e5e383ef07e2088c1438f2895932b241c78aee993717341574c7d81f231e61f683ef21660ca43628c7c977b17bc3484223978e2ef41114c41871e) (ReplayFast.packedGroup 6 0x3e407b8bec978716542c98bc18d86135a31acc3d172231e451785df0062101c43a88dd1782140c31a86390722301c1a3827917692f0661e8bc119061ab4647846d173231825e0cbcb1776014c3e581ff0b22165c3568c8f0bee1e5434684a90b8a19ac03c8eb904c52eee2c8859709452ea60178ecb0909129607684a4974b1f6c8374ba1850202025cbc28901052e465c28b91187a13b464a4b91972213646214b91970a138c61e4b8589b241225bfc5fd1d012d260df8fba968f00d48384b459fca121259eceb904cd2cee018840710e6213c07b831520d63c3259cd09d09092a8613d848491470a1479d48798b9a16fc34a486b80662d1a3b7c22105660b6c47446e1971a1b8421085930ede2d2441e8ea918462ea45d0846d1775209604b82aa8f8316542cb8b8e8edf1dbc5c68ea918791dbe3b78c890bc22e343e084210b2600cc5b08485107a20c443c84071846209426d8c82904b31d42368c5a8f8313ec5d2476f84f23222370cb8d104a00fc3b7822d19121ee42c881f50f8e164c27a81c10f822e6460a834b10d60ce41a2857f0b060304624874116d213643b38017012e228c7a98bc318362f4c60c86b70dc20fe4110866311da209c30286071dee305a3e0c76f104a07043e087b90b22164c2bf85830a023272517c43d187920962108b608edf1f043dc8825145e2f94517882515420d443b78ca319321dd4617476f96721dbc3b98c2a9673325c3b8834b18412a8651788250f7232243e38351068a1d0455086ad194630443958b1a95432a842c885931672151c59d4aa1992e326460586ad0e562cf2517c82508422d145c88b970b2e164c76f8473170920965c6835106961f043dc87a10d25208607e86bd011910864108b9908411ff62798bc6884310845da8c8f087211f461e45038c12181c63c44398c02435a210c82117323224777882b11ba09e42f088210b22165c2108439172e1ab431c843b0945108664487fd08422f442818c9708f63112281c47d08fe30fa210ceef10520b1c015821d0b2a164c2cb8bf908ca118c04480170caa171477b85030d5a2a745508a9312a611fc63a842118a1140e41985e1043a325c63d8c5708f60fe43038c45104a140c35b8ca28ffb1ee464487c716fe140439f8be10f96322477788310ffa07fc75c8279058e00ac2c885950b26165c23280890952128c070807900ee02cc51a8a31145a28bc5158a23138e1f6c103817b07d6032c7824b7f9dde20c43fe82c7005616442c9859708ca15fc0448193016603842544821985a2e347788b7f1de631a464f87c10f722f8c3cf88211781327e2c88593193d3bce23b8c6096ff13fc5bf4ef1982a2dfa777c02b0bc20b1c77a4ec58c023d1a615c34b18552f0e5e18c2f869630ba756c84f0625327e0e1857e8b03064c3b38580993b0d2c3cf4c498bc2177c2ee8ba106a2312263ec66b055913d627a8ba496ff30f45b8c47118c110e62ca85970c12181c5b8843916fd228e64a872b180d12ce4518488884312cc21087e698f316542cb8bcb0872313a63bc03702e20a14635c0530105311e0228f7698872f1c6384c2d990611d46304bc188e23112462c5f711831e5c845486b8b22164c3ca8582904342d42c881ed03ea164c7548bc08a573d5c399400b8d72201c2f483f30fd203dc36f86dd040605ec5bd8317062a154c29583d5027e2304462885d10d62084835800b1fb5309e2dd8c7698471e542c885930a0215f260ac5f91f112fe62ca85930b2e1194231801f0b9a135a5f2c34b0f452f8e2c885930af92f862c9859717b3028c33a846a97ab0f843cf4bd18b26165c2328463001e16f47c34b9f8b2a164c5cf4bcd87060e1418e82590bad2e962ca859317492f1e3618f389783071c2bf4ba5820a13425cfc4011de12e662c98597172b19a42314b8f80aa10ca5c0c7d70ef91d963b2818f07952dee35d8751062d2dd61138225051d2dce02f8fa496d30f74798439b87360e125b3c04d04992d6e16a88d096ab184c21a4aaf85a22aba5a6c2d1046d2d2e0cc8ed696871d6429c4a198ee62862563c66b0d212abe0cc8ecb046d29d6334846694db19d42344a658afa06142c3490f830a1502433cb55033223c44028ed6906f0db413247eb893e10d235acead0fd51a2e3de87b50cfb1bec3cf45ad8142028c1e543b78e3641821d8c5bd0b76123421a801708cd0a5607e8317076e08da000c0010b5a08c44148eb7109e0a52000c31300022154417822e86cb09ac11942999d5a20aa14ac313062216cc004829c84872ec408d824318720a541ad8c1d006617b461b8831100a20a44198bef17120fcc26c80f70232067463f86fd109e0fc42798c6d0d7a0c5c18a83ad07aa2f6c14c8ac2852f0a340ba429598722ec408d829506b22d7414b83b1171e1a2c23686b517010a5e8558bef0066088c601836104da03dc111824b04460b6c5ed42959762090c26c811b052a2d345a188670d7203dc111826b052d0a565d88c390486046c14a83430a1e0c3e1f690c0852b42ac2f6803307e61364111821f03f21f241a1829516ea2dcc5ca8b99057a196c35c8237105220c441388790c0a18342038b7b08de10ec5c08099091a119481b8430852b0d0c85585ed006613645f780f7052a2f9464f82bd046e20c440288790232045c203819302b210ec18742959916)) (q (ReplayFast.packedGroup 6 0x168233ec7b70f7e1a0c33e8a88873709441cd4cd9891e237a235c46b0bfe17c46c9446b8f7e1edc3cf846b19b235da6c6c7070e6535fe6c68d7f08e635ea6c6c46f08f236326bcc0f90fcd33661668cd915561dc46cb4cd9859a33626bbc46b1ae535c6225805516a935be17f8a489acb267c1828a2688d71efc3db879f0bea18042de8cef059e0b3415b8cf31c1e37245f2832d08d611bc70d4cf783060f22677ca8519b31a0c5444cc5847a33146ca4cd7806a1f343e5835d06aa040c74b802700a2335a662c5f51ce92e4e3ec870714b71ac43998a3d91f22392473c0d105d11db646782c391ce1ac211ec5bd0c460b0c11e86ad17260b3415b876d0bfe32d46b38d5f012e09f415582e5051e1c9a3b6c23d05862e4c15b82cd0d5a188c2de87bf0f6e1f143cf87410eda32d46bc8d671abe025c395827d0556296c172828e8edb08ec356876d04fa29223b6c2b7059a1ab46df8e9d1b4a09cc3b6423d8586188c2de8cc5047a17fc6bb8cb51ada0acc13e8d63012e0aac172828f14920c0c0768998847b33143db82c30c461f143a0823d1aee35b46ce82b304fa1cac6b18a4b162e0a3c1728cea847b08ec67782b3047a292413e8cd91d3a370a11ec7b70f7e1e7c2e087cd0f960c0c17b8301147a3bc44cc8a37030640ec10880d107920a7c1008107047a01440134cef8c461f143db87411c5a3794395827d0476292a676cb1719d70bdc5604cc58586365411d86230f8a1edc2ff874119893366139827d1b5533165428837944e18bc54342c3906e2e4c16682b7058632d453b8d5e858708ec1614ca999de11bc6754c29984a35ec23b8cb6984b11f42378cba96f311c467a4b53812e02f241bc8370585244e00b807e906f08ec6ca42c3858620dc356872704e62a1416682b71aaa3a746af47278b7a1efc3db872714661e7c65a82cd056e17f46b78d5f08de2f944898d70906f0b0c5a98d7704e6356c74e8d63056620da5a9c2c31aee289c65a82b31677358c53bc09714bb03b44a9c0350179244e3df848f0b5a119a410c211038d1c9e3b68a3285871c9c35682c3059a2a12161c7270d5a1efc3db85ff0f3e0b0c16782b70eda09cc4108cc51b3e00e4488c0971e11208674e8c25199d1db63448a5c85871ab430085bd14662aac13982c31b5a11bc23e8daf12263312161c953068a3a745bc882114ee0f9c3a885ff0c0217642dd876d1c2637146eb86b906123ebc6128e0905b233ac30382c28edb17fc2de85d90d3211bc23e8b3b0eda30946548b5319b20c24488843d19d930963df87cb0f6e3b2a59dccf71c3e244e2478ece8e4f1efc3db85ff0f3e16f4782872705960acc59d830104e60cb477a891319962f946d049138f7e1f2c3db8e9d1d96244a59dca3d0f7e3bc40c18d64947b29341e98a3c8e4f0d142ff86010bb216ec7088e2d1a622cec01884ed080e21cc43a8ea7109e237477787271b6a182477982f70c711c9e3008e11068a34c401885d90bfe38b4276840710ee238c439884f1852309434c824116f220846ec86b901ee1c9a782ca850f6e17fc513862f0c461f1477dc73f150d385e0a08fd0967710f470b49118d7213b40188ed10e42244459d4ef780aa10d2393ced1062e0c5436f87270e0e2cec3a889109deb1efc1e4818316320f5c5074b798b7a0cb45bc4eef868a34c43df87cb0f6e09cc7778db4996b32d416682cb198132d665a82cf1aed3bce60d804d1c2f385c184c49306113a762de85bb1d393bc652683d713e5359619683c8906f16f42dd80531f5e20dc1728b791aca358c1d68a729ddf014c48b883706be3764775c0f717213b2e48b80ed072e3d32235c7bf0b5a0f1c1e482ab031e1aa42354e9d85ca098c00b82aa96f31efc1e383c905ca027c15548218b7e16ec1b6883700320ca21fcc3f910410a5635e8294908b082c7f842c3858621122eec5dd16f12abe0158aae90cf178c4334d0f997e343a742c7d520c5328e3eb901e993f0e5c8234bc384123fd248bd097122d15262a48bc2993b00ac7be4c99805e121231ac5df0c692d6e10e8b5a969700a45a54c9787d6435263dc0d91d09316e0658fe882fb05f47e4454d8a9a3dba611c2c318b505460a88c22873705241cd4c7987aa41f2474c7e11209088611088e891a308744684c198072306227dc4fb213531d62c98e9c98d324ec179894298b7022c32d829a9543177c0198aa098af1c6c8104c518c1e18443e7444f8be6113a621c57118850d9e38383669893025c0498eb8988b167c811848a988712fc6174c3f803e004407781bd017530be0c2853c985b07bc0f381c888d719b42354c2b8c2e10d2611c257070930861818a78983718241264c1985163baa60bc59701a60802608c22707fa187c76d4c0b8ab235125ffc675014615cc2344bf98d42175a5f6c0c70d36122a29ac0a10a6a11a25f2c09705592f8e3db87bf0f392f4e3ef873e97a31d6c18c83dd079207bc1bf4bc78dee16d25e1c17b03492ebe10381a2834b081c0d24b918d720c52370c7db04163e7483b4635887a3e0213dc27b084f17f486b427b98f2164c2cb8623145e30f413d84210dc22d84647846f1dbe318213dcc3d0bbe31e45178b910062101c43d88330c6a2f0c5cf833b178e03e45d7842704f60cc45ff4bc79722177c7864bc398f218d461e8b91145e177c78680f31786) (ReplayFast.packedGroup 6 0x1f6435787d5150e2a243778a391ace29f22f9cda50d520c2453d85bd0d321f142f989f9040636b44488487102633cc0b381390a4536b653c8da50d5229ec3df87cb0f6e1f1421f844119e6101428e8c5714fa12fc48b8463150211546dc45f39b4a1aa425187b70d3217cc44588e50d6235b63418cf98fe22a222f9ca79088210143f98a7c890f2224445889911ca121c358847708de341c2f98cf89acf41246b2c4051c89356e3e28ff69987105c3168e58998305ec8089030993f127c35541d381da17d20d3c1a703a606a24d1c02f046505a63a788d682cb05a40ea8164932b05e47b242f98abe3f7c7878e8485e70bcc4ca8a3313460be453345f59ade35945424497886a0364174427d9e52017c3548c2a810f09f42fa808704763a4a11ec3bb06b1021e076823d0bea125c13e823b006a17043e687cb134a327c32282871ab60bfc0438dad1e8d32e618189b0993f2694784828e98370c0c4dd4997830e3a5a31cc0351b3909f624b85f5047a3c4c3db87c504fa17c43a1904484fb28dc35482d90bb21edc3e28d671962343c6b68e9d04fa265c30483091972013460d8ea711b618e42fe874119861cac6b146399a1e327c66086389acf35bc51b80d10d521f343e587b70f8a17fc3a083331ac600146b382ff070223ec03b82151d66366410081391bbe29241c68ad09bbf0c043168a41147629143838dde9acf1f143db87411ac61efc3e589171f7a3d4c3438d671ce93d5e04189c90942410c5234f139e2617d26acc27d04e23562782cce9059e381a6b6d0691ad92696782830305ee26927a9ca490722278a79cc05b04c9358e5258301162d32c66588d62892f08f419f85f51d2617d424b828d1e2703b46b744978bea08f419f84971d2532be0268c1a892f03b411e833f0bea32bc24b4da1838a3e342544497867e125c74949ad95da0c0c4d644978f9a1f2c01a8d5b02e605b425384970402267604a899c9b1f026405e4d899e720ba26adc913006a267448987cd0f9600d446190269983343c6d086ad11be32de6c18cc108e2363a64fccb91a1e10f464f82cf196d32e665c82cf1b1132be2268f12932f356c1678cae85e70bcc18182f70602265a6b7cd6f1eda0c0c4cc4f4784023ce606a80bc9e6b2bb477ac2f7156928de77a82f7060228da6cccaed060228fa6bfcd7f1b1e360c2368d989deb3bd45244f2980be098a511c05b14453c261728f089e270d0c3014f099b2a0adc6b04ec18e0e3b045e14da19a1e1ab46b1cd63056a33026cec0bd037703540dd4cb1859e0adc6584a398f7e1edc6ce49a788aa34324cdcb1115ee2c5c10680c70fb6122c81185a085ff07c46d082e885e70bfc4cd82f3134d0bfe17a82ff1471395e20b8e569e0b3ca44dc4ef585e62afa6b7cd6f1eda266a779c687016211546894e6d896239b2777c6a909453b2e3db87c50e8d17d62fa8a849d57003c00b80829cc3364c1398d569c3f014c02883869c37082c2d04daf801a432264fcd9b1b1210f46c1499d835e02e24cac99505f60c144ce4885827e3f4241fd09311ed20ee41f824c819320ec44280c894470dc41324995932a0bf451144938926017c21a4c2598422682489c00f1225227619b83828beb36bc2fa87c5193e20dc3118645184a376470786a91396019c5aa89cb14f601d44cf889d1c27105c7fb8a7e913b2fb47f0889c9c1f3314704c0751395309641b86450be6375c3e2800514f236541438a87071e29ac6be8385061230940aa8d850d5229fc20b8a7a9bbf105c7c5851511662222612c5bd0b761aac662848f01da30926eccc21139a01d44d04dd78f6e1f146e4c6f50c861d0264fcdaf1aca37246eb89cb00ee289c11e85f51b5e3724543862f1aca375c4e582150f8a096c6b5838d193e29aa6ebca870cae00126e4c7b70f8a1bd43a14cf394f629e420b8a7e945728ac6798a28911b22342d04dc58716289a6d7c5f5106e0a346d74db5950e2e4c5354daf8bea20dc6d790449b6712845414daf8be60e8c6ca8d651afa03b423e8cbc906f20dc6c94da1877a027c7e74d55877a0ab2679c417145920de3568d948beb2a1467988371b4208f46aa85f50bfe1f143db87410c0208ec1998a8701da36bc32b89cb1f7a29ac1c68a269b5f37b423e8ce48caf0e4451341e38112119a07ac58f027e1c1c1f48733120e23f447b88111142078c42d88d502c62fb407a83670cae1aec30683b5011936b60fb8e9f0377025c174408783d206ec04382e89b573e142d04da5944e0bec5304da1906e1ab4679823b146609f40024d9f8706354609c8166906f08f441b85f5067e17fc73f8eab0bb208ec702834b066635446ef803109da3c4c5134837906e33cc2ff85f50f8a1edc3a08d67155136762ba879c906f17d42ff87b70f8a33cc3a0823b106d35d635484a89acf00146afc72b1cf1355611d8d6499e70cfc11e4cd784063ed2662ca6105fa267a393c1c5017d19f622a8e6088d71edc3e2873e847b17042de87bf0f6e08f4662846b0cfa0b3415b8cf3196a35d46b38d5f0be2025c3cf82ab05ce367466b82cd056e357c2de8cb5012e0aac1728d5504e21c9a679c2b7059a0b3c3db85bd0f7e17fc2fa879f1bc633cc6e4809705560b946d982711b3e08ec5244d9f859a0b3c6798d9d86061a1407689bc8cfb331433e8a849aef04c41ae452b8a56)))) (q (q (q (ReplayFast.packedGroup 6 0x3aba35dc1e3150e2b2c03d89cb133e08244d386a914f6031c0438a5b0cf2176434c869315a629ac312c707027e0fa43ec858f128a25046da81670c4a202442d88990fee23541b38489076a03ec32f86bb01192b4e4cf869915a629fc662c30918ad2b4e10480c702821c140b38809101e226445987ff0912144c0718455095e02b45408c7513f12b2e0f186af134d296e2fd85ef071236e414749a7934a33120f1c1d3010e16f42dd849f0d56078c349441d880a11020f1c5ef0bee11ac20e87b7043201d403c85f90bf617bc0f189e513b218b46eb8405120a27720f1c41d03c61edc03c8ae3043216f43f885a701da28142b580b115d2118c4d348138fb2296a0f1cacb083a1edc2dd80791dee08642fc85fb0bde16fc3e289d51ba23c243168ad31026078c45dc5a70a4614742ba856b029e1352409c13f082e1c2428a88b91176227c4098f9103ae059a784cd9301da0b1c68c4dd79b0203b41638d009ba30e2414782e51bae37441588d929baf08643db862d01da1fc42d38a110aea02c4580840519f933fe202856319fd2b2e2fd85ef0cf21a6457c87d90c5a1ac447288f91bae1ccc38389d51595375e1c4838f051e0944565441d85b2038413485ef0bee1edc3e2830710923a9c77d8075139601e453c82d904d219e434c87d90c5a1ac4472888b087e2d9c44489d514d5074e04385fb0bde17dc3db87c5083a074c6eb873f1835375e18189b7134a1aa44d786991bae263c03d84aa9baf2694181820b20da36b44d488c904a2226414783892086077c0a0848b1ede26ca0e9c41d010e375c03a807903a527562fd85ef1e25074e33c8eef03a6275220ec0870bf617bc2fb86791e123d1c20e4f6f882a315a7a3c07b13961edc3e28a831df633148368a6b1e2709441ca828e883b30943db86990f8a2a0c20e899f041a342454383a70e813c2603c80870cf217dc2f78075083b1edc34c87c5150629e44e587dd041608843168a870e820e741c4841c9b9305046e44ea386322da274ec13f06cd3a2639f8d629d0b0c341b34e31880a38c271cc20707a23e626efc53f0a7206247974483880a158c2414dd78bde17dc2354dcd93722b444f1813f20d6372e104902e9b93105c38285149b5b1f742d04da5827e058a6d0c7dd0b35265608a83d1132935e62b5853e911318b44444d6d934a33145424d11946e369454241d385ee1db40e98abc9a1318b41104d0793c6275617b89d4960f3aec0ab4ae7878208020f1cb070c5a2b9a0e9c20b0d320882043c1d30b86021c16382c903c632660768d1a8edb0bdc79a862d158108863ee876d0b41074e2e181e303a601e41104b518ac21df2425c4090dfe180a396cc5708561aaa20ecfd1027e29aa110ca8514f2170c0e9841d050a0a341c481e300ea09a4043872d073a272c535813f11222a0c64c80e10bb216ec16c86a9060e3bdc53d884910963a9c4158233005603b411086ad16a122463ee8fd08e5b10742e181d30712078c03a80e104d2021c2ec89cb150e18b43968a8319320b64183884b105608cc019802f088222440b2472da0da191220ec5c303a61edc3e28dc914f200142e181d3010e08b420e828f03c601d42de85bb13962a1c396838f14d6094464f472d93962a0c543820b071e1f743168a6b0b42233444588f9088210fc20184150c061b4c3968d0398ae29fa20ec41d14f1335646f882d9d12339c66e846f19bd10762e181e3010e074c03a806d105a107264cc5c303c616f42dd8c9e905b170c0f181d301c209a404385bd0bb216ec118882d109a0c1c16c8c9e883b0a1c31182690f8a08742e185c10bb225144e58a83150e082c3ee906d0b4229ac4668385101a222c09c81551d42058421f8a7f011200bc64c841d0dc235e44144cc98ea62352214c60d085122464098890995f063c0c384d48c8b0e5453541e383a6021c6b68cc9195e0b24163826903c608b43228d0f08761764184844d1a12332c5a2cb451d7d32be0e980871ada32ba665c0330056340a664c08703a635b425386a9134a32be0f18a84984720440b3490782aa0e12444c7d9120d078e83281e28cf700cc24241e3911211343228cc50d520b6413485d903c600ac11988291d6e19ec3568c2308ee11f471c88df1b9919ee1848269198a19140f185d900560b6433d823310523a9c72a85f3195e36f233dc07b050a36e46ff41e38c8a331435482d904d216f42ec8d1b0d5a332c68088291d6e19ec23781e31a22237c66a4221999208846834ccb846632740198d0096a3332c1108d0890df2d444144419803201fa126c86f11d5088620d84190499078e61182210536078c6884d898df6180a6b6cd6d134a1aa404382b105920b143db8035017e02f404b8da11b9535b60e98dad150a33143548d89017e35b42544d89998a01ec01a8d891b3a331414282e51b72370a6c4ccc5006a0a446c4807b050a00146dcccc504a229ac4e5838f1bae2a1a6d6cdad0d5e26926d6c8891509359e75180e296cf18345b34889998a1abe35484a6890f29ac383873311fa20445e1899e83a7074c043822d1d262a140e98087144e09e42438451089a17ce73a8d1908fa390a243cda50d52289c53d808704d609e413b85f503a61a6453c85f3139601846158d5b19e629fc21f8889090e226445987a91f22077c28a45f39b4a1aa42518a790be6) (ReplayFast.packedGroup 6 0x2f0c68184311ca507563548a2714f62a0c39886310876021c353864d03aa10c453f8cf303ae09dc6c3852b8072030a192c31d0705075e38287dd0a561ccc0eb88fd11423e420eac731144e2a0c3ee8631196217d432b821501a21f343e5814b1d660c94535838d0e0e363429588f703aa081c42d89f906d240f40c082411f9d0c9632b814b0e6210ec2fa832518ad340e3db87c502961cfc3618520996317d46e686a30d4e021c52dc9470bad195e32b8a84917300d40414657810e1a9c398843b0c9a17d46e689471e3236d439886a9144e29ec04385f51b9a251c78c89cb0c621a9c21d864d0d321f145438657117229fc6818a7d1962296c1d44db98d46021c72986ad0d2239526dac7b70f8a1b9c39f4d03898237f476983a8996310ec20584051bd9296e0aa8523064b1a8c35386a90f8a09f421a88e7070e005c19282ac8e6317d4398807714f128b62a1855b17c62a22384c70902861efc3e288b710ba36d249bc31d1f791cc62fa8731094229e2398c73115090eae1d590768e63272c3988a6b1b8a023c541473193961cc42fa8dcd010e24dc4a38a831e32082c3ee8cb114fe36b446688f9145a38dc5434a2d8cae18bc681493793961cc40438a31126e32c45168a5b1c6e28d252dc6571b711cc63988a84910b082c08a8f851e051cc639885f51b9a021c4e5894715063c643ee8e37110a29aa398ca85144e17d43df87b714f2272c5438a8314fa1f6452d86570c5e082c6d688cd11f21cc436986d915121e7c7f790b8910b37144424e378f6e1f1437383990e85385e0a086e120ba13946d54e139ba2394a4a6c51d1299375e06386b49ba318b43198a329b9b08a411388e69b771efc3e587b7122e36ce6d98e609b7305048214db384f236ca6dac513201e12bc18686d09b6709ac6dd47a989823c5239acd49211232aa398c7350f521cc26aec6d90d0639e26adc6e70e8524de49a89371e31340e3828732999b130428e4cc58d4632ce0438690996313047694c5b815a33f23ebc4171cb1166e3eb859a978710547094b9d81be08022a4c5491575166e2ad859a8a93081c2a441a5834a16722a4c59d119602c440b8548972711fc67e4b8181360aaa5a8ca8314f62a0410588e52046316a569c17d1136316a292c54103de1492565c0cb0d6b050c20b87090d69292e3eb8fd0947f1f4c36c8b50903f02c41eb8115103d124e2498c56947b3a5465841a7822a069a51dc395108d27562b98fa893372e7439749158e0e424a40fc6890ace069c40f877c91cb1f6c2d048bb9f0a1672423c3191dc9203e0aa83868fff080c3e9855f200a2e02357c1bb1f9d074e128828e834b3b740d240fb81f632cc1588ccc81f70b1c15a8d5c81c718b45c940c98d6228f439a40ab81922d9a047c13f1121021e0e9808f0bea021c055807713c5021e04785f50156074c0438a85094217bc2fb87b70f8a1cfc58881591ac63d4c3ed80e31c2e2c12071c159000a33141d440ab811e17d40e980870bf617bc2fb87b70f8a2a1439f8aed1492358c3198f08811f074c047807b13c6021c2f785f70f6e1f1439f81d31476023c03c8b17010e17ec2f780fb03c6283c03c89b9015626943548af70bde17ec42380e31e262b42071c209018e04fc0b3880f0ffe038a20dc1e50a7903ee4dc89a50d522c5c42386990f8a2c443ed8fd1133604e40a084150a462c12047ca3b011e03ec20d86ae8d6b3f4c245441b80ea023c0e989e283bf152c22a8e3681f7269403a8d0681530b141658cbc811f074c5768a3b010e17ec2f785f70b761edc3e281df134a1aa477b808f0e7e2c5a047c9a50d522bdc4dc820905b209a434c884711ca2c1462b89b9018e163c104897f12f605645688dcd07d204fc5e18809101e216c44c87f70ffe0d9c244848b01f6023c071841b16ce02a435a41df83be074c57680870bde17dc2de85bb0f6e1f1424f86ab1dee2bdc39f81d30f6e021c34982190bf617bc2df86990f8a2c5c42388b911762c1245cc4171b92239445c81d7113e122a423c389071e0a3c1288ad083bf28ec0ef89a50d5212aa0efc0870bde17dc3db87c50e7e074c5888087162e077c83689d515a1077e0e98b111476021c4238b1703be0b82423c1d3162e1f6c10580870bf217dc1c78ad1198a2c140a085a10dc22334257880d02c2044c2858aff09c62452170d06d15a1077e58b85fb0bde2afc34c8395051e09043ed820b208616840ef88c9108e0b8415882b501da32ca51dc1d3150923960a08dc907570eac0b343098aea143a0e9c1d30bea344435480870bde17dc3db87c511ca28fc250873f0602292c03b89c900de01942fd85f70cf21a64523906d0d7628ec1848c5701da29140a08f570e56365c1638d1c947f0c042fd85ef0bee2b2c51f424d8fb218b4358824d1f152b2e3db87c51d1218b478448e58bde17dc3db87c511ca01dc4e58efb14b7289c31786790d321aec6d948e58bde17dc33c87b70f8a1cfc53d8a79144e18c42dd8ef70d322a1c3ec86b111ca222c52d89cb1ab633cc21f4a5b8c621f6435888e5116e0e446e48d031b691aee105822083c71fc434941d3810e17bc2fb87b70f8a1cfc0f18acb00f61aec181898f134e306c16c81d3010e1a4c4ea89a9071e0c2418182690bf217ec2fb87f1000a02fc4c982850162331c68e8cfd197a34145b380331d4e)) (q (ReplayFast.packedGroup 6 0x1c0419b85791e7a327a49fc93f0ece250636c86830d2639e249fc8b307c22a22493c0f51a220e54772831b06320c343db87cd0f961efc3e289071e6e089c53e88131506021c4938701066e251c2eb8f3d0ad61354769492794e627e41018115124e1edc3e687cb0f7e3cdc11389251165249e2b28c7907aa05e4816492593f204541018087079e0f8c2b187bf0f6e251c53985d702f219940d1879d102a15ac47ec8650fea2a02458c60f0c91204e07a80870f9a1efc3e587b70d321f143ee820b150e29f445889f90b422324465889911de204c4838ee5044e3cdc18c831b14c2251c53985d70d4219b453d8fc7082a0edc26a89d51512155434186d90ea21dda459c7b70f9a1f2c3df8f37044e021c4a38f2b151122c607a87b714fa082c3ee80870f9a1efc3e586990f8a156408a8f03119a232446588b110ca226440b8813120e3b941138f37061a0c64530894714e6175c63c86a10cca2a2453d81791f8e068c20a83cf076e1e7c25786d309dd204e07a83951a211fde54487a98f3e1df633286908ed303d44d346f98dee1d0a352c6a517f11b9619083c886d31f4c36c872e815723f447b88a110b6122c055836881eb03d454246db8ab20454340c59d0cbf3e0c0b043079c3a2de47084015802a008c06041d58f9a1f2c75d813681eb075418380f50d461a9c04387c5153a195e1d186e7210914566a486ad1a8d03d6353808703aa0c1c07a80790c92086435186a90f6e14543488a8714f218b42d38e750aea15a4341846315462a5422a8e5c8a2b075407a80790a2a2a3454c80870d4e1a8c3248691081618a6202859b0c4b1ab47224515810e075407a807908161a9c32485150c5a29f42cdc4051c8514560ea80f5099301e453c44878df228e207ac1d50d4e1aa434c87c501ea10ec53d848713960e6c53581d7133e031c35a8a7e890f2a1c3ec80f50c5a021c35386a3153a07543e2836b12aa121a20fc18316d103d661281d501ea01ec4e543f99bfe3c1c6f443b588aa397a07ac30703aa1a8c35386a9010e1edc34c87c501ea29ec54e8a87133e29fc2c787d90e0a0dac4aa8a6b07d20ed453e87f30dda27e405f86910e1228e405688d71512346c3b48d1c876b03d43e281d5010e1a9c3518a9d150e29fc1b58a6b12aa267c4a086a914f60c1c34c83b5022a27e434883f915121bac2bc8be287f31c144aa8515018e08243418624876b0fa43828141018e08243ec858f02c62e8c40486db10b6226445988d50fee0d9c5f6848920ee197c1da841f07f10dae1ca836a81eb0c1c0ea86a30d4e1aa404387b70f8a29ec54e8a87133e0e1c4aa8a6b0e0e18a407a8a7d0fe627e405f80ad0992338207ac7070d5229ec4cf80c704121f644a289410d46021c34c859b0d2237fc28a86ad01e918a63ec86d30d861cbc28e88fd082a22845f6459b860e1a8c04386910b36357467c80be8b37267c18386a3010e1efc3db86911aba2a243f8879f13f20d04056811519550e1e12881551da61b3c1c34307860e2a0a2a2c3470f3d0c1e2a281d5060e38221b5c25106d50c1e3e280870d521a9c35183070a8a37342cd820b1b5a233445b81d50c521a0432b85d71f8210041fe894c8c5303443e286291b9a3c64340c7b70f8a0e8c6ad4629804624fc128839d1f9e0c641c044c18f7e1f1426086ed0da1166e2a281d51c12021c54386a914f61a9c183843b03aa1a8c3e2820b11ca233445b8dc914fe252c12881551dee0e1c49383b68a8b1aa4183843b095514a626286d0860f0c1c54145158c521a0440944c98f7e1f1466684c10dda110c368832f0a150c1e0ea808712920c1c26480750d461a9c4e686e50c8e2f0a264cc2513960e9c49243079292132418345139b5a232c47787dd0d06156c110872b0ef90dae18e8380860f1f1404386a70d460754294854501c21f742c4826905b2272c543830714fe0e6c424870514d63a9c427869106d636842cd87a914590dae0a183e90f7e1a643e288cd119222dc42e88d50a2614542578b6706d60c3407e86d116f61ea63758a888a8b373452d452983aa1aa43e28a8714f6272c1cd8a6b0e0e0fa43ee85890f7e1a644cf8a7f041a031c81281431b5a114c46688c9116e23543fb851302ee14a42578541150113264a484c903aa01e46ec44c98fba1a8c35386a9010e1a643e28a7b13962a743d48ff71e2a29f420a84c9133e2a0410680c70a8a31125e1c7b70f8a0e8c3738740953b250c52d4a978982054e290851d02a610d24a4c1d5129228ac53c4a9388020ff428e4a2b874624924aacc41150d25264a48a87129741b4535494983aa094404387c51292402c1c0822905ce0c7418c8f1900463f3a4a4c39503a9249e11584010d9e175a492c7b70f8a1cc632387468dcb249449385d68caf25244a585d683ab1a9c35480870f6e1f142fa8dcd0e6210ec326865703aa25545498f190e6610c454e841714562aa439f86e508162a5c2028e2e94571cc435481d5152610ec32b80870e662a7420b86a70862193470941d58bea195c10a80870d4e1cc421d864d0d461aa43db81d50e6610c45158cf30c621a4472c8683151224145e18a7c94571a9c398843b0d52195c3998431010e19345158db89787102c71847338d4e1aa43e281d79dee3fda0eaccb10cae021c35387310876193435487c5144e18c453d81d5150e) (ReplayFast.packedGroup 6 0x102c2cd41618c5a166a046c0f50f8a0234688816108560e8c37b9084885703d43db808d085634443e28565874610ce379874285bb04542028d3483ab086403681d482c3058404680870f7e1edc2b282dd0af61bc421942dd81ea2a242b28a831a2202343db86990f8a0e8c37b82dc8acb0584046808708561bcc350442b94fa021c5448493085629e420584ef8d063592215c0f51a2228ac046431d8f7e0f6c81d8825038d05860b080f51a2202343db87c507461be216ec7410c461a0c35d416193f22a0c3ee8a7d022a156478188cb102e0b741c48161011a1efc3db86990f8a1bcc3a086230d7619e43cf83cf07ba2ebc0bc8a7282c32a0c4fc8a8914fa1f7478188cd101a04541058161085629aa0b0c2dd07121f7478188c910ca2334406811504161f1418e813902c110ae09f8160863b22bc1c142dd8fba3fba0a8cf830b3d02363b480f502a2171c2e686ab093e2a1c3ec8151010e1efc34c8a830b12082c16e81930efa2394464808d0712310418e84c91dca29cc53f870521262a243758778811b03d45438a8304160b74043876902a2171c2e686ab0efa1a64046842b15121a0c684849d14f110ae3df87b70af61ba43ce408d81ea2a1c541808d14d6082c68882dd11ca233447c876904221f640a885c70b9a1aac2ea85d30f9a29f470b8a7f02aa04f460b42dd950e05443df87c505ba0e24620831d1dca29fc21586ed0da212bc370442b85ba0e245438c4102a20c747728a7f13f2159453e42dd81ea27e454387d91a2205443e2808d14d60e5418e872d070629f409c8884834710ac28e415182a22a1c4aa8a6b011a2a0c0d187f10f6e2a1c0a8895514d6023454181a30fe62a1c0a8895514d6023454181a315121a0c043877d0e0e0fa43ec86990e0229f436c856106d2328473e88f711aa15b43a78a8083472a1c0a8895514d602345418707027e021c4fc82dd15121df42a680870efa080c3ec87bf0f6e29f42b1811502c6266c40586d3102e1e7c5f183cf0ad6068c0bd8a8085bb023454187690d3212842778a78811b1c1c3ec80870f7e1edc105808d15120b744fc88e5119a23e41f0872f0da61ea216ec0f5011a2a2409f87d9010e221453e86fd10260f745398179041604fc1f487d90aba21844eb82dd14c1023610585890e0e04fc1f487d901ea1a644728dab10c22334464821f10ba23e484988d506ce2984397874b0e9a03dc12386d7128a0232277c68301c5124e332868e82a31edc27781510fe6054454384ef010e124c54486fd0d430f84409449381ea1efc2648a731506082c3ec85a11192162434c8a612126124c3828a7e8993060c1ed83190791124e4a387c501ea34441ca8925010e1f343df87cb0f6e310c4838f370d42175a219c77d0f39054607a8d1109de1da404387c513f213243be839502a2124c2198a890a9b1bf451c443381ea2a1c53f81410e0a163404387690efa080c3ec86990ace1a0c53083eb086615a4540874f02f6236464b849f14f510ce53f849f094229ec2198e5714f1124e3e687bf0f961edc3e289071e6e128424944c981ea27e41018a870fb234442778769010e1efc3db8699150616241ca8a61128e0fac4598a890dfa204c1ee8a730a9a29fc38284c9124e1e72264c6990cf23424264454d928e03d453087c5124a2a0c04387cd0f7e1f2c3db89070a9a3cdc3ce85d70ade1a863508b5091671f1407a8d11072a24942c487d9010e1f343df87cb0f6e1a642af859f119221944578ee507020e0c53f8f3703de1c142eb90930cde0f34539472d840622cc54486fd01ea34441ca85890fb2021c34c881307ba29cc1f388fd14fe1c1439689278a8615bc2cf88c919922a02396c0870e592496113822b070123f60438813079e1f643df87b71dca0c342a6879d0a8615bc2cf88fd1191153607a86990cf219942a648b381ea34441ca82030fb21f142af859f119a23244068865115e367a412c66f104922be186831918f229ca2a6c54d1a1229e22a6c1550a99204e3df87b70f511cb63be8be28a9b10b439644ef810e1efc3db8813150e29f453f84ef0a9a1c041f088af150615e43be87a2915f1b8425784b118ea2a022a6c193150e29f453f80870a9a2a0c3be87790db215843418e7d0ada133c7368a808fef1efc3db8bd48ef31efc3db8a8921721e7a2a6ca7f14fa2a1c37084af09622a0463a8941151113be4098a7f150e29f43b480870f6e27e408a854d0da61c042b28a830432158c27784b11f962a02277d07709de22bc45a45658406050436d454d81ea29f44fc81151a221efc543881314fe0e5438287d9010e1edc4938a83116629841f58565079e153454483dd0efa24fa2a6c94712861f343df87cb0f6e1a643e287670a9a0f8c5408319031e0e041e68f370cde175a2b2c7bf0f6e1fdc2c687bf0d3215942a68a810ef229cc18c8ffe8ef3424c3a883d512061de22a6c58d0a9a1d3c486c8bf121922ce07a89f9022a34443df83950e0a021c3db87c50db2250c54488b317a20e04186877d0f3e2494199860f051d22ce54489471286021c3e687bf0f961edc79b88b30bae0f3c1ee8665127f29cc3ce8e4b0ad62a02493ca7d13f204541018a87102629fc0a087d90cbe3c0a325c60f0c95204e3b480f5010e1f343df87cb0f6e1f144098d1115062a1c53e8395120e3b9479b8927127e))) (q (q (ReplayFast.packedGroup 6 0x1acc2cd86330c4e18ac524830b1092209c33f82f903aa0b74507416181ea128407140f5802a2c5c05582e101ea2c4206cc01701b23f3a07ac08d0ed21d2c043867d0f8a02342fa80870ed21d2c78c81610d461aa44dc8aff0efa02bc07a8b0502820d9c166816910c2283a1b3c2f9017e346a17ccaf70af22f8c3618c75161a118c2604169822a158c66b40f59372023405780870efa1da43a58f190bea1f143f88387141e02fc56881150ac6346c09f82cd19ad02ae043808d002a124c07180ab1b9a038435386a905b21a643e28b1712fe2bdc4bd89811632163c78c87d30d6612844588aed01ea2a5c58284310d121c146e48417116e396462988d70c66189c315874d061621342dc40f589422bb457f840b0d123592055c08d002a021c071849301ea02aa0b0c36b215903d658c87b70fe6283c05f80b10d12346a055c6a9002a2bdc4dc80c70b1e2c64043808d0ed21d2c78c8f6d0bea2c5c3df86990f8a2bfc07a8161160a02ac25341618db21f4c382836b05f242b40b48adc815710ec3548af705b21a643e28511070e42b45688707027e02ac1b440f5802a2bfc58c8087011a1da43a58f190bea2c5c3e28a0f06d642b44598ad081c700541708b10802b1edc00a80f506ce0864482808701ea0d9c3be808d0942102c0718b0115de10143438e4481c7021c00a80f506ce128445887f1011a021c3be840b0a52373406881d501c60584343808c82c33edc0b08a0481c71a1c0714367998a021c07a808d05c20c04523868706cd03d600a808d06060b84043874b0ed226dc07a867d8efa121a07ac08d0606306c04387690e963c6417089b70d5226bc00a86a3136203d44c98579198a2f8c3618c75136a118c34384c18a9619f207ac08d060626c404387690e963c643ec86a9135e17d435187bf0f6e1f141018115198a03d43cf8be30ad61c9c4da84631de503d607a86d30d8a1aac5d189a91366094440743b5810e1df207ac38f06d626a200ac08d06020b84043801501ea13041da876b8f6e1fca1dac0f5010e023418083b51636293458180791162102c0b08af0876b03d4043808d05c20c0426084930d0a128420583b51602359457743b5810e005407a808d05c20c0426086a90d0a128420588b1076a2b8c0b08af2876b3734458840b076a3c644b4816112dd0ed624988b10d461aa43df88af15ca1b642b083b50ada30bc3618e7c876b118c1da8ae88a530c0452181611b3113062498a47162a1a141b3c079162622c44578aea81eb0054046830305c21edc4db87f30f7e02341818015137a021c3b4874b1e3203d41e982f9135503d60468303136226f434286a9135e163c04387690e963c6460d87d90bea1efc34c87c5147e240c1b582f9135224544d54015811a0c0417086a9010e03d46e684c106ce12844588015130a2be458d8a111e321a143ea820307ae02c42b3890911a62c3c40f8ade802b12846e680870926023435386a90f8a00544c38afb15e23c643168687152e2c24262c4310fad00562508dcd010e124c04686a70d521efc3e28685002a3c6454b8431098a282c5028cc3140d131634283d70a520f8c37683210da213144578ae312122ba200ac3fb12d2005447245299c5618b45718567121238a42b48ae886cf1aa43df87c5162628344bc8a4715ea2c543ec83d71e32163c34286ed06d62b3c1c7813f06ce1d443a78adb0ef22c2a1b3c70707d21efc34c87c511aa235c481885d0ef60d9c2a9830d0a522c2a260c0f501a2021c249808d05c213043b58d6316362844580868503aa3eda3b5c087011a0b8418080f509820344249876b149a284c5818079022a22c40ea85148ed7021c04682e1060203d42608dcd01a2124c3e286850ed623f403c88b103aa038c36c8fb7140a24b43168f191cfe0dac1a18a01071e3812071c6990f8a25bc5728f1906d62b341c780e291fb1f644f9859914851dae043849301ea0234170830109821a143b582cb1de20f5c03c8a05116218b40768d228ed703443b58079116207547158d310c5a2b9408a8a048ed7192c715862d09423662260cb13141a2c5447e8afc81eb021c249808d06060b8435487bf0d321f1460d85f50e961da44d789b7137a264c3ec8f190b1e1a141eb88fd19721bb41b589a907d21c1c1c7813f121a1dac1f183210da2130426289b301ea26d23b5ce2d0ed638a2486c569121226d23b5c70707d21efc34c87c50aa61dac4da88d7098a217474286d091fb1f642cc48e58c5a17ca467c33f1d2522ce3e98203022a1b6435548af8c5a39d240fc569098a421a2ccc6d9103d0b8617085991ddd218637587f685c30b84046808700f201bc06180ed0efa3a4a41fc83f059a0acc6e1483f9b7e0adc6f248259d22333a3d4d0691ce10be61ed87a885871a143ee83d71fbe0be4467872b0585202e44281db0e591ea61908cf68ef3131419086d08e5b04547b242e18ef22c5c3bc89e30e5a0b843bcc08d18360234181872d131e41b44d4472d8f8a17d41b5872d00f2023404387691e321d2c046476992fa0c0c48d474b93020c0c48e472d811a021c2fa8dcd1e321c264c0830112791be61148227045640d2374c397126d1b862bc83e10f451b5e2c7817d0ea62432355c13f0e0e266a18ec1830639174e0c582aa82d320fc82e40f58e1205a2046ca8501ea02347078d108857) (ReplayFast.packedGroup 6 0x2bfa21fc203132510c66b3859e8857043c26a44298ad61e72205c2fd13fd0fae026842887b300d403f43b99376263c1c789a88737278c609898e86cf0414282431d8026008405d430b8eea0f6217cc7bf0f8a14920d2c17903490b866f88dfd087a37a216ec7951f1d0b0e3cd8f8e8527044c422424d8bee1a320ebc18b132d0756446843e835308ac0858e968343041409b418399e238642388e0c82fb05f42a041818fb62c420bec53f098e161a0bbc4cd0da10586103820b138505066de82db1ba503d67c784a281c7185c21840cb952641ca064c9e104062832063c66d08cd02c604a80930401005600a80b11ade023202cc0590869005600a80b1011a021c06484a100d6018406180c70d521ccc615864b1ac603b40468d99010e1df468780cb0c662922064c01500ee021c05880c90c960234180801500d6030c06386a901a237346b187091b322904523862d01c603b465f40e3842a1f3434c8d09049a081c52289f321023aca065c3011b322904522862d082e361c1648e5881930054058808d010e01ac06180c71b9a1c2478c87c5002a02c452480870c961ba46dd40c79a2202c600a807b0162005404680c718361f144d283030d5226bc3538087135a22c40eb862d136610c482d40c7802a1f1404680b1134a0e6c568807b137226943548af7018e1a9c34c87c5135a075c35a8b04816301d400a40ab841e04a41d081cb00e2019c0bf8181004e08941158352802b023400a8d07002a344417c80c9010e1efc3db8b1712fa260405580b107c21a84375877d0d4a37543d18af7161a150c2bc845516223f9c3ed820b2046167a058c1d50156084404682f901922c5c1f58015010e2c643e980b1026a0c7456e83d30ed62c44105855b0d120d9c787909081632c5c58c87d3092608443df8aff0db202c4588820b0aae0b842cf8add119a060c1ed903b0992203433790ad02c102c658b8b1915fe1b643e987bf0d321a242b080cb161a162c3a78777120602c446a83d30e0e2b742648ad0819715b461790b71cf902c643287d30f7e1a642c5874f11aa1c143838b0515a213241ca8ee515ba0c343fa40ab811a0be406481d5162e005404387c5141e032c58880ab15fe038c58c86fd10260f3c1ee8add05261df45f180b10ade194458640e3811a1f1458880ab15fe1f6c10187bf07ae157c16e859f15ba233446588b7112a23bc0718b0d031e03d42a0845301621a2424040f5895e12fc83b8b04815702ac1c490ad01ea2c640a0899515b9050618c8b6903de0e0a07ac7db1e06232c40b8559022a080c1eb86d90ffe0b3c0d440cb811a283c10180870f7e032c3be854d01622c643e983d70ace1a2466082c3161a2b742b4818f1a4214fc24f866d1d9d032e04687b7141e080c4c0897d07d6021c3df8aff022a0c2c58c877d0162158c07a87a30f3e15ac3758b0d0d4a162c0bd8af70342032c40a8817104622f40a0813f02fa2c145688a3b15b903d60468a0f15fe158c058811504060f3c1ee81a901ea2b7440a829302f221940bb83b907ce1d4c693856b16190f9e01e80c1070f007c09b42c3a0f205e41618869059e3e4a1b3c7d30ab6167a185c7d30b310be60648015157d0b863a883d319450b762af9079058621a4167881d1c710b0e1eb907903bf3a6484841d5802a26940464177816204542b18ca519a60d2c3cd8a3c82d3156445d41618f9a1f2c15580cd1aa20802071c55f0fb62e94167903081571f6c05540c9802a023404387bf0f6e0bdc4d380e3158205a43be80c902c21b844ff4161811a0bdc043877d0a9a2ae41c78aad0d0e28dc10181150162158c0bb81a11036225c2418079156903260468015134e038c0b480870efa058417b868715821f6434c84a114721db436980c882c3023417b8015134e05a434380870efa2ae4250816082d3023400a82f71582038c0438abd03aa077c55c86fd10261a843be83cf02d227fa0efc08d05ee0e3c556820b0fb225644ab80870f7e1edc34c81df13fe0f8426486a115621bac3be868707ce1a946ea8555156e2aec11087250dad077e10585591e060454465881702ee1cb416581a082ef05dc0bc8ea31561075600a808d05ee2af456081df002a023417b81d513fe28dc07180870f7e1df41f08395099203d441f41dfa0da2ab20eac08d05ee005456087d9157a02ac55c80e3010e1bf440983cf0efa05a65f1855d0ade1522071c015011a33ac04682f7002a269c0718ac30d0a021c24984a111621db473a41619dea22c4205876d080a393a07ac66f0551038e0438493002a023417b87bf0d322af4561820b01c60e3c556851305860f4c4ff84c91561038e51b868505ee41b455683951bfd02ae10585591016045478188850596232c0ed88170341005600a89e3002a0b8435386a9011a021c1808303139224ac49489e513c2263c03c8f191162276431680e30efa121c05540e393b6276431687c50926279c34280ab152e13144ef40ab93b210ac4ee4015810e005405580f51b9a038c3be81611302121a0b0c161010e03d405580e30efa373400a86a30d5202342058169130a358c5958b231e3210140ea857917c61b0c63a8b27166e118c0ef41d596462cac0688a2103aa0b720b4c01502c2021c45880f50156038c3be808d0816373406880e10d461aa416c897f12f6260457f8aed1e32)) (q (ReplayFast.packedGroup 6 0xcc18a84e118da42cc5f786b90da6179433c83f30446087c3e183ed0f760fc41e787710e921e7c414884f08de31748738bdb0cb60eb41898827048e2aca2d8c31509c231b48598bef09da2e2411181f903fa07ac0f9834b183a11f45ae90ab17b60d141d688b106c216c218ac3ed07e20c5445acbdb0c1743942378c5c8493213c10f86b901ee209c3f3824917210c5618a847d08de11e45ae8c5d18fe0ece01e8936862b11f45c4865b0bca100c1f9822316ba090c08d803f17de1ae407b846f08f228ac62e8c6d062a20043f481931f2d0c5610f884f114a209c18a8317055e428c306860b07663ecc45a8fbe94571ae401f865b0bca0fcc111821f08de11e462e8c7f013214bc232848d1896183441388010fd2064c0604a2189c2139c636852f18fd282e2ca8fea940f1b2419449ff8bee1a424f2c4fd0bfa3e1a4f0c5eb169919fe24684430cfd041601b810493bf36442758d968dcb1d7c37249db81a2239c75c82010d4e3ce2189c6b9075a0c4a4ebc6f30b6927563888746939319a423449b78c7e190c2eb49b5960e08024d9c5cb0b8619223fdc38f159a1b6456a44fb885613ec1aa40b3805608dc3fd80b2935f17442e1868c935b16ec21b49ab8b8a16f432442f184520bc24d3c31b06fd26863df83c8928b3fec0e342458446087c1f8894514c209143f3499b9a9239142718e668d3f1a7c565493f808e24fa2d4c2db0b5112962c88597094920ee2f58b390d6516ae07c84e50d6e12ea2d4c08b046708cc2d585a90b5f20ec14d4233846621bc41485af1d6e0a6a437c86f0465265e3d180dd00bd22fe387851c916b22fc45a418d8ad623820c4c18d0311250601a8940932b0a1c12d49858eba175c22e853e8c2318cc308497f808a3e1a0c4c189004d202e25f880b209e147c3de871703de1a5c2eb84610a8125ee30990c2929b0e3c7604761831e3f123aec75d0ec2175a3d7c5eb09ba1dcc359461187221842203c5e9080d1eb641987f68cc7028423446118f5e07640f087ad1d850e1e007838688b7184438985d6882713c401d84128123163c2c580910cc6116a4a5c039172d252600c8136927b00f449e440789c2101c79f84b58b16163435b84b492830264013493f8c02103a212c58f0b1a109225bc58b0b1a03e425b4105820a009a49ec1bf1f2d24de0e08f96862b1af418a492b85960eb416d8f1c86cb17b41b2422f8fc63d2a000c26d06c208bc00088290b663ab2493c03900a62e82492c6e30dde1a9248ac3ef0e221f3a486c0a314d923ae28b8c1680bf017c475490787c21e92482c70f0e81008600980210179240e741826691fb173c2e0869491df33f4682843d1a3123ae30f843491cb0efc81948bb91760baa46bc5eb213d23566a68d3908da34f2363c6cb0d8e1f3a469c0d51d7122ee06a82ac8cff17e433f840e8d831b0435f87ce916f048c0998f729167165c3ef87430e8e1b8c37786150d4a3be2458cc071806080244bc70d0e16175a320cdf91c0213846f4439f8292085c3888f71073e05d419e90848c7b18f43208eda90430844410879b039122563718bd2911f1c3c2914481890226c240fc81f149d2236628864881c72dcc17786a901c522163f185a690d31b340138f7300a60bba433c26b04ee36a2178c22705e121962878bc10a0d21864d689a118422a2a426ca7d19722bfa424ca8718362c5a02cc5c700b121161a986c5065120fe34d8dd690470154040481f94b218b452b481d808a1032358c67108c5153e333868e84f709ec644452d8c26112c326448988aa1a6c3ea86830a9e1d3c35888eb111e228429681dd0911206e53288210b0d1ad617286b4902b00a443346d78bda1b5a30bc75b0c2d10fe104843e83031f640c048138eb235e2192c71506490dae38a836a901f0e3c74e480b8e2633323ffc21712091fde2f38c9c8feb1d644ea47d78e36241a3d1c61f1e51186636990cc8967163c259413b827e04ea13ec61904f91dee1a9879706b11db63cd879506b9031e35483ff0eda031a3bcce411a2e11c472d465f8416197a3bbc0110032020a3bac0391e5919b633684628edb008478c476b8026006c04147698bf2000a35ac0530d691d360f7853c8e9715442ae8b288e6700cc86342618c32098233fc00f14e9159618c8f608a8b19fc1da85650a8a3a4c04645458f7e1edc19f854482d3081c08a81688dc318cc3188b2a8acb159433fc67f002915962b286f3002915961da85650f7e1edc3fb879f07ba005468883990d4e034437086ae8e5b0e34535472581f2138c786470586ba16641aa46e986ba0db41ad46e1a082099236bc5e50bbe366a367c5e10bce17b472746b58c32098a359c6b70dbd1aae0c78b688c1f183c2f7864c8d431bcc5e9467f8f6e1f14219467d806213b4768442b8d9e10aa328c3530f320d62325c23b1b1118ae51e808c8c4f25544e541a594e6081c0d2461787ba0f2a0b0c38f0d5503260b080c88ba7043426845b99a82138469b459b84761a422b2c7b70f8a159400a4599820604da2b0c1151815156e1018ffc8aaf0e544928bcc8a9b3d842e98f308a93389c3958e228a53043c285452586520d6a289d0370b0505f60c4817c899b19b42478462898b15bc3ce420d841a02b42ae8f94849f013412741df83be3f62260c1e70b4d121e2ba87a0890715b47d444819736) (ReplayFast.packedGroup 6 0x42d419e804716ba087c5c440f781ee0f3c0008c390f861eec0f581f307de1e7c60a8b89032e2d740e3821f833228020cbc7c3079e1eec3cf813b97f6115c5ed411b8bd600bc36f909d186d03de07b83ed07de2b141e98a6a81ef0fbc56a4047a16a0cf40e34007800230e408d8bb10c02011c7c4822303d607cc0fc81fd02362ec4023834511620d843dd83511922001c60e87c307de31fc3d0877315a9011e0038c1d07da07ac0f983f11712011c63f81cb033a03dc5ed90e52156317423a8b5c81ef088c1f683f10275011e5c480f7000230e408d8bb10c02001c60e8223008e42ac85a8e8117b6324426c84f1075a1ae4636831710ae214c4558841055e0c2c2938c8b107a1dbc62e404782362ec4003830d000230e40238357051239aa09dc3ad05b627f2023cb89000e30745ae819903d607cc0e380011872046c5d88047044607e40fe83ef068e13f44588f7706c2322c16b89f482370fb41f8811b17b63dec87290ab1916317423b8b5c8237001c60e800904460fb41f883ad05b6297a004c2d30572065c6454007800230e411181f903fa07ac0f98007176200241a7834111620d84136813b1916046c16a82bd05be2d7209dc0071762088c0f581f303f207f40048341116209b41b0834f000230e408d8f7b05622f6a08dc7c90f761d0c1f78a71144a189c86781311e8500260008c390486322c00483f507ee312c33f8c5c801300245ae80071762090c6458f7b17b60aec0458001187217e45c480f7005e088c10f803b02360d0c64888d110521f9c026813b1895090e0048b5d000e2ec45c4802f04460fb41f88ee705aa179c414824317b6439415482a718ba1954007808907ee046c12483431921090e0038bb100122d7411182db11e904ee222840e8013000461c8041171203dc0038bb1005e0fb4004811b0686324435c88d10bd620a4418882f100a238c09d8c8b20120c3c26c8619217e046209dc6b921562f6c0008c390082088c43e865b18fe07147cb80c118ba02241fb824882372ec418680011872088c0fc81fd0f7607ac0f983ef0f9222c40ba835906c209b431385fd144a1bdc3a38647082100268558bdb000e0ac45d84007800230e411181f903fa1eec0f581f307de1f241a6834b067e32445c488b102ea1d0c35c80f706c22e44427862711da001c5ae90ab17b60adc645900909b2177460c8c84800f0ad45ed8f7b059e322a000c1f903fa1eec0f581f307de1f240048c8b00023dec5ed8007023604ec1a6833f116205d43a182b50c4d04ee09d8bef02362e2400380a70012322c7bd8bdb07da07ac0f98c1d038e0afc0cc83ad13ed04ee08d8b89000e029c0048c8b00023dec5ed840303f207f43dd81eb03e60fbc3e4833b21660cb41998c910a163dac45881750e8630740e38b01057e066462089c28237002464580011ef62f6c1a5811a800f00246458f7b17b6001c08dc4571839001e201811b17de00040048c8b16ba3dec5ed822303f207f40f581f3069a0d2c19f830f19222e2428788b109da0d8442c40019762002464580010066001c1238bef069e2e2407b8f7b17b6088c0fc81fd03d607cc13582db04960d8408bc343116100060038bb1048e2fbc01985ed07da0fc460e80010276045c16882371052213c75b808b075a0a7414a88a90b6631b462e83170d8613cc29780f309a900065d8824717de30740048c8b000e00cc201822303f207f40f581f307e22d741218ff317b60eb415c8001069222c209dc47b18fd001e5d88c910536001c09d8c1c832f3dec5ed413b806627844148eb7048e2fbc111847118ba439c4958bda822f2f6c872847118b9001e1238bef192200cc2f680091916088c0fc81fd03d607cc7bd8bdb057608dc414884f022e13b45c4834111620d841368b91000e16a208bc009191617b4648824717de00cc7bd8bdb057608dc418847b18fe1e6c41788e3100a20a404586b907e6088c10f8b4107ca235c23886df18ba1f4c3348311190a433c30485dd0e420d044138b890cba198407b87e9022e23640cb813b18450c462f7868c85372ec40048c8b08062d74121829b183a0c3c49e8c7f08da317214dc00919160fc47f98bdb048e2fbc35c80330bda0ae446383ad105220bc14a8eb711c631b44548c5d0cd220f48628a2116d631fa123d0b318da091c64886b709c2100c08d80330bda002464587bb0f920a6c5db832f066a171c3a18c1d05a21ccc46b843b17ee433a14dd0b318da091c64884e10806046c2f68009191607e40fe87bb03d607cc1f787c9171203e45578c1d1ef60cac5ed88b102ea1d0c15d8626848f42cc6368403023617b4369833d171214342718337155e3072004c40300122fbc23e811a80130024648824717b60c4c421885505362ec41a68c1d075a088c0fc81fd03d607cc1a88347171222c407b836106210c4e1238bdb0012324414d8bb106160d3460e430b8cb6088c16083ad0c6d0a6e14d80a7048e2f6c2f28403045a00cc15e8243046e20bc4368313032606fc0e08c1d18fe0eb418543138536029c201822d048600f42378f9718b90a6e23e8b5c848f0fb41f8860a80130fb41f888b5048e30742d88bb100660c542768b8909c231b48598bef0bca088c32d82bd046e20a475b884f06262e4400482db05350c4e11181f903fa07ac0f98361068222c2123c5b11762))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dcc80c8b8e81c71124071825b0c26430c6888d7120323d2406e8f670d5214b40aa85bd055a0e6442341558f820ff40078eab0822208a071c05508923444289808501a20c0474d827d1dc617ac02f8f6701c6020c01b8eab04621f040ce866b18fa05541de89ff0dd105560aa808501a20fc40ae419d80aa11246888513010a03441808e9b04fa0e6477185eb1172017c0718083007600dc118819d0f8210542468155010a127c7b380d11d560fc447f815d0aaa14840ea86c309e632ba2aac6e9077a075213ec4491a22144c04280d101c601541808e9b02aa17ac02f8f6704fa020c01d80371d5622e411883f10f82211c1568c7d1e4619cc07887cf182e155437488ff03661e4c1f1455588923444289808501a2038c02a83011d3605541f8805f108e08c445c808300763d9c0788c170bd63aac7918c7d093e1dac0ce841507fa075445986f714ca23fa289c4491a221f041fe8513203203747b386a916e63a6c20885f48a271124688805500be0c0406885f483ab31f47498a2903aa28c2208c1550c163b4a118c7c100aa0ff401c882301060344071814b060208c402f4301a03230ac17742319ece1aa474d860b0bd614820cecdb30c061044289819d07fa11243e08d1107e2089c02f861f1d3617ac118808500aa22e424f8083007609f420a8d8918221f3c3e88b110c323a4c545855515510676224805f010a127c1808415139629e40ce8a828a2710442248db30c06021402a88b9010600ec01b8d1116e63a6c0aa85eb0a42017c24f899707e21f0407882010276144c47f81b314ca13cc37445138a2623fa208c6930c360ff46888db3044e11244cb861f16e63a6c0aa85eb0a4218cc3018055010600ec01b827d07e21f0431b850f08222bfa30dcd111b66112474d85eb04fa0fc43e0861b0d2618de3c787850f9d144e28985868c370ff46888db3044e11244cb861f16e63a6c0aa85eb0a4218cc301808500aa020c01d80370a1e017c24f84150822186a319c6c3098717dc261461b93ba2bf4572819d8416067230cc20b13c5182e1f8821500d60804086809f10d1180e2248db316e63a6c0aa85eb0a42344402f8f67132e089c1f887c100aa0ff430182150be9182637a85b48c07080404f8105072e05d2300c6c709a907565198a35138e082c0ea45eb8c361c6c86141d58fba18b40ea45e58b4623fa2aac63303a9151e2a3855d0aaa28522eec14b2131176e23e847118cd157e2af82071e3516ce3f187468b6316c465d802d1af516c6015803319f50aa630d870f218509ce1548d5904e516a623d847118c5154e33286670f9d14ce0588b9c8a4f1b0c1ad450d9a2217d400a824a89ff0b8c7fc8c7c89873c642eb866b1d7112ee1bb8ae6890b0c641f144578f661b42222cb690d2510d63ef874688233d7c13c89df1a490fd6332866b1f3d0fce7cf8c7d1d461a4a1f2cd73058e33c21d8c6f50c050eb615186a31f3d0cb6261814f048d0c46869809f05460c4410043178136027433b43158d9e1b5c6c185db1b010c4e37186ef0bad0c460aa90d0861f357c73a430d989240e2185c11f02e90bee0f4817485bf406446f42d7860a290a16acd4909da39e2169cd1509c23472160ce75059e346215fcab905f62bfa0bec17d0b050a9e33582a6857b17a436a42bb92fa0c1448d42b98cd237ca15bceff1b4d0abe62480bc84e70aa46a982731ad50aa613c8866854f31f4154809b05dd0a7601c828101850a6e2f6886a852b1f8c387874684970344177424980fe00e414742478e1e1482118c23117a509163358be484873f8c6d6419d833a36b2118c9250dde3be20cec8cd1116414a0cbc1491e7100262798008832b17fc061415d84020e0c07881730109056e338853308d104ee246805e823724347b3846482330274248846481ef14cc358404b89fe2072023c3b1091a103c006800f21b610d2014c48d08690026361852f09a9001e12882ee8003088c0fc81fd03d607cc0038bef216631b40008c7f005230740238b8906720cbc19e8bb11162324413687af0bd623cc41980090461011e0148c1d000231fc0038bef216631b43e187bb03d607cc089819d09be072c0238bb1067632443d085091431011e0038bef216631b40008c7f09be00a460e819d01f2088c0fc81fd03d607cc0178119032a201441788f10f5e324419888b104da0024847402983e6001c5f790b30f86000429e8c7f03d61eec2d38c6d044607e40fe83ef0f920ccc19b833506562ec46488b890a1222c43a185eb005e137407c826d107630045d487670aa6157c3fd8b348003001c5f790b318da2d0411181f903fa07ac0f983ef07e203dc64886b700023074199833506562ec45c488b10bd600bc27280f904da121441d8c01175220bc0ad815d046a238c25d86dd0e9e05ec3948723071e012c556400181ee32440038bef216631b40008c3903f207f43dd81eb03e60fbc3e48029008e322c3b881971712046c5d8832d215622c43a1817517b60b04313411b8d6e139408d4047827600a602380f71922001c5f790b318da000461c8b5d0486322c60a8b8901f200a45a588011ef62f6c15f808b0489090e07b8c91000e2fbc8598c6d000230e440a8b89032f2edc2df8f8881ef001c5f7800118720fb41f786c5065200444f24047879e001c5f78001187207ac0f983ef01ee) (ReplayFast.packedGroup 6 0x237475f47c186c22fca372c6e50bad1eee00f82ac8f5f2d841638bb48f5700d460680808f4f005c04047938b9a16fc348476f8ede31842368779987a16442cb844d09451dbe5cc876e8ee717e43484771801a30323b7c5930b2e3b7c647847f16c10dae789825106d608e411d814d0d9e1cca37ac6f50dce175a124c24901090bd6009891b05fa0bd23b3c70f0e85006e1158227003514e61078fa3025614e23aec4bf0a3d0bd617a89508ea71bbc0e442ab814619d4155474f81b6009a3a5c3971f351d263e287b70e811cee2b485a703ce40da264c615044e17c439d87370d8219cc2eb44c38c2a0a1c264401d803a130a189c01d06251cce00e901c820b00740824731803a26da397c01d12811ca600e89848e4700743ae4721803a202a22dc01d08b5062600e81888e1300744a246f9803a21a2377c01d1ff518f600e863c8dc7007444b46dd803a22da2abc01d0aad075e00e81d6827b007409e41a9803a06a2055c01d01551a9600e86a48db7007483f46d7803a420236ac01d2105047600e811c8243007409046d1803a1fe2367c01d1e311b2e00e90068d63007475e46a9803a246234cc01d1df11a5e00e8eda8d0b0074750466d803a3a7a32bc01d0d2d18ae00e8e96804f007401345d7803a175a30dc8df023619b446945318d9614c426b460b85ca18aa2eac22b044e0e5c7ae45b191d62d52262c75909890d960198364829b05344d345658e16225222ac3dd0ac90c76634801285e3025c47240478886011a15dc01d05b2004c7b9400b8b16002a0bdc2030db505e62b1874a82871c2c32b40c792860086010897c804b1544569402185ee004a00dc9231eba24e2009c9570026373448d4013818e24ec4ab86cd0f8a1be44ad89570042050c0bc8229044e0ba40fb86cd0f7e1f2c3db80e1004a0fc42e18b751ae2004c03d8967111a182c44789708027006c009892900fe41b4323898282f30e841d1892920da260a0a1c02512d500860108976818f255c6e682ba81171354148402581ba1aa417840218452089c4ab82e90d9a07a43db8dcd044a008418e85a7004a15d4045402592ae373411382290d9a1edc17481e90042169c18e8225004a15ac045c9af0c5500964ab8dcd04521b342ea8021063a009411284d50d0a28f44a7858b0026170c7c389571b9a089c80c82290d9a1edc3df82e903e207a42ea80c704560f3401085a70a860c743e286f903ee031434c85cb0a423ba430d817b0962022c22a895d123e258c49783e9028608140bc8ec91201022e1128227045216c46858dcf1b1636dc72882b5011609ac119c04d046505ee18e89311242257c4c480ad040a050c0bd461b92ca24cc4c6898b0ea6115430d40218f6e3e3411282290af226bc010862a8d0b170c2e8c5d10d2119ee3ac87a08cb326bc51e4655843223a2319c2130aee07220b1c707027e203442e88f902c6203c39781131215161e30a82871e7513f627e8f768a771c343104431840e15740568430897b150429d87590b0d0b5e57f82d713610a661278299097918663df87a08c071f8c39843858e220e122f3ce8d19c5173e3de87a08b931f64316894c8b83151412545678fc21ffa2afc0d1000d14e60f781748967128c25680d381a612620bdc17b08aa2d5c259451385620b1c66842d385a633f2138c27704e2355a264c4510c9912f62f6867a89131c441c044759c2a10f471144338b1a162c25e4237843a179c32c9075046d0ff682a83fd1c6a11dc67e44018ef2100471a847519f90ff623783fc880311b423d8d0c87ff15147cf43fd88fa34321fdc7bd0f661d0a17cc7df0865093e306824e85233dac7238d4b09c639a20efc7bd0f3d070e37e87a48047070c285401d930200744ac82f7128d00761fd83fd07fe10043018619003a008c4b6892d130e26043ea8489099225843a888fd0ace1a0c48481df12ea157c1488979094214e47cf89690ad20be44b78973080a105c71944c98912008c00e89871302180c4b6892d07fe10043b0890912e9122600e8023130e24b41eb894680471954301896d0c32008c244897508aa13242ba896f09420fec1ff85c112d113260768512891315ac31940238c32251c01180790e11008e30184a2803b186400e80d100461224128824b1f9e1efc26445c1880a38d200ec01d0c32251c301896d0b82173c4c085c90d221a1c1ff87f512ea251c22a8e1d07fe0b2c0768d128b93260400e85c10b9e261c347860312da251c342802307fe10042e482cb07a625843b0897508aa297468945c98c32180c4b680230b9e0ffc2008e1d0d620ab47cf87bf121e1722358c60312da0ffc20087610b9311544ba44898e12251a00ec61901a2007401185c909120994346c3db1f9d122601185cf091219fe1ed82ac891318641ff84011f3e1efc48789750f6e1f144c089470c0625b42e085cf0a8a261c3478685091200541d1867f0e81122631184888cff0fec20086f7069e266c4b7466186e6099232ec1930b0514e61ff8401203614e40f887bf1d7119562e085cf0d2118ce1ff84011685186e7d3889b10fd18664c0891d0606251a301c6a90c05182e20b87ab1f81180e1fe83ff01ba12622aace631c821384739452d8296147a289c3fb07fe23fa208c0dd0f4d09f636584ce846302a46b941d5847a0d720cec20f207905766148cb682ab)) (q (ReplayFast.packedGroup 6 0xa040544847908e0b341658ce690af203c3474855931e0c0c4f148538f720c0c1dc484f8482088c20b83790aa6175a423ccdb059e3792418cdc7056a33c2417c307059e32a217bc2f70f71200640080a900f214ac2dd8fae900320c4054882f1002210e67882cf1c4920be03c803f01a2090411180c7105d20c642187f885ef33b417b883089eb090411181f50d0a13d2421c2cb059a02a44008c9890831bcc3ef879e907b021c37248018bf6200241dce071c0613ac6964831871e2ab2417cf6901d614ac2de808718921be47cf868517ca061c0fa46e5802a2f0c367463985420ed6063823b0dc90ac600c86f8815302a41584231a05e41aa054c0a904620ed425d8638904f1df417541cb83e207a40e543b5815208c41da8c49104e254a415c7bd0f661d02413cc49006a1be41f880eb1f3e091427f8187020e3cc43494805900a28123b9c1bd036207d225dc0d107ea12ea1f2c3f50ee50ac615883e51ae5208e148884c902b264c1eb89bc90171f143db8087002a199424983130e810b166248952803b0fc42fb801d10161a3a158c2c9058a0ac4712480782ae07d215ec20f1d650ac6158866b0462201c06884bb057a02a41588231100e20543498097048a0fc406380eb03ae18ac27f81071e612056172809707e2031c01a80eb00a622e437c866d09fd0af6118880701a20ac433582bd097732cc17742bd900e01e415880a9048a08c440380d10cd60fc434980ef0d2216ec2fb82bd03de3ce425d8f30857b025c11883f1057a07d406083c1007a0d6a407c6e3049d202e3c48500900f02a43fd82b08bdb00cc2f68279087a2d12400c3f50d211ffe3ff877d18911ffe02080bc84631ffc1188cb510020acc1668b3a900b0f5c578417382e605b40fa423190020acc3ff82311fe63582118c7ff046120066b987ff81520ac47f982c9058a3892158c2b1058a371a3fec5ef158d1fee01a8b528ff3269403c8a368c932efc32447e9816202f21f2c2cd1b2902a605483e48fa71bbc0fa47cf8d2e1e7205cc2f501721f2e3368efc8353027c0d447c7820e055a3e0d0b106b11ee685789e28f5f041c0fa41538e1e054a3bcc54507c509ae6b4826b1b4d1dbe1e282ac8ecb062c39bc187004d1c9628d90008d6700f40b5816f01621acc05d81ab04e91b461f7814903e91b2e3b2842a8d93047c09682ba8d8f085406881f48d8304c437b835d183216d235cc29f03163f7475c46b385ea02c401e811d01751a663f08fca8cfb085c32ec14b02e918de02d805703e918061e081f4832b00e40ca45b98b7218046a184e71a65180626d84dd1a7516e62dc8d4e8bd3027c0fa44c9874616d2233c46708ca19c429e400b80161322188c00b062113fe00584fe8a67002c29945538016154a2efc00b0c010676005819c8ba7002c31b44bb801612ea2cbc00b136916560058a068b27002c4ed45918016174a2c0c00b111902c600580b08a07002c363450180161b0227ac00b120513860058f7e8963002c48a44a580163b62210c00b18a1105e00586c8857b002c81e429980161b42086c00b021909ee00586ca84eb002c780426f80163cda136c00b122d093e0058698843f002c39b420180163b320ffc00b1d7507ee00587ce83eb002c1004161822a05820f6c20f185a05d208bc3bb06322cf2005c00b0ef210ec2528b61043e2dc400587790806165c2ca843b171e313c5178c8903ea07fc0fd81ed022e22c4146859308ca0e94755421f80161de420185970b2a10ec5c78c4f145e32240fa81ff03f607b408b88b1051a411208bc117192a1de4005843b094a100c2cb8595171e313c5178c890f721f1c1c48743208a1de42f48b61005a09a41458287176a1ebc5e5860d009a21bc16d8bdf17c22dc208bc00b0ef2100c2cb859508762e3c6278a2f191207fc0fd81ed03ea045c5c683491162087c1458287176a2f2c19e87c1049d087e0fa81ff03f607b408b8b8d069222c41a88bb504ee1dbc6418117171a002c21d85970b2a2e3c62785010ffa31c425884171489045e3b78c830ffa31c40058779087612945b081ff03f607b40fa84e301f2087c5da85ed155e307c08b87790ede320c3fe8c7109c603e410f8bb50bda002c21d84a516c22abc60f879904ea100c2cb8595171e313c5178c89071209b41378bca84eb1de42f6876f190616442c9865d175109be0fd87c7113a161a127c77904da0a6210fc11300161de420185970b2a10ec5c78c4f145e32242528b6103fe07ec0f681f50f8e00e41a3828b116205d40418c6b06760d3470f8bcb17e6307c0e38361043d002e3bc81ff03f607b40fa8bbb089211446278c890a06177c0058c7108421c94271863510e621d475388dd057a09ec1378bb5068e22c413a8f1f071e093a15ec2bd192910863b78c83171a10845b084af81da0eae0e080be857b1de427085df0c6a21ec43b880711c61602005cbbb08a232242248c4f167e1de43b78c830b2216542c984af0ffa13d45cf8c95171a2fcc01884ed0c6a0af435c887310f621dc33e884f100e238c395800b1dd61fa4836813f04060eac59645818ef213b4018811308061dbc64185910b2612bc76b86b30a16160215ec7790ede320c3fe8b9f192a0af45f9426f8ef209bc14d42d180a60a1c7d640b383320b4405944b18b2a164c2cb8a5514a212c452947c39056) (ReplayFast.packedGroup 6 0x2b1c2a284ed0b7612ac15344ed81520f7463e800f1e5a007c00b8f230a561e1c3cd853f07c21e5c3c8866b05b2004c1f88545054e07ec137826506f2198438d82c50e2a0d642fc84d70a0a0e1a255c1970d8d10c6137826487cb13a42dc43238b7213b472642b1801a0ac20eeca0b0e2e175a088c1dd0861007600e811105b2004c140883d05d50c363b185d685ab00fc5a941c58aca1b3a088c2d5003a0b6400980a9069608ec372833f069a0dac08883e105020bbc125887303d207dc0ba81c48607140c124c10d1e5d07162da8853035333841678dfe822302a400e833f05b2004c11d86e504720d2c08882810e660bbc125801903d207dc0ba824882230b6400980a9003a0cfc1b5834d04761b9411c833306960b54140807900f6406417f873305de06a40fb8111060607142da884910a63c1436c884d098e13c45ec882c838b071418643038b6a0b6400987332032214c5a98303109a131c5ec844d11fd0c0e41d82cf19d2329c2758ce285e313b42758e4085c7370415a8ce085ab007416c801300720a041448866858b1c6438a85d6855f0b6400983f1053e0ef433681f483271fec17540c18e46062429f401d8326030400e82c5006a3b2c15742c5818200d41428d9c803b0074749801501820b120d4c9bd06062c62060c0c1032503ce32f8e1a8183030403c80f303523b1c2da41a980f20a141258087000503ce07580c100c601e406882d900260fc400a824b1f3e312412a825111460a6431580f31d8e0d620c9c01d1d25030600e80c11d2503ce0d487ae8183030416c8013107a3e7a060c0eb003a0c5403180d104d20b6400983f10152025c17882990c5603cc08680c103260714617890d1afe0b2446a899b1751030604b806d018108f633a8f230dea08f208bc2d51c8903ee39c873d03f500761f2832310220a3c129825104aa0b64009880b01f610ec054801d05b2004c4058eb903d210ec05484ab0fc61ffa00ec2d9002619ac171801d09fa144c08b44fd922601fc63e803704790c8e408828f04a2095412080fb07ca13f4038824109fa0b64009880b08761a4c054879107e21e1c0fd85131d7212ac0f881f705761b2433e83230e39144e1ee879107e214ac1718c7d094a007c2ca877a822f0b6400983f10cd614ac171908b003a12942df8359022e0ca400f8c7c89fb212442a885309f90f961f28811051e095403a806d04a6094434982d90026202c054879107e21e1c0fd879b1f3e14ac06883f5003a0f741f08c7d003e16541ac813701e207d428985190a090b1e47782c71083364c6be843d1b0920461d188588fff200c2d344fd90ba2224835813f1b9626e20afc71d03f503ee0af85f901f6000a25dc2a705d50cae33585d681f7057c2fc84bb0ffe00ec16c801301521b94195828f04aa03ec42085b51e2e3ae437984fd066e0d3c0f881e903920f341f140fb8152057c2fc84bb0ffe0b6400986e506563c4c03d8853158e03ea195c28506561a4c17f82eb16d20a9a25dc3e502bf057c430885705b2004c06883f509760a3c4058255102112ee14284ba90af057c42b886089573d9c255485782be005442b828f04a6095478982d900260fc405480d107ea3e7c03a801d100221bc6b482c719c121be07582450532217e08b835890af0a141258860902300742da415f82be0e8c05486930f2e16d2289c3f105c614ac63e81f5003e055a0afc85900f201a403d8857051e0954128815e86d3144c65e82b51ac1057e00a82d90026215442980fb0cd60b8c00e824110922174835885b11ee217c4088707027e00540548369109a057c1ac81172162142a0afc113026a10fc0af436986d2059c21f820907c226f242ec9a906062b4242cc015050a0bac15380a907760a1417f844490af01e403982d90026215c1d1880b055d215e0398079002a0aba420c2d900260fc433582e510ad14ae1de809f18f90ace3c3879103f502a642080c7015214ac159884301520acc295884787e200e44938f6918d6030c068825d032e1b1c2de80871d72027c15681870df1210e01c80c3010e1ccc17780191ec521061598a3690631df4177482f87e219b4363472587ae279a29dc0c70d2e2102166c05d0e490ace0548c19056620bc42182b3059a20bc42e42b3905e14ec1598830859718ac36a80a4856720bc159853b05950bde17b8d06905f20bc07689a48797031c0eb83ca8d2b1a543aa85d6905f02a42958859018e08ec37288158496406425348019592276229dc0a904762b1a295c52b0a7628da295c0a9100214ec6b780d105de021c295453b8152306441780a9047208ec29d880100f2269406386e5018e20540918732905f01e441789a48a9315246f0482f815208e440080791b3918863108696904b1c742e94815818e0bbc39981e920ad14ee0548c190a750ed61e58763076914ee3fc8875100221bc03c8873104a211c063836b00f602a411d885310f62054224844d1d9616d429d86e71ea220ba40ac815060621da43dc8410f7a10d243bca0f07ae0f4458c8add0eb62102165c2cb19a121d605482391002031c43787f910cf202c177873303e20bac43382a7063e2da2405c6a7101521ce0dd903890df0a24054486d91be0ff2435c7110e8121a606381f103d21b740e348678bf6422a400c859100235ba330c61d0cc121761658d1a90b3))) (q (q (ReplayFast.packedGroup 6 0x2da3fcc2ab14791cce26d8e688e5b1cb439986f905e5171e79d8c270fbe171a3fac08d0732161c3edc5f5049634423d7c6cf05dd0b3e37485f70f120b3a176d09700a6425406882ec8e6700447a047098a8a0aca22dc4d908b51b360f381c682c3080c0b0436b872a0daa225c0c70e110b4622582d08d731b3439946a98f4e1aa206ac0d50d711b1e1f886c686cb004c1b247a9889625ea3b4c44d0ed11e9e6e682f48e8b14bc27885bd08d2007c2df84d48e7f01cc034807905ea009a137c24104dd1cf62c690148b270fc42c9431181360c42046c01301191ce61c889ba8e5b003c76a472181be07d203ec035181a01f2289c513144d1c667208e4709d634d21c6cacd071a2c0238ac6c903251b96285850f0ae2135a26fc00f0f4d0f9626f83e51c7d0c4e407831321411b062378df487a70f4c0fa410b821607d2346c0c70da919fe00290d68cbf0f0c1ad43239c9a0c8c71e85b88c93141c0868864838b071428745df821a177a2d4c5a916c518ee755876b0e4611a2168c2d10fae25ea30ec0f101d207d20eec1dd03f5098e3fa8a9e832f065c10a86370d8e098a138c35907ba0ca2135c27104d5171e755826d0eb631f21eac3d514e515961d286c08a7f000410f4531824604cc01342798f7a09e2096c12d023e009a0c3c1870db514ae3968a868a272a1c1c889ca874f1bbc1d3426f844609ba11bc3f7046d13f610589ca87a32b641e88a0889a7031c0e681cf006e1bba255c1ef014a1a12233c6ef0b2d116e269829087a7062433143cd803e29d21dfc275100d008e2c180230af90ef60ff810d0a150e9e3b283e286d316ec2e3870086670e4450842ff8cda009c0ff817481d703ac50183d314250bae1758ca885f7005c12f42eb88ee382a0e2c5310a1503ae1eb83d115c1039607880ed018e04f482640218e1e055a00ac0eb01c9004e0108d6f0026005417f82870bde071441342c185d635b20e2c0150ffa004a0ddc2c51f79064e0fb82fa8173027c6aa40a98a1e1c842c14015802a00842fa4015858202a4009802105fe00540c983a7050e06ec01a80b88327064c160400b80161d0a0c9c0a900260054323802105fe0fc40e240158582008400a82ff00260a1c0c942ff804235b2163c7db1eb241ea010c01300420b1c17f8a36861b027c15642ff87ea2ef217bc00103f5039607281ff0c550b8e1e6875f06190b2604c84988043004c16380ed00f20a340098c19059217bc01080a906d219ac84588c10dc61e443a142cf8aa61a42164c0130bde1922163c0ed05833a4c60c8012837f06fc1f342b58f8a1edc3a142798cee116a0aec7bd05c5004e0ae8013146d02e65a480b8838b00d44ce8913058e0f620d4c669093105760098d6d0592057400980a900c606a42da834d051e3a4c1b482790f221e5c0d7cf790e821c4413341a98746057605481af05fe0d3416482b5038a2c5c0d4830f059e05720e2c1c500263cd417b82c085ff0b2415a8e92835f0b2415a81ae85ef18b467642e38cee0b12164c0ed002635b2163c8c304e90ad60098d6d038a1da40e28013059202a434987911e6a1e1c3cd8b7501da01d416382810bf60ccc1ee8fd7056a004c17182f7058a0b963348400856b00540fd838105ee2d3c15a8bce858f018c1478241044600540fd81c500260a3c13782670bd60b1a164c1c5002602a4349806300ea252c07683dd1fae0da2158c70d04cd09e62fb908a838b004c3fc41af919e02a20becee516e5057668c872b1a39007600e80b10321039e10881c8816f00543f281fa80cb119c47f401d81de039c0fa4013803a019416c80130bea3e7c47387c50f6e1efc00a86a70d4609b41cc86f50e81021e00b82b080cb007416c80130bea03440328215010e01dc6cc815d016e1b4404f86db023e1d2a0aec01d0bea03441f880a905fe0bbc28686c702da3b2a05bc0e31e763da42dd90d7058d021e00e85f500ca0b6400980a9012e021c5f586da810f0b6400981af016e20ba032c01d0bea034416c801302ba0194177850d010e38dc3674065895600742fa806500a6414407183bc82bb00742fa80d100ca12ac16c80130a26057417786a70d461bd4235415d803a12ac03285f50a261c7c07180531e763da482886051a1e14ac21d849d11be05741648ccb025f09e431d4065812e0194097801d0bea034434680a8825f025c00e85f500ca02dc16c801304220fc406880a9035e07d43428f390b8a19fa032c01d0bea034425580a902fa2d1c09787df00ca3aac47281c505ca12c413641c585b2004c0e282ee80cb1f7c068849d089a019446f88ff0f3211ac2da873f0cc20bba097c01d0bea12ac5a380e3002a1434289812f20a20ef619f8d99108e0b1a19fc49d10d9071604381c482fb00742fa80d105b2004c1f880a907c60a7c1de84fd01c603c40fa827520a205f4342806f007214aa0bec4fd015200742fa80d10956144c0be833f069a3da43a482ee82fb007427e80e301520f8c1de83f10bea03c413a905102fa1284295417d803a12ac27e80e301520f8c1de83f10bea03c413a9051077e0a7c16c801302fa14ae1638d9882fb127403788df02f9144e28683a911f63da43d4417d91fe05f401344fd81520f8c14f8744886b1c441cc843489db0b6400983f103f60bbc162861d04c912ae054852b003a0fc434983dd0bea) (ReplayFast.packedGroup 6 0x1a5c243447588ea383220cc01108311b2e1d186ca8b2f00042cb454183121502354c449095918be58e862f163d093600880370499125e17a8bfd0e5d01e603c807700f90d9e3f08f8e80b3016486842e98a0a0d9c26b40599ece016202fc6a91f720ba202cc05900be16ec24b473389e642da372c0010aa50d9e1b3850e8a970b7c87242e985760ba2233c13308cd151e1de86e484c33d9c486841082f3151c2a5817880b33d9c02f86a900b20ba20e3c1f103d2071a12fc2bb1d71027604e8a7480af1e8c12f826100ae1262396c0d70e9d18663db86188e4b041c2ca45cf8f6a173a07ac0f5094d0f362678f2f079a377a310c5350c411c8e0dc81ad03e91be605286568aab1a5c3d0427d8eb209f226ec5550df2139c26e46f98e66391a0bcc54702f1152e2a58563143d1ba600689488dbf0cbc35583228d9b1ecc2d346cb874a01f2360c7bd0f8a1f240ee46638cd2198a35ac39700f9137626e8e3a8d571b2c85843d38cd212441e945278856149c26a46a7817e04cc0da87e88a6706f40d885328ce719cc1e187bb0b29150639185408177363c05d438d871a290a351ca83162a0f5c506446188c2009a350c6890dbd117622e857e8d1f1a5c3cf4671858a3ec22f4c09b0bd1198639289c28cbf201453c45b98b72266231dc0130c4d18c61c78acc89ff1c3427f4621892207d2164c0930591183e50089c3071e2842255c38106fe0b140fb86690955182e0fb84aa8c0f02740fa45e58bca181c23d847d1c05181e673847919c518064fc80ad133d179e3e386008177179c05d84790d81179e6f78e0308da37da138c27106b9070e2ba81c2817737ac2398de6816302c405d45e59bde37ac23f8cdc8b8f290c4ee8391160116e639c898e8b0b0d545d5835c81bf037c0ff45718f2a1a4a29bc5f903a114ae0218f2c8a5314ac51345198c622aa2289c50d0b4d092628c82488a1b1f84349421f8452087c37a44ff8e1e10da275c4050e31087e3378673043d0f06083832883230f040c844d186ba004413843c7878e0f2414f8736886b14dc28444319a6a34fc26d8d4487eb2f8c310417982f2285a0a8c7dd02a10fce08386b0823707bc366406f80de046c45c43e59a22023412543c58e4614f21dfc137076300040ff415d87de041c814410b8f8a057203ec06f01da01f2083c10702150ea6407869280fb01f40374323864616e427583e487171f8c4ea43738eb61082073c18501cd02a674685e7015211b466f40e78ae2039a1b8ca29151a18bc545436d8bee154c3bf868e86330bb447342cf8fbe1d020c7c08d031d0ab601d89e482a30594105815084bb040c294424d89a20a420c7cf9f1a2101be0379051023734440468086816f2d3c23e8c0e81533a3466e406f80de046c68880a9016e01bc3b58085031e092c80c87c50d461a9c25186f52109063e0378c6b006e063c05b80850152038c0098eab0ed609341c583f8849b182c7cf825d049a0d4c18c87ff077d0936472823d096210443f184a2831f01bc04280d1015202dc12683f505de3e7c5de8693086a171a054c06f016e02a4009851307f102a60468eab010a14346888c6b07ea3e7c01b869101520ab205bc06f016e046e01c8c6b0ed61ff205bcd11016e0e6403787771d5602141f8811b0a8a1bcc3ef86f9010e092c7cf80370cbe10c208dc06f010a034405b8399059e038c00987771d5602343fa846b0df2021c1258f9f01e200dc3308f3b0b8a0ab481f811b093e1f8c46f826d0fda23fc32f86f70b09046e1f883890946272c24c811b031e1fb40fa87d10272181c7e88a470c6217ca05bc2cf01c601bc755876b010a096c05b8d890a8a14341d48d11010e3e7c84b836d04ba1a5c35a87e109460ff43ff86ab023502de68882cf00de3aac04283f107520fcc046850d1f3e0dcc1b8825d0c3a02dc24f88df11fe168c0fd86730edd02de75580b7078a0ec41fe43f380de02141d482cf1d5603441f8808d0a1a021c7cf80f118ee0dcc1b886e903ea197c05c80b70d6a19d42f242cf859e0e6403780850d26151468880850496171c7cf42cf8eea01bc0428eab07520234688850d07e6021c7cf83f518ee02e416743f3811a0fcc688446b802629e2126c66504990ec6338863a867f123486d8ef6849b183c2a2824d0e91043e3ef87a080df01bc08783b108a23b2c19f43bf9a2221b47cf43b1821e01bc2fa80e9093a004c0468d110a26335475c410f8bea004c0378693011a34441fa824b177a1a442dd8f3b086a144c00240a98bee0752037c06f068e00e427f839908a211ac3968d111ed2092a037c7db09fe11440378349104d01be27f87db08a20ec418e80e3073220ec0468d110bea0fc47cf80d1010e092c03784a101e21274330844b11be1a8447f881b0b061bdc28580a903120d6c08783be907713fc3ed84510686209e235833f9a2217d419f8f9e8fb713fc62a839917d23cec228846b0fb5204668b81991a89203e2a285d290173cbc14844ff863a023468885f50a1a021c7cf83a906e201bc1f780f1093a187446f809f07fa13fc01346b58cc21ad40fd42cf8d260fbc33082ce900f0f0464d83288fff3d9c79184108717289c535838b139512161ae848506b1197e33988e50cbe0ab215fc2bf14851ff64218d108c0f2a944e78a4b155504be303812e878b16f437d82ad078a)) (q (ReplayFast.packedGroup 6 0x1dc0ae80e90dae18740b6818680c303b400d812901d2071403a806b00c2006c10a844b04e60f840a486d71d6602cc03a8195038a01dc00980e3144e11ac1708277108102ce10a80e9003601d4030806b08960f840a486d70da201dc059822501aa099415f8e9b0601089603a8f6907c9052611482250cb20522139c0b320910976346872284b71edc3df879e832f1e4c5f48824831f051418540d588b60d6200dc001042a0714030806b00ea01dc07480d50035061e03a8077042a018403580d582ba0bfc1f2818f0c2a027c0cb401b80ea038c0748075042a006c0a58eb318ae061a00dc07700d602cc20680e900ea071410a825d01aa006c12d86d081ab03a406a84a5038a01d40358061042a0c7417f809f0c15035605981c500ea01dc074825d042a05d40a2826503de01ac68882730f4e20bc06a884484e702cc0e2807500ee03a412e821502ea09940f7806b00c2344418c82af0f4e20bc1d688c507c61de46c4878d0f0613b2132c5b506b2116c1c682e115c9097603a806b042a030c2dd825d02ea1d2c79c83e484bb085403a806b00c2089417f84a504b7027c0c742278eb61f843cf41c5874205b430e816d072e061e18e8186831711dc72e415f899612f20aec5cb0b8619320a4c227029104c6098881e82930894139893482631b8431741218d0e3482067c5ef094620d43be8498816702cc09580cf00ea01ac09080b5063a1f2a090c077042a02cc09580cf0cba039c29c857709460dc4070c15504c1033e059816d01d2067403a83970315006e035806107de085417f822700ea0d7c10a815902ba09cc00d86da816703b405940cd8c4a390a059c215060e031c05981f7019a033c09040b3860e08542ee8307042a0384059851900ea01ac796830d060e085409885651aee05d40fc815e81670c1c10a80b301c3052484c40b380ea01ac1838061061a099410a80b3032a030c09883570a1616fc0ba825d2166052c0e283f31a2102ce03b807500d60c34063830704ca08540708013026215940ba825b05da14a433683151ad633946958de3011202ca28cc5670d25057e2fb86fd02bd0c36074830d0a32159c03a806b07c63444157c2150da20abc2c94519861a14641f781490c39146603b807500d60c3410a84a306e21e9c3638593203219b4051805686e301d4688430d83de0c1c10a909885db0bb41b88dd10a310c1e1cb807502da0c34063807502da061e0c3818a85d70bac18346398c72340469184791a3d18e631c8e4f08f639ea31cc47f08fa39221b6c7bd0f660db22d8c66d0241099603b893f04ca16c40988359000616fc03a82150e9605d40a2832903aa182e18c8d10824304840ba44d78002187207fc0ff153d064604f819085db28d46e88a2884cb01d403b8061072e000c2dd826505d9124e0fa810709ad0c363638d1085db01d41f2418b87ca01d484a8f3b05da1b1c2e2830c830f062c0c3415f8926309c0af45b180ee17f4001459b954a2aa44e7905914dd111604685f500e60a146b686ab05de1ae40f8831f088916663ca8500800f02340038d6c8af3094480c43f1811a35b41f881fa8aab05c403e45018f3601120ddc1bb0ce10c960008500841b07dc192411182220832281c0010a05086e10d888e8aa309bc13341bb845606ea2a7c21b0a3d15261c381a111c227221c2c60b070913d632385b481bf0e1c06f8136892f36bc24b44d7813e201a19fc449067d121e3f0848687db1e9c3d7436b8f4e0daa173c66f05cd0cae1ca86b4847b08a41954163845208f2077c38f02c50076077801c859701b416543b98b62429213cc7c504f10ed611384f4872318e41da422b8456213a1bfc3e90e79057e43c854f0fca057a190c321078d0d16223852282cb0e440b2421b83de07dc37c4045808a01ec2fa40ff8aa227ea022c5f508a201145f487930d260bd410d87e10cc6126c2aa83ed0bf60ce42cd8239068a2b1c34b87370fde1e847a285790b4a1ba41c381370a92040407f864107720fbc1bf8720877302fc1dc8627015e0b4a1f6c69304360bd45f480450fc215543c983ed006e112426b87050b3204dc14281011e621aae04684bb1ad9135e33187e1090e15d447481250f7a14140f3852309ad0fb634987f1043712a410d85fb158e1dba10dc4a9008a2fa434987930d56086c1f680690e721eea2a6c66b0a9a3f5a39cc03704820a14133822306aa03740ff8f750d611aae254804517d21e4c09183ed00d21cfc3dd82850ed60d521f6c2f506d635b2160c51b03e9011602285f484ff3d9c17940458eea01142fd827f0efa2b1c16040458d261f243f08775072a2fa43c982f506b61e8c2fc8691158e1cdc3558f87008a0fb430b855303de1ce438e47a386b61a4c3e4866306121e8a3e4c7750f8f12a414287bba03235b23bbc08d05811dd61ae877517d20bd4349835d0bf61a5c1ab82390eee1f8424386631f0e1e8e21588228a932c042a483d114f91dde1ae85fb158e12a43b7cf671ad919ee75c8d6c8aab17e47c4855486ff09441bf81f71061198e3f0856b0cf50b7e16f82aa85cf0b9c5c046078cc6181c4e446c18f6a1b022abc149058b0b142ab44c187020dfc3da84c08ed70ca406a82668e9f182c1bf4741877202b43074525995634742728d14808b004402285248e73110c28f40579d36104402b47378fc2) (ReplayFast.packedGroup 6 0x1db41aa8bf504f6064413f400f8bee17bc2da808b01421a4c3f085011e9601f40458d6d01421a4c2fb85ef0b6a022c280849b016e02fc00785f90b7a118c200400f8892028424d86930fc217dc2f785b5011614042d381e51026237c0f581e903ce011405b85fb0b7e16ec007875d011a0acc80b871c801f126c349881314ea007c007818d0f0e1f847a583cd0a92315c13840a18142022c34984a90bee17bc2da804507ba03bc354841081df12343ff40b9849207d2050cd6d011717e42fb80790116200c05083410a1e004c53c84eb14f9028634985fb0bde008c1478241044617dc2da808b1006018c036807901d203c42e185bf0b7a16ec1ee87910e1203d405082670e3a0ffc3ff80b90a361872050c24104460df41e981788117008c031806d01d203c4076801b016e17e42fd85f70bde16fc2dd808b0e0a0a3c0a6835517ea0ef43b5837706f2187405086930a8a03fa045c69300460a14195806300f203a407880ed003602dc2fc85fb0bee16fc2a285c101de3dec153854d05560cbc08385e70926022c25180d30a3603fe2e98400811703c404540ef8002004c365832b071203bc07f87d10fc201dc132829302bd03fe2e789f90a8a0e2400d85a703f609cc2cd875900ee099408980ff02a103be2a286cb065601b400d878f0f0a0f2c392835b03fe04dc2ba80ee816f1a4c0bb85c30312066c05b817704220f840e6419b81da05da05bc17701da17dc0bb801b0d261fc40cd882100021e143c78803042217ec2e181230266151436a880f033e04e413a827b00f2008425182cd0026034c2d681a506aa0e241ba80b70b361f7413241a586f61c920cdc1770b86062600d813d00f905de0bb844503c505e63e285eb093105de34985f70bde16d43f884ad07c201120afc1cf033627e20a9c5b30c121b8a02fc5fb00be1df425d405f80be08e42fa405f8bf62b1c02f414f8bf61e9c770803f0d26053c122866b012e1d6c1ee81530b8202f20a9c25304aa0c842eb414f807e17ec1ff8c310efa097a010c4b10041033e035811500ed0296388900c805b13d403e40298e22180a011c01b00f9002600d807d00f201b40168643081e006c03e802d0c8618fc004828d00f2128c011848f00523a9433480a5062500a600480790946008c00d807d050e4064076828b0ff2099427e801b00fa0a1c004807909464064076802305161fe401686430c7e188c53c807714c22a1434e8dad0d762334341888b1512110429d83dd217211f423c83cf0349008e011801b00fa002403c84a301da0a2c3118029147a0234132807714f2034c105841504862a12014c6930052002403c80e9005a1f7c5de80cf0552154a052c6430ba100a600d807d005a190c2e88693001201e425187cd01a61ea4074802301da07cc052801b00fa30e40fc802d05960cb4014815f0afe05e42d44029805a03b400d807d00c6208408282468047006c03e80ed005a190c31f828d0452008c61c90e7005208f433588790f9a0c4a014c5db0c9e2d62011c08d003601f40368063050e00b431f8643001201e42518029045203c4076828d02a6087c3d482a9049e053c47f8177027a0ee42a0802301ca15f20bbc3fb0b0606247e14029805233640a9c22901a6087c05186751ea2152c48680270dc61d7c1938176829f21e411e414d818e0d741aa81030c5505060358077022a047205bc2651fa201da016c01b00f20024009808d00fa0a1c251901901e203b44d58bbd089e26cc146862304ca01dc05b820b009a150c2ce88cd111605043138a79029a0b44220862b005a034a0a0c20b0a861674466880d105a417c09c86208013006c03e8287051601b4146807901da113c00489ab177a004c0a0804d809a412a0a0c9ab177a127c2d183f9003626ac5de80b70432189c0a683fd01ee118c2c085690ada1a642f88137090902de1f78c390c4e02da004c009003601f43218ac7093e237c22780ed07f900263f1801b00fa190c31f849f1ae203b4146828700da01e447380f5002600240a089430435050624f88e712860e1404440098fc621c411f84b10012022653d8a7914c229ac34f8a7e8013223c0a781530e1e0024842404d809a2e4c722402d805a005c007807d08a2006c040404d88f611e468d402d906a0264051801701120c2c014804d005a11f472a826900260a2c1438d951b7a050411940298c26111c014404d814602641858d1b04d202246828287009a1834663430b9ba611f4668404d802611f432d804d198d0c1e1428554860315a425f873b0b4e1ef420d40198bae0dcc5f240118022006404042fb86562fa4451844505db1eec25342db885e148a15fc26105f611a2157c3a10be909de05f81e383c612b212ec7b508ad067e10881cd024604cc12e419b8336067c408419b9a5e33c40cd8e2081df004c132811d0aba09dc009826500ee082c2cf80ef119909de0c087dd155103be54380ef14d509ce1ca835b0a1e1b7c035426580262a0a045c8e90d32022c0354225935a103a10acb1b07ae284202ec05d02ad071600f831f18f9062e73a818b1a31061e00d89f082bb12843f540ff8aba03fa0a4c50f0ee6195c2a3411d802627e2059c3d5151101de009801b1395013616d804d0b5d01d63ce8f5507e901ae0098a7c8037006c03a822304820f92030c11d02e9006e03a80610036)))) (q (q (q (ReplayFast.packedGroup 6 0x16245908ad7117e2cd429689ed0c2231340ec8887110620cc75887f7096a2eb20ecc38f03b207840ce823083672ccc3418b30833f11dc0c24175830a05fc0ba40499876012423b8c5e82eb05d426c9002833b163c2c683ea82ff04c40bf8c8c830b04c4646417f889a05d623e8c3a82e72e9c5dc8049175905b623e8c8c829b2f5c0488c3482631da461d8131029a11c45af414d98be19a40078690829716dc21241478fc61d9a098c0ed026105162c78589094212740098a908263099c34980e381c61dbc5b240e3802602fc2c5858903f1036e21e842481af249c140802280c31ab42f6405588a212b2013c3db1e49005e0f9801b041e005c01383a100aa0e941cb806102e215b42bb80db0fe2035c0d98343061a0b5c071814b0499035e26f8011043a149c0e380d705220b5a06bc36911463f3c0a64061804e05b40b8820f003606740cf903e80ab00d40d8830c804f009c00d84a6804f005c00d856d044a03846b6401780360bd402a8027001a005c1734027841e006c253805500c20bd406b817503da051401a8027024f025c1b940d780360bd4093816b05950186107801b05ea07dc02780d700c10156107801b02e201540f8804f049e072202ac16d02e2083c00d84a7045e036c3f8817302fe061402a848d1d160d7c84685bd0b9a26ac18c870104c604ac09887ab0c7104ae00d82f500e2019c165405582da083c2d387b70036129c24c805500e2038a06dc20f0036400c01d812b0fe6051c25387b702da0154157806701b60b0424c42af841e400c2bb812b0076006c0a382f5049e1d4a02ac01b05ea125402a82ca825704ac40e41a580360aba0a5c14b0a3e148c38981a4844b04a433e414780360bd410785770fe604ac32e85390f661edc0ba8035028e05142d8872f0906219422684a7044a0b221bac26f0aa2175c367867686e7023433d437184aa03aa086ca8713962a142e48a6a800300040864237800208da0a4c001029105ce000817286db00041e041e38002078a11fc001047d08ae000822a8173000405c419b8002066a0cfc001033d00660008018832f00040cb40df8002037a1afc0010c0d0a36000828c86b70004391433f80021c92197c0010c410cb6000877285170004145421f8002087a193c00106d90c8600083a8863f0004407431d8002177a18cc0010c91077600081dc85ff000417f401d8002007207dc00101f50af600082bc862b00042ca431380021642186c00109c10c2e00084a48607000420b427b800209ea179c00106050bc681b84bf0e990b9e09487ca816313a405842d193a218b44e740eb91760fb2059c0eb016627e200ac0150045080e1018da4801700043f1800b05290b3e37586fb0bad0b3600085e905fd0b2e000820f0fa50b06000803b089a435c82484df09c216f42fe84690a6a10d2159c35b043a0d5a058c4e71a950106000804101610ac60a08d28854f2c0431889dc840b081421f89c2851318b4235423788421d1a0a4c1bd013214bc862810d023217340a442238e320bc42748e72843b0a2403e801b051217d20fec0230be9020603c808083b7076c46588170ab501263a28412805f397423b8d191cba11bc721802f026a351a017c223002642d473b802f1cca13c4824402f854e39740fe84e508b21adc07c802f043a0fdc46882371052181445287e70972012428884231ca6110c21b42239cba11cc7374135a09203b411181348557300413487aa854f39742378e430872364a09ac44d026a30220fec5e30d6e13942d588ad114a20cc47686a111a1061e0c3801b13a503960728022802b000400a41c5818e071200fc1fd003d0a662ea855685270004353428b8f660a2a100c001040109d63f08274851b04a4233424d89b20932145c7bf0ce509fe06383c684ef19844e542758eb210a2139c7e30e8e0e2c1584205840608144c7427180120622133c00f158d098e26c880a849f0f6401a83a1010109261ae812d2055091e1ac81d521610436862852f0b9a046426a8c3f0219090e0768276847f026417a8035092e08ac336877280bf0a0402f8d6c846700d46c7422b87b2302402780510ee50366772822b0fad00f605f8d6d000206ac0da812306720d2c17a803d0dba036414c808d04bd036631b80d913421ae2111c0010d65086e507840b132507fe146807c83f7026419f41f98fe2098a0fac2590ce107ce03d801b0be9007e04d801e83d7055420841e3858207ea054c6270151077e10189ca839b0fa453541c58eca3c9a0d2c01b002213520cfc1f7006a1fa20cdc7710a6602fa0c8c6670d290636142807c8313006c0774179850e014c01a808082ef17843e189a281071c4416740818102006c04141518e2a0bba0a6c3e505e5041e6f48eb51bfd040e06387df0c7e190c34740ff8f6a077a07ac79d01161d5c3aa873081df0a3c03e408b90561e7200fc8e505ce07ea007c08b05f6007c007808b0bf617dc2f785c30b7e16ec147805301de200c253835506ba040c01b80270e5a001c3b540ef8bde17ec00f828f00a603bc007808b01ea00dc03f816f0a2503d600f800f011617ec2fb85ef0b7e0d646b681d30d2609c425381c51ecd03be007808b095902de2c28355063e0f0c35840a18026057a00fc6930116003c00884df010a17dc05b85fb0b8616fc25684a70fc2085c34c85a71006) (ReplayFast.packedGroup 6 0x2f206ec4a10d261f843ca80bd8b4e099c05e40db842a2a1a06cc5ef0a1a128456380d9094202ec32381fc81b3169c05ec1e906e502ee2cc86928173217c1f140b18f120bda055c01b05ea16ec2e281f4814f101462d4057857e015a04cc7d704b2036204bc209139502563c0878b05ed024620487ce80b3099c7cf40518a0a140c1744049869a057a01ec16f059900ae1bc828e80330124028803d00561e543cb801906a2073c0a78d6c803301640488019007a0dca048c05900a200ac3cb8795007a07dc14981ca80b300f4028802b0f2a1e5c743805906e5017614780530aa10166028802b0f2e1e540e7833d005601442fb87970efe1e2401e82f5083e153402c82f70dd61b3a02cc66b0bee1f1435f837104790066028802b0bee1e2401e82f51fe60914335841f0d8a08f400c8255186500ae02886fd0055000600087b0807f000446c402b8056023401e83e11fda00fc1ca900d1ad900fe02c80510de6004c02e83e1005600f43138095007e0d240e580910d5e35b2048c285007f0144379801300b2189c04a809100ba00ac1f086eb007a025c01f80ba812f189c04b81330175025e1a98c310651025604880510056107c19881068123017402886fb1d01017601583e11fda014437d86f300b2073c747801306920cf409983830c4e3e1c2f2402b807a00ac02e8d6d01220ff202ec2ad00a100ae01e80510f02016404685730f1630c40158d6d036206f406e82610af20cb40f1805c8057014437d803d18621dc4046878b0f020bdc192857300b20bd476f87fb07be042c33b83750d8203ac015405987c202ac094805900a21e6408d81c70255016601a803d017a024c5a9837280a30164028405b8fbe03d202cc05b00920f84483861900b208ec0a78e87012d016602c804900b60f8430c85cf201a241c055803d05ea0d741aa86dd02463dd4177810f04a614c4022891280b71fc401e8d7507c215ec02482f51e42016c11c8ec5012a21a4177825504a60944377839101320acc85888228133012401e83e11e42016c11d82f50fe235d404a886905de095434b825104a63ae42b981b906720d6c298828d054607742eb825d0952145c130405b8fe200f46ba83e10af615cc02c804905ea0d7427d805b0dba06e40d681290f6a404c63d84a90346165a02dc35d06aa1b74099835b06060bbc75c805b04a202da04bcac71d71025601f8c31029e0b5415d825b1d7102462b98bff1ece186a02cc049007a1fc43e34051807a35b2027c051205501262fa803d81da00f402481ad0fe2135c09c85430226099403b820b0d010126108801b00fa018c1f084d2807b084400d807d00da018c1f0844a80631c6411180b11a8900ae0ab819a8003000407e401182fa0162000c1350002313422481fb18be11bc1218c8c8003000409a8149002200ac6438b8b01da036c01e8887176620cc1a48aa1180900060a48011009204d46378c8701b600c444084d909d2224c000809114ee2f72008c02b009e00442f8877d17d20c9c29f8bf680230044646404f8022323409a82670d2605140714011809231bc01586c300120bd433c85f1082a04d4228809700222ff424b8b4718123cbc13c8ff6802304d420a800900561b0c228804f012a2f9c08480110832083c14b409588a2002409a80990126025415e89128133297409a404f85ea00d47998201020a3eec0d581b50196013c05c4097826a11440bc802b09e6026409a80a7178a06744408893012e2972000c1351902000462f41499876029e01585fd009204d474084f718dd01260158427187604d405384d909c6136c5c58c81038201241f340a7829212dc053802b17160cf45f84149914e21440ce80db026a2f24643845102f104d60158135190203f423d8b5e826b15c407e816d16bd04c618087b50f660bc207ecc3b084e00aa053c6bd01fa10ca018c43d029618d2015c02b16be00c45c28031209200c409880a709e23234640847318be03e60768232814f029c2848c6f014e00c4226843901da435c11585d902b22e2c5d980f90555029e09a8031806230ec0c2809988f23202018c0311875025e04c80970299012600d83aa80630124018843b014e04c4646846f18bd029e076822b092e08fc00b8491094500c60988c8d009203b417a8035192612bc5c58031080e11bc6378c5f0292125a024cb5f0057061423e818500560124640847f0309011e27c881c805730ec0cf8175030a05fc649802b18b212d4456883308fe3194025893f17062d6c5d3402b9876067c0ba818502fe324c02381730056400c05381d908fe32042c685890ade06ca0ecc93f18de147c28e81e103de1ef429e804b1715029e02380a7209e1ed418040a7826209d40c2858f0b1a029c5928689151d029e2c6849f014e07644e08683137d07662c680ad143a1a0c50d40a78ada084c3668c2e8057162c2c6802b165e1a1c54d402b808e163c2c581d90056029c29689e8814f162c02381d908fe24fc053849f03da012c28f852d03de27ac4c88633015a27120f6c58b18e642345dc84b513de264445683050f5900ae637893f0d6e12d445688330a3e14740f387b50e2e169c02581e116da2df401582350fee06745bb826914462dba0f0c4b5115a20cc5ad8bb282e724fc443888310663ac425a847f02e631cc5ad804b170d07661db893f0b16)) (q (ReplayFast.packedGroup 6 0x3bc06080dd01ce04f42bb84a30fca1a9406480110c3e2dcc0f188e50622175a064c6ed004600241a18b750dfe1a9400d834d01de01b407480f10192034c13085d708be0ed2060c00906860d340118b75066e1bb437f80c10262168c064812d0bad0326004834300360d3407780230dee0322098c0090686006c1a680ef00460cdc37686f70dfe04c4064c259019104c6004802316ea175c3f2812c818300241a1801b069a03bc0118b75069e0cdc37686ff0006018c03680e901e204c477282590bae141c060831882630d0c37b800301da01e4004801b0bca20043dc86390c5a02c2096c02300122dd4031806d07c60e9c171876309ae0a84152868500b904ae1b38692823f07f41d081fe81830304263846081eb006c31382b081c7189c34387b881b30124002408184aa4062024c04905f61a4c3f0849f0586038c0fe80810bee01b413386930cc6047c2a2839507461f842e185bb1dee2e541b380f501b1038e32a869281031a4c3f082fb05ba1df4348866905f6127c0fe807901c6031c5f481910d261f8417b8ac70f26121c331806d1dee020407ac21901d203b418e854e81c71a4c3cd836705f50156228808d0012129c004805501ea1eea02ac05502562054071412b8b0e0e7c4ca4129854e006c4264127822600ba07bc4d903421372054c0f70151047e03c84448237347423e8e4682271ab4087c013150902d61c7820281271c4437b8399210900560638093016a0052049c123018e06ac0da827b0126049a085c3530d8a0db2084c30f000901560048054820f1c3411b40df84d207f206cc1970d2502de37480de8043008417b408b8fbe022a054c5ad08c902762ac816903b61672043c69301b200646b68037011a021c12f8bfd024a07f43bb82511ece0dcc0838013013a311c17d87050de61e5405440879ada07f404680370cd61a443c98bbd0df60dac17d8087016d041e6b681fd011a00dc063811f0d92097c35c8253025a027c18540d99ada023401b85fb01b2047c563825e81b317ec56380d9043a001206cc52b002608741a88d6d0eee402c14185b50c4d02b605682d281a31f8c435404f82d6013a058c013150d02ae3e381fc801703f4005801901a20234125801b03fa10ec055821901b21954036818d20060efc37980b081b302340fe801b0abe004c313824b031a0012064c013018502ae005801901560234125824103fa157c00d8009031a03244eb80130c4e016409f81671012216c8358aa911222a9a061c6270009016600989ca8017006c046824b031a07f4005801300b2157c4aa800480b3002c046824b03fa157c02c801b0026002403c818d139a0b4431381871c09002e00d80131396006c046824b031a002c0048bc6801702ac09f81fd011a092c12a82531f3e03442af87a70026030c08983a301b2084414685310e1e0a8c004800b0dea24143e880f3150503660fe80d1018601ac055813f00361e9c00989f9070e041410c80d8820b0ec431540c3818603f6009807914f1030e03580ab027e07f4046824b04aa3e7c02c801b0f4e004c21d80c300c2063407e89f9042204f407681c9200603b440d816307f903f600980d982f62a0a061c43b200607f41d1806b080a07f4046824b04aa3e7c02c80130162087c0668a84816301ac3f18219011a03440a382f3052102be0098a6a8157004c04681fd0abe29aa047c7d9150902260098a888107237c33a832e800717f400140818d960cac38e400380f2000a01fc8a1007d018601c8f4d00a60a04040405f8efe02c2024c2fb0656004c1c480491505010e05680af13f1007600e80430bde2b1c14387768087001402189d70c75010e00e879b0f2a010c03085ef0bf6020c022805e80c30074030869080bf244c06380ef04ae0922021c0430156007402f808917ee074c6b640898f1e1e143ca82b50961017e05585fb003a031c3c7805f03760186335900b1ad9017e2fd86650531010e00e879b0f2a01143238082803b01e43c787850f2a00742da82b50ece188c25880590026010c24f80888087006c00c80c90cf22a0c54282210d3a298200ec01b000a18ec03c805f0aea3eac3c787950f36198c03086690dca16f400d801904ce115400e8705006e0d7200ec2670036031c00e835707ce010c14e874e803b1c6c19c837b0636116c00e8a7d07a2060a02fc0610cd201e43c786e50cca1714002805f0e36430c2594061800a1e6c3ca86910bde17ec18f805f06aa0de40c4405f803618ea024c01b14d6272c0478a84800b001486b800500920a746b48de9098637f402f8dff00c237c4224813b1dd9017e0028de900be03646fd846d01f9017e1218ce11bd2001434886691e21012602482711ad2369c13581fd051e113c0828de88093001401c80c3020e017c0838769011a004c60c8dfd00f203b41258267056e298c53382e10c5a29a415485b506420d4402441079bfe19fc6f48107007203b46c78eec820f001486b83f8820b0d944148ea71ada369c16c901916ce35c46f840fd85721a4207ac28700f9024604888e903ce10b425082f50aea1f8405e86fd03860d2c3e78f55068a212a048c8e903ce10b437e84a105ea15d43f080bd01220c22075c5690261038e0048d6c81bb08443a940d980f202f42b880bb05f601542da40bd8942111406c80dd0b6a128434987e10176) (ReplayFast.packedGroup 6 0x123c266856b0041015e36585b4802b005401d403f807e122a012c21702e200dc012830b031e023c036402583fa05c403681f1004a027c7b3803c802f2a144fc811500be27e408a856301b60e240418057034e2a0c40c880d1e1629fc00b8a8702ca02d43228a26802f1f8401a86f3002e1c3c5e98a7900ce032202fc03b0092020c02f8cf5068232b203cc0a50de61f7c47485670aea0c240f2834107f6041c3a18767056a01bc385805100da190c03c401b812615d405283dd0de60c24284844f127e42c45e9801b1ea9005e0fe8013017210ec05286f304ca0234087803d013a02bc1ee83a3028e29fc00b883f14f502e60528013217202941e781110fba043a045c6f30fbe1e74033808a814b1bcc052804901fe07f40818bd2814b01544eb409d873a0292014c39d00510076024801c810f01243b640598006016203fc027017a14da038c10d0069015e103809c808b3a6c02b4007800e07f200bc1550ffd000e0fe83a100e207f401e808d02a2094c0f987151d72000c022825500fe021c1b580bb06b20d740ea80b9041e005c3f2833e817701fc05881fd007a021c1b5808d0e2a3ae40a8825303e6000c03880c10da611ac0098a85015e09943168707017503060228715002e085c012829f07c6042a05dc2c7006901c60f9846b03fa00f4046815104aa1c5475c807f010e0dac009801913f22a1405880af0c5a1c1c03886d301ce1bf4151806b004a3d6c132407183e607f401e8087008a02340a882530e2a3ae4001807106d60d6412381d50516419c017806d0cfa038203fc1fd011a00f404381f3005e031c12a85b50e2a01fc75c82a30049021e04381930d9200f2043c1fd007a023414382ee808b01ec0274031817a009e349801900761da4013802f0176003c1728690804f07f4013802f009213d43788692804f01ac0fe802f0092021c27a807300f601140028769017607f4009803101ee06fc0db8027018200f41288626810f021c2b88693005e07f403d8013003227e4132856100b1021e1a780868133012406390d10092031c04c8b72818f013c14740638e1e018a015c0190075000e001802a804b031c01240e7818e0b3a055c0030155021e001808681cb000c3bb40bb800602ea03ac0c700e90376001837280b7031c02d40db8006081206bc0c70a610106001804081a7000c81540cf818e054a065c0c70f9d001e00180068193000c1f840c180061aaa05bc003016d02fe06382c4808b000c02240a980061062051c0030e81023e063872c810b031c146408380061802040c0030b7101fe06386f480f3031c3944077818e1bba033c0c70c79018e06380ca80c3000c393405d8006244a01dc003017d00d6001899e8043000c254400d80aa1bdc00686cb1d950036031800d000602143f184191226013c0368035110a0084030818d04e60a540f540218922056c01084b101f6020c75c805c806b01b4031803b006a00dc00680030832021410985a503ce07943f18067091a13fc47f80490e8d019e17a888f17ce019c1d1860901020f14130406d8006129a033c48104360e6c08a843080c70154001807f00a6021402780618d960a3a027c00301ae0bb201ec0031ad900be00184ac80570bd4027803700790096038821700ce0bfa011c9c3066627ca00dc0490ef5002e1d18bc68013023c54340038006002400584c90045004600285f302121cac08d400b804601e400d80110026002c542802b004a1a4c00e846b00ee02c43168a610d3a1aec0958264804b0044012402b8092009607e8013150a002445780b08023004400980c700c201e4008801b003227e40ef8a8500560ffc33c800301da00245438a7914e6023c316802f08a6009424f8a830aba168446688c9111622f420e84410ca601ac2018a810ade18e2012c4a304ea0092030c02b0046075c30b402594c22a0453d802514e5004633c802b01da004421c8a3d19dd017e3418088802303b4004867900260044542402b81da01e4133802b00be24fc1fe405f8056002401180030992099c07680791d2602a40c5402b8452000c01180e901e201e400d80a305be3c8c082818d01ae0752008c6ad0be5000e011806300da03b40788009005601241a183490026112c54280030dfa017a001c02300da00ac1a480f101da018c1a1844b0092004c001801100c100ae03c800900560304001801100262a1453e862914f101864fc80ed00c10306015802301da03c400c806d01d2006c37e83bf00f23f5400989f900c3033c39a405f82821452015c02300c601b407480f10012099c34985450f2e1e240e2805f00c20cec015833e80c303c43498019004601b4074801b0dfa0efc13385f7018200245ba80ed0ef60184255801301e9030637986930dee01ac03c846b0de602240098a85000613ba008c0030dfe1bdc008873301da01e40048639002602a654282890161004600880e501da01e437b800300120304069849f019202cc02683fd0ad202a2069c079018e008c07680090036034c05980db0d46197c13b81d7030223bc26b811d0272066407940d380f20024064c47508d5030600880e500f2000c011806301da030424f815d171e1714075846307f90306251848d01821d8405982ea8183160c47f40118dda1bdc37f802300c601b407680e901e201e4004801b06860cdc1a6834f16ea))) (q (q (ReplayFast.packedGroup 5 0x1d2c33e800100aa021c1ae865101aa275c1ee83150252018402f882c808f001c00785a5008a41242b58047009a0a4400d404d88563b94189820d099d011e003800f008a41242b5801b0522001421582b30f36045c03e80e3028e050c2674045800e412400780670f2a00463f8803b07f90006000804e801f1fc401d8011009a003c00887a50df6001c4bf8b7f0141007e00387f113f229f405380348037001c035400f801e00463f085a703d2099c06e400f801e1f847a5818d001e0d0c3f08f5517c6011c00f80e4801f3d3c00390490036001400780070fc21fc402880450fae004419b84c08023004403540518de6016c0fe401b800a003c00387f1069e0cd47aa838105f20112007c0070fc21fc4007801b1e96022c0028045807604a430787b90c4e028c2b181208037003c022806300a2161c00d805c80c7001c8548005001e1bcc235800702521f843f88f4b0c1e028c01d8cfe808b003c02287830fc209b2022c7e10f3a1d5c13a800f008a01b202ec7e10c96032a028c0072005003e0fe82510079001e37e85750fc2003c3ce8755098a001c04882e9089e110c2048075019607f400dc2550079001e0fe8575001e001c1ca87a50682006c2b3803e808f0bbc01e403f802600e60388a78800f01b43f085750fe2003c2d381e903ce1e743aa875b0eae2f8c7aa84c50ace01f401f803900a216ec003893f00da018c02385212186126402e846880c71f042844051927e02fc20781d109a100e63f08575001e2f8c7aa84c50c9600e4065403f80da00ec22780510a46123447f400f8092003c01885b5089e01e2007cbe90ace15d43f085a70062099c037800f03d201b45fb8f670d221df404c81a88073169c02881e705b500463ce827d0645000600885ff068e10e401c80310876065460c833b069a0a7403d806900262a14049809d016202943738f17091200f40728059011209fc057800520320fb43ea803f006a29ec062809b14e6025c34d875100022fb420a806314fe0dfc6d883af1b4500060e68899113e23240008e1b0e0616cc541403f813e004c54280a50dce3c5c244803d14d62a2413f81cd20320fb41b187d514e629ec06287510d3600fa04fc2690c1a2d9c41c8ea710c6236c002839306c237740898f1f1bb502760098a8505fa00d2049c71f0022065403d8c19068e0252008c0310022024a04ac08f0009004610e8c190872042400880f9024d024e10e8c190b6a02c2047c0130c4e0dac01e406780ce023c010849105be0372047c56b121a023a033c78b0f0209bc02f83250f321e5404a868b1ea21bf4073801900ce15ac047c11901b9019e22e802080bf) (ReplayFast.packedGroup 4 0x7601087ff0079006e5428011007604dc080803515120f240218683016633d200cc13703420e1c05b81010b4a0192006c00d034a003402481fd050a0064039844d0156039424d891110d90066006801780261b2c1958038801b00342268003001a10ec06f8055000a00c402c80130892005c14d8033150a07f428a811513f2006404780890e3e1a0c72a812f1ce9005e0098e431a6a38bc0668176801b000c02a822d005e07f4009800d007a0dac061400d81de014c05487e3001a0d741ac8017035e0eec7b3806c802f0d643a487e301a20c52004c08d0d7200f2003c1fd000e27e41b58009016202240358059015e1b640b04011804e006c349400f80020a3a003c00f002e001c226804a800f07f400b800700f60092003c011001e001c2b580170766004c3f8838708ca126c00f846a8023004400dc017001e15ac2d280070fe201243cd803101b21e5403f80a5004a12bc00e88fb0b8e0204011804d0159005e022800f002e00ac08f806700921fc40098083024e346a00bc04500921fc43f08007001e16942b580470036005c15982270856096c02085250026020a00bc3cf0026000c00b404197d601041b78314808f006c0018045001e15ac00387f1052210ac15983cf0026005e00b8058808b003c2d280070fc201148248047031e)) (q (ReplayFast.packedGroup 2 0xcac01f4007801a015401b800f060e1b2c00b801b000e048c00440078022005400980ab0936001c00c401b801a003c1838037024a002200bc017001f01540fe8005011e00340fe8055001e014c0698011002600dc5e389d7005a3b2c78b834f067a006c06b80770792112400e80cf052a00a410983170109) (q (ReplayFast.packedGroup 1 0x2a140008008800b0014009808f0016132453c802f052a00348548001000e2102006c1550079002641b8007800600340fe8007089a01547548057012a) (ReplayFast.packedGroup 0 0xfe80030002047c000821d0092004c0048a848003015400280310026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28633 : (runProg 6 (evenMask 217) (s28633,get4 s28633 0) p28633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h86 h88 h90 h96 h102 h104 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28633 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R (R Z5116 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6473 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z7681 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u68 Z190 68),Z3645,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6675 u44 44) u108 108),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u38 Z2765 38)⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1195 24),(R (R Z5736 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2181,Z6998,Z2181,Z2181⟩,Z3012⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1389,Z6138,Z1389,Z1389⟩,⟨Z2397,Z7254,Z2397,Z2397⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,Z6520,Z1783,Z1783⟩,⟨Z2645,(R (R Z7723 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3686,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1064,(R (R Z5409 u86 86) u120 120),Z1064,Z1064⟩,⟨(R u104 Z2074 104),Z6711,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u127 Z2846 127)⟩,⟨⟨Z489,Z4022,Z489,Z489⟩,⟨(R u90 Z1268 90),Z5779,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2238 u108 108),Z7032,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3073⟩,⟨⟨Z693,(R Z4789 u86 86),Z693,Z693⟩,⟨(R u90 Z1434 90),Z6196,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7305,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R Z5260 u32 32) u96 96),Z917,Z917⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),Z6558,(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨Z2687,(R (R Z7759 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3737,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1085,(R (R Z5462 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2112,Z6915,Z2112,Z2112⟩,(R u113 Z2943 113)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4269 u32 32) u86 86) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1326 90),(R (R Z5935 u44 44) u108 108),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2347,Z7159,Z2347,Z2347⟩,Z3119⟩,⟨⟨Z715,Z4893,Z715,Z715⟩,⟨Z1490,Z6230,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3579,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z965,(R (R (R Z5316 u32 32) u86 86) u96 96),Z965,Z965⟩,⟨Z1917,(R (R Z6612 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u49 Z2718 49),Z7813,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z353,Z3811,Z353,Z353⟩,⟨Z1155,(R (R Z5662 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2144,(R (R Z6977 u44 44) u108 108),Z2144,Z2144⟩,(R Z2991 u26 26)⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4472 u32 32) u96 96),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1343,(R (R Z6084 u44 44) u108 108),Z1343,Z1343⟩,⟨(R u38 Z2365 38),(R (R Z7197 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z737 15),(R (R Z5008 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u90 Z1545 90),Z6338,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2545 49),(R (R Z7638 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R (R Z5141 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1752,Z6478,Z1752,Z1752⟩,⟨(R u49 Z2598 49),Z7688,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z194,Z3652,Z194,Z194⟩,⟨(R u68 Z1010 68),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2001 u40 40),(R (R Z6680 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u38 Z2773 38)⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1205 24),(R (R Z5742 u32 32) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2185 u108 108),Z7007,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z657 79),Z4622,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1394,(R (R Z6150 u44 44) u108 108),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7263,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3214⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5198 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,Z6527,Z1791,Z1791⟩,⟨Z2658,Z7728,Z2658,Z2658⟩⟩,⟨⟨Z259,Z3703,Z259,Z259⟩,⟨(R Z1071 u86 86),(R (R Z5415 u86 86) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6890,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,(R u127 Z2852 127)⟩,⟨⟨(R u90 Z497 90),(R (R Z4078 u32 32) u96 96),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1287,Z5843,Z1287,Z1287⟩,⟨Z2315,(R (R Z7113 u44 44) u108 108),Z2315,Z2315⟩,Z3084⟩,⟨⟨Z697,(R (R Z4827 u32 32) u96 96),Z697,Z697⟩,⟨(R Z1445 u96 96),Z6204,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2509 49),Z7340,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨Z937,(R (R (R Z5265 u32 32) u96 96) u120 120),Z937,Z937⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6568,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z2694 u120 120),Z7763,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u15 Z317 15),Z3758,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u24 Z1089 24),(R (R Z5598 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2121,Z6929,Z2121,Z2121⟩,(R u113 Z2953 113)⟩,⟨⟨(R u79 Z544 79),(R Z4282 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1330 90),Z6036,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2352,(R (R Z7165 u44 44) u108 108),Z2352,Z2352⟩,(R Z3123 u108 108)⟩,⟨⟨Z719,(R (R Z4926 u32 32) u96 96),Z719,Z719⟩,⟨Z1496,(R (R Z6275 u44 44) u108 108),Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z7441,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3595,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z970,(R Z5325 u86 86),Z970,Z970⟩,⟨(R Z1922 u102 102),Z6624,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z7836 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),Z3830,(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨(R Z1176 u88 88),(R (R Z5712 u32 32) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,Z6981,Z2154,Z2154⟩,Z2997⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4516 u32 32) u96 96),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1366,Z6098,Z1366,Z1366⟩,⟨Z2375,(R (R Z7233 u44 44) u108 108),Z2375,Z2375⟩,Z3182⟩,⟨⟨(R u79 Z744 79),Z5031,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6410,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z7647 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R Z5146 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1762,Z6488,Z1762,Z1762⟩,⟨(R u113 Z2622 113),Z7695,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3660,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R Z5393 u86 86),Z1023,Z1023⟩,⟨(R u104 Z2007 104),(R (R Z6686 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨(R Z1256 u26 26),(R (R (R Z5747 u32 32) u96 96) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2189,Z7013,Z2189,Z2189⟩,(R u127 Z3051 127)⟩,⟨⟨Z669,Z4746,Z669,Z669⟩,⟨Z1414,Z6156,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7283 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3218⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z886 u26 26),(R Z5204 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1812,Z6534,Z1812,Z1812⟩,⟨Z2666,Z7738,Z2666,Z2666⟩⟩,⟨⟨(R u38 Z267 38),Z3710,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1077 24),(R (R Z5443 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2084,Z6902,Z2084,Z2084⟩,(R Z2880 u40 40)⟩,⟨⟨(R u90 Z501 90),Z4162,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1318 90),(R Z5857 u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2327,Z7126,Z2327,Z2327⟩,(R Z3095 u44 44)⟩,⟨⟨Z706,(R (R Z4852 u32 32) u96 96),Z706,Z706⟩,⟨Z1464,(R (R Z6214 u44 44) u108 108),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R (R Z7348 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3555,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z948,Z5285,Z948,Z948⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6588,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R Z2698 u120 120),Z7770,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3763,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1093,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1093,Z1093⟩,⟨Z2131,(R (R Z6941 u44 44) u108 108),Z2131,Z2131⟩,Z2961⟩,⟨⟨(R u79 Z555 79),(R (R Z4302 u86 86) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1334 90),Z6058,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u38 Z2357 38),Z7170,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3128 63)⟩,⟨⟨Z723,(R Z4950 u86 86),Z723,Z723⟩,⟨Z1508,Z6306,Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R (R Z7480 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3264⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3620,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u24 Z975 24),(R Z5350 u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1931 38),(R (R Z6656 u44 44) u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2743 113),(R (R Z7844 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),Z3848,(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨Z1181,(R (R Z5716 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2167,(R (R Z6987 u44 44) u108 108),Z2167,Z2167⟩,Z3003⟩,⟨⟨(R u68 Z605 68),(R (R Z4530 u32 32) u96 96),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1375,Z6108,Z1375,Z1375⟩,⟨Z2381,Z7240,Z2381,Z2381⟩,Z3195⟩,⟨⟨(R u79 Z748 79),(R Z5055 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6431 u44 44) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z7655 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z5177,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1771,Z6504,Z1771,Z1771⟩,⟨(R u113 Z2633 113),(R (R Z7707 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1045,(R Z5401 u86 86),Z1045,Z1045⟩,⟨Z2029,Z6700,Z2029,Z2029⟩,Z2806⟩,⟨⟨(R Z484 u26 26),Z3886,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1262 90),(R (R (R Z5751 u32 32) u96 96) u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2231,(R (R Z7028 u44 44) u108 108),Z2231,Z2231⟩,(R u127 Z3062 127)⟩,⟨⟨Z688,(R (R Z4773 u32 32) u96 96),Z688,Z688⟩,⟨(R u90 Z1424 90),Z6166,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z7288,Z2454,Z2454⟩,Z3222⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3503,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u90 Z904 90),(R Z5219 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1817,(R (R Z6550 u44 44) u108 108),Z1817,Z1817⟩,⟨Z2670,Z7745,Z2670,Z2670⟩⟩,⟨⟨(R Z294 u86 86),Z3721,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1081,(R (R Z5457 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2107,Z6908,Z2107,Z2107⟩,(R u49 Z2921 49)⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨(R u90 Z1322 90),(R Z5867 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2342,Z7135,Z2342,Z2342⟩,Z3101⟩,⟨⟨Z710,(R (R (R Z4856 u32 32) u96 96) u120 120),Z710,Z710⟩,⟨Z1471,Z6219,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R (R Z7372 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z952,Z5296,Z952,Z952⟩,⟨(R u38 Z1880 38),Z6607,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2706 49),Z7794,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1129,(R (R Z5656 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2136,Z6960,Z2136,Z2136⟩,Z2977⟩,⟨⟨Z565,(R (R Z4328 u32 32) u96 96),Z565,Z565⟩,⟨(R u90 Z1338 90),Z6070,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2361,Z7185,Z2361,Z2361⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z730 15),(R (R Z5002 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1525 u26 26),Z6326,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2541,Z7586,Z2541,Z2541⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3639,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u24 Z983 24),(R (R (R Z5363 u32 32) u86 86) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1941 38),Z6666,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2753,(R (R Z7848 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1188 24),(R (R Z5730 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2171,Z6992,Z2171,Z2171⟩,Z3008⟩,⟨⟨(R u15 Z621 15),(R (R Z4540 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1382,Z6130,Z1382,Z1382⟩,⟨Z2390,Z7247,Z2390,Z2390⟩,Z3200⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6450,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z5127 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R (R Z6474 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2593,Z7683,Z2593,Z2593⟩⟩,⟨⟨(R u68 Z191 68),Z3647,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1000,(R (R (R Z5369 u32 32) u86 86) u96 96),Z1000,Z1000⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z6676 u44 44) u108 108),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,(R u38 Z2767 38)⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1198 24),(R (R Z5737 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2182,Z6999,Z2182,Z2182⟩,Z3018⟩,⟨⟨(R u79 Z647 79),(R (R Z4546 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1390,Z6139,Z1390,Z1390⟩,⟨(R Z2398 u102 102),Z7255,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5193 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1785,Z6522,Z1785,Z1785⟩,⟨Z2647,(R (R Z7724 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1065,(R Z5411 u86 86),Z1065,Z1065⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z6712,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,(R u127 Z2847 127)⟩,⟨⟨(R u90 Z491 90),Z4054,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1271 90),(R Z5786 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2240 u108 108),Z7034,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3075⟩,⟨⟨Z694,(R (R Z4796 u86 86) u120 120),Z694,Z694⟩,⟨(R u90 Z1435 90),Z6198,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u104 Z2494 104),(R (R Z7327 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3227⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R (R Z5261 u32 32) u96 96),Z922,Z922⟩,⟨(R u104 Z1845 104),Z6562,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2688,(R (R Z7760 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3739,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1086,(R (R Z5463 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2113,Z6916,Z2113,Z2113⟩,(R u113 Z2946 113)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4270 u32 32) u86 86) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1327 90),Z6030,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2348,Z7162,Z2348,Z2348⟩,(R Z3120 u108 108)⟩,⟨⟨Z716,(R (R Z4910 u32 32) u96 96),Z716,Z716⟩,⟨Z1491,Z6232,Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z7432,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3585,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z966,(R Z5317 u86 86),Z966,Z966⟩,⟨(R Z1918 u102 102),Z6614,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z7833 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z3823,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1167,(R (R Z5709 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2145,Z6978,Z2145,Z2145⟩,Z2992⟩,⟨⟨(R Z588 u44 44),Z4482,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1350,Z6086,Z1350,Z1350⟩,⟨(R u38 Z2366 38),Z7200,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6342,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),Z7640,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R (R Z5142 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1759 u102 102),Z6480,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2609 49),Z7689,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u68 Z1012 68),(R (R Z5379 u86 86) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2002 u40 40),(R (R Z6682 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2775⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u24 Z1207 24) u32 32),(R (R Z5743 u32 32) u96 96),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨(R Z2186 u108 108),Z7010,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z658 79),Z4626,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1402,(R (R Z6151 u44 44) u108 108),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7266,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3215⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5200 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,Z6528,Z1796,Z1796⟩,⟨Z2661,Z7730,Z2661,Z2661⟩⟩,⟨⟨Z261,Z3704,Z261,Z261⟩,⟨(R Z1072 u86 86),(R (R Z5416 u86 86) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z6896 u44 44) u108 108),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,(R Z2855 u120 120)⟩,⟨⟨Z498,(R (R Z4080 u32 32) u96 96),Z498,Z498⟩,⟨(R u90 Z1315 90),(R Z5850 u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2318,Z7115,Z2318,Z2318⟩,Z3086⟩,⟨⟨Z702,(R (R Z4838 u32 32) u96 96),Z702,Z702⟩,⟨Z1447,Z6210,Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z7341,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z939,(R (R Z5266 u32 32) u96 96),Z939,Z939⟩,⟨(R u68 Z1854 68),(R (R Z6582 u44 44) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2695 u120 120),Z7764,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1090 24),(R (R Z5600 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2122,Z6930,Z2122,Z2122⟩,(R u113 Z2955 113)⟩,⟨⟨(R u79 Z545 79),(R Z4284 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1331 90),Z6042,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u38 Z2353 38),(R (R Z7166 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u63 Z3125 63)⟩,⟨⟨Z720,(R (R (R Z4941 u32 32) u86 86) u96 96),Z720,Z720⟩,⟨Z1497,(R (R Z6276 u44 44) u108 108),Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z7442,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3596,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u24 Z971 24),(R (R (R Z5341 u32 32) u86 86) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,Z6626,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z7839,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u68 Z390 68),Z3831,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1177 u88 88),(R (R Z5713 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,Z6982,Z2155,Z2155⟩,(R u90 Z2998 90)⟩,⟨⟨(R u68 Z593 68),(R (R Z4522 u32 32) u96 96),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1367,Z6102,Z1367,Z1367⟩,⟨Z2377,Z7235,Z2377,Z2377⟩,Z3183⟩,⟨⟨(R u79 Z745 79),Z5037,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6414,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z7648,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R (R Z5147 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1763 u102 102),Z6490,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2623 113),Z7696,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1025,(R (R Z5394 u86 86) u120 120),Z1025,Z1025⟩,⟨(R u104 Z2009 104),(R (R Z6687 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R Z1257 u26 26),(R (R Z5748 u32 32) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2212 u44 44),Z7014,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3056 127)⟩,⟨⟨Z671,(R (R Z4757 u32 32) u96 96),Z671,Z671⟩,⟨(R (R Z1416 u26 26) u32 32),Z6158,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7284 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z887,(R (R Z5205 u86 86) u120 120),Z887,Z887⟩,⟨Z1813,Z6538,Z1813,Z1813⟩,⟨Z2667,Z7739,Z2667,Z2667⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨(R u24 Z1078 24),Z5453,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2096,Z6905,Z2096,Z2096⟩,Z2912⟩,⟨⟨(R u90 Z502 90),Z4166,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1319 90),Z5859,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2329,Z7131,Z2329,Z2329⟩,(R Z3096 u44 44)⟩,⟨⟨Z707,(R (R Z4853 u32 32) u96 96),Z707,Z707⟩,⟨Z1465,(R (R Z6215 u44 44) u108 108),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z7350,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3557,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z949,Z5286,Z949,Z949⟩,⟨Z1871,Z6593,Z1871,Z1871⟩,⟨(R Z2699 u120 120),(R (R Z7788 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1094,(R (R Z5606 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2133,Z6942,Z2133,Z2133⟩,Z2965⟩,⟨⟨(R u79 Z556 79),(R (R Z4303 u86 86) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1335 90),Z6059,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2358,Z7176,Z2358,Z2358⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z726 15),(R Z4951 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1509,Z6308,Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R (R Z7481 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3632,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u24 Z977 24),(R (R (R Z5352 u32 32) u86 86) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1932 38),Z6659,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2744 113),(R (R Z7845 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3849,Z406,Z406⟩,⟨(R u24 Z1183 24),(R (R Z5725 u32 32) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2168,Z6989,Z2168,Z2168⟩,(R u90 Z3004 90)⟩,⟨⟨(R u68 Z608 68),(R (R Z4532 u32 32) u96 96),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1376,Z6110,Z1376,Z1376⟩,⟨Z2384,(R (R Z7243 u44 44) u108 108),Z2384,Z2384⟩,Z3196⟩,⟨⟨(R u79 Z749 79),(R (R Z5062 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6432 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z7662 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z810 u96 96),(R Z5180 u120 120),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1772,Z6512,Z1772,Z1772⟩,⟨(R u113 Z2634 113),Z7709,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1046,(R Z5403 u86 86),Z1046,Z1046⟩,⟨(R u104 Z2061 104),Z6702,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u63 Z2814 63)⟩,⟨⟨(R Z485 u26 26),(R (R Z4006 u32 32) u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1264 90),(R (R Z5752 u32 32) u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2235,(R (R Z7029 u44 44) u108 108),Z2235,Z2235⟩,(R u127 Z3063 127)⟩,⟨⟨Z689,(R Z4781 u120 120),Z689,Z689⟩,⟨Z1428,Z6174,Z1428,Z1428⟩,⟨(R (R Z2475 u40 40) u44 44),Z7290,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3223⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 Z905 90),(R (R Z5236 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1818,(R (R Z6551 u44 44) u108 108),Z1818,Z1818⟩,⟨Z2671,(R (R Z7754 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R Z295 u102 102),Z3724,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1082,(R (R Z5459 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2108,Z6909,Z2108,Z2108⟩,(R u49 Z2930 49)⟩,⟨⟨(R u15 Z513 15),(R (R Z4210 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1323 90),(R Z5870 u120 120),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2343,Z7136,Z2343,Z2343⟩,Z3108⟩,⟨⟨Z711,(R (R Z4857 u32 32) u96 96),Z711,Z711⟩,⟨Z1478,Z6220,Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z5310 u120 120),Z960,Z960⟩,⟨Z1897,Z6608,Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R (R Z7808 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1130 24),(R (R Z5659 u32 32) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2141,Z6971,Z2141,Z2141⟩,Z2979⟩,⟨⟨Z568,(R (R Z4426 u32 32) u96 96),Z568,Z568⟩,⟨(R u90 Z1339 90),Z6078,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u38 Z2362 38),Z7186,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5004 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u90 Z1532 90),(R (R Z6330 u44 44) u108 108),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2542 49),Z7595,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3641,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z985,(R (R (R Z5365 u32 32) u86 86) u96 96),Z985,Z985⟩,⟨(R u38 Z1942 38),Z6668,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2756 38),Z7849,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z423 1),Z3861,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 Z1189 24),(R (R Z5731 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2172,Z6993,Z2172,Z2172⟩,(R u90 Z3009 90)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4541 u32 32) u96 96) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1383,Z6134,Z1383,Z1383⟩,⟨Z2393,Z7249,Z2393,Z2393⟩,Z3201⟩,⟨⟨(R u79 Z753 79),(R Z5084 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R Z5138 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1723 38),(R (R Z6475 u44 44) u108 108),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2594,Z7685,Z2594,Z2594⟩⟩,⟨⟨(R u68 Z192 68),Z3649,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5370 u32 32) u86 86) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R (R Z6678 u44 44) u108 108),Z1977,Z1977⟩,Z2768⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1201 24),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2183 u108 108),(R (R Z7004 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z4548 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1392,Z6140,Z1392,Z1392⟩,⟨(R Z2399 u102 102),(R (R Z7260 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5195 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1786,Z6525,Z1786,Z1786⟩,⟨Z2652,(R (R Z7725 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z244,Z3697,Z244,Z244⟩,⟨Z1069,(R (R Z5412 u86 86) u120 120),Z1069,Z1069⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6886,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u127 Z2849 127)⟩,⟨⟨(R u90 Z495 90),(R Z4058 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1274,Z5827,Z1274,Z1274⟩,⟨Z2241,(R (R Z7048 u44 44) u108 108),Z2241,Z2241⟩,Z3080⟩,⟨⟨Z695,(R (R Z4802 u32 32) u96 96),Z695,Z695⟩,⟨(R u90 Z1436 90),Z6202,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2495 104),Z7332,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R (R Z5262 u32 32) u96 96),Z934,Z934⟩,⟨(R u68 Z1848 68),Z6564,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2689,(R (R Z7761 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨Z300,Z3741,Z300,Z300⟩,⟨(R u24 Z1087 24),(R (R Z5587 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2115,Z6921,Z2115,Z2115⟩,(R u113 Z2947 113)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4271 u32 32) u86 86) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1328 90),Z6032,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2349,(R (R Z7163 u44 44) u108 108),Z2349,Z2349⟩,(R Z3121 u108 108)⟩,⟨⟨Z717,Z4916,Z717,Z717⟩,⟨Z1493,Z6255,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z7434,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3589,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z967,(R Z5320 u86 86),Z967,Z967⟩,⟨(R Z1919 u102 102),Z6615,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),(R (R Z7834 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3828,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1168,(R (R Z5710 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2146,Z6979,Z2146,Z2146⟩,Z2994⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4490,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1356,Z6090,Z1356,Z1356⟩,⟨Z2367,Z7225,Z2367,Z2367⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z5010 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,Z6346,Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z7641,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R (R Z5144 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1760 u102 102),Z6482,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2610 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u68 Z1016 68),(R Z5380 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2004 104),(R (R Z6683 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1235,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1235,Z1235⟩,⟨Z2187,(R (R Z7011 u44 44) u108 108),Z2187,Z2187⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z659 79),(R Z4682 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1403,(R (R Z6152 u44 44) u108 108),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7268,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3216⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z5202 u86 86),Z864,Z864⟩,⟨Z1799,Z6530,Z1799,Z1799⟩,⟨Z2664,Z7732,Z2664,Z2664⟩⟩,⟨⟨(R u38 Z262 38),Z3706,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1074 u86 86),(R (R Z5432 u32 32) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6899,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,(R u24 Z2872 24)⟩,⟨⟨(R u90 Z499 90),(R (R Z4148 u32 32) u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1316 90),Z5853,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2319,Z7116,Z2319,Z2319⟩,(R Z3092 u44 44)⟩,⟨⟨Z704,(R (R Z4849 u32 32) u96 96),Z704,Z704⟩,⟨Z1452,Z6211,Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z7343,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,(R (R Z5267 u32 32) u96 96),Z940,Z940⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z6583 u44 44) u108 108),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R Z2696 u120 120),Z7765,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3760,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1091 24),(R (R Z5601 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2128,Z6934,Z2128,Z2128⟩,(R u113 Z2956 113)⟩,⟨⟨(R u79 Z550 79),(R Z4292 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1332 90),Z6050,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2355,Z7168,Z2355,Z2355⟩,(R u63 Z3126 63)⟩,⟨⟨Z721,(R Z4942 u86 86),Z721,Z721⟩,⟨Z1499,Z6298,Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z7450,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3602,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z972,(R Z5345 u86 86),Z972,Z972⟩,⟨(R u38 Z1929 38),(R (R Z6654 u44 44) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2738 113),Z7842,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z3842,(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨(R Z1179 u88 88),(R (R (R Z5714 u32 32) u96 96) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,Z6983,Z2156,Z2156⟩,(R u90 Z3001 90)⟩,⟨⟨(R u68 Z599 68),(R (R Z4524 u32 32) u96 96),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1369,Z6103,Z1369,Z1369⟩,⟨Z2378,Z7236,Z2378,Z2378⟩,Z3188⟩,⟨⟨(R u79 Z746 79),Z5047,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6428,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z7649,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z5173,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1765,Z6494,Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1037,(R Z5396 u86 86),Z1037,Z1037⟩,⟨(R u104 Z2010 104),(R (R Z6688 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,⟨(R Z1259 u26 26),(R (R Z5749 u32 32) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2214 u44 44),(R (R Z7022 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3057 127)⟩,⟨⟨Z676,(R Z4768 u86 86),Z676,Z676⟩,⟨(R u90 Z1422 90),Z6162,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7285 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3220⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z888 u26 26),(R Z5206 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1814,Z6539,Z1814,Z1814⟩,⟨Z2668,(R (R Z7743 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨Z275,Z3718,Z275,Z275⟩,⟨(R u24 Z1079 24),(R (R Z5454 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2104,Z6906,Z2104,Z2104⟩,(R u49 Z2917 49)⟩,⟨⟨(R u90 Z504 90),(R Z4190 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1320 90),Z5864,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2330,(R (R Z7132 u44 44) u108 108),Z2330,Z2330⟩,(R Z3097 u44 44)⟩,⟨⟨Z708,(R (R Z4854 u32 32) u96 96),Z708,Z708⟩,⟨Z1466,(R (R Z6216 u44 44) u108 108),Z1466,Z1466⟩,⟨(R u49 Z2521 49),Z7351,(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3559,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,Z5287,Z950,Z950⟩,⟨(R u38 Z1873 38),Z6594,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2700,(R (R Z7789 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z3765,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1095,(R (R Z5607 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2134,Z6943,Z2134,Z2134⟩,Z2968⟩,⟨⟨(R u79 Z557 79),(R (R Z4304 u86 86) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1336 90),Z6062,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u38 Z2359 38),Z7177,(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z4955 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,Z6310,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3633,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z979,(R Z5356 u86 86),Z979,Z979⟩,⟨(R u38 Z1933 38),Z6660,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2745 113),(R (R Z7846 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1185 24),(R (R Z5728 u32 32) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2169,Z6990,Z2169,Z2169⟩,(R u90 Z3006 90)⟩,⟨⟨(R Z614 u108 108),(R (R Z4536 u32 32) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1377,Z6118,Z1377,Z1377⟩,⟨Z2386,Z7245,Z2386,Z2386⟩,Z3197⟩,⟨⟨(R u79 Z750 79),(R Z5075 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6438,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z7663,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5182,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1774,(R (R Z6514 u44 44) u108 108),Z1774,Z1774⟩,⟨(R u113 Z2635 113),Z7710,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1048,(R (R Z5405 u86 86) u120 120),Z1048,Z1048⟩,⟨(R u104 Z2063 104),Z6706,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u63 Z2815 63)⟩,⟨⟨Z486,(R (R Z4008 u32 32) u96 96),Z486,Z486⟩,⟨(R u90 Z1265 90),(R Z5771 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2236 u108 108),(R (R Z7030 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3068⟩,⟨⟨Z690,(R Z4784 u86 86),Z690,Z690⟩,⟨Z1429,Z6182,Z1429,Z1429⟩,⟨(R (R Z2476 u40 40) u44 44),Z7292,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3224⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z910 90),(R (R Z5247 u32 32) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1821,(R (R Z6552 u44 44) u108 108),Z1821,Z1821⟩,⟨Z2681,Z7755,Z2681,Z2681⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3733,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1083,(R (R Z5460 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2109,(R (R Z6912 u44 44) u108 108),Z2109,Z2109⟩,(R u49 Z2932 49)⟩,⟨⟨(R u15 Z517 15),(R (R Z4212 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1324 90),(R Z5872 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2344,Z7150,Z2344,Z2344⟩,Z3110⟩,⟨⟨Z712,(R (R Z4858 u32 32) u96 96),Z712,Z712⟩,⟨Z1481,Z6222,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R Z5311 u120 120),Z961,Z961⟩,⟨Z1911,(R (R Z6610 u44 44) u108 108),Z1911,Z1911⟩,⟨(R u49 Z2713 49),(R (R Z7809 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1135 24),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2142,Z6972,Z2142,Z2142⟩,(R Z2989 u26 26)⟩,⟨⟨Z577,Z4438,Z577,Z577⟩,⟨(R u90 Z1340 90),(R (R Z6082 u44 44) u108 108),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u38 Z2363 38),Z7190,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5005 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u90 Z1533 90),(R (R Z6331 u44 44) u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),(R (R Z7624 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3642,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u24 Z988 24),(R (R (R Z5366 u32 32) u86 86) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1943 38),Z6670,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2761 38),Z7851,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1192 24),(R (R Z5734 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2179,(R (R Z6996 u44 44) u108 108),Z2179,Z2179⟩,(R u90 Z3010 90)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1387,Z6135,Z1387,Z1387⟩,⟨(R Z2395 u102 102),(R (R Z7252 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3203⟩,⟨⟨(R u79 Z754 79),Z5090,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z7679 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R (R Z5140 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1736,(R (R Z6476 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z7687,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u68 Z193 68),Z3651,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1998 u40 40),(R (R Z6679 u44 44) u108 108),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u38 Z2769 38)⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5741 u32 32) u96 96),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R Z2184 u108 108),Z7006,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z4552 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1393,Z6147,Z1393,Z1393⟩,⟨(R Z2400 u102 102),Z7262,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3212⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5197 u32 32) u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,Z6526,Z1789,Z1789⟩,⟨Z2655,(R (R Z7726 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z247,Z3699,Z247,Z247⟩,⟨(R Z1070 u86 86),(R Z5413 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6889,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,(R u127 Z2850 127)⟩,⟨⟨Z496,(R Z4060 u86 86),Z496,Z496⟩,⟨Z1280,(R Z5835 u120 120),Z1280,Z1280⟩,⟨Z2295,Z7078,Z2295,Z2295⟩,Z3082⟩,⟨⟨Z696,(R Z4810 u120 120),Z696,Z696⟩,⟨Z1440,Z6203,Z1440,Z1440⟩,⟨(R Z2503 u108 108),(R (R Z7338 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,(R (R Z5264 u32 32) u96 96),Z935,Z935⟩,⟨(R u104 Z1850 104),Z6566,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2693,(R (R Z7762 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1088 24),Z5591,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2116,(R (R Z6927 u44 44) u108 108),Z2116,Z2116⟩,(R u113 Z2952 113)⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4272 u32 32) u86 86) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1329 90),Z6034,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u38 Z2350 38),(R (R Z7164 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R Z3122 u108 108)⟩,⟨⟨Z718,(R Z4921 u86 86),Z718,Z718⟩,⟨Z1495,(R (R Z6274 u44 44) u108 108),Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3593,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z969,(R (R Z5324 u86 86) u120 120),Z969,Z969⟩,⟨(R Z1920 u102 102),Z6622,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),(R (R Z7835 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3829,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1171,(R (R Z5711 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2153,Z6980,Z2153,Z2153⟩,(R u90 Z2995 90)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4514 u32 32) u96 96),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1364,Z6094,Z1364,Z1364⟩,⟨(R u38 Z2368 38),Z7227,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3177⟩,⟨⟨(R u79 Z743 79),(R (R Z5011 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6402,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z7644,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1761 u102 102),Z6486,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2621 113),Z7694,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3658,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1018 u88 88),(R Z5391 u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u104 Z2006 104),(R (R Z6684 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R (R Z2801 u86 86) u120 120)⟩,⟨⟨(R u65 Z452 65),Z3881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1247,(R (R Z5745 u32 32) u96 96),Z1247,Z1247⟩,⟨(R Z2188 u108 108),Z7012,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z4740 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1404,Z6154,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7270,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3217⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u26 26),(R Z5203 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1808,Z6532,Z1808,Z1808⟩,⟨Z2665,(R (R Z7736 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u38 Z263 38),Z3708,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1075,Z5436,Z1075,Z1075⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,(R u24 Z2874 24)⟩,⟨⟨Z500,Z4158,Z500,Z500⟩,⟨(R u90 Z1317 90),(R Z5854 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2326,(R (R Z7123 u44 44) u108 108),Z2326,Z2326⟩,(R Z3094 u44 44)⟩,⟨⟨Z705,(R (R Z4851 u32 32) u96 96),Z705,Z705⟩,⟨Z1453,Z6212,Z1453,Z1453⟩,⟨(R u49 Z2514 49),Z7345,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3242 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3553,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z941,Z5270,Z941,Z941⟩,⟨(R u68 Z1860 68),(R (R Z6584 u44 44) u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2697,Z7766,Z2697,Z2697⟩⟩,⟨⟨(R u79 Z331 79),Z3761,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1092 24),(R (R Z5604 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2130,Z6935,Z2130,Z2130⟩,(R u113 Z2958 113)⟩,⟨⟨(R u79 Z551 79),(R Z4294 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1333 90),Z6054,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u38 Z2356 38),Z7169,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3127 63)⟩,⟨⟨Z722,(R (R Z4949 u86 86) u120 120),Z722,Z722⟩,⟨Z1500,Z6302,Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z7462,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3613,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z974,(R (R Z5349 u86 86) u120 120),Z974,Z974⟩,⟨(R u38 Z1930 38),(R (R Z6655 u44 44) u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2739 113),(R (R Z7843 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3847,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1180 u88 88),(R (R Z5715 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2159 u44 44),Z6984,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3002⟩,⟨⟨(R u68 Z602 68),(R (R Z4528 u32 32) u96 96),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1370,Z6107,Z1370,Z1370⟩,⟨Z2380,Z7238,Z2380,Z2380⟩,Z3194⟩,⟨⟨(R u79 Z747 79),(R Z5048 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6430 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z7650,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z5174,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1770,Z6500,Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z7703,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1044,(R (R Z5400 u86 86) u120 120),Z1044,Z1044⟩,⟨(R u104 Z2013 104),Z6696,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨⟨(R Z483 u26 26),Z3885,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1260 u26 26),(R (R (R Z5750 u32 32) u96 96) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,(R (R Z7027 u44 44) u108 108),Z2230,Z2230⟩,(R u127 Z3061 127)⟩,⟨⟨Z682,Z4769,Z682,Z682⟩,⟨(R u90 Z1423 90),Z6164,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7286 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3221⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z889 u26 26),(R (R Z5211 u32 32) u96 96),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1815,Z6546,Z1815,Z1815⟩,⟨Z2669,Z7744,Z2669,Z2669⟩⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,⟨(R u24 Z1080 24),(R (R Z5456 u32 32) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2105,Z6907,Z2105,Z2105⟩,(R u49 Z2920 49)⟩,⟨⟨Z507,(R Z4192 u86 86),Z507,Z507⟩,⟨(R u90 Z1321 90),(R Z5866 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2339,Z7133,Z2339,Z2339⟩,Z3099⟩,⟨⟨Z709,(R (R Z4855 u32 32) u96 96),Z709,Z709⟩,⟨Z1470,Z6218,Z1470,Z1470⟩,⟨(R u49 Z2522 49),Z7371,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z951,(R Z5295 u120 120),Z951,Z951⟩,⟨(R u38 Z1879 38),Z6596,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2705 49),Z7792,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1096,Z5643,Z1096,Z1096⟩,⟨Z2135,Z6944,Z2135,Z2135⟩,Z2976⟩,⟨⟨Z562,(R (R Z4326 u32 32) u96 96),Z562,Z562⟩,⟨(R u90 Z1337 90),Z6069,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2360,(R (R Z7183 u44 44) u108 108),Z2360,Z2360⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z4980 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1520,Z6311,Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z7578,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3637,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u24 Z981 24),(R (R Z5360 u86 86) u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1934 38),Z6662,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2750,(R (R Z7847 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1186 24),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2170,Z6991,Z2170,Z2170⟩,(R u90 Z3007 90)⟩,⟨⟨Z618,(R (R Z4538 u32 32) u96 96),Z618,Z618⟩,⟨Z1381,Z6123,Z1381,Z1381⟩,⟨Z2387,Z7246,Z2387,Z2387⟩,Z3198⟩,⟨⟨(R u79 Z751 79),(R Z5076 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z7665,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5183,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,(R (R Z6516 u44 44) u108 108),Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z7711,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R Z5408 u86 86),Z1063,Z1063⟩,⟨(R u104 Z2065 104),Z6710,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u63 Z2826 63)⟩,⟨⟨(R u90 Z488 90),Z4018,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1267 90),Z5772,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2237 u108 108),Z7031,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3071⟩,⟨⟨Z691,(R (R (R Z4788 u32 32) u86 86) u96 96),Z691,Z691⟩,⟨Z1430,Z6194,Z1430,Z1430⟩,⟨(R Z2477 u44 44),Z7296,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z913 u86 86),(R (R Z5258 u32 32) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),Z6556,(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨Z2682,Z7758,Z2682,Z2682⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3735,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1084,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1084,Z1084⟩,⟨Z2110,Z6914,Z2110,Z2110⟩,(R u113 Z2940 113)⟩,⟨⟨(R u15 Z518 15),(R Z4264 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1325 90),(R (R Z5934 u44 44) u108 108),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2345,(R (R Z7158 u44 44) u108 108),Z2345,Z2345⟩,(R Z3118 u108 108)⟩,⟨⟨Z714,(R Z4891 u120 120),Z714,Z714⟩,⟨Z1482,Z6226,Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z7423,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z964,(R Z5315 u86 86),Z964,Z964⟩,⟨Z1913,(R (R Z6611 u44 44) u108 108),Z1913,Z1913⟩,⟨(R u49 Z2717 49),(R (R Z7810 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z349,Z3795,Z349,Z349⟩,⟨(R u24 Z1136 24),(R (R Z5661 u32 32) u96 96),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2143,Z6974,Z2143,Z2143⟩,(R Z2990 u26 26)⟩,⟨⟨(R Z586 u4 4),Z4442,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1341,(R (R Z6083 u44 44) u108 108),Z1341,Z1341⟩,⟨Z2364,Z7191,Z2364,Z2364⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z5006 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1536,(R (R Z6332 u44 44) u108 108),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z7630,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3644,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z998,(R (R (R Z5367 u32 32) u86 86) u96 96),Z998,Z998⟩,⟨(R u38 Z1944 38),(R (R Z6674 u44 44) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2763 38),Z7852,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1194 24),(R (R (R Z5735 u32 32) u96 96) u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2180,Z6997,Z2180,Z2180⟩,(R u90 Z3011 90)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1388,Z6136,Z1388,Z1388⟩,⟨(R Z2396 u102 102),Z7253,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3208⟩,⟨⟨(R u79 Z755 79),(R (R Z5091 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6472,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28633 ok28633)
