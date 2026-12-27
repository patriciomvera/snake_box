import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s21379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008898681950863400) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 1004411580500721714) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 6936804524210208047140) (lf 778319) (lf 778319)) (lf 3490073)) (node (node (lf 10134659219) (lf 1117024661198012470) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 111057050402890) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196222757368004648) (lf 9002893904764476096550) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162451)) (node (node (lf 85837127663781805736280084) (lf 1135039062526099552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519692063694914) (lf 6272640657369000624136) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936101522781798484) (lf 9002956965054864048184) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 131955220398115)) (node (node (lf 8486285992611741450374) (lf 1004400584444756004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734814781461) (lf 8117333085738890510356) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345131228) (lf 108858631127110) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 131951596568600))) (node (node (node (lf 4630683653) (lf 8264979110216524578862) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 101162049855544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 8707709969688055742500) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 10201768082) (lf 1117024661869101120) (lf 10201768082) (lf 10201768082)) (node (lf 516143) (lf 122610311200848) (lf 516143) (lf 516143)) (node (lf 200118431989860) (lf 828755795830571050) (lf 200118431989860) (lf 200118431989860)) (lf 3277149)) (node (node (lf 1826971) (lf 1004403881100640264) (lf 1826971) (lf 1826971)) (node (lf 15906611397) (lf 828737103596027912) (lf 15906611397) (lf 15906611397)) (node (lf 16577880279) (lf 891816085681651772) (lf 16577880279) (lf 16577880279)) (lf 117653516222480)) (node (node (lf 31338833158153) (lf 90166329540644) (lf 31338833158153) (lf 31338833158153)) (node (lf 118211661586583) (lf 846758100785922068) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 1062964968028831826) (lf 2056439) (lf 2056439)) (lf 864783491727163420))) (node (node (node (lf 13355901063) (lf 16107651130) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136281) (lf 107758515519556) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 1062939679261327396) (lf 1990819) (lf 1990819)) (lf 3277113)) (node (node (lf 14429905047) (lf 9150566958536455831630) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 122610311200856) (lf 680003) (lf 680003)) (node (lf 16175194287) (lf 7305757431078695960632) (lf 16175194287) (lf 16175194287)) (lf 3228009)) (node (node (lf 6509830161) (lf 122604674154504) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 882780299124572168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284664) (lf 8117513251714218213436) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008889885857382424)) (node (node (lf 1400875) (lf 882810541465698342) (lf 1400875) (lf 1400875)) (node (lf 12691792317210438565912) (lf 945837291514511380) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 8657838145) (lf 1116998268757737500))) (node (node (node (lf 5301739535) (lf 1966164) (lf 5301739535) (lf 5301739535)) (node (lf 864792845495894168) (lf 1004413780866187334) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16443547845) (lf 7231952430489609371686) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 720660063086346376) (lf 1135030259721961556) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14430101703) (lf 134155384815720) (lf 14430101703) (lf 14430101703)) (node (lf 8255332403) (lf 891813887195267128) (lf 8255332403) (lf 8255332403)) (lf 3375481)) (node (node (lf 1315106069458231330) (lf 1004413777510744084) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410953375891) (lf 738671709728833556) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 1062957271447371844) (lf 16846119099) (lf 16846119099)) (lf 123155503644696)) (node (node (lf 1941693) (lf 1099000915765919782) (lf 1941693) (lf 1941693)) (node (lf 51133398294557) (lf 7453232293481722200100) (lf 51133398294557) (lf 51133398294557)) (lf 3293443) (lf 100066832859176)))) (node (node (node (node (lf 548869) (lf 8265105207707556298792) (lf 548869) (lf 548869)) (node (lf 133603213631667) (lf 1004423675128807474) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 828752496758816804) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 12013723795) (lf 1135009369000935482) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 1004423676739420234) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 990883183661285414) (lf 7315742795) (lf 7315742795)) (lf 3408215)) (node (node (lf 221207) (lf 860277697908342792) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 8117315064743311228936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135043461982863588) (lf 1098979471933505592) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10200743952)) (node (node (lf 2751782949) (lf 882795693293994020) (lf 2751782949) (lf 2751782949)) (node (lf 51133264076821) (lf 7305739396888977145876) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445872510601273245884) (lf 1062964968028782672) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 8265105198911463276568))) (node (node (node (lf 4764803079) (lf 131953072963630) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 882810542942093372) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 7748515306650433257508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)) (node (node (lf 1245333) (lf 981897974504915022) (lf 1245333) (lf 1245333)) (node (lf 1564847) (lf 129755190755408) (lf 1564847) (lf 1564847)) (node (lf 16980484331) (lf 882798992432857130) (lf 16980484331) (lf 16980484331)) (lf 3440993)) (node (node (lf 1564815) (lf 891817738707189768) (lf 1564815) (lf 1564815)) (node (lf 129757137682628) (lf 828737105206640648) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577650871) (lf 909830484728037436) (lf 16577650871) (lf 16577650871)) (lf 1008923970718318608)) (node (node (lf 7046897705) (lf 105014367158308) (lf 7046897705) (lf 7046897705)) (node (lf 1108007568553853078) (lf 7748515297854340235284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 9003074072938827055186) (lf 2023663) (lf 2023663)) (lf 12482723868))) (node (node (node (lf 13745036271621) (lf 123158187999296) (lf 13745036271621) (lf 13745036271621)) (node (lf 66524279021593) (lf 107758515585092) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 8707809048879858073636) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 48932092846101) (lf 1135039061318139982) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 129757338239064) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 8117414170323392626744) (lf 16040911023) (lf 16040911023)) (lf 3195245)) (node (node (lf 15101075617) (lf 1099000913752653832) (lf 15101075617) (lf 15101075617)) (node (lf 184724396580880) (lf 990866691792273416) (lf 184724396580880) (lf 184724396580880)) (node (lf 140754200461496) (lf 103361073053756) (lf 140754200461496) (lf 140754200461496)) (lf 6715371531134182948888)) (node (node (lf 15772016811) (lf 122606687223846) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357961242) (lf 990873288056700948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050817) (lf 131955220398108))) (node (node (node (lf 13892706439) (lf 16107880534) (lf 13892706439) (lf 13892706439)) (node (lf 9150449853405433495704) (lf 1004418178912763974) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7047274567) (lf 828753597881057318) (lf 7047274567) (lf 7047274567)) (lf 3162443)) (node (node (lf 828750302635262088) (lf 8265123247394833252438) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8486466157489704943750) (lf 6124985639985762959368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 909828285704781880) (lf 16443662547) (lf 16443662547)) (lf 3219847)) (node (node (lf 15369314469) (lf 81370236518420) (lf 15369314469) (lf 15369314469)) (node (lf 981902380672499858) (lf 6936723450620822208532) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329366077) (lf 945863680867319876) (lf 68727329366077) (lf 68727329366077)) (lf 9150404799263056248856)) (node (node (lf 96218744414351) (lf 1004410480452206634) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057693) (lf 8117315080136474017828) (lf 68725987057693) (lf 68725987057693)) (lf 3211529) (lf 16107503656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150593959243499175976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376620322978) (lf 1098976173398679602) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106390194929471084095471648) (lf 8707691955289546227748) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178789)) (node (node (lf 14161436819) (lf 8043708263219759530048) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 1098989367538212938) (lf 12953559227) (lf 12953559227)) (node (lf 16846266603) (lf 9002956955159259398182) (lf 16846266603) (lf 16846266603)) (lf 3227993)) (node (node (lf 86441664369572614215221262) (lf 747672311309844488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 6789167505832317108232) (lf 129207314800843) (lf 129207314800843)) (node (lf 138555110105316) (lf 1098979471933636664) (lf 138555110105316) (lf 138555110105316)) (lf 131952669949968)) (node (node (lf 2751782921) (lf 909832139095752740) (lf 2751782921) (lf 2751782921)) (node (lf 64327672045637) (lf 828743702276407316) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007727) (lf 134148203937872) (lf 1007727) (lf 1007727)) (lf 8265123213309972791320))) (node (node (node (lf 4765048839) (lf 1117024660661141550) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 1062972120223285308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 8707745998485074772004) (lf 1876163) (lf 1876163)) (lf 3162419)) (node (node (lf 10268893331) (lf 1135020364117213262) (lf 10268893331) (lf 10268893331)) (node (lf 869299194305118368) (lf 115455096979538) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1974509) (lf 9002956957358282653738) (lf 1974509) (lf 1974509)) (lf 3539297)) (node (node (lf 2214830105) (lf 105012487913480) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644899552838074382) (lf 7453331357280361742344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528305946681) (lf 9002920938456868274236) (lf 66528305946681) (lf 66528305946681)) (lf 1117015860944044048)) (node (node (lf 92919941079177) (lf 1062972118612672548) (lf 92919941079177) (lf 92919941079177)) (node (lf 66526963769431) (lf 8707745989688981749780) (lf 66526963769431) (lf 66526963769431)) (node (lf 1958079) (lf 1099008059235991640) (lf 1958079) (lf 1958079)) (lf 15033171996))) (node (node (node (lf 9740061028098951421956) (lf 13825114190) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 136902151184567) (lf 107764958167108) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315693637) (lf 1098968476817227812) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 84628054252200188107194376) (lf 1117010363385823316) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1459221259480481796) (lf 1062970465587028060) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 140753663541484) (lf 7453367412465659838520) (lf 140753663541484) (lf 140753663541484)) (lf 3285391)) (node (node (lf 352291) (lf 1004393986301149204) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 6272631656766815633428) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599027) (lf 8707854098070271393852) (lf 16980599027) (lf 16980599027)) (lf 1080956279746527256)) (node (node (lf 1400997) (lf 122606687289382) (lf 1400997) (lf 1400997)) (node (lf 9224371956933029675162) (lf 9003001981259928535060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17248952545) (lf 1008926169741606940))) (node (node (node (lf 5435957263) (lf 16107962464) (lf 5435957263) (lf 5435957263)) (node (lf 94902964506261946789871642) (lf 108864469794886) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911015) (lf 846767995316830246) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 6107389979) (lf 1080987070233313366) (lf 6107389979) (lf 6107389979)) (node (lf 13289160840) (lf 9002677715489687502856) (lf 13289160840) (lf 13289160840)) (node (lf 16846315699) (lf 945857082321141816) (lf 16846315699) (lf 16846315699)) (lf 3539325)) (node (node (lf 88859811120682653817520134) (lf 122605479460884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133264076883) (lf 8117315071340380995604) (lf 51133264076883) (lf 51133264076883)) (node (lf 114852675792889672121417788) (lf 107759119564868) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1080969473886257176)) (node (node (lf 1071961176664260750) (lf 122606955724842) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 139103322218715) (lf 6789167521225479897124) (lf 139103322218715) (lf 139103322218715)) (lf 3457297) (lf 7084387486198430908456)))) (node (node (node (node (lf 1409359877) (lf 11677630510) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 122607895183416) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 7748479277853414228004) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309861)) (node (node (lf 46731190542357) (lf 8043744292016778559552) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551351550138) (lf 6376063056) (lf 138551351550138) (lf 138551351550138)) (node (lf 9224444023324234301610) (lf 990883184466690086) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 1564833) (lf 1004396184519131144) (lf 1564833) (lf 1564833)) (node (lf 1663173) (lf 6936777487219280986120) (lf 1663173) (lf 1663173)) (node (lf 16712130803) (lf 882808886963765308) (lf 16712130803) (lf 16712130803)) (lf 1966096)) (node (node (lf 57727112241161) (lf 122606553006116) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 7453331363877431509012) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 134148204068944) (lf 2105591) (lf 2105591)) (lf 9298167903037351002136))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558553) (lf 909834889686761540) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 945846087204864036) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 12282159251) (lf 9150548944137946316878) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 122609640210514) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 846774593460338738) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 2214797329) (lf 122604674023432) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998051014) (lf 8117414143935113560072) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643749955258445145505848) (lf 103361072988220) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 837753097467166744)) (node (node (lf 101166412513444) (lf 1004400584578973734) (lf 101166412513444) (lf 101166412513444)) (node (lf 53332287332377) (lf 945837291111841812) (lf 53332287332377) (lf 53332287332377)) (lf 8658067553) (lf 102260219002908))) (node (node (node (lf 92369178402950) (lf 16107814990) (lf 92369178402950) (lf 92369178402950)) (node (lf 106115288604825) (lf 1062957271447494724) (lf 106115288604825) (lf 106115288604825)) (node (lf 6778560549) (lf 1098968476817358884) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 101715631349909) (lf 1117012562409111636) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630279) (lf 129755190755432) (lf 1630279) (lf 1630279)) (node (lf 17181843692) (lf 882806689014251576) (lf 17181843692) (lf 17181843692)) (lf 3277173)) (node (node (lf 1400995) (lf 1004406080929234964) (lf 1400995) (lf 1400995)) (node (lf 102158438002440724053245970) (lf 7453223277486374420500) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315739) (lf 9003074060844199149628) (lf 16846315739) (lf 16846315739)) (lf 105563317338136)) (node (node (lf 1941675) (lf 91266445205542) (lf 1941675) (lf 1941675)) (node (lf 53332555817045) (lf 6789149506826970382372) (lf 53332555817045) (lf 53332555817045)) (lf 3187075) (lf 1135030259721961500))) (node (node (node (lf 1204243) (lf 1080969475899523126) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 1062972120894373958) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108016365720617126) (lf 7748515307749944885286) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178833)) (node (node (lf 119859250946194) (lf 1080987070501748826) (lf 119859250946194) (lf 119859250946194)) (node (lf 1663051) (lf 738665111048454152) (lf 1663051) (lf 1663051)) (node (lf 68727597867123) (lf 1062950674377605176) (lf 68727597867123) (lf 68727597867123)) (lf 1966243)) (node (node (lf 100616656707719) (lf 860278799299035172) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995625029) (lf 6936741465019331723284) (lf 51132995625029) (lf 51132995625029)) (node (lf 141304224719037) (lf 9003002007648207601732) (lf 141304224719037) (lf 141304224719037)) (lf 8043708241229526974488)) (node (node (lf 4362461201) (lf 1062972119015325738) (lf 4362461201) (lf 4362461201)) (node (lf 1826911) (lf 8707628904894762926116) (lf 1826911) (lf 1826911)) (lf 3293461) (lf 9298023796645367906344))))) (node (node (node (node (node (lf 90117) (lf 131952670310440) (lf 90117) (lf 90117)) (node (lf 11289920813158002606098) (lf 105015306485810) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843423) (lf 7231952429390097743908) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 10403094675) (lf 864793388674187322) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 1004418179181199434) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1621361843598311464) (lf 909818391173873702) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3195219)) (node (node (lf 10478164998020239958042) (lf 122606552866852) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12175256455500754599946) (lf 6936723444023752441864) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104933028083) (lf 990893079266000952) (lf 139104933028083) (lf 139104933028083)) (lf 123156241842260)) (node (node (lf 8486322021408760414342) (lf 1004403882979688484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158293) (lf 9002776801278559600660) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445872513900345131196) (lf 115454627168336) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1116976278525345816))) (node (node (node (lf 4630814725) (lf 1080966176827719726) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 122607895380024) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 9002857874867945439268) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 10201768082) (lf 1135039060378615872) (lf 10201768082) (lf 10201768082)) (node (lf 1581247) (lf 12818645072) (lf 1581247) (lf 1581247)) (node (lf 200119438647402) (lf 846770195413827626) (lf 200119438647402) (lf 200119438647402)) (lf 3318163)) (node (node (lf 1237135) (lf 860290892048072712) (lf 1237135) (lf 1237135)) (node (lf 1810629) (lf 7748461248061741924360) (lf 1810629) (lf 1810629)) (node (lf 16577880247) (lf 891816086218522684) (lf 16577880247) (lf 16577880247)) (lf 123151745450000)) (node (node (lf 57728185999397) (lf 122606553071652) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108007568553951430) (lf 8707709960891962720276) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056431) (lf 1098993765584666706) (lf 2056431) (lf 2056431)) (lf 92364614205468))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (node (lf 35737953443865) (lf 122608700489796) (lf 35737953443865) (lf 35737953443865)) (node (lf 8929278100447367282850) (lf 945846087607533604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 1253401) (lf 9298140911126400680014) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 6980100184) (lf 1614019) (lf 1614019)) (node (lf 16040943823) (lf 7453331383668640809016) (lf 16040943823) (lf 16040943823)) (lf 3309929)) (node (node (lf 6510092321) (lf 1062954524547579912) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 882780300735184904) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153058410315284664) (lf 945859282820808764) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1116976278524887064)) (node (node (lf 10994736874783047434250) (lf 1004410480183771174) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 8117513229723985657876) (lf 1794139) (lf 1794139)) (lf 17249050873) (lf 113255335444508))) (node (node (node (lf 3154239499) (lf 16912449620) (lf 3154239499) (lf 3154239499)) (node (lf 1116998273120780456) (lf 108864469598278) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16443547813) (lf 828753596270444582) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 828750302635278484) (lf 136355548954708) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15503843527) (lf 1099008059235991647) (lf 15503843527) (lf 15503843527)) (node (lf 7718199347) (lf 891813888269008952) (lf 7718199347) (lf 7718199347)) (lf 3449251)) (node (node (lf 10773348921001831055364) (lf 81370236452884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605092909203) (lf 8707601874500905631764) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298289549712696230074) (lf 1098986069003206724) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 16107372568)) (node (node (lf 129754989936804) (lf 1004403883382341674) (lf 129754989936804) (lf 129754989936804)) (node (lf 68725718605853) (lf 747687703466000420) (lf 68725718605853) (lf 68725718605853)) (lf 3318163) (lf 102265856147496)))) (node (node (node (node (lf 90119) (lf 1080981569588084776) (lf 90119) (lf 90119)) (node (lf 133602945163411) (lf 105015306682418) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843297) (lf 7748461263454904713252) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 14161207443) (lf 1135039059975962682) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 111063493050442) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 91266445082662) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 778267) (lf 738665112055087112) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 747672311913824264) (lf 14698537163) (lf 14698537163)) (node (lf 138555110105330) (lf 8707854095871248138296) (lf 138555110105330) (lf 138555110105330)) (lf 131951596077072)) (node (node (lf 22542605918217) (lf 1004410480049553444) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610181) (lf 7453313349478921994260) (lf 64327403610181) (lf 64327403610181)) (node (lf 1056891) (lf 1098993765584617552) (lf 1056891) (lf 1056891)) (lf 1080981568514342936))) (node (node (node (lf 2617368583) (lf 1080981569990737966) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 105015977574460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 882795692824231972) (lf 1892581) (lf 1892581)) (lf 3211569)) (node (node (lf 3691192343) (lf 1008919572671791182) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 129749620613200) (lf 1581121) (lf 1581121)) (node (lf 1941739) (lf 8707746001783609655338) (lf 1941739) (lf 1941739)) (lf 3473761)) (node (node (lf 1826959) (lf 1004411577682149384) (lf 1826959) (lf 1826959)) (node (lf 44535523139655) (lf 8707691939896383438856) (lf 44535523139655) (lf 44535523139655)) (node (lf 2039929) (lf 8117477222917199183932) (lf 2039929) (lf 2039929)) (lf 131955757334544)) (node (node (lf 7046766601) (lf 90166933577764) (lf 7046766601) (lf 7046766601)) (node (lf 53332287348821) (lf 882786896731209748) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023647) (lf 1098999263142838360) (lf 2023647) (lf 2023647)) (lf 12885426204))) (node (node (node (lf 22541666230281) (lf 16107700288) (lf 22541666230281) (lf 22541666230281)) (node (lf 11511056563710617518104) (lf 122608700555332) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7047258181) (lf 990882084149723172) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 48932092846089) (lf 981902372551442516) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 134148203995224) (lf 1613893) (lf 1613893)) (node (lf 16040714415) (lf 846777891995222072) (lf 16040714415) (lf 16040714415)) (lf 3244397)) (node (node (lf 123158188531864) (lf 860277698713649172) (lf 123158188531864) (lf 123158188531864)) (node (lf 1728595) (lf 1062924286098735112) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 1062952873400926268) (lf 8389615707) (lf 8389615707)) (lf 7084306412609045069848)) (node (node (lf 15772115115) (lf 945860936248999974) (lf 15772115115) (lf 15772115115)) (node (lf 121510733439179) (lf 81370840498196) (lf 121510733439179) (lf 121510733439179)) (lf 17249018097) (lf 1117005965339246620))) (node (node (node (lf 13892968591) (lf 123159932829786) (lf 13892968591) (lf 13892968591)) (node (lf 1116998273120665752) (lf 108858027212870) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7047274535) (lf 8707691956389057855526) (lf 7047274535) (lf 7047274535)) (lf 3195211)) (node (node (lf 1946378251) (lf 1080983771698380886) (lf 1946378251) (lf 1946378251)) (node (lf 13356277897) (lf 6789068426640514777096) (lf 13356277897) (lf 13356277897)) (node (lf 16443662515) (lf 8117477220718175928376) (lf 16443662515) (lf 16443662515)) (lf 3391869)) (node (node (lf 125355601207458) (lf 122605479329812) (lf 125355601207458) (lf 125355601207458)) (node (lf 1089988771729391762) (lf 7231871355800711905300) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329235005) (lf 8707809066472044118084) (lf 68727329235005) (lf 68727329235005)) (lf 7084387477402337886232)) (node (node (lf 131403384971431) (lf 1004411579963850794) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718556701) (lf 747687705076613156) (lf 68725718556701) (lf 68725718556701)) (lf 3260681) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 1117024660258488360) (lf 1204359) (lf 1204359)) (node (lf 1089971177395601554) (lf 1004410481391730744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 106390194929471083827036192) (lf 7231970443788607258660) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 1080977173152120896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472891) (lf 1099000918181838922) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943819) (lf 91266445148198) (lf 16040943819) (lf 16040943819)) (lf 3277145)) (node (node (lf 1319067) (lf 1004393985495842824) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212802) (lf 6936741458422261956616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147479) (lf 9003074058645175894072) (lf 8121147479) (lf 8121147479)) (lf 131953072652304)) (node (node (lf 7046766631) (lf 1004413778584485924) (lf 7046766631) (lf 7046766631)) (node (lf 51132995510293) (lf 8707691946493453205524) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007711) (lf 120953259130960) (lf 1007711) (lf 1007711)) (lf 9298140881439586730008))) (node (node (node (lf 9597689991) (lf 1135039059170656302) (lf 9597689991) (lf 9597689991)) (node (lf 9076653868811560468630) (lf 1099000917242314812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 891802891542118436) (lf 1876131) (lf 1876131)) (lf 3195187)) (node (node (lf 10268893319) (lf 8043744299713359953998) (lf 10268893319) (lf 10268893319)) (node (lf 1153027620231151800) (lf 122609640079442) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980484325) (lf 1098971775352111146) (lf 16980484325) (lf 16980484325)) (lf 3162467)) (node (node (lf 2214830097) (lf 74773166686216) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 846751502105542664) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926621024313) (lf 945859281344397372) (lf 70926621024313) (lf 70926621024313)) (lf 136355548954640)) (node (node (lf 101716168335497) (lf 1098968476817285156) (lf 101716168335497) (lf 101716168335497)) (node (lf 53332287348761) (lf 9002893894868871446548) (lf 53332287348761) (lf 53332287348761)) (node (lf 1827007) (lf 1099008059235991656) (lf 1827007) (lf 1827007)) (lf 1966108))) (node (node (node (lf 10268778631) (lf 117661569302606) (lf 10268778631) (lf 10268778631)) (node (lf 101717107875993) (lf 107759119622212) (lf 101717107875993) (lf 101717107875993)) (node (lf 7315693605) (lf 990882084955062308) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 101715094462613) (lf 1135024762163740756) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953940565910645915652) (lf 1062972122370768988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175186156) (lf 882806687403638840) (lf 16175186156) (lf 16175186156)) (lf 3482023)) (node (node (lf 417827) (lf 1004396185324437524) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 6789140490831622602772) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599019) (lf 9003002003250161090620) (lf 16980599019) (lf 16980599019)) (lf 9150341748868272947224)) (node (node (lf 15906201765) (lf 990896932522786854) (lf 15906201765) (lf 15906201765)) (node (lf 9224371956933029609626) (lf 1098959680724336660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248952513) (lf 131956025802780))) (node (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550600218) (lf 108858631249990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 846767996390572070) (lf 16577781959) (lf 16577781959)) (lf 3359055)) (node (node (lf 12550627475) (lf 9150593984532266614870) (lf 12550627475) (lf 12550627475)) (node (lf 13289160840) (lf 6125057697579801018376) (lf 13289160840) (lf 13289160840)) (node (lf 16309182643) (lf 101160975990840) (lf 16309182643) (lf 16309182643)) (lf 3383707)) (node (node (lf 100617059377319) (lf 1062972117538930708) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933972369477) (lf 747678908983590932) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067245805) (lf 1062957271447437380) (lf 139105067245805) (lf 139105067245805)) (lf 9150449835259330035736)) (node (node (lf 1071961176664227982) (lf 1004423674591936554) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 7231889378995314442276) (lf 16980353243) (lf 16980353243)) (lf 3522833) (lf 1080966176425066536)))) (node (node (node (node (lf 2483101701) (lf 16107552814) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 1004418177973239864) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 846766895805202468) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326245)) (node (node (lf 10182728842672787832836) (lf 1080981571198697536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532543) (lf 14965997648) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 1062940778773151782) (lf 1941613) (lf 1941613)) (lf 3440987)) (node (node (lf 1826977) (lf 860285394489851912) (lf 1826977) (lf 1826977)) (node (lf 15906611403) (lf 6936804508817045258248) (lf 15906611403) (lf 15906611403)) (node (lf 16712130791) (lf 8117450201319434911804) (lf 16712130791) (lf 16712130791)) (lf 131953609588752)) (node (node (lf 3825541157) (lf 945860936114782244) (lf 3825541157) (lf 3825541157)) (node (lf 48934106587207) (lf 846758099175309332) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105583) (lf 1099008059235991632) (lf 2105583) (lf 2105583)) (lf 1117024659184746520))) (node (node (node (lf 11208351879) (lf 105565599039546) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023607) (lf 909834883244310596) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 90165859713060) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 14429642899) (lf 9298122896727891165262) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 1098993765584724050) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 97862441107506) (lf 16175194347) (lf 16175194347)) (lf 3342691)) (node (node (lf 4362346521) (lf 1004423672310235144) (lf 4362346521) (lf 4362346521)) (node (lf 999912930287337614) (lf 846751503716155400) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905775554745) (lf 1062952873400860732) (lf 136905775554745) (lf 136905775554745)) (lf 864774695634042904)) (node (node (lf 92919873962120) (lf 860288695038050342) (lf 92919873962120) (lf 92919873962120)) (node (lf 66526426865689) (lf 81369766690836) (lf 66526426865689) (lf 66526426865689)) (lf 8658067521) (lf 1116994970222805020))) (node (node (node (lf 2885804043) (lf 14362001492) (lf 2885804043) (lf 2885804043)) (node (lf 136902151184553) (lf 1098986069003329604) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443613413) (lf 7748398214159633039398) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 101715094446217) (lf 1135026961187029076) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736550504854511682) (lf 129757338239080) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990771) (lf 8707746009480191049784) (lf 1990771) (lf 1990771)) (lf 3309941)) (node (node (lf 1466531) (lf 1004410478975811604) (lf 1466531) (lf 1466531)) (node (lf 102158438020455122562727954) (lf 7748371182666264117268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315707) (lf 909834883848290372) (lf 16846315707) (lf 16846315707)) (lf 113259898847256)) (node (node (lf 1548453) (lf 122606687420454) (lf 1548453) (lf 1548453)) (node (lf 68725987057755) (lf 6936723459416915230756) (lf 68725987057755) (lf 68725987057755)) (lf 3219847) (lf 1135043453861691420))) (node (node (node (lf 3422724115) (lf 9150449851752004452406) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 1098987168514957382) (lf 138001260109995) (lf 138001260109995)) (node (lf 1621361843598311524) (lf 882796792335859750) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211601)) (node (node (lf 33537051025429) (lf 9150593986731289870426) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829979639883) (lf 738665111585325064) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727597867109) (lf 1098979471933440056) (lf 68727597867109) (lf 68727597867109)) (lf 1966147)) (node (node (lf 127005875314855) (lf 1004393987374891044) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045651) (lf 7231889370199221420052) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664527069) (lf 1062957271447568452) (lf 139104664527069) (lf 139104664527069)) (lf 1080977170467766296)) (node (node (lf 4362412049) (lf 1099000916034355242) (lf 4362412049) (lf 4362412049)) (node (lf 794719) (lf 801730898994544676) (lf 794719) (lf 794719)) (lf 3326229) (lf 7896134297435675148328))))) (node (node (node (node (node (lf 155653) (lf 1116985074618368040) (lf 155653) (lf 155653)) (node (lf 11289920815357025861650) (lf 97862910869554) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827035) (lf 7305739405685070168100) (lf 1827035) (lf 1827035)) (lf 3490077)) (node (node (lf 12013707411) (lf 9150449853951027707962) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 111057050468426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361843598295080) (lf 945847186716491814) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3277139)) (node (node (lf 10478164998020239958036) (lf 14966128703) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12175328513094792527882) (lf 7231871349203642138632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104933028069) (lf 101162049798200) (lf 139104933028069) (lf 139104933028069)) (lf 16107462740)) (node (node (lf 8486322024707295297670) (lf 860290893927120932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133264076869) (lf 6936804515414115024916) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445872513899808129212) (lf 990907372917112912) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1134990677303263256))) (node (node (node (lf 1105927) (lf 1080969475362652206) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 1062972119954849848) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 7453367401470543560740) (lf 942183) (lf 942183)) (lf 3195179)) (node (node (lf 10201768082) (lf 9298276011418640646208) (lf 10201768082) (lf 10201768082)) (node (lf 1564859) (lf 6980100176) (lf 1564859) (lf 1564859)) (node (lf 1639378441399517284) (lf 9002857878166480322602) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375457)) (node (node (lf 1564823) (lf 882810539452432392) (lf 1564823) (lf 1564823)) (node (lf 1941701) (lf 828737104132898824) (lf 1941701) (lf 1941701)) (node (lf 16577781975) (lf 891816087292264508) (lf 16577781975) (lf 16577781975)) (lf 16106815504)) (node (node (lf 57727112224777) (lf 990896932388569124) (lf 57727112224777) (lf 57727112224777)) (node (lf 999917328870719638) (lf 9002857866071852417044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056415) (lf 9003002015344788996178) (lf 2056415) (lf 2056415)) (lf 131952669949980))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (node (lf 66524816023593) (lf 945863680263340100) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 8117513238520078680100) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 31337759285257) (lf 1080987069696442446) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 14966128728) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 846777890384609336) (lf 16040943791) (lf 16040943791)) (lf 3342697)) (node (node (lf 12953329817) (lf 1062924286098661384) (lf 12953329817) (lf 12953329817)) (node (lf 184724396580942) (lf 74772696924168) (lf 184724396580942) (lf 184724396580942)) (node (lf 136905708437688) (lf 8707809062073997606972) (lf 136905708437688) (lf 136905708437688)) (lf 1134990677302804504)) (node (node (lf 10994736881380117200906) (lf 1004411579695415334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278219) (lf 8707809040083765051412) (lf 51133398278219) (lf 51133398278219)) (lf 17249050865) (lf 963883575726948380))) (node (node (node (lf 5301985295) (lf 119861129461846) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780440) (lf 108858027147334) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15369543845) (lf 7748461264554416341030) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 828746454143238280) (lf 138554572243028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15503909063) (lf 1099008066416705644) (lf 15503909063) (lf 15503909063)) (node (lf 16577896691) (lf 8707755016679445807160) (lf 16577896691) (lf 16577896691)) (lf 3506553)) (node (node (lf 10773348921001831055364) (lf 122605479264276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361344659) (lf 9002749779680795328532) (lf 133605361344659) (lf 133605361344659)) (node (lf 2072701) (lf 945863679793578052) (lf 2072701) (lf 2072701)) (lf 136349643374616)) (node (node (lf 1433647) (lf 1004406082405629994) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 7748380198661611896868) (lf 68725987057749) (lf 68725987057749)) (lf 3326211) (lf 105564391079976)))) (node (node (node (node (lf 155655) (lf 9150548923247225389096) (lf 155655) (lf 155655)) (node (lf 133603213598867) (lf 122607492726834) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555800657) (lf 828752497295687716) (lf 53332555800657) (lf 53332555800657)) (lf 3490079)) (node (node (lf 12013756563) (lf 9298276008120105762874) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 122609103339594) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181262891) (lf 945847187119161382) (lf 7181262891) (lf 7181262891)) (lf 3178841)) (node (node (lf 188431) (lf 1004392885984198664) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 8707610875103090622472) (lf 15772278987) (lf 15772278987)) (node (lf 136355885498596) (lf 9003002001051137835064) (lf 136355885498596) (lf 136355885498596)) (lf 229392)) (node (node (lf 57727112241189) (lf 891817740586237988) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 828743700665794580) (lf 48933972254741) (lf 48933972254741)) (node (lf 1056863) (lf 6980042832) (lf 1056863) (lf 1056863)) (lf 9150548914451132366872))) (node (node (node (lf 4764852231) (lf 1080983769014026286) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 103360469008444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 8117450188125295378468) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 5838675991) (lf 131955220447310) (lf 5838675991) (lf 5838675991)) (node (lf 4362575929) (lf 134148203995216) (lf 4362575929) (lf 4362575929)) (node (lf 16980517101) (lf 93464394596394) (lf 16980517101) (lf 16980517101)) (lf 3490145)) (node (node (lf 8191210140627507527822) (lf 909832137216704520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 9002839845076273135624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077785) (lf 909830485801779260) (lf 66528306077785) (lf 66528306077785)) (lf 1117010363385823248)) (node (node (lf 57728185999369) (lf 122606553202724) (lf 57728185999369) (lf 57728185999369)) (node (lf 66526426882133) (lf 8117450179329202356244) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 129749620686936) (lf 2023615) (lf 2023615)) (lf 688156))) (node (node (node (lf 9740061028098481635332) (lf 136352327729216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106115288719529) (lf 990899676537126980) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047258149) (lf 90166933520420) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 84628054252200188107210772) (lf 1008923970718318676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459221260487139394) (lf 134155384815704) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8855513644349823500462) (lf 8707709980683172020280) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933)) (node (node (lf 303139) (lf 1004392886789505044) (lf 303139) (lf 303139)) (node (lf 50033618231379) (lf 1098953083654569992) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615675) (lf 1098981670956761148) (lf 8389615675) (lf 8389615675)) (lf 756688305919426584)) (node (node (lf 1053944579064422562) (lf 1004418176765280294) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956933029675210) (lf 1062930883168370708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249018081) (lf 138546787287068))) (node (node (node (lf 113261375774854) (lf 16107913306) (lf 113261375774854) (lf 113261375774854)) (node (lf 1531963) (lf 122608834773062) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 9002839861568947552294) (lf 6912794663) (lf 6912794663)) (lf 3244363)) (node (node (lf 3959660571) (lf 9150566962934502342742) (lf 3959660571) (lf 3959660571)) (node (lf 1622212) (lf 6936642379230459625480) (lf 1622212) (lf 1622212)) (node (lf 16577880243) (lf 909828286778523704) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 1368103) (lf 1004423673115541524) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 7453232284685629177876) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68726792364093) (lf 9002956971651933814852) (lf 68726792364093) (lf 68726792364093)) (lf 9297996766251510611992)) (node (node (lf 855780147877691534) (lf 105014769614890) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12839492374438441861204) (lf 8707610890496253411364) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3293449) (lf 7084369471799921393704)))) (node (node (node (node (lf 1335443) (lf 1135039058768003112) (lf 1335443) (lf 1335443)) (node (lf 1089973376418857106) (lf 1004411580903374904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 140752589668572) (lf 7453331372673524531236) (lf 140752589668572) (lf 140752589668572)) (lf 3227941)) (node (node (lf 1220629) (lf 131954280923200) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 115455096930384) (lf 16980091067) (lf 16980091067)) (node (lf 16846250187) (lf 1062940778773020710) (lf 16846250187) (lf 16846250187)) (lf 3342681)) (node (node (lf 1319063) (lf 860280996443275272) (lf 1319063) (lf 1319063)) (node (lf 14832722117) (lf 765686710423339016) (lf 14832722117) (lf 14832722117)) (node (lf 8121147447) (lf 882808886426894396) (lf 8121147447) (lf 8121147447)) (lf 12214255632)) (node (node (lf 31338833174537) (lf 105014366961700) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045589) (lf 7231970434992514236436) (lf 64327672045589) (lf 64327672045589)) (node (lf 974943) (lf 1062970465587003472) (lf 974943) (lf 974943)) (lf 1080987066072563736))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 891820491177246788) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 909817290588504100) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 12282175639) (lf 8265105228598277226574) (lf 12282175639) (lf 12282175639)) (node (lf 9445602264933595545760) (lf 1004423677276291154) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941733) (lf 828760193340211250) (lf 1941733) (lf 1941733)) (lf 3195235)) (node (node (lf 4362346525) (lf 1004418174752014344) (lf 4362346525) (lf 4362346525)) (node (lf 113813078204559) (lf 7748479262460251439112) (lf 113813078204559) (lf 113813078204559)) (node (lf 66527500640313) (lf 103359999246396) (lf 66527500640313) (lf 66527500640313)) (lf 138554572242960)) (node (node (lf 101716168319113) (lf 1099000915631702052) (lf 101716168319113) (lf 101716168319113)) (node (lf 66526426882073) (lf 9002902902068126203924) (lf 66526426882073) (lf 66526426882073)) (lf 9445859000902036996286) (lf 16912449564))) (node (node (node (lf 11342520455) (lf 119860592590926) (lf 11342520455) (lf 11342520455)) (node (lf 136901614297257) (lf 122608700686404) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852564549) (lf 9003001990056021557284) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 101715094462601) (lf 1008926169741606996) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940565910645915652) (lf 1098999263142862940) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663541484) (lf 7748515317645549535288) (lf 140753663541484) (lf 140753663541484)) (lf 3178869)) (node (node (lf 1351843) (lf 1004400583371014164) (lf 1351843) (lf 1351843)) (node (lf 102158438020456222141603906) (lf 6936714443421567451156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599003) (lf 1062952873401057340) (lf 16980599003) (lf 16980599003)) (lf 1080959578281459736)) (node (node (lf 1548459) (lf 1004423674323501094) (lf 1548459) (lf 1548459)) (node (lf 9224371956382669815962) (lf 9003074038853966594068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17248821441) (lf 1135026961187029020))) (node (node (node (lf 5436088337) (lf 16644964472) (lf 5436088337) (lf 5436088337)) (node (lf 103916399648923) (lf 122608834904134) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577781927) (lf 9002857875967457067046) (lf 16577781927) (lf 16577781927)) (lf 3490127)) (node (node (lf 14698111123) (lf 1117024663345496150) (lf 14698111123) (lf 14698111123)) (node (lf 1622152) (lf 6789140484234552836104) (lf 1622152) (lf 1622152)) (node (lf 9224480056519836713138) (lf 990893079265935416) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131952670957608)) (node (node (lf 96218610196615) (lf 1098959680724262932) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327403610195) (lf 9002758786880050085908) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067245789) (lf 1098986069003272260) (lf 139105067245789) (lf 139105067245789)) (lf 9298023787849274884120)) (node (node (lf 4362461225) (lf 105014769811498) (lf 4362461225) (lf 4362461225)) (node (lf 16980386013) (lf 765702102512386084) (lf 16980386013) (lf 16980386013)) (lf 3195157) (lf 1080969474959999016)))) (node (node (node (node (lf 4630585349) (lf 1080963977804431406) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 105015709204536) (lf 31339772698647) (lf 31339772698647)) (node (lf 140752589668512) (lf 8117414159328276348964) (lf 140752589668512) (lf 140752589668512)) (lf 3162407)) (node (node (lf 10182981044251920580612) (lf 1080983770221985856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516155) (lf 120959097602128) (lf 516155) (lf 516155)) (node (lf 1639378441399517284) (lf 1098969576328986662) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539291)) (node (node (lf 1269911) (lf 1004400582565707784) (lf 1269911) (lf 1269911)) (node (lf 1810635) (lf 7231952413996934955016) (lf 1810635) (lf 1810635)) (node (lf 16712130775) (lf 882808888037507132) (lf 16712130775) (lf 16712130775)) (lf 131954280759312)) (node (node (lf 2751766537) (lf 945846088077295652) (lf 2751766537) (lf 2751766537)) (node (lf 103367511432038939215151126) (lf 846758099712180244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105567) (lf 990907372917162066) (lf 2105567) (lf 2105567)) (lf 9298275989428408090648))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (node (lf 31339772715033) (lf 1004413780731969604) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 990882084149657636) (lf 1990891) (lf 1990891)) (lf 3506487)) (node (node (lf 12282159239) (lf 8265123242996786741326) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 1099000918718709842) (lf 581699) (lf 581699)) (node (lf 16175194343) (lf 97863514849330) (lf 16175194343) (lf 16175194343)) (lf 3178857)) (node (node (lf 6509830169) (lf 105012488110088) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998050958) (lf 8707709954294892953608) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303956283577) (lf 1098981670956695612) (lf 141303956283577) (lf 141303956283577)) (lf 927825091356753944)) (node (node (lf 101166412513416) (lf 1004403883113906214) (lf 101166412513416) (lf 101166412513416)) (node (lf 66526963769369) (lf 990873288056635412) (lf 66526963769369) (lf 66526963769369)) (lf 8658034785) (lf 927847081589604380))) (node (node (node (lf 5033517067) (lf 14630469716) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184537) (lf 1099000917779185732) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906676933) (lf 765703202024013862) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 101715631349897) (lf 131956428505172) (lf 101715631349897) (lf 101715631349897)) (node (lf 12027736546106338197510) (lf 134153237332072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679251) (lf 9002893914660080746552) (lf 7852679251) (lf 7852679251)) (lf 3342709)) (node (node (lf 1351717) (lf 1004411578487455764) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222074355730) (lf 738671708655091732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250203) (lf 107758045757508) (lf 16846250203) (lf 16846250203)) (lf 10201235480)) (node (node (lf 15906349221) (lf 1062972118746890278) (lf 15906349221) (lf 15906349221)) (node (lf 53332555816989) (lf 7231871364596804927524) (lf 53332555816989) (lf 53332555816989)) (lf 3252619) (lf 95668786282536))) (node (node (node (lf 5570207763) (lf 1080981570527608886) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 1099000917913403462) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196222757368004648) (lf 882796793409601574) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244369)) (node (node (lf 51131384569877) (lf 9298167939321234718810) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081278475) (lf 8117306057544056471560) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867093) (lf 945857082723811384) (lf 68727597867093) (lf 68727597867093)) (lf 113260637093966)) (node (node (lf 6715398561535624495238) (lf 860280998322323492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132995624981) (lf 7453250299084138692628) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664527037) (lf 1098986069003403332) (lf 139104664527037) (lf 139104664527037)) (lf 981868287690965016)) (node (node (lf 167130062766120) (lf 1004403883919212594) (lf 167130062766120) (lf 167130062766120)) (node (lf 778331) (lf 7748434241857140441124) (lf 778331) (lf 778331)) (lf 3375385) (lf 1080977171541508136))))) (node (node (node (node (node (lf 286725) (lf 1134999473396285480) (lf 286725) (lf 286725)) (node (lf 102816619585683) (lf 122607492530226) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827031) (lf 7453313358275015016484) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 14161191059) (lf 1080977172749467706) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 122609103208522) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 91265371340838) (lf 7449976939) (lf 7449976939)) (lf 3359063)) (node (node (lf 778273) (lf 1004384089891045384) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 747672310840082440) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135043461982863588) (lf 1062950674377670712) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1008926174237950042)) (node (node (lf 1384489) (lf 882810541331480612) (lf 1384489) (lf 1384489)) (node (lf 64327672078421) (lf 7231952420594004721684) (lf 64327672078421) (lf 64327672078421)) (node (lf 9335178535360133824700) (lf 115455700910160) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 8043744270026546003992))) (node (node (node (lf 2617319431) (lf 1008901980485746734) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 1099000916973879352) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 882795692287361060) (lf 942187) (lf 942187)) (lf 3309867)) (node (node (lf 1220754) (lf 963883575726997582) (lf 1220754) (lf 1220754)) (node (lf 1564855) (lf 14966128720) (lf 1564855) (lf 1564855)) (node (lf 200119438647396) (lf 882798990822244394) (lf 200119438647396) (lf 200119438647396)) (lf 3408225)) (node (node (lf 1826967) (lf 1004410478170505224) (lf 1826967) (lf 1826967)) (node (lf 1941725) (lf 8117396129536604045320) (lf 1941725) (lf 1941725)) (node (lf 16577781943) (lf 8707755018878469062716) (lf 16577781943) (lf 16577781943)) (lf 136347495596048)) (node (node (lf 3825541129) (lf 1004423674189283364) (lf 3825541129) (lf 3825541129)) (node (lf 1108007568553951382) (lf 882786896194338836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 1098993765584797778) (lf 2056383) (lf 2056383)) (lf 1134999473395925020))) (node (node (node (lf 13745036271623) (lf 119859653066816) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524816023577) (lf 1004418178778546244) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 945846088681275428) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 48929945329673) (lf 1117024662808625230) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 129749620613208) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 846777890921480248) (lf 16040911055) (lf 16040911055)) (lf 3178861)) (node (node (lf 15100813465) (lf 1098953083654496264) (lf 15100813465) (lf 15100813465)) (node (lf 1513262256791076880) (lf 74773770665992) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140754200477880) (lf 990895278289256508) (lf 140754200477880) (lf 140754200477880)) (lf 92369177608216)) (node (node (lf 12550791339) (lf 1004413778718703654) (lf 12550791339) (lf 12550791339)) (node (lf 104575551798932480008470554) (lf 9002956945263654748180) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 17249050849) (lf 981897974504865820))) (node (node (node (lf 11745222791) (lf 123159664394326) (lf 11745222791) (lf 11745222791)) (node (lf 1116994424628641944) (lf 122608834707526) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1892455) (lf 828753596807315494) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 828750302635278472) (lf 1135043453861691476) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14430036103) (lf 6051198663690790535176) (lf 14430036103) (lf 14430036103)) (node (lf 16846332147) (lf 909828285167910968) (lf 16846332147) (lf 16846332147)) (lf 3187075)) (node (node (lf 1315106069256880132) (lf 1004418175557320724) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970954113218) (lf 6789149498030877360148) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329366109) (lf 8117513256112264724548) (lf 68727329366109) (lf 68727329366109)) (lf 7084369463003828371480)) (node (node (lf 3154468903) (lf 882810541734133802) (lf 3154468903) (lf 3154468903)) (node (lf 53332555767837) (lf 747687704002871332) (lf 53332555767837) (lf 53332555767837)) (lf 3178761) (lf 123156577386536)))) (node (node (node (node (lf 155659) (lf 1080987067146305576) (lf 155659) (lf 155659)) (node (lf 837769598262853778) (lf 1062972119552196658) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106390194929471084095537184) (lf 828752498369429540) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522847)) (node (node (lf 14161240211) (lf 7896134310629814681664) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 1062960575552520266) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040960235) (lf 945847188192903206) (lf 16040960235) (lf 16040960235)) (lf 3211609)) (node (node (lf 778263) (lf 860278797419986952) (lf 778263) (lf 778263)) (node (lf 15772377291) (lf 9002758780282980319240) (lf 15772377291) (lf 15772377291)) (node (lf 138554908754148) (lf 1062950674377801784) (lf 138554908754148) (lf 138554908754148)) (lf 16106356752)) (node (node (lf 3825541159) (lf 1004411579561197604) (lf 3825541159) (lf 3825541159)) (node (lf 64327403610133) (lf 828743701202665492) (lf 64327403610133) (lf 64327403610133)) (node (lf 1007735) (lf 129749620555856) (lf 1007735) (lf 1007735)) (lf 9298122867041077215256))) (node (node (node (lf 4764917767) (lf 1080987067548958766) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925142) (lf 1004423675799896124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 882795693897973796) (lf 1990885) (lf 1990885)) (lf 3326257)) (node (node (lf 5838921751) (lf 1117005965339295822) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 134155384815696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980517101) (lf 945849386142416938) (lf 16980517101) (lf 16980517101)) (lf 3514795)) (node (node (lf 1318945) (lf 1004413776705437704) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 7231970428395444469768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306077753) (lf 8707773033276978577468) (lf 66528306077753) (lf 66528306077753)) (lf 131956428505104)) (node (node (lf 101716168335525) (lf 1062954526426628132) (lf 101716168335525) (lf 101716168335525)) (node (lf 48934106603545) (lf 882786897804951572) (lf 48934106603545) (lf 48934106603545)) (node (lf 1958111) (lf 134148204068952) (lf 1958111) (lf 1958111)) (lf 14362001436))) (node (node (node (lf 9740061028098951421958) (lf 138551351017536) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 106115288719513) (lf 1004423676336767044) (lf 106115288719513) (lf 106115288719513)) (node (lf 7852630117) (lf 1062939679261392932) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 84628054252200188107210760) (lf 131955757334612) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459212463387459588) (lf 122610311299164) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 140753663541484) (lf 9002857885863061717048) (lf 140753663541484) (lf 140753663541484)) (lf 3342701)) (node (node (lf 319523) (lf 860278798225293332) (lf 319523) (lf 319523)) (node (lf 63227757764691) (lf 6125057704176870785044) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255135803) (lf 990895279094595644) (lf 8255135803) (lf 8255135803)) (lf 8264898033328603856920)) (node (node (lf 12684976293) (lf 105014501244966) (lf 12684976293) (lf 12684976293)) (node (lf 8191345281055680184474) (lf 1098959680724205588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249018049) (lf 981902372551442460))) (node (node (node (lf 1140973577) (lf 138553095848026) (lf 1140973577) (lf 1140973577)) (node (lf 33539064487979) (lf 1004423676470984774) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 846767994779959334) (lf 16040911047) (lf 16040911047)) (lf 3260747)) (node (node (lf 6107144219) (lf 9298140915524447191126) (lf 6107144219) (lf 6107144219)) (node (lf 13289160840) (lf 666607518621007880) (lf 13289160840) (lf 13289160840)) (node (lf 16846315731) (lf 8707773031077955321912) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 88859811084653856798556166) (lf 81370840555540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056095482002) (lf 747678907909849108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 990899676335767620) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8265006119719660945432)) (node (node (lf 1071961176664260774) (lf 93464864358442) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101305051) (lf 9002758795676143108132) (lf 15101305051) (lf 15101305051)) (lf 3326217) (lf 9150404808059149271080)))) (node (node (node (node (lf 106663500726406) (lf 100067235512366) (lf 106663500726406) (lf 106663500726406)) (node (lf 8929061901273685835922) (lf 101161445752888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709958095008) (lf 846766895268331556) (lf 123709958095008) (lf 123709958095008)) (lf 3260709)) (node (node (lf 15944596496403) (lf 1135012667535818816) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980123837) (lf 122609640030288) (lf 16980123837) (lf 16980123837)) (node (lf 15772246187) (lf 1098969576328855590) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 1319055) (lf 765686709819359240) (lf 1319055) (lf 1319055)) (node (lf 15906463941) (lf 6789203534629336137736) (lf 15906463941) (lf 15906463941)) (node (lf 7986667575) (lf 7748515319844572790844) (lf 7986667575) (lf 7986667575)) (lf 688144)) (node (node (lf 57728185999399) (lf 90166329475108) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 7305757411287486660628) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105595) (lf 1098999263142838352) (lf 2105595) (lf 2105595)) (lf 9150593950447406153752))) (node (node (node (lf 11208302727) (lf 16107618358) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558569) (lf 1004411581708681284) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 909817291662245924) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 14429659287) (lf 1080981572138221646) (lf 14429659287) (lf 14429659287)) (node (lf 1153027620231151776) (lf 115455701016658) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2072813) (lf 828760193877082162) (lf 2072813) (lf 2072813)) (lf 3228003)) (node (node (lf 6509830173) (lf 74773166751752) (lf 6509830173) (lf 6509830173)) (node (lf 131405532684431) (lf 846751502642413576) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445950812216) (lf 990895278289190972) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819738698689249304)) (node (node (lf 828755251310133384) (lf 860285396503117862) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 66526963769429) (lf 9002920916466635718676) (lf 66526963769429) (lf 66526963769429)) (lf 8658067577) (lf 1116992771199516700))) (node (node (node (lf 11342651529) (lf 123159127523406) (lf 11342651529) (lf 11342651529)) (node (lf 136901614297241) (lf 1062957277017636932) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564517) (lf 1062939679261524004) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 88520954912905) (lf 131956025802836) (lf 88520954912905) (lf 88520954912905)) (node (lf 1876165) (lf 1099000919389798492) (lf 1876165) (lf 1876165)) (node (lf 17181843694) (lf 882806687940509752) (lf 17181843694) (lf 17181843694)) (lf 3195253)) (node (node (lf 1368227) (lf 1004403881905946644) (lf 1368227) (lf 1368227)) (node (lf 102157552558725185994768402) (lf 7231862348601457147924) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980598971) (lf 1098981670956892220) (lf 16980598971) (lf 16980598971)) (lf 100065759117336)) (node (node (lf 15906349227) (lf 105014501376038) (lf 15906349227) (lf 15906349227)) (node (lf 1810525) (lf 6272640672762163413028) (lf 1810525) (lf 1810525)) (lf 3162371) (lf 131956428505116))) (node (node (node (lf 10035389081661512728584) (lf 16913399932) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 138001394393267) (lf 1062958376529264710) (lf 138001394393267) (lf 138001394393267)) (node (lf 15503777959) (lf 882796791798988838) (lf 15503777959) (lf 15503777959)) (lf 3539279)) (node (node (lf 14698373275) (lf 9298276023513268551766) (lf 14698373275) (lf 14698373275)) (node (lf 1605768) (lf 6936714436824497684488) (lf 1605768) (lf 1605768)) (node (lf 2007157) (lf 101162049732664) (lf 2007157) (lf 2007157)) (lf 11678277678)) (node (node (lf 127005338443943) (lf 1099000914557960212) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933972369429) (lf 6789167512429386874900) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067245757) (lf 990899677141106756) (lf 139105067245757) (lf 139105067245757)) (lf 7896134288639582126104)) (node (node (lf 3154452497) (lf 1062954526829281322) (lf 3154452497) (lf 3154452497)) (node (lf 138553499295962) (lf 765702103586127908) (lf 138553499295962) (lf 138553499295962)) (lf 3277077) (lf 9150449844055423057960)))) (node (node (node (node (lf 2483200005) (lf 8043618181331607306286) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855638) (lf 122607895248952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 846766896878944292) (lf 843877) (lf 843877)) (lf 3211559)) (node (node (lf 10182981046450943836164) (lf 1080987068756918336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516151) (lf 120952655151184) (lf 516151) (lf 516151)) (node (lf 1639378441399517284) (lf 7231952432688632627242) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178845)) (node (node (lf 1269903) (lf 828737104602660872) (lf 1269903) (lf 1269903)) (node (lf 1941707) (lf 7453313342881852227592) (lf 1941707) (lf 1941707)) (node (lf 16712130743) (lf 9002893916859104002108) (lf 16712130743) (lf 16712130743)) (lf 131955220398096)) (node (node (lf 7046766629) (lf 1004418176631062564) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038939215052822) (lf 8117414150532183326740) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105535) (lf 115455700959314) (lf 2105535) (lf 2105535)) (lf 11274616860))) (node (node (node (lf 11208417415) (lf 123157785346106) (lf 11208417415) (lf 11208417415)) (node (lf 66524279136297) (lf 107764957970500) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 90166933454884) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 14429642887) (lf 1080983771161509966) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 120952655151192) (lf 614467) (lf 614467)) (node (lf 16175194319) (lf 7231970454783723536440) (lf 16175194319) (lf 16175194319)) (lf 3211625)) (node (node (lf 4362346513) (lf 74773770788872) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998018190) (lf 9002857859474782650376) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140754200477940) (lf 945859281747066940) (lf 140754200477940) (lf 140754200477940)) (lf 981868287690506264)) (node (node (lf 101166412497032) (lf 1004406082137194534) (lf 101166412497032) (lf 101166412497032)) (node (lf 12691900407449987498068) (lf 1098959680724140052) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 8658034753) (lf 105558753935388))) (node (node (node (lf 3154255887) (lf 15033172052) (lf 3154255887) (lf 3154255887)) (node (lf 136901614182553) (lf 909835989198389318) (lf 136901614182553) (lf 136901614182553)) (node (lf 15906676901) (lf 765703203097755686) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 6789122479188201341064) (lf 1117015860944044116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12027736550504384708614) (lf 134148204068959) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679219) (lf 891813886658396216) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 1315073083908046852) (lf 909808494965243924) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605361377491) (lf 8117306064141126238228) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 107759119499332) (lf 16846250171) (lf 16846250171)) (lf 117657945423896)) (node (node (lf 1941669) (lf 1098983323579875366) (lf 1941669) (lf 1941669)) (node (lf 68725718605909) (lf 7305658340891777351716) (lf 68725718605909) (lf 68725718605909)) (lf 3285391) (lf 1080959579355201576))) (node (node (node (lf 5570453523) (lf 1080987068085829686) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 111063492853834) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1621353597059760168) (lf 8707745999584586399782) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293521)) (node (node (lf 10478164982626875818004) (lf 1117024664016584800) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 58829174300683) (lf 738665112659066888) (lf 58829174300683) (lf 58829174300683)) (node (lf 13724918087124272316500) (lf 8707809059874974351416) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1008919577168183374)) (node (node (lf 8486322024707362447522) (lf 1004396186398179364) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135158341) (lf 765693306419363860) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664395965) (lf 108857557385286) (lf 139104664395965) (lf 139104664395965)) (lf 1008889885857841176)) (node (node (lf 167128854757392) (lf 1004410480989077554) (lf 167128854757392) (lf 167128854757392)) (node (lf 778327) (lf 801730899531415588) (lf 778327) (lf 778327)) (lf 3424537) (lf 963862685006069800))))))
set_option maxRecDepth 524288 in
private def p21379 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa942ab828283e70aa40f9484d8896120241cc1ef0bab13242628442859f0aec167441d8ba2107215cc5d505711d9622582d28eaf1d5c3b28835048e20e23b2c239048221323abc7650eae08ec3ac4e3b8b42165c2a34b0d961a064c5a54e39816e0e9a313c2bf091a189c71a4e37854a139c275827e9c6b054402e81c485ab114416a46598d461962719c113023a039a718c46502d517e635185f89c5f15fc2854e2d8cb617ee32385fa8ac710d421b85629b7f11dc6df4e2b854617540a482b49c5317540a482b69c4f16ec1574e25857611441684dd5889e3752711c5530b8616d2710c2c50812101c17440e98baa03a270fc05d038518c637386309c3b05540b540e98806052420e40e581ca04540744e1b81220dba10fc29f043d38662a486529c2f00741684e15858a00f403582e89c27088c6df420b802e3704105822e9c231a9c301c6ed0c05154e2a98551088506060ab81809b7f055c6df4e078546173c12882b89c0b0a8c15c4de9881201ac6f4433d858a07cc19e804305d1380632686ad8d5e1ab265bc2970b051b2e04080168d7f13cc04882128bd31394221851b0a19178e1cb807b013d059622681648bbb11b401882de8bb3184c2a4c6e90bd1127e26084d488bb34142ec8b250a9230340d286bf0bc633a42228cb708ba341c24481630c2a1774365849f196e11746838e011a12159c70345498bb2119417b45458a9216642a246bf803a006c35f8cd68bc717645928e011a1211142f182bb1c09178e2ec8b251c02342422285e31c0b335c232845d181a341c0d283151a06159c0b184210cbb382430a45e39c02342432e86550cb217742f186cb0c320c746818e0508be341c707c567084138162ec8b25088a188c6064cb78bb20bda338c6870de617f232ec44505a1188e0d281628bbf37e432a45db9bf218522ecce011a12176c21984310bb2303400b8623033e177a311c4dd09be33f40488cb68bbf17646068671171e007c7008d09029a11140b286170bbe1b6430a85dd0d96188c66b845d1a0e19742b383950a0119c62ec8c0d1c0234242ed84330862188c66b8017010a32dc26f844508ba341c7028161010e33f4338837b1c0f0c8c6814161829a0582702c5d91b9b067c60646718c2a185c2ee85df0d961b6428085670cbb340c18a8ce90c4b122425046238bb23034011814d0bb638046848445086610c400b86230cb2178c30c819f02c9059e0a681668bb3176c7008d09086610c400b846519ae117c683844503b607446638ca10ad2122c24f86c70d9617642ee86310caa0aec6fb8623171e37340428cb68c470aec6fb82d5171e0dfc0438cfc8c3b122c25045db8cba187468385db198e076c32e861d1a0e176c663862303aa3282311c65d181a00dc633818d0c3a341c0a7803919c211a401281e70c4a375a30ec45f08ba30340118cd68bb700dc6338193088a38046848025006e319c01c8ce108d2004c32e85db1942122c2b4861d0bb219c230ec48b0006053c219842f0c3a188c3188171038a373410c826d042e32da2edc03718ce053c22281d1181a06342ed81608cbb383c650865d006e319c7038cd71c0a303401c8ce1057a111422f8d0705a219542ee86cb1c0234240e78cc70ad21082707c65d006e319c7028c0d08be341c01c8ce108d200947008d09088a122c0a781db198e15a40c981e7093e05bc6e186c69c1b0b442528e0b8caa382636f86ca9c0b00dc633814f088a3812703c14f088a11946068e05831a059232ec03919c20094009865d19ae176c35fc4651819197630c85e30cb218442ec865d08d20af47008d09088a10c421782df05a60e641bf836b19f9176e01b8c67031a111430985db0d7e00e46708e0388d211fa700c44508c611846068cd70576008c70086190bc619641684e0188c630342308cd7004611146ff4dfb9bf6188a6ffc19f02c537f629480c1045d37ee37386509bf3177436584a09bef1154010839705a937d629480c1074d37ce09b8111081e182437986a48bef1b442fb4df18c021abc3724def897e1352370c117022a07cc2d4823089b30a7c0558515044214e431c86f30dc1129e2aa83d08947100c20e4421894e108425144d389a6166c26c4ded89121292040c083010204b26f5c4811bbb377430e4de989960cf20f8c2a903e1162620484cb0681161e2c385970b1136ee0ad8dba9b9700240018dca9bcf102419e4de588c635f26f1c6210ccb1a8c3324dc59b8a188a334c6e70cd137862ec865c9bbf001c000846b02dd373600380051b99377637386bc9bb71b9c3114dd98cbe19aa6ebc0070006122c0e14dd58ad21292342c5df0d09374e00480011ba311a416e4dcf8bb61afa6e6c26f09be081231ac5df0c69197e2ed865e9b97122418246718d8e1292313c3050ce2189a6e4c4a51b8f19a46e2c6e70d8d1896312816e8c3f1ba430f41ed855207b2338c5e30ce1189630f86e90c49370e373861c8da7021c05345f18da617c205fc0bb017e005a6e0c0bd0172005a059c0b30162005a15bc2a3056d36fe02181829b7b1014185833c8a230214109450b8a2210bc285472387720edc1d5878c8e431c9c39183b10e4136ee04284eb0425058e0a681628413055c21b8209030923ee47d83b7075a23a247dc8fb075623b26dcc373070a2f0a6dbc2bb071a0b3a6dac143055d) (ReplayFast.packedGroup 6 0x3a2e1468e8a9d670724221441187d216e42084eb18b923962757c1c70b2e166c141811f1d0d3ab674385a305053aae076854d04e53aa635c86489d4f104c752ce67019d3a8e6e786c89d4301140b681ba9d3f116474ec023059a058c74dc61b0cb53a6609180de9cdb0abc73680ce9d2f3704118406580ca0cba74ac56107a93a4e0a282591c093a466e0822a9d1f145c746c0af073d3a2e07683e9026e39ca744c0b5045d08362ad80f3041a0a12743c1c703e13a1635f828490eb21d4378c4b109a5153e2a786f09d0702d41184e81806e060273fc30b07a539f632e84a49cf70c2c6f44e7981ee15841e94e778132040273ac2a9081237a42da830d09ca110a739ce11020539c670084109cdf0fd420d4e6d8c02193272fc0ef0a96393e1a683c89c4f132c0f84e1f8246039a70bce3105ed052615181489c1b051c2514df38cb218326e8c03905d936de019803502591b6e22a86da9b6b0b841d44d6d8b7223ee1f4840e907313040f74773812213cc10a47658026029a3a4c2a91cbd0cf6154833c8de70b243b9420b854e082a376c3fb1be51bae15d8e0c8dd312f447d46e7855220e2371c1571c9d1b864048d6c89b3090426c40f187fa03c236fc01d0ec9189e02e8626846f1d2411b46d98536389a16ac2bb05a91b4615d8e168d77123470f46af82321b82351c2bd1ba105960a681648bc700842f1415f829a057a0e2c1510389070e0a881c286130afc184441187f6104216dc2bd05b50b7e15e82de84430a7c1104171829e05c20b7c14f02dd0c1615f8304840b054c1024675853636d2157c29b055d0b4615d82d08c9f00846db42cd85760b321acc2c106b10b7615e82dc86ab0b041aa435d85820d721abc2c106ad0f1e1fe83c6865b1004196460b8c9e182a322c64f0c8918fe327863e8be7193c2f941118d5e0442302c6af0c09191e35786748c031abc30040118c8e0042317c6470c5d186e323861a8bdf191c2f745e18d46178233fc6a30cfd1a2e371868a8d731bb437546998dda1a622f2c6f30bc91a5e37986968d0f1bcc34346738de619ca31cc6f30c711ade36886d88d431b4435046938da21a4a320c6d10c8119f636f867c8cdb1b7c336462d8dbe18b2347c6e90d1d19ee374867a8c571ba431546b38dce1aca2ebc6e70bad1a06373868088531adc21446b58d6a10a2359c6b30851183e35d84288c1b1ae421441118c1a0442305c60f0221182630581108bcb182408840118bca00422f0c5e10021175e2eb801084e30a741384273853a09ca1e4c3fd07910e761ff839c873f0ffc1cf433188020cc2197c401065d0c0e15f8302860f0afc1834301857e0c021adc2c106b5103e1fd840e9b730e346dc4e2d828638b2253c405094d1076201841c857306c43f7414982920ae220cc4030831391e0ab8e469c73101c71c4e5185923942709c4771c2538d62468e349c3713cc70d4df7857637da2eec2bd0bb937962328de483df0aa40f7434188120d021e6c40507990c4e16383128a23056c288433b88120cea19cc40906710cfe204833e845b0a9c1164231854e08c2119c2a704650d9e1648366850b0a94142427f854a09fa13ec2a504f9060e0ab818282ff055c0bf418582ae0612107c15b041d084e0ad821286df0b241b7436985920da20bec15702f90ea620383a8874f101c1d3422b854e08aa117c2a7045d085e0ad82168423056c108421582b608520e6c15903990ba616282e886db0b241b643a3880e0e8a1d2c40707490ace15182b2856b0a8c15a42b185460ac21eac40507a90f4620283d0879f10141e743d3880a0f4a20bc403082d105620184148837100c20d4e57858a395a721c2571c8539161648e449cd7118c70e4e3182aa38c26fac4071be91afe0ad86be9bfb0a9c6fe4e69819a399e35485ff8dc617fa732cdbf05e5398e0f6806700b1398606d82f69cbf021c0408e391c29397601082d28c771b8c31d416b82fe10ac0b546db89fe0b4c32c86da9cb701ec1b54e59828a0ada72bc04308ee0ba272ac067002d0b4e15d82d29c870a9c28f80b5045d38b61fd85c1081d181e2e083b907ce02643a58e110c0d12ee25d84ce901320241ba838f07162ea2404c80907060dfc5d5480997820e5c6b242438592090a3f6c7ed18f60e5c5b747ed871e0e2c5b54607826a0a2407681008a9f193c30340f181e2153c1a683c88f13390c6148b5706fa30b2209c3fb08251d9e1db83ad101112f61dd83b7075a1e2225dc4bd0976110a3a5c3fb026e0f9c20747498ece1fb43a5823b0e911fb612382410fd91d9e124823f048a1d9a6b6cbb31aea0ddc6b6436b8576008404e8e2d05a5090e279836a846f090c11b4e53880e149417283a890f7051c071436b81220daa140c2a505011fde089811d01bd1fbe01b80588ee70db41b380bb075110660a3841884871dcc12182390fdd1dce3fb823d10f51da608d812701bd08de3b48753046e1dca47dc72311f60d344794e51810e0db2727cd411c8d39360518e4b80260162724ce4906f20dc46154e4998860e146144c19983a30641b88c1a9c8f00dc0c14e45880a101c1b34d4188ea11c42da420382a6080a69fc2c9010e0daa07ec0fd1a820ddc6a340fd87120df407e8d3e9c87390c5ad837916bd390e1c9838118893906164836a9c7f1b0c2f6c6a30bd90a0e15282829c7b)) (q (ReplayFast.packedGroup 6 0x378432c82df059a0e6469f899b069e0de435a89a509120c744c849af8b4e08fc79089f7135226344d7846914520c7c484844b1322265478c832b030e374c6f086bd08fd27de001823f1e42295c18c832515522a3c56c8a770656374c330866d060a12340e889f694af08fc79d8f468b4f3cd42d38a2914fe077c52b4a7f847e3cec2d8859f064a133c554894314c701cc38c4a29930e0c944d745a78b4e3cd44f385a7030e3cd411f8f21135226344c383191451279e2d8859f0936134411f8f3b1546298c38c848b0912279c18c8a7f00e624b2551ca510e3f1c7c18c8a8a94c708fc79d85b10b3e126c26881871e42111c38c84a10d92373c54e8a6300e624a238fc5b1047e3c8409482f90682167c24d84d114e224f4551832b00e61c7a54ec4691457111c23f4a29932212244914a039e5a1b22491c44708d2246e23f888b9d4612822d3cf35047e3c8415282a7055205f40bf8025086a07342d389a9131a25f44c387f386320c944ca8991135e1224195805d0d463764182462780e63d220b5c15702d5169e11f815705520a9c0b54217847e085c78c8f210b62167c0ef81db09a2169c49489251236248c18c826f126224b419586268b4f169c7a480731405169e15285a7145206ac13787f28b4f169c152859f064616147a48073155228ac54e826f0ada222a7a4c1ab0e213cd6165823f1e923cec79c89a905a2194c6e78f3b1e693d2611f82cb1e8f3c841784f4582ae0a9c154818702d53d0e2748e409e8301f404e46eb8ace1baa6f6c56d1bd92426011801d12113cfe274844293cf279c7948a38909b030c1b541ad835a007432d86530bde373c026824110993cf62f7804c9e7706c478c4f399e72113422589869e73294422c89a89e6f37c40664f359e4226342348f19030e11fa72dc3971cb53cce29788749e6313a469f4f2f8afa143a75dcebb02c1085e15282a7055205f40bf8013042d083e15282a705520844107843700260612796cdcf08fd3cae79082a70552119c2348185006e24a2794c2a50552125c0e64f278036059275cceb908fd3c9624586b29d6f06bc70e463d9d6e18f210bc437042d198e34286629e47113475d81648bc3178430c4f21854e0aa478fc477008606126f6c45302ce19746f649d788b2008c4eb4e9b9d36059a78ec46905b53c6e02e848d060d277e296838f09fd275e487816693a713a4283423f847e16c42cf82a9054613444e549cf888e12824e0c4eb0421210e144884292f3134443b423f847e077c4bc46f3921e058a11fc23f030e275c22686f31382008c0b2890f8c32196416847ab89d215ec28746f38de608fc2d882a705520a8c19287ab121e015c13284f11397212c40d81f90e311eae19289d7089a08fc0c385b10b3e046400d81650c26373c24289cf0946133c43883b710c11ea63d587a905161ed24ddc52d10e911f63098dcf0c2a3824226847c936f058430a86131c12373c23ec4a1084611f24a7c53110e9205e02b80e68fc3138c03f83588fbb021c05246f382ba06e411f45b382ce13fc35b8616847f08fc15382a9054620d43f081f5102d08fe15382a3137625e411f8261139e1f7406d894f0b6626dc22689d68b6716cc2d6838d07120ddc1c789c113a6272c4ef846109d2143c17583f30de526de15382a3047e09843ee80db129e26dc4dd8979003e030c04e85f70c2e058c4dd8979033e275a4dbc2a5054e01e403d820f136d1f7648789d7137625e400d82a7054608fc13080c3055206940b287e50fba18642f681f900a108fe11f859f0b5a151a4ddce6b1e3608fe15382a310ea098c4dd823b047e1f9278dc59f0b5a14fa78cc2a705523c5e01b817c96f7008c00f8b7a9e2b05640ab81ee89e3172c26844ed89e213b2789c1f103e607240bb84429e2316641d44f0f822e379a786c14505613c2e02685d902c53866013801d009a38641674f0981ee15841e84e6f828e171c7374e3d852a38f2783c52704653c0612d8f0082070fa40814f058c36183a403c3e9100d3c0e22c82d29e03173c7024eff8352066c62b4efd9dfa06ac0ce8c0e9dfb2ca40cf8af48c7f18fc35846cb82b21b2a739c13701de0f74739840e9def090477b4221848202ac28a82209b673bf468785311b653bf629685351a253bee1da83bb11993a9e09e8ea69df30f6c3a24ef781563bda045c08f011604b277bc5bd027a0ef475348af8b2e135a393c8af06861c9a77ac8ff0e660d0c4634ef3899601ac19f4ef185d606fa777c4eb0a193bb60e382829dd707641414ee9804e05c2771c4cb1dc53b9e06083a89dcb39540f94ee380d607ca050c01301413b8618585970b360f4c08f8de69daf093470285990b363b5a76fc44b05a13b762a7856e9db702dc6da4ed9823e0f4a76ac17303de07b42d48ed49daf05cc0f98ed5824608c2756c2911d59389e0358e269da7373c3294ed1808a05b40de4ecf85c20cfa766c2e106713b2e6a68b9d072e34626dbcdb700b139fe2aa8e7e81a304dc1dc809901a21d2a764c0b501c53b1e2e284d69d8b10b421e850c9d5f1a643534e9b9d360b4a257c5c5095e127a756ceaf038e0adc08981171d593b0e08b82b69ccf081c00b40d19cce0342760c4610a193afe2cc85a10b093af629085b489db13b42da4ebb89023ae66e786129d6f1ab42094eb589ca1432099c1330822) (q (ReplayFast.packedGroup 6 0x115415d85e300f6140427f813101de1384102820307c60f2414680ab0d361a7431d86450c1608840088eaa8c131a2c30446e9880e101446c88ca8c1f0ed456243538072388217eca8f0c1e2954228849b0b5e16742038405154e133c46b86e905fa0d4c55c8a5106d2169c4b84353951e183c52a845114ee0d4c1a888db128229fc32882cc94ff2a3c3078a5508a22b745468489057e101c2048669060a0cac53a8e570072276c710814f08ce1aca46dca8f0c1e29542288add151a122415f84070812007436886510cd20c141958a751cae276c0a780270bad0bf646b8add151a102417e88ac91af183c5458a5491630dcc5624799872e0dfc3cc89708c1f0c8c307477d86ea2b12374c4050b5e167426788d68c1f1ba455c860f15c22a3c24d8add151a16942ce8405159e16041bd83c50ace236a374ca5112e22b745468407080a0da47228013086e388453a877d0c1e2b84547849b0b4a16742048323159e16041ca85671161183e53f8ac508c21ba453b8127080e046c204839b14ea395c4ed82eb12820384073860f0eca3882307c027029e2b745468a8f09120afc374843708ce143412f82571cd636ec4d68a0d08a6006c0c584e31e7a183a547cadb080e10147698ab914a20da452b897100f22b841938acf072a0c945478a549da72b6c56e8a8d080610141938acf078a2b141b888d5081a2a9a46cc403080a23542ce85ab158a14fc1d888d89d7329444b84add880a10241898add157210f47224add94ee10242028319062610d42038409158a261c56e48e1880610143e688db07ba2382751c59d0b56151a24bc4050812125c1894e9b810a376627582149a7f17dc32b82ce8f2315fc1fb46e98dd22b123bec32b154d1ba63748a7f14ee34fc20184050f220eac3be4d3f869a1d72374c59d0b5634fc29f89710dd21e665288ab88dd329dc2018407080a2b1437487989a7f2b8453b859d080616ac562853f071e1e663c183b10efd1e4e2038405147d1cfe39f87990f220fa43c9479987ba0f8c3cc4add873629d2547c45506d529de2d7859d14ee12c42674a778806101c53b88f095172a3c5458970951f29445478ac495b30f04554c68f0ca52a8e2d7859d09a12a3e1b98ab895170e5c1c08ae114ff295c55c4a77954e101c20488b706861caa538c5af0b3a135a1b7c08706dd297e1de8efa94a3101c2028a5094af13a47224a51810e0da251fc2c91c3528e622f8e1c922b158407b82828ed70a3c146876a8a9b1224228891489c313842a68204946b051412e8e048e83055c0aa81b88e7f1cfc77c87409453094c1184a0b9da611fa4fbc44b13eb14d40cb848093db11244ef49e7806205ba4d7c52d077d26a62aa83cc934b14b423d471f888e1c7a4cdc46900520b724cac223030526462358ee8931b11a4240498785d200e417b4985879639424bec0231e05252e22b84df02c6080c4a1c6310c2124c603f8930927b11640118e9a9263138c1ad492d83ce1aea494c45b0a1d2496063804c801f003c10247ab88b2008c168405b89161292015c45b0f5500460a7805b00560042441c28d1105242648486cd0949246e6e1816e922b177c169490f804e062c78549098cb237da2d3c07906d508fe0f381fc841f186c0b041298bb60582004c009041e04a4226890902c6184c6e78e030b4e0c64192820f001204a4226823f1e4229dc52f848909421b3c30d8163030e069478c8928921304a40cf8008910f113431347f3889a067c38fc1630ccf184c6e78e028b4f083c0048129089a08fc79085a7146a11a433389251e32061c3134667825208fc7908a3508d2002422681a50c4f3ae40b145a7841e0024094844d1bfe0024094844d121d083e004801b004604a4226823f0b4e083c333861b02c2061c78c83251249083e11f81290012006c795802300023c841928a35063e28e41078a3e8b4f08fc0948009089a189c78c81870b4e0582313c0090036008c094823f1e4224944948943063224c41a7892c8b4f184c6e781290012067c11f801b1e56113423f420f86560b720aec0c9013904a60ae8ad902520024229823f0c4e3c640c381610c2a38242528565054e0aa401b818508ce05347908a71057a184435984370856083c50584df0a1e2b720aec15d0012008c1928a5082bb08fc3138f19030e00240af86190cb2057419285a68c4f08fc790862715b20c941784627927a057438f8a510c4e196c30d8009042f006c10b415d8012057479c8453064a2b62313c00900360b422d3c2d114a1085e0ce81628253122c24489f51e522a2a004c9af0b4e08fc0048129042e0074228893d1e56074448a8f450916246a10bc009135e08fc7908aa3042e0c641784217825200244d7849b047e3c842d8859f0c4e1fcc10b89288c4f126c2d8859f125a085e267821713ce189a3f9c9af0252169c1a7821793ce085c0e889ec869f0cac6e58dd91ba504a600489af0936169c000823f1e420a942d881290b3e0a8c4d4898d1212261c3f9831912fa0cfc4ca84cf132207541958985110e224c14487c8801326bc2d38003047e3c8415382a91e3200dc79d8187030a26a44c684670012261c18c8995132212241958a2b060a19b43604009847e3cec78c89af1352111c15382a9006e061423384371e4226340c385a7001200040038021129611fc35e86c31b9e) (ReplayFast.packedGroup 6 0x1a6a212c9c506b306bc718422386b2191203dc2190446280403d8202804b11a4235802512ca19121e4c9c5036600dc4ca402588d211ac012835994ae24aa012c60f0806101c012885f0766216a012c35908c2183c1e4846908d6119c21289130bf218d417e8e1d035e01f400c8187138a027401285490be917e623584691226107c233801b034a058c30c85ed004a0bd2212c3c908d211ac212846705d6271446d81b3006e265410c8e31140218d403f82030c6e17e43be842901b61fba3bec01f01390d663be860f0792107c21284030f0601f4010836b05a6194434083590766217a3c1c4291cc202a2307c46908d61e0c3228a570c1e24ac1b9877c8f0711a42358375071e25e4495460f88d211ac52b892b06e20c8c30743c988d211ac34d898712560f241b883730c1e0c8c3be43c988d611a44b6878d05fa18d40d1869b0a6a16ac2ce8547024e046c1e48783102e20124c3c78d12f3294421449739402395c4dc478d824e046c04a80e308d211ac34d896d019216ac2ce85470a6a100c3cb84070f1a0eac3c1492b880e10244e68e5714d1009671080250099244e20384091256395c489496589ee11a4235896492db101c2048a151cae26f24b5c307002219144b2c59d0b5614fc4dd869a92c30694793492d8c26058a46dc1b31c8d22c604280a6906706340d289128c6b101c20488da884f0544496430788520bf40088a51060e267c18f8325064e264c4c589a708960de416686510d0213844c0842909d63a6c2d281211dd6116c79743078852004431a88330a56294418f8325064e28f45238a4f078a22c418f8a3d078a1df422684070812290c1958a371cae270c0c684810d7a1b1433486810c36058c0018005060e109c1ad895586e2292a458c4050812215231ac83311621bac2148011064a113452881270b561df452389c312aa08c45098dbb13fe138c03f821b040618cc31a861f0c2e05c4000816292ab21d452589530186036c493801b004e3c2a4a9c403080e23464688efb0ec123461d883bd0ebd22c620484071cae0c9417648338dd6004440fc44d0de7008c37946eb833e0042214c2fd002223444a6844d085225cc192895b00460b443298dcf0c191ad611182108c1b11340cf847e8853004417e894d089a22c440f89770852258418c831d12b625b401186ea88530bf44a6814d103e004422688b111a225dc41982bf0852382435a8dcf08f61274306856712b60c8c4b64951880a102418948b18912122c4b0849712a5207e506849b05fa253400885af0b3a100c202870112b60c8c4b6831912c20f14267896511f210344b54701889a008c168865b0c3637fa17ec011103e208c46882fd08c60c8c4ad844b064e25cc18e89611c3a061c501862485fb208c4bb88231066004422488d1103e16bc2ce831d06460c9c4b0895b12e6133c4b282bf09121c0435a860d05f91c062038409029e1c044a8832b11611836214860d1c12196424e84fd059920ce203840509ba137c4b38a3f12a9208e40f8327103e208c41983231cd602a4203840900ae25661788e57037920ce40f859d0b4a100c20283f7105f076c2c1482d930e0bb2411c81f01520c8c730482182a2111c792481f8b4a16740ef881f03b6161240fc83303be16bc2d2812b0b3a100c090840512b2288c0ed81d109a207c414189791466118c74d8eb710462b4c4ee8a3113f2283c0f3826f103e0f6c410482382421694141812b0b5e07c44168a09145e27cc4ea826f03ce208a416c12b0b5e07c420184050ada26fc4f281e7105a0f6c4174a3395ca2b5c2b68a329447288c751850a944725e45728ad70ada076c519497992f2159c2b581db146125e6569856903b628ba4acc1df0b5e16744bc483392da077c4b985af0b4a04ac2ce811b03b607444ac858503e2134415b856d114620cc0fc8734941b295c4b349e1888e177e2ef82d0935b122c250846b140525c602b82f492bb061c718494f81b602924a0c0db015124c619583f8920b11ac013819902dd239629a8ef491b711ac23488d992f6395c4c748d794160b42468c407081211ac23489511163395c4ae486f90de14bc2968a1e90df2b3429a8a268f3314b454346878bfa1a1c1cf477d880e102423584691386395c51b46e994a2291a34ec18d02c91a6e203840913a2395c5364645880e10244f08e5714f90dbe203840506dd183e203840908d611a44ea8e5714dd178e1f2886e89c30f1449842fd9b9e11ea102c1b51c39004617e80c3040a2b3c00880a912e10816102832314a90f262708403080e0f2446844e18806101c52f40118022081452a8a5715720bf4201840706fa2b14063894105d629d41cd8aa7081a2332102c01114ae2ae4458820487f300c423682dc840b0814201885e840b2b1417e83b3080e216a008c01114aa0c8c567820515c216bc2d2859d064a2b6c2c084cf0ace23921e4c3b311bd0816570820512e20e3c562420595c229443be8ab880232b843cc8ac500222b842ce85ab0a7e08144a78a22840b00744a08023135a0bf4061859d023606d40ed82b704d50046570845505a6195c35b801109ba13fc17e8ae10022137422a82d30ca21a04102807d0c1e0d62102c97105fa030c05440118dd22b8422a82d30cae1adc32886310cb60bf4482840707f2101455c82c91c36283475c84df0bf6)))) (q (q (ReplayFast.packedGroup 6 0x2d1a289c5c11ce219d21cfc513073d18f609e863c946702ac066463d84420ef431e4a3188d23c8a514c08d0259288e2b685691a19285607b80f306d9283e0678df10a6d083e10786c4941b108c2504a09818208c2501c02302c5246e48d86109403122c25089e78d8e1b3c6ed861b1bae058a496c46d13cd228e04688a28c5718ac49649fb821204024fcc5f50a1504161f484111c2204124fbc8590e3227ce1a1887093d706a40c78bea93cb21d441b82410ec500fe01f818293bf04ec73644bd897a271c47149dd8ea2204c1da880a93b70fcc2c049d5808606024e8caf303262bfa4e6cafb03222f9a4e4c1ab08d6241444fcddd08fd224e4498343113d23fe47f89c790e20ef43b148ff91fe1e6c1dc88e2914709d410a489d912a22741ef88a2884b0ef421249c5989a064c5f346658b7a04f41de841285ab382c16a46218c4219942ee42df9bc20b7a4e1ce2d1c0219d24dfc52f1b6126f60d58b0c91e705cc47949bb8a2a14e24dcc073182d266e6f98df6932b32740c88b4c93230224109498f8846273a4c3c46b08fe1af43618dc30cb2377c168497b8a56142a4bcc46b08fd25ce50588dc867b385419e412988a604a24b6cf15002d22be2ea8f12887f168c457420b887e082a391c44b1d3911f60cf847c820704dc08146e39e321b8a25ec4bd0e4525ae00f816292cb112c72e495188d627da4a5c4470c491ebe1f08e5e817b02f43d7491383322642479c0b51451104609b84108dbf0fcc73f46bb85761b7a0a8c1510d7519d62e08674904702544114307860e276a46ec44b0da1236677e819b03522bfa462c01705ce0ea245bc081014d22b62948ee6843f145410f481f8b86151a3ffc3130651124e2498312807b00f409647af82f208c20d3c1a71df905be235816e8f2f055c16284770aa51e361dc83e717911e0e14487b08eff0a243d747238e461e5c39183af11e51da60ef84d28c8b130c221441b87de0c2c770841b0226045c1e985a31bcd188e2e1853e8beb173c51a44db86ee0e3c1c684db14b90dbe549849713f50da61b78a5700f60c8c2fa83190b5e16742038409064a133c1b48aa1156a2a24195839b116d0da62d7859d099e100c204862315060da454b4623880e0e6c1b888ce8bf30dc446545f586de0c8c18c8a5700f610142048a8715822acc1e2832515462a6c19588be8a930e6c3f045098ffe0ec440044db94ae291a21cc4eb0a1110d62318eb6884b16f473943c9915a23741a18724860f2744183836f80f60b641764307860e0c8c4ea4307860e271c03d840308120c9455189c906d3103419588c4860f01ec16c831905d90bfe0e38e3c82a70bfc52b8153071a0e04559415385fe295c0a98a4706ee292a17fc307003e054c03d8025080e1014204836f138629741c18a470592386c1b48e4513fe01e421b84db087a0c4c51e82ff124e0f2446d8219033e252a1e4ca5d0b3a16ac2a08f3314250bfe226814d057a00a431186111bc2175c35982ff13350c1e0a9830706de29741c78a4a86df0e5c1c68acc860f0c1c0a98a57148e0e34559430782a601ec1c083831316270c52e85f505b20bc20a9c32302a6295c1838ad7071e2b02183c39507122b32179c2d905e9054e0a9822387120df45594153956a0ddc560407b84460afc03d815305f901ee1838223057e0bf403d8913012a0bcc538836f084a1da21b7c781018a10944b642f3860e01ec179430784460afc17e815300f60bdc20484071cae025448985af024e1674201811b0d3603844e480c70efe10343c089d50642133a15fc407081223620a9c1530d35088e03d8913003618d20a9c38f06ee088a03dc3070b3a16bc26b89c502a601ec21a80250bea263c226819f12a2298415f863708510afe15f814d080e10142048a5112562164434886d02c20bec1a88f04860f10242038e5706de25ec17589c30d360c1c214838d0896008416986531b9e01ec215802508fe061c70e436f8812101c72b82eb13861a6c1838429071a112c01082d30ca6373c012860c860f10242038e5705d6270c34d815300f610d404a8a5105fa0c1c495897b13ba0dcc4a880230a9a271a0a9c07b0872167420385ab081219141b781531cae0bac34d853f138614b41c589c90806102439388de86df101c20284dd09be24ac70d854882a70f244c7814d138a00dc322844900f610ec21c8437086a00942fc87830852067c1b789511256298416086b3091a27ac00b808502a615223c1c3c90c6e263a2fcc6bd033e1124012869b0a5a12021e4c9c500f610ac1a9c1b11c3901ee2ce85ab06a6271403d8549079225b43c1898f0bea17e23c1c07b0a920f244b683530b3a16ac3c18a370f1a17e62fc86448f1b16742d584610a8e3bba3c1c07b0a920f244b681a3103d057603e837702b901ee1a989c5006e00942d7812b024e16ac100807b045e060c0c281870362263c0f8844d0f06191452b892b09c6054e0a9849714c20afc0b086110d6612240ec8a788f0725b42ce85ab09ee17e6297854110e901ee1a989c511b606cc74085f90f06263c4e285f50c8a11244e284df00f618c436a89df0d351e0e2fc8637803e18d6012860f889a067c31345f9804a16bc09582fd131e11340f8896b092e183453c8a610d82382431243c986a60f222fac1b11cd51526203840912e50096234846b004a) (q (ReplayFast.packedGroup 6 0xd1c4ba802108020fec56f844b0d3f397c16845f98cd21a7a1a3c34714b617e454886ff0cf222ae20083fb06891bfe20083fd0cd20c04244832515c517e61a38a5b062a17e231ec087002d17e656a834714b60b0c20083ff07f617e4187830b128e1bfc45588b5017e2b2c1b88abb06be0b0c16b863c928f105473b84170b2e1f7452145f995aa0ff41ff89471596105473b84170b321f7408a8abb074e17e24a3c94707fa0fec26988f89367174420a4947868e0c5c52d4347868e26cc46ec40107f639821a3c40107fa0ffc1fd815515be112c1a38947068a19e433d8de10d02194c16880051ba629ec1628039002e021c0428abb14220d76271835c868f01cc20083fb068e19ec32988dd15bd080e27182029d27172415941ad88d6009c32881ad1b863ba220cc5cd0831144e70e842b1d01050e0a185129d07140c28286449cff0a9c28f85b48bc313042f04e77828e105a73ac117067d39ce29283a89ce313b410845b388ae16ca033c1f100ce060a736c4fd10e939a61c8839716bd39863d58e5f9cbe0d12315c62b03f9397e33e86549cbb139c27285b49c8b118c2874a1f8b96127a429c407080a10244298855069a214250eca1f143a04b2259c51b0a32110a254c4a9096538f60b98ed503a606e2716c2571d05386e1708db51c23048c19f48f38a3e23ca1cfc0ad076a0e7a2a8c5550aa216843118505146e0b942a94e0b8b8616026d4c5030c450d9628e83a880a30d941ea404f80a2000402747f58b9a10523efc7df0e2207e43fa463b8c761c926d2c4730b6933ee0da8e3098d33c5400b8e55006e07ca5e3c189033631a25e1c4e906cd2e1625b858696930da40084b09828e1fe62e684a28bc3172c26b415f8bc2057a3f8c1a9032631823d0c7a10ff20a343f847d387ce0f643e9487f88b221fa10fc241043d019625c8064941314a450449d588ee275257ec4cb1ce92bce70582cc94ff0b844564a618dc220241c68373178d1c8e0c6872293a329844e881a503163262238c47102fd29e61bb83891b4929c61c7838706ea2f0a530cb0915fa06345a449d198a606645f449bb94f229fc4e845d98bb2057a1b5c07d07020daa47dc5a30b362236191858090ff11442258c5690f3113422984591af520be23881809053063479143a187420f5240ec4dd0a011d0e3a18b3b15ee063458147438e86307c0cc8bda8e87062c0d28c7289e713cc1b9838b1b5113ce6d8837f1b410db6279836c8e6f1d0c12387368fb721fc11c87948f1b02643c647b7818e2e123a1c7b704721d0a3ddc08709e91c6e38d828b051e1eea38dc7db0512223238ac057037906de02b81b684e308041384031806205c2386c3eb1ced1b962db83bd11f518f672984428c03207438d45158bf61b12068c6f101a1136605584d9137605b437286010375034628a859b01a23834438451581a214544e582971c5221c231dc63b112914563b189cb01a221d431e870d0292093428a470d81a221c231ec235029221c231dc1f91051179667b852d19f5104e6798d910a5e3632068c6f101a10a860b481be81a3166c0688e93139504be2d1859b03be20ba068c8750b36272c06882b31c0a0a1c1488297025e2982068c9cb046a0934386876310ea16f42d182a100e61ecc06888608543050420986a90c761a941fd881b106e1ecc150805f015618f410f85e503b6074410080ed04fe2102386c9cb10ea1c2412682350b7a1c3438a80ab15821c5a259c4b30885207640e88788c7b16f4538863c94c316f43b183bd10ee210453087b286db02441b646018c022bca44dc4590de520760fc881c90571cac41581f91135380639988a103f220c23b8c7710e1607e43aa4dff822a08c2586cd5d1b1e2c3461d47378e7608ec39b4df1836a06c41184ddd8b7e0aba6e6c3bd076a23c2686c46f05d12f162758212969b2c2c4254a6181da2982586c4530de5082e05e820a956b2b3c55a4105826e0412585c7b30512210257fc5b10b4616bc2cd8afe960f0a1414c4aff9a82061235dc3810d7514de12383bb0a6d2bee1ee80ef0dd92bce02280ce94c30fa453081028a733cdc29c4515906e1ecc43b88610b6e04c41dd809909fa14524fdc2c505860bb236cc32505ed191e323864c833b067458344cd886e10f4266464b87de0f4229bc09902760a3c1f586d90c9619342ff860513f5145605585150a6d2b8608a83a6958b16f4562454f87d6153a56ec15702b608b24fdc9fb01991916263864495b72f141b98bb095af097c5664acf85920b141d146af849a3b5c0b986ae959b166c2d48546958b18f47688ef695830ee409e80991cd21d2a55ccdcd1a092a9e5b9818916c1271655389c4956b02fc1d44aa7833e062464948d989d214320d3c1a711b110760a3841c951f13f42b74a8d80ae06fa545c06d025928de1d48a3707452a0e2a580ef0a9f15bc2a7810093bf02b44ef4a7f833e06245854a7d94fa30fc0c48c8a94fb067c0c98be294f306ac0c8819d17d514de79b853688270ef42de841281830304119439d833a2d82057c0af073929de3d9809910c129d62cd85a90a7d29c67508ef694db09442a04a619c22103a52fc5b907ca103a52ac3ef0829290e08983d0947b0d341ce46718ce2033a51bc0bb06d919d633a81ab033e2be210fc0ab043d28d61e983cd01ea390233acc3f033a) (ReplayFast.packedGroup 6 0x153c1d08779012a08d405b887a88630fd41df441b828e1de43e383011151047620082c307fa0efc20a85d1117d043e1df811d086210cc087845f022604540a3848d082a0f2c2cc841b06c22312246c3ef077d117e22f83be821f0efc087845f87de105a087c003058610041df82f7008a03a43de83ff0f8a13dc2ca8107021e16340a3873d08be37d437787370f96283c1dd87c288bf0ffc16184010f8a0d8408e82ed05ee00e42198431002d106e1df83f101d20b0c00184f70b26100408581070b1a0ffc44788bb0eee0c04453411d877e0fc407482c30006164c200810b020e16341ff841b023a223c3e288bb114e13dc18087771612142a08ec00309ca13a427383bf074e0474325441b877e106c1f8c5c707e2105220dc003077e141c2e68a5487970f442cb8414877f0fec20082c310ad0b2618a83d485870b0c1df82c908360ff41fd886b07fe0b0c2e883fd11d60efc16143a18ade3aa46ee431186160b8440e42c385860c441fe83ff083621921aac0f70da2090c1aa435f81ee0d562b08280868f09740a282b486230b0c1644301851e0c02161c311091a0b0c08b84a286230c441858ecc86230b0c09185a9066e0ea2180c3eb1dba1c32161c00305863b3c18084e906130b8424d43018b520b8451b42c7858e22aa161c2c31b79049672e84e909ca04941d342c38b460b0c08e830b07420cea161c5a91b69000e18482c314aa0c44161830900060c041a384010b32165c5678355079639dc20b8113022a0f4c1e88e5307520d7c17384fd0ae2117c44c44fd8dfa1c1a1e5c30907de0b0a1dfc59b0b32386a188c2c3061210041ff8311077e173420d88b8877f0b0c52a830886230b0c184834708020ffc18883bf09fa0f2c20a84a307e2045c6de88ba87970d1c1df84fd05860c2420083ff0b8e1a121dfc40107fe229c1aac2c308360c22188c2c30612166c52a42c987fe0fec43342c387fe0fec34f82c305c2219a161c69f068e0c2416182c907960ffc1fd8339067616a40918db510cd0b2634f83ff07f60efc164869f07fe0fec46542c98d3e0c2418083ff07f60b24188869f07fe0fec1df42c38d3e0c2418083ff07f61f3c1aa83bf05860ffc1fd8311919a0d7c381831086ab1a7c00187cf068e0d5445e48cb8936233245ec3ff07f60bd41dfc2e111990d5620083ff07f60bac7798ac314e62adc1aa86830cbe1a3c16d85dd077e119c4ec85311d0206cc51047cf8f9e0d1c00186d311332b0c1c7896e90ab0b8476d85a906711f3e1a380030f9e000c56147cf86ea2ada3c3c0f5002d1c1e18784428ae30d8400b43cb8ae20e2c1c38375149a0f2c522457194920dfc1c88ab107962afa188c64506720cfc18881231ce6110a184c40107fa0ffc1fd8571061223a445e898909370e941d181230b520cfa184c3fd07fe14e4184849b11dd1bbe3fc851d15c115c61fe83ff0e0e21542b8853911dd15c638383ff07fa215424dc3470936173447684fd1195126e07483ff07fa22642c9858d082a0f5c3e7828f0f0e181437785710936134c475478787fa0ffc70687870216041c38688ca90ab1c1c184c003068e10041fe830905c2215229cc5c707ea1052184c0e908020ff41848115022e051c1d483650b520cfc454889111821de43e38099077614e2184c7f9094616642cd85c70752384420083fd061222a2383c30107f60ff420088bd13120ffc4748707059202fc7398db50b52148419c88ab861a110a40ec3390676168c76c46d181ee3a5234fc3fb0802215a342c41b11750c2620083fd061119f62ac855d088519e622b837b0ad6207229cc2470b2a041c087858d0a7112361fe83fb10d5117e00a80a28613230427e88c280070d1c001844908020fec184852d068a19ec33f86c90d861116506847a86130d1c0018309149210041fd8685068a2a1433d83150d92383c55f4309889222ac46e868512ea19e433d8de10ca61bfc6fb82cd0da20dfc54282c7134229ac4b48937156205540438039002d000e1a38449088a000c52c8975158d000e222834708920c9c18f800312ea29341c38308800729240018a84888b0c945638347064a11141c3832315a111161a3830988020fec33e84448007112420083fb0d3e10041fe83fb0006117c181405d88020ff402e848d0611262620083fd07fe0fec47482e1117926162e3841492bf12246e488b48bf322d42fc89468d23108c24e468588020fec45a845f868a19ec335444587fe0fec4d7430185ae1a14222869106020c6c51d430188be26241808a528d231a14222840107f62964348867906891a4633488b5063a28ea342c44514a611141a38a4d08020ffc1fd8a490a5a0e1c1df867d8d2219f41a2430188020ff41fd83450cf219fc33486c30602108c3064445868e1114521868512be0e44508495f888a25d455f4685868e11144af837f06aa1a1432b82cc92bf0d1c20083fb12be397c6fb497587fe0fec1c5852d059a2aa41df495f888a10041fd898508020fec1a2842f088a10041fe86790cf619a432982d100060c0c4ba831d12bd290e1a3844514220e2c5614a1188020fec4c2ce5f059925d61c58391157e2ac44c28a84928f0ff41fd894686ab0ff41ff84dd06a9251e2b383ec868f0d1c52d88ab0cf219a41928ae3116a0c6454848b588020ff424483008dff10041ff8f1c868f))) (q (ReplayFast.packedGroup 6 0x370c0b8821b1282302a359c2bb17ce2d742358087010a11fc6218bff0d7a138c3598489063a30d23e5c7cb16ba312c0438e488f970dcc1c28c45010e2d7a2cacc3118562f74235847f0d8238242ca8c2d071239240438b568f0b00ac1758445059a30c45ee846b08fe1af43608ddb1b8638240e18bf30f0a30b4210856d03aa304a3c2c47f0d823824175859592960c7461244458ca619546e78e0908fe1214211846b0a562f9c5f6852d093a2fbc2b2850a814700ac2ca80a308961f2c3c782cd01461e141c683730f9600ac2ca844b0de6209422287f10916273c36386c91bb6370c6e781c3090a2f945a785350fba036c5ec47f1814e2d423e5c595104a028c225802b0f962fb42228bf903ce261a3e5c5950e02028a3c2c8250b2a1e140514627804611ac3134785889600ac3798be7130e079c2228bf48c9f00ac735852d0a6a112c63687f116ea1e3c32740a385d6028c3c2844519551e162ca82eb014631fc235802b03ce209461888790c1b183435e86c51b86186c6ef816281471114015859501461e14223846b08fe1af46ed8dc303860bac4128bf28387079c245816f0016070a3c2c2eb00720b143e58bdc8deb06d473540a38b2a111c01580a30e0a058a051c01f058a00e4175802b0b2a134c3c28b6b002e028c37a478589a60bac235860d0d7a370c6ef81e7109a056437a8b7b0147015c05147058c2a1e14309459585d61c140158039058a005c0ac882718fa35ec2ca8ca8904f21e43794705904e1c14412c039058a1f2e0aa80168e0b0bac6178c4d071a029c5b0444582b22132213c2971d6100ae175802b084e271441284451132063c0c487c3111e1f2c2698705109b00e416280168f970bac21388250f9600ac43f89c5088a22640c4818f0f86223c03c884d030e22a601c80588f97109c22288990312063c3e1818700721f2c5b0488f86e60e34623888f16c12266222842717d60bac4eb8824888b064c213819f138a0bac412802b10fe22442228bef03521f0c45482cd0ca619546e78e0909421084211889891530dcc1c68be5111e2d3a44cc47b0aca25ea222c38b0a5a111416648919122064c0cf8bec9123315c0c48c9a90af382421044458ca619546e78e090889109e17584270056209e26988608fe300e43e5c0db00b1109e0c38e1d08c6109c3e5882718f631f43f683750fe2036c3ee8c78904f063c0c98cd91ae20dd41c78d69111e2eba3e5c4631bca064c6404427884e1f2c64e8c9703520dcc1c68c6d1922223c5ba47cb831e064c3e588271b5e036c1b980a5010e369a213c38b06fe109c0c7819308ba215c6cf888f81b61f72213c7ed192632340d48087129e319a015c2eb084e21ec4e2882506e60e141c5888f032606246238c5300563162447c88f033e323c64c802b1939223e5f78be500562fa243dc1871471215e1c583971795209e5e9838d1b5d109e0c38a39084d1c4e16281ef1c4e07b434f85a91a1a1f1472a442790f6215c0c98187138a29f40c787c303b22fdc0f382eb104a209c73180db063e2d84389864f1bf6109a413c32718a6103425881f501d2209a43dc85705d620945f5844b059a19443298ddb0cf621ec0ec8bd690f729f44e2887b03ee054418f871290f70d24206832717d1219626b85cb0a15215e175893d104b20945ee8193185d20960cf818918f91c4e389819f0312320a389cc3703262f8222ac4551cb51a7e21e869e83eb07d43894817822e07ca0fac1f703ea1c72389c71303f620923e7c02105a11f1616282e501761f123e5cd05071634423e3c44b130d1f161d3836308851f0e3de8bd90326303a3dec19f178d1e3e32986550f0b373c704898f08fd07162cc85a909ad003e137800f03891de61628e908eef27546df8e271bfa395a39ec89b1ab91cde0d4819b18991c7e37887e88e1b0ed40568671073d1c1e58480588e0712fc68646fd83be1bbe269884a8dd702dc368c51d074d14a605a803e818314a4060469f83921b9a200c4011cad1a6671f84808d1311842874685828e02d412988168c97147c716460b84b23c322e9c4a51b8a38d21a3c5cf068d1746216843d0a1d1656229818903ce28022c9c6f116991636274850e8ae3101c75e454f853e02ac30544fd83f61cba135c52304d608c207bc5610da203dc74244e58ba60aca24dc2971d25123621584370a1d080e128851f0a8d01fe03f820288bf01fc4a18202886711340b0443188b2113466c441b88360eb41dd878e8837234c1da8784880337d46df43f1854e02e451483cb8a3e08ba1dfc05701c90e86156884a869f0d3c5e68d73070236821a7cadb071a0ddc6b542c38b5e167426b82c3134e169408d812103a2076c5178283056e2d32161c01113ae293c1a78a6f05d624ec4b086151c120c64544894b05850d3e375801113ae293c18c8a89064a2b4c550834f0e3d0c06245845309410b0e1928ad2823b246c0b1410f803e189a085c6990d11041e15484c90b69000e1df8003021e041c1f783f108c2105c20a81130b9a274c1e541078006043c23083bf0586164c20083fd0216041c2c683ff1166047445480e9112213dc1fa88c30f8e106c18084a30ff21de42cc850709d238e2087c3bf01d20b0c00184f70b2610041fe810b020e16341ff810f1166224408e83d70862230c20d87f9118222a43e3828f0602) (q (ReplayFast.packedGroup 6 0xcce094820389a6272a083c545020e05b45a48477159a04a426989cb040617342a384150a3a0c7419e420384060cca11cc8370ec608e442543cb9856310c1c08b5c866722a42a2810702da2d245668e3b1b7e39fc2e689d508ee0d8401c82c50a52390c4b6808501c6045c199410782e200e40dc870702e206e401c83cb022e04ac091805902e206e40158e3b0a8a04a41b084d300720b1407187df0c7a3b8c37582e9085610dc23983f1020d0f2e199836182ae0054051433384060ccc1b0847707950d8656682030252134c1b0471381761b421e5c0391c422b3471d89d51b7e147c73f85c31d0e04a40b884d300720b1400b8dc1053208bc048831d088a2d343ee8c190336067c6654333959a080c09483cb06651bf62a383f18b86143a1e5c4d308ee0d82199cacd0252134c19981f106ff275401587de86672b346f3812909a60ccc1b0c02b03e61f7a199c03905d215144ea8dbf080237f404881c71bb1080e0b881b908ee1d0471d8545058a080c21685d10b86151c28f851d1e3e2bf472b420382e2015c175820304c721e443f8c31088e30ba105c5030a0a110a101c171037211dc3a081870252134c1758039058a005c1998443096636a42a3820b0f8a098c2cd8f1f040601ac1bf4333858a00e43a080170a8a05c40dc816d169204a40a5818709a60bac282826305c2080c1b08333066a0fc478f837f83e207540e3839f09a62d3469a43619bd20dfc5864263858a395c28e80bf074e0d841fb87fe840738ec16282e104060ca46f483f71e3e03d46e083d504860f2a101c54502da2d240a584d306660cd418583f11e3e07c474381d507ee02a45a682030de6300460e8b551836032439f42039a36346465f840d0fb62272094c17100720b1413180570e8206e423b8e2102523c042e782b30406151c78f85a90a3a146419e8e57002e045408980a905220844049830b06cd04a6074826300ae134c47f86fd05d605c413181871ae235cc615844702c204a430984231e591bf60b88263030e21fc37e87130de6015c6278e25004202a45ae471390fe196c30d8a0310fe31343c78c4e8dfb03a4131805709a623fa304c9bf1b590c3666b8c0d10fe1bca131c5950072098c2cc8e05028a016214ec7370fd1098e01c84771c4236fc4ea8157058a016400b8dc1028a1d240714171853a1ddc0d8826302aa134c01c82c502e2282474b847305d23b8c4e54171861a1ddc02b84d313ca05c43bb805709a60c3414e81b1014600e4162871305ca1bf42d485210c1207bc0aa81691d651826186829d0eee015c26986088e2705540b4880d0e261dc2406c80d11ea0ebc471480d82aa0ed4415871383a21c4a37ec60902aa0b140b4869f0f8918267008771077618ea186c29d0eee06c4051805704c605542698039058a1514447860902e20c3405d86d10a3a13a42a385c31c89182641b876304721bf20b8c1b1030e098c1758170861b1514231815509a60b141cf87f90b9a045c2a385a908e612cc174830d1bcd0e7e434887107661d8a1bfc8710ee20ecc415429d84c6055401c82c5104e1ddc0d8826300720bac0c3805701460a7407484d311fe05c666b8d071a0a112c3c7817105990a7626987190ec603a426982d9058a21c41fd880d13ca2824357837f040e04e43d98875108221a440d829d01da02b41cf805f0c1120360aa82c50a8a38ec2e7888b08c60acc2a38399039e16a4239880c911f147c74b488b8b9e151c28e8868904f151471d85cf08c60acc2a381cf0b5211cc28e880d89660ba418684988eef098c269803900b23874215880d1e1a05140e78e050b36209416289d50a521ddc4b6808501c52036269880c904b00ac3f4480d8e321bf43f6c1fb0fd11cce409873303f622823c2c80d0ddd098e0e881b504c6384c0ed87851c4e1004162803902aa016400b808f04fa36fc12780db0dea0bac3f6480d83f61c623eec7250fba200a3f6c4d3088a2d343f687f19d961fc45ca838b17491fc61c6838f1a3d098e0ed81d1007206d402c87850dea055438981ef0856166c72c82628fdb1c943eec1fb11291f2e055813d0766145c343c687019d1e160da864f93aa1656015844489e70edc1d5880c84c7028c00a84d3005600e416280590fbe02cc0f78e270b520ba429f83a704c60244060444589a61fa21bfc0151d210d3e66a837519b90b465d98387175905c60b882d1069e0dfc5e6838b17a90dfe1c683971b610d3e05182eb02e20b441a7801509a600e423184e903b6387428781d1036a3a4c38989ca85a3028c043877909e505c601580a302e211fc35e86c30d82376c6e186591c120b44010844503861654043837f03a2193c3bcce6b0d67015c054464f99620dcc659437f87160dfc0e88cae8b2b0b440108595070a07445bf4595894212240e88b81063a2df2222c44516de0e145b8894b063a2db2222c08703a2187462d837318b905c6015842302e2222c242417185d6028c235844509a614ac0b882d1004216541b985350c9e06d45b386d318c9165600a8b6f192e39ac0428057036a319c3bc89e4888b0e2c1bf87ed010e32320b8c02b0f1d001e051802b05d61e142ca844505a200843e58007189e2d8c1b980871891001e0108001000e1acc1b98171010e2d3c235847f0d8238244a5831d16b105c65f28b5b08d6021423f8bfd0d7a) (ReplayFast.packedGroup 6 0x188637886f8808302cc070403d808200f2242c069002d057e1d188ad0a42084a04ec001001a02720a6c14d02bd00c63108030890713ac231821102e6387220fc485083e120a3c3c01912491e162378da48f03378c496410b821602ba105c9fb0415043e4fd810e895327ec254433193f60cc23bdc9fb1dc91a7e4fd869e8c7b27ec31e467d93f619f23bbc9fb0f0d1d9e4fd8c688aa327ec2a844b393f612ca3aac9fb1d2d1d464fd8e828e9b27ec733464593f619123a4c9fb12d91d064fd88ae8d9727ec36545d593f61752373c9fb0dcd1cfe4fd8e228bd327ec2f4455393f6154a397c9fb1b8102ce4fd80b2817f27ec05f401793f6005a221c9fb08850a764688874835b0aac14e4195832a06b2092c40702490cf62e7833c8a2706c4289405181ea0142386c5191b51000e00189628e0b000c52046f7800624ca379c00315491bbe0018a9e8dcb000c50246e18006285a368c00313dd1a1e00189968cef000c555467180062a02327c0031529191e0018aac8c7f000c532463980062a62319c9fb03ca17cc72a462f88a6279a316c38f14f1187e0018a2c89f713ec37c461984b611b227dc15502b213ea306c59b1d8517f605b83648be71bdc0ab815910721be22edc3b714bd042e08580f0897727ec2e584ba8a131d9c28445b98a3611e2253c8090dc22984253459587c20fac1f388fc8b130a34427458383ea1f7a28bc25b093513ee25881e2815f145c05744f98b9a151a207c5b9081d0a4e0a2824f0b920a4c15a434d89f613e44cd40af869a02ba2a6c3dd026e16e4541452986ee359a26cc37117510efe0f981cc869f0d3c1c583731a010b3e55482ce826b097c1df4101826a03bc08044bf8a3e08b214fc21b053e01fa162c54510e90a7e319861f0061092e14f829b04950a76162829c897b16e457d44b98036114c2ed816288db173c159419d939a06240ce403188da00c2253cbcf0702368a248c5a10b05121e1f481370b720eac3d78eaf081d11161138182820f051412780b5020e08ba200ce8b08210fc605b83a4873312fc19c406b80d616221b1cdd90ee60234253433d84a20aca199c2510a3e08bc08a8e06866310ac21b84ba865f13bc1b3430d84ae3b2210fc13d0dca18fc10f42e19b7e3b8a162c28f0f510a7642187a884c7307c0c98bda844331640c48c9c841f35746c883971775080e3de89eb0f8507fe16282e51e7e1b42094c48f092216d2003c007096204a441241fd902e0ada0b8c45b0b1905be42587ed0e3104a600381d9058a00e40ab801708ee27540038e270802395c1b1810f896a12ac22141078b323812032c3b700c901d653b876280e3203c40187510f1a1e92032c74d077a2012003c1071282001a015c4d31699001e0838039000e061c015847711b60194127805880cb04a4003c4d3020e001c0d987e8800f080c03281e5020e08d4175817104c60b64087800704c6313462b8b61185e0e340108e250a9a196c3298655186e18bc33d8e0903fe07f4250842100ea01c424385bb063a05bc629410f83ca1bcc0878baf1af635c400f862b02c6186430a867f0c5a38240ff84a1084201d40388489090e16ec6ad831d1aee05be206856d068a0abc3238330821f1bcc087870502c6000400f8b6b08d6227c0b7410f98fe043c5d84203820e080c0c381b3041d043e235810e841f01940f282eb02e2098c10786f318ee357c235860c841f0bac0b88263000e30fa101c107007201642ca847711b6093c222812989a61e12067c7fd0686203a032c107025200ac26980650147015c3f44065820e04a401584d30fd2134c16c8045061a01943c587550ee21c2c170805f01d21dec3ca84b90686050419786770be601da032c1070406096c074830d0146134c47f810704b603a409484d310e2019417088f5041e21f2032c4d3106e134c14e8107025208d416c80450156033c2fe8673041e20c44638ef500c9083e083823509a60a7402280ab019e17f431c802b05d605c413185bd044213642358007041e11fa186c0a3020e08d426982d9008a0c3412d87710c020a7419983af0c750cce28b80ad0ce23a32186c0a3020e08d426982d9008a1d8c1cc80ad053a1c34700888101d2145c25e8686853b04ec09e81390e5e03a438e40a3820e04a4051823509a60b6402280c10c9e093412a882b1c021dc4386813b02721c72060c0c1012237d2094c1b313a9041e269812913960a740b881b902e6015c08381290eae0ccc14e818700ae05c40dc8173067a041c269831d061a075447f837f882e10541b0c1170b3607c2199c2eb03ca0a740c3817104c60c340ea83330de6334466d8cd9193e279c4a5433398222fc460381518c3a37140a8430d853a061c09482eb02e2098c26981e3038e2d3460086f3197d0a7614e82e10b2a10046df8dfd01220d84426429d820e04a42698039053a343426580d106fd0a7614e81710372165214ece57053a37a4199429d82e2134c17583f10a520a7455c830c8a53395c1f889d51c4e0cd429486ef13aa04a40b884d305d63a1c5a6873f033e33646658d0f00460a64712856510ae195239fc4d3169a075460046ef820e04a42698733048a1bba294c10709a6204c40583ad10050fc608384d3030e015c1998173067a21d41f8878b075a1e021f8c3b50776233a19ec107025205c417587570619))))) (q (q (q (ReplayFast.packedGroup 6 0x169424e834d134626d426d8dcd14ae198a017c04d005200840088edf0cb617ec3288de1004a018c0c3801912620cac183815305ba00dc04e80c300b100b602680290042004476f865b0bf619446f0802500c600640c9807b060e054c19582dd013a030c15c400d8316077c0ae801100c6064c481804d005200840088edf0ca619ec32b86b70ca219a46f0844b004a01ec5a48153065626d416e859500160034017802d13da1404181809f097a0d120c5c1df1326057631b801080c700a401080631dbe0042031c6531b9e00a40088025089611fa026ca9b009a299c008807b0052112c00c806302ba266417e818b0192001c0da8a1882bb1c8c014407d851e050a031c029059606541b98a57152d013601482d905960bb2014c7e1149600a40ca8a5d0e9e0044224852d09fe1b5c6e7875280531f840268029142600445a48197149600642ce85ab0a8e015c2044029809a030c52b87e1148e006437a80db1316292c4ad807d09b6007c3be85f70c2e00a2026c40708061f8400c806314961bd44c580a912b600445a480250099018e3f08a4b0b3a16ac4a9854710e9013646887948053004434e8b488033088c161801906a2006449c8029046a049c08d80e70b3a100c20385ab0a8600640148939046a049c08d80e714ae24d41b9815c803300a400c81a104460b0c026889b0646292a026c029019608d4093811b01ce013200cc029046a0064093811b121a039c03189a283170dac54b8a570f262abc22a8a068137088c18e82c2805300a404d87e11495026e49c801913460b2c17782d90d36062c44d402980520ad44a482fb0032243429580110136009479180230a290ad600c890d024e100c203811b056a241c070838f003e234417984df09ba1f62179c0190b66243215ac4f714a224d426e8375056a1f8400c890d124e008c36d42b594a224d41ba82b48137006400882f3169100a604d802905f721d415a8403080e0b061db83ad10cd0ad620184070497217c1d8885a843b267c528894c832b136c0ca8a5d12ee0dcc5288abc832b136c1c583750dd2256a0aec403080e217c42d83b3009900a62958019024e167408d85ab002214fc012836914ae0bcc0ae899f0fa2025406380e10051057600d8f228137046c093809b0032260c095812102ba160450e415d82ba1f84509415d88b20dac50d8a570f26289c22a89fc813704ac093811b0242255c04d8a1c81bf006c487409b94a2286c00c89830fc2284c1b9893c8033006417d859d0b5600442a087bc8033006400840638196013620184070eba1d841d5875e80530ddc3ae401985f60bf4411819504460b0c00c83231425006608d812705f6208c06f82fd032a1a6411182c314ae00641918a4680330da40cc82fd018a00a400c804d0bd617dc11182c3080610140ae8063088e0fdc2bd8ac880c701f416080c506d206640148019029e009411182c30b3a100c08d8405009a179c2f585ef1b86175c2fb86410d8a244c48280630136092c240821d047603ac29983f70dda15fc15a876e8d330bec17e8823032a145611182c306a30c8c493419586d2295c1a8844b03321a6409581270236048450e8ab3032a1aea1a8c021124224d449c89510a2a057217dc7d514ae385c0c382fd035e0c1c3ef80110896008415d814f004a04ac2d781f3080e10143f689350702214c42e885b10320d440f38919092e24bc17d8df305a51fb6225802512e51f5670b818705fa1f7c008844b004a25cc0c38949072e112c3ea47df8fbe1f86111832305851f7e70b812b0b5e06bc0f983070b3a077c268881b03ce07444f447db886e143236dc9270db625223ecc407080a247451f89348fab009450589648f0f13ac7224699802200a401281270806101c08d842901c21e1c46886988fa7006c013818b00991f4611182c314ae004417e84291692267c4d18323131602a41b980c301b624341798e188f8706f471844098806101c204850909e713cc40842bf933e0e6c15f47bd90de21d2331c99f1e8225322eec39b0bba198c3f047af84ba0a623a9c0251349027e0108d3f013d17761cd85dc8b2b137426f8595133d1696244848b1326125c4bf45958f2626022c0c0c701922482204c403080e142440242f382da20cc0cc890c84471ef42c082f304460dc42d28a570806101455183190ea61f4c47c42f384460de44aa42238b02295c1118a47070a2aca111c58114ae1654111859d12ce2acc05485af080616ac2048a9705e6036c0088ec70a8e239450d42f38b02295c11185a512ce11840538ab3152e103400980a9024e100c203811b081224d407382f314d224ac55182e9002210dc0cc850d04be203a111c58114ae088a2d2c4b70b2916062ce85a507ae165425b85808b2b16543d788e08b2b100c20285950f860f641ef87d88f87101420185950faa0f943e847bd880610141eec85f10ba0f743d647af8806217c20283db87b621723cac01f1051150e2a1829c8f1f0f7c435476b878a23523a9ca87078a2aca014c027005201ea3a7c4dd09be291c3c989fe8e770edc3a547398ed61ce4145873a80cb1d3c032880507721d4a3a7c74f10220eec400478d9dde02146dd864b0149003e26f844f0ad2122c28086d51bb618c4007415f82be02ec1d2478b8aaa276a1dac3b513bd1be65e48db91759016e02d8dc71e35) (ReplayFast.packedGroup 6 0x2222130c3af11e908de38184ce843b12a423784ac838b1c6c3e040f989963432050c0ef078d01c617182c680cb37a472b40598eee0f5201ac0590142016407c80650de203a43f78039006a0d9430483231c620e7c4e2807081f3019407c8acd0de217ba07cc26100b200e41768065006a0d940198e4b0fde0a9c28f823304d60c641928323043a1fd40a58025038a078c13c8dd901f217ec1e641c584ea228c386829880cb16040e280e90de20c8c726806500e1071602c8033006e18842c082eb038a2ad437885830c8207b418c81d104d2171c101823713ba1ff46798ce1065633a2134c5810de20b5c134449d8b52127234cc599056507de37881f68cc71cd448083431191171e02c8037006a08c40e2c5a9038a17ba292c5cd0b8e142a046ce091ba902265e284eb011a022429282108cb71cf461d4653833e1fa2320c0071de6160a266c50f099a027a032c00704d60bb403287ef13890afe15f8493013918de73688768c6b06a40cd8c3e848b09143a387e5048e21d230bc5770bf5115604e84548b2b1654604406580b200dc13580648bef03a40b741f78fd21c640fb881a89db1d6c4f9870884d738c4304406589da0192134c059006e00d4310826904d617da131c263033e062463944a98e1a12a2170c2e11de5149e2938e808c13374402c45fb8b42165c29f45f78b0617542f7ce4b0ece160a222c2d113ae39a42228b64895b170c25645eb8f721f3414587be8bcf35bc4eb8c4a8baf1cdc55c45d39b5e064c64b45bf8f921c3c1a187d6819f033c38843b58b7e0ed22c6c3d30b1917166a68b9d072a351a276c2eb09d9099e63d81931ae10196133820300c90ed612383b4880b0e3c20245b79e2a1dea216c42d0d3d16d631087408b67188437345af826e35b22acc5bd0e7501462ac805089bf01540b6c621002d00260b6800883ff07fc1b2415188a20542201c15b0e990e161c284de85a316bc20182d08b5f35bc6ba83951755137e1c584de8b5721cc424828f0f6116961178add0e5d167660b819f1a7116560cf8cf68b1b2b743aa4589839e2c1a2c0c00705d915ee4248783107d15ce2c4883a8ae33c7c0dd40bf817e0e9a2b0c1d11c6e391200ac0150f89150e0d687a08a83147440f4533837e36fa214c42900510cc62e58330895b12cc25e857300510ece2e28ec7095a0b9e2d1858480c7114457984a08013002403142e585ca0b9c1d943cf8eee0f3a253c8070f4503ce12184a681170a0c079808b04fd14be2e581c50a8d09261f383e50f4d091643a8249048a1d62292c2a50049148e011846b031a0bea016c0b3002e00b407145158e721d12280ce73030913fe1e98e8889e721d41de885e89db22b414e44df88062f4226dc55b050912762d0849c897b12cc29f449d89320f4a096c5cf025900662848018892f28d41b34495855207bc0f8803b08a9120601d818288b3170c04e445580c6060a113c227005111266048c050656301a0afc6bf02bd11161c9839718a910a62b885250885102610682850ac20d9a203cdb30c1101ee03d8e40880b0e5c1ca8d6e88070e341c783891af10f4e293852308850ece33e83a98eee0f4a1bac09f0a19082e10588fa86df14ec29e802886d7024c319434f83560bea1a6c34f01960d321b4c36906d6355c2988d4886d714bc29a8d4c86d3333c665852d198d0d4623a8444869f2bb40648b36869b03145ce431396361edc663430f8b42165c2a04307896600ba181c09f08850bf60f387c685f7112c46b42f3865634ea177c085002d0b76230858c847708ec43a42cd83961262161c56d0ad6366a045c08b04250afe24a83128577122c2e942b5988230f42b68c1684470c3c24c421d8ee639e451f41a181e6005a0cbcdcf083d065620b8415022a3c420c5c1171d310586378887680230fac008415d86560d120a9c19f1d3d053e1d483651d6902ee1d38e3901760292096c51f14d900f62298160801b003401e412b801a36da094c00d0f09049e0068e7082430034545411b801a04a204fc00d1cb902760068e7e8137003445b408b801a13b2040c00d0d9501ee006808a80c700346a0404d801a1b8a017c00d0e7d00b60068080805300342da4025801a04b200cc4f3100900462db8a8e801b0094008800d015210a2008c00d08522944014801105fa0b2c00c812b024e046c09080db005a226c0c681a316920d3c50e402d801a00a410e83731345009600880250052008c31a4025805200942258010804b026c006804d0052004421482fd004a29444c982cd0ca23784016807b06560b6c15f89a2805b00a4008800d05fa0b343298dcf004a10a400c89a313ea25044c1400d80c600a40108223058600442258edf0caa382400682f9092e0c6c0178197031a00b4014844b0032027430e8ae5144a1bd44d8409d80320dbc4f186f512fd00be006822305860c6c17c80290042004476f86551c12112c5a4802f15ca18741b7402f8022003411182c30636125c01480211dbe1954704844b005b00b42968ac90c3a27c2016c0290042004476f86531b9e112c012847a801b00a401080111dbe194c6e7844b004a003423d802d16921e64549402d8022064c031400d8b5e167400684cf005200840088edf0caa38243298dcf0cb617ec225802500c6025416582bb0806101c016847b005e01ec0a7818d1362)) (q (ReplayFast.packedGroup 6 0xc9444641ff83fe0a32247c3c500b508ae11585271d1111b637e854488b7122c13f444588561f6a18dcb4b0322326a13fc44f121108ee11d883684eb3bfc687819f1821062613a8c530312326213ac19f03262fa2124c123012612120afc8ad02bd07860b98ee283af224c38e41d390a212a438b41bd81b600d20c2c52910c105c631a8594821f09243f340f380a6010200ac1e1096e0052060c0090309005600a827503ae030402b80f30a162b5c1e981bf03a607c2079c05701ca142c0de8e3b1c6606fc0e982831d36390c78f82f481830c940eb844504ea11b4310831b002a116c079827f037e0154255810f096613a427384eb09f20e1419380a9035a0302079c0a9002a09d40eb831b088a074c49484eb091a05c47138e3d06d606c40ba8acd12b21c4c07944458a16005218dc0150a1609d423684b11395075e258827503ae0c6a13fc177037104e61b98b5a80ef04e403b424596760644639401589620c9400a41d79e1a05ba00ac01504fe0914786816f03be075a21dc05705ed075e13f824503ae2a32216c19f03562b9a13fc54504eb12c40eb426b95da2e840d28b54818309fc13582750182123c6644409889a3aea1ecc0a90eca3a2457f426984d20f643c788728387064c0e143438ab60d0a047c243011d07ce01d81f2866310ec19844078c4210b2177c15b05dd082e21b820a87b7076c2b04383846a101a047c08f08110d3e00e834e848b091418dc0350db109a61ed885e848b0c9412280e9063609a400a82b1056604542cc852d13ca13bc13f8d0286370c9413480a9088a2182134c321063600541c180e90a4209a443a452d9be20bda1c1c321048b005443a8245070509a64fb8412838b0714134436185660d84158452185660ac42cd8f0e848b09144e544f382e62822277c4ad09e5137e2ea81f0848b091471e8756896b21d4209c413096a179225ec035034d12d629885351b31123e0d18c1c87071d8c4e580a910c20eec6848b8f091e0e0c0e3827d19f9123e5a68cc688e7212c123876286830b8c263833883ff07fc1ca837b17710bc669a8d390a5a34f2035cdbf00d60d020a3c1af0366094c6f48555028d01a66f489d500d1051e19c833b00762bfa070c14701c10a360ff8d8507062ef2119c83d0efe2112085c83b108e20d4085884483ff2efc6c5837d1b2d07f65e48dab070636720f9c1e902f9075e1928014824b05d43a441198a4202ea079c7490309030668d8e9f1839005617682f701e6030424785a905ee00d425a8119002a137a08cc0c105ee00e407c8119096e142c17b803504b6272a08cc0c105ee00e407c82f7006a29d406840c185ee0304079c057000d0306060862103ae14f429d80f30ff21fd408a811702320c6c6f381fe81e712dc06081d701e60bdc01a853d04aa096c16c8045046a24a409287710c0221c43e5882a81e70bdc01a84ab0a76116c0d9848d01e5075e17b80350182096c0d981b5030e188425b84b509560bc405489cb1dc607bc0e381d7035a1fc44fb84ee818312dc28580c081e716dc00a84bc81830bdc01a80c101d206d425b8861095a18dc14640c193960bdc01a81b303de075c310842d0b6e3b8c0da8187018203a40fe8599096a005414e89f70cb5030617b8035036607cc09185b70c42099406084bd08e63c1c11980f310c108362d9820d0b5d17360f789ca8b8f071c4e54261877609822d5c1ef0b05129e20685aa885307b430681ee84930924214427f84fe129a2d7c63303d913ce279875c8b5b064c0d58b0e8ae309342b8459f8eca01b404d45739c0220ac1d6863a897b38540f942f18b9a12f2032c06505e1158e0dd82551e3d15560dd82531e3d01a619d833900d220ba042ceb7010914fe18585628303061412a818086d707b408f812306d502160f785b303da16a42d18633010a1eea294ce6d02c10e9e05d85ad074d08ce052872f010a08ca288cc1f183614b4611446f983e24f468e434193aa05f4238803b068106b60d685730f510476235811c838b11bc1dd81c489df345474f8c16865f155419743db87b6218a253c85f0f5a0fa425b886287b30f642f14429894e20021d3c0b7074e0fae2cc842884fb24541b6827c84ff09fc1f383e5096e1ed213fc7b107d612dc439427d84fe09f42778a14885316842d484288163144410980b101c114561b689150ee50a3662889d71ae908763d98877051a21020ffc2ed023614fc22d81ff043a123441642898fc61e7c14487e489af167c26b44d98042007457642d585aa108226ac4d909a9136e5118d130ad6342a26ccdef09250fe63c083f8899f1c842678729075a1cc21a1c4db03aa0a02160c34305820edc1d588b8899f0edc1d5872c85831c9c1a183b1114d092e43a82c1049512b643a83b707761d82254c34310bd11d673e816288df1ce428a877505121db20e2c71b03890f5605b88ad1ce6060a1e9c1171c3d092e1258874879b3a2c2d7422d87a608b21e3c44b08a2343a1d2c01d00422baa172c2e51ca100fe6fa8dbf07460e9423a803e873f191419c438583420a020e2c1c5110a0a3445243799b720de41c484d886f336e429486f886cb2eac5e0837917910b1e7848298854f0e14168427986fa359213acd77127a314a134c2690bd6220c44b4031873600c2135c78913ae346c5ca837d1a2d09a62f5828f0512) (q (ReplayFast.packedGroup 6 0x5c04185d10399020612281d503a207640e38a1f1d36390c087802b034e07cc01b80d70101043e04a8f0d0a86043c18e8de91612033c3d2880f020a2052087c52b0832043c6a78c1d1aa2091e22689b6848b03940ea82450ba212342858e4302b202cc09a80e31c762b347238113022e0a041df424582b2142c09a84eb03aa3c340ec8acd09e2160c0e4848d088611842c0422187261522098c13114650476226811c840f091c6ee41d7835e05a41064125824a16da03ec3e900f9064610385a4831f0a8c266408d873a2bba015c6f10312061c0c8818f0442099c04681bd03ae00ac6be838f10c108860c38191031e33ec4e2808d037a06240eb802b04420e3c101c6f110c1075e0c38baf1c622a9a0c9c38b071a0bda0c4c2cb048900ae0c381910b02061c0c88035031e1bd44e28a7d0056080c0c98ee303ae15fc2578e6f0312103413f41d7830e064401a820303263b8c0c786f514fa271400382dd07e20c6c0eb852504dd075e0c381d704fe07ec3ee83ab0e550c6e260886484ff13f40eb42038322061c01a85f5084e142a015c18f03221bd40c3803508c2098c0158eb113f100ae0c98015041a00aa0c9c6f103e9063e0c382031c620644101808d030e00d431080c303be01940c9818f19b22e441e380531cd6344400b83970b4d064e046820300ca2dcc63e802103be326c255848b03a2317a046c27f033e064c122819117c6061c0038bdf011a005444884a306322f82122c187048909fe0c38e31048b16040c8408d8326061c0c889c510f609140de86f51c62174c64a8b6f04ce07440ed8df718ba31c40468654848b064c0d48c66832306444dd8187048a09fc18d84b9072e39ac254431b84fe064412289bb030e39ac2548065072e2bba13fc27f032326ec0c3831b035606447188c7c863726ec0c3831b032638c4582431b9376061c7188b42848b26ec0c3827f08b6091418d84b909ae2bba25cc9bb030e064c26b8ae888b7076c4dd431b84fe26ec0c384b903be0c6c73584a903a215a422d8b14897309fc4dd844b0326259432a81df1c12074418d861d160109fe4dd8187035606440ef81db18e6326c73581d10952317c2b4848b09ae09fc5b9426b9e3e37d472b4179880605e4298415d9742156c5aa815d15da25842ad815d04d600545d18aed16aa0d3e3098dcf1456108c25c415d869e2e54191856117362e7c1a78b95173a10341758b97002a2e8c54e86c3063219fc0ae8b988ac3156c0cf8b548ab72e845cd856116d2064c00a8ba3088e156a2b0c01509a615845318aec8ac30d3c5ca81b11c610d3e5d0834f0e022d521a7c34f15da15840d882cb0b0115865b48015174611445d081930ac2189c5aa4561802a2e8c5d08b69032611442adc1d1135a2de22aac6bd0387376c6e181c28a930e4417b434f802a2e8c1a78ba0841b071c1064531839616320ccc46b033105d60ba85ae8a5b0ebc47b452986e21772293c55b0aae1a22121c24305010236245808c8a031a44515437d891612aa1a2c3450c5a0e541be8da2880b0b4420282a7072636aa262c5c5071e0e246a944a3888e13121f0c54907361a0c16fc68f078109be01a80dd0945059e13782ba800311a44c68f230d7a000416f411b8886154c08d8584800b00140b3409b8546026a077c3e101dd02061518080827b0f9409e44f984aa00d226fc183086e055c21584df02f9103e2b881be854b158c0df408b854a022a1bac46106e90d961bc836484270fd45c2413d827a0ee4207420984be15120bdc209088605ec10942378b9608da1efcee308ee3bca1d3c3c90cc60f941ef88f8868b18b40fe42f797a60e9c5d9834515e20bdc3808b64874f2f4c1a28af105ee2d9422682eb176a2efc5e7801517aa13141d344db8d7a37846e944c58656252c16d86c8868b0d141d8c6f10e310d160398bbe85b711a432f8dcf0cf60b6c23d83b106890e9e18c8bb685ef0bdc00a8bd485ef0bdc5d98bd3088e11940e88b830c3a1b1c6ed8dc303860d4c5ba42f785ee077c5ea42f797a6112c0e88b83091618742ef86c71bb6370c6eb81c303ca144c5ba41ed824608bc24040e79e3e1402042c24d0d321692032c4d703b6019430580a880cb1da44e584d700ca06d40d7816903a2077c0ed808503de039c19182f681cf0894285825f01510196073862109ae1da44e580a903a205a40ef81db022e035c0f681f10b6a05d42d485a3098a2b3400b82ef010e0e9c27a850b00ca0892073c62109ae02a405984db0362039a032c323063a019226dc4d70e2a02a226bc0a909ae06f470b44d783b63c343b4816e85533afc112802e8547135c15482a31395135e2d884d688ab136c6678cc90ace33320ccc1991bd6244a1e5c6f110e1090e1528113023e026a0afc15f048504e609c83ca87d738ec566845487470fac1d144cb822e048c07144bd836600d225bc44d0cce25aa1a7c01d069d12ae22885de869f111c1a784230bbd12a62d68994817f3b1428685e909d202fa248c599092111d6229847486071114231830286ef061c25e413986ee0e3409c437798520ddc5ab40ef81de393a173c64d055d08962cd82e6824f06cc0de406d805208940934033806601b2124c11f0491089e77184cb044d0c6e4de831a848b09140d581931605073614081cc809f107c36185ed0cfe013c1dc8348851b) (ReplayFast.packedGroup 6 0x33ec12582279a46352460d84690443007c30741d381b621d4178822109a60bac18b832107320b740e9422190c20c8c16e40fd8b7e03f41e441a39a72305c0d18cc4842b0da416241dd959a16e20ecc6251c1e34aa0e0c25709f1063e66285351a7101b6275806d0a1d0626252865d086505fe7788dbe828b118446c4133816a264207bc0a9003903b62858e6d05ed00ce31085d5006502b600a80ed181a02b466b87011a0902b60768d07015a2c9468285d7063233a4244892305d63382076cd05002a341c22380ed18ce00ac4bc81d10d7a070c65040ed815a2c9422e8352815b005467984d314c5029606381f0812b0c2c42a408d812a03dc43b40618d5e212c14d84f310d205cc3b1813b015a1ecc38c8ee302663b5442c81c1038e01844208b0b01da0234052858b05cd04d653b82a282671c640f0885900c21abc425813f1daa071c42084f310d207040b987b3161603b438a884b05361d8c23980ad10ea029425f864304e103de12f80570a8a0f4c38685050b69025604a8b0910e102563d9814511e6097c38c809501ee04cc4204095828a212c147840b04be27dc09a85451cf6025427b854d10d903de425828f07d216ec38c84110d4a1a9c2e386730d72389c42c806102fe16442a5832d10da0be407b4145828a3c020bfc56f09ee15120b5c01f1bd904b62b38d36811b03b4052864304e5013e2fa8034803b013c00e8b7703a2275c5a9401d825a00745a9802306f9007600e8aeb002a2e4c228848b09421b1c6ed8b91002a2e4c2458451059602342ef8dd703ca144a00ec01d03be0df45c9408d970e2d9c2918b5303a200ac17e8b76809f2e1c0278aeb171a2e441758b89171e0234096c0151725023625183191715013e19284d317222e3403981ab008a1c945c780e5009e0eec385406b8a7601e428185050ba900260c385f5006a002409682511cd6069a004c08d030e00ac035816b02fe0a5c2e78009052214fa0bfc08d0056061c6df816b098e173c73a82b682d7061c015808d05c205fa046c5cf002a0624128808d030e0cc424f817f005502360b581870bea00d4054808c8313061c2fa8035034e05ae0c38e31002a17d401a802b031205ac0c7812d1cc9063e71885f5006a3ab424183331cc905ae2e7816b025a0ccc19e846300da063a0c4c5cf09a2127c2388e6b0259023603a842d0119056e6ca85691b2d054e0568a3c800b115c26e8679078a1b5436e86810c3600141ad414b85c205f2088c4070b19043e22f803c8193141428185d508b102e61438b4d0b06071c0f140338c8a00ca036c57d052a13ac10a829703aa084405c801303b6228c0ad806d08c20c6429c849d00f21914063810f029603241298a8c81931184063882f0c961432036c1db03aa0a5c2bf83290af20d8c26a857f06c601b406484931c4e160a064c4eb042201e411485aa80db056c27582110afe0d8c08885790aee0324068807900da08a40dc41118af215dc04e8751057d032676a8227092601b2063c1e50be61752060c1b9037e00dc06040038006153a052c003022101e62bc85770051017615382d1080a08845e440038c7201741ff83fb000601e4010838d059e054c05280c9127e26ac063843503120f044ec8695004e3cf2064c003012a0b3c0728079071a076448f80c90eb907660018079071a00841ff83fb03b1054e167800300f20e34010831f03ba194406380c9123e0b7c0a9890a85bf017421a81d103be244448b81c312890b3e001805d014a1a1c37986f503ba032437041dd800601e41c6802107fe0fec56c831e814b000c03c838d02a61bca03cc2cf0c7e1c1400183ff07f60c8c377838905d61bdc06383c10d1a0c9418c86690cee22d43384003800601e40ee82df0ddd01e603c86d3000501e600186f300f20294343877900b90296327837302a501e637b844b07fe0fec00e831b05a6194432b86810d260f04061815300ca0ff41ff899d06ae01e4052431b86e6193a167c2cf0e0a1bcc22586ff1bc219443d587cf06350b3e37986ff064a0c643308677059e19c216fc3ff07f61b4c19380a90c9e1a0c061837105bd0c9e1fe83ff0da622c4053864f0dca01e41ae431f88960b4a167c66d1169076606382cf07810176323805d03b21c141c5863883b30c8c0ec405d83b201740eec3230e0901760ec864700ba19dc227831f0d0e008c0ee82d2863f0764323805d0cee01940018df703bb194433488b5063a19c20ecc64700ba19dc37781d903ba1c144a386a10cae25f46fb831a83bb1bbc0ec805d0cee191c18c85f90ce1076602e86770c8e159c22783910e0a0c644af867080bb191c0ec83fd07f60c7c19383250da219c438286ef00ba0e4433786690d4219441f6897d0ad61a1c0ee861e86371a1c0328002860f111c015847e86072c7444d8af485bb13140ae411b9d7e11e408d41fd83fa0d1453882f683fb0d140fe82f706f62f02151c0a902b9046e151811a85530a8c154427f85460c0a137c2a30745099e15183ea80db0a8c03642278546089a122c2a30b3d0736151837480f70a8c03d402d854600b20acc2a306dd04ae1518306801b0a8c0064129854604aa090c2a30251043e1518120813f0a8c04f402f854600ba014c2a30051009615180248103142c0e88a8d048a22c4122808103aa056471d810e82b31d94122410f82b2)))) (q (q (ReplayFast.packedGroup 6 0x33dc22686d319e211843c680ff19be38bc1cd852b0001016602c8c6301520054369846101b6036431082f5013f029c3b2809b01060036006825f0dd608dc3f4400d8a16111428680bf0af2003404f405999161b4c11a853510ea38ec07e8621014e1d940418179062a01643c84179990a32241e8837107b905c66c3829f1979055600a8d8d190e363c0ec81d51959052602e87c281ff318c0568cf119ea32d42948cde8073001c4ae86750072061c01a86f101fe3ab40748427010903fe0c3816e8073001c4ae818700561bc433a8171097a3c5c12781f4800f1bc401c81e51abe00546b080ff000e061c0a481d1184e05540d98c7708d60c1c35e86c51b86186c6ef816482ab05240ea8d1503a2309c01c81c71abe005400381871ac2111c0f28b410036085c31586131b9e11fc15581870846065c23a41499abe00e400a8007030e03fc6b0844703ca329c0a48c270c5e0c02003c2ed000e1fa40d58b40829306d40d78b41139231da07fc03919a603fc0ed81d11a2a0d841d040ff984e357c66981a90866309c6af8cd31aba005429a847d1ac100e64e580ff002a0554176840f02f206cc78f849b029200e40f18291010b21043d98877080221c201cc2ed0072075468a8085080608720bcc0ff02aa0aac00a8d61030e357c63b81b902f2096412d8ca703aa38a447f8d5c81ff00546b08155030e357c4e582ab01fe06bc63b817903a2329a0bcc23f038618a207fccd302f2076c032860b01fe1d8a0bcccd30a26076c305861905660ac411e89e482ab0bb44ea812b80561fa202ec1db08ca0bac70e89710de20814095854510ea21843b1805d077611cc0564153835a08344e5412b8256015c735412b88ca08140aa82b902561bc40bc850b0ba22b340a985cc82f31194378819302560ae41758205093605e456685cc82f3081424d8e1d02aa090414e8178832704ac29c80e908ca0814292815f0a1e10540f98e36825705540e7803500a6015409580e90a7206b43c38527070904ae232803500aa073c02982eb040a074c30c8e3b02561e1c0aa81ad0342064a095c465040a0bac0e982b903ba00d40e78619159a005426981550256101c4e541d3806a073c10281550482142c14e8e9302f1064e0af8589050105e676281691dde06d40b482b9045a02b20afc2990325017630585451c5612b4107860b015205e4357805d1c560acc1588e930b32165c0898115045e074c0af81fd05920fda0e9c2eb081d05e6357860b00ba119415982b10b3204540e9823102f207f417a83150a4209aa107c60b015a13942a289e480bb02a402e417989f608bc28a81790ee50176715805d09ca126c1fb82b30562166c08b817d1b7a27da0bec20f02fa358c1c78ba6849338740f142418a1a3b14274826e847b16646ff423b803617643e9422d845a1d5a07fcb41018a2e9a03cc0790531009e60b8b3318de34e400d802701fd082e1d6820a832706b4029417d8326083a076c56501d9028e3b1823d106d00ee170817d0076028a0a9c5cf02a508ae0f281f68453061c712865505f638244c7400d801a0cdc1744129823e045c2658128844f146427a42158aa6172465b420b899e0b04478418d831a0b12103c34d062504c6120813083e705542bf8e2f0ba2118c0a9c4b30a8d03be077858f02a5076624589cf03861b1a0e9cdf1006905ee0bd8442805f00bc17440f38c4203ca0d1c02b019d065e425828b108106366d98383015905ee2af82cc82a70ebc0a94147828e01a209dc13b040d055e0ab817a830716a41ec41378a8a12d208ec441041504260aa827e81ff063408e40b5816a08aa066c157086e060c21e84eb09fd02662e0874b01320f9c09b86a90d4e17fc30180cd021203fa0c7c0690055053e4438e030656136a0a5c0ad071a00720a2c23b109503f658480a881a71bc40b7402f866e188404f802f0a1d009606980d90049037621584370a3611b2051c9d508e20cfa040c8db038221d2029c01505ae014a03dc1970d91014e029814501fa028c03d82eb06460c640f180dd0a6a06a420f86bd0d8a1b046f0861b1c1202046108d271a5e11340b182f31ba502062238625084207642b28d31010202a2029c0530152028a029cd3905d6349407e80a309f6030c02983231a9e0bbc31e840d1972350c1b883e0828b028c3598e1c81fb01ec1758d49015a06a46a48d4b1a46111c70186c11c12252c18c8d2881470c94051846509a6057403a80571c3903766628ccd199633042518cc281470c8c175807b042a118427d80a306320e7c19d84e909d60922051c07b014608540a582eb02ba03742858539028a03f206ecd35031e03720a5c3b30a15028e19282eb00f6057429580dd06461fd42a28e3b159a13c418c83390145037669c8c171a42068c00f8a30814713ec07e85bf0792026427680530bfa0ea45e1407b928233ec03d826302ba005426980a300e901ee67d814f038214ac1758037036612f409388db02fa052c1ea870701ba057421b84670bc20c8c00a81e303e601ec07e8d39182e1674204414f829e02a41758cfb029e074c27d815d0452118476288d904de0a74113422982ba0bac67d814f03a621d428884ef003e348c3f98d4883a7011400a80e904ca134c45688750ec6212c1da8868829f015c0a7841d0bed053e0e9846105d603540a780db02ba) (q (ReplayFast.packedGroup 6 0x15d40ac80290b860aca014c5750b8615fc0148505006500a61fa857502b2170c014851d046602741eb80b90af60eac05682ad07e6042a019c09d0052022c0e580328173218405bc5030a0a021e258808680ff005403f4013802605d2059c0090e6502c606881f681330ee404c40a7818604d2050c42f019900161bd8004812721dc3d983cd108102260bb8211005e16d4044811f0246024c1b3855d0445027e75684290d6a0d82004c0d30de200243f4409b959a151c24a81c90065023e049816c811307a42da4071844a01c2043c6210975006631080188107188455a407f8c420852035c62100d501e631080c880e3188408d40598c420682021c621075101063108484807f188433e403d8c421542019c621096500c631080b2805f1884221402788361e7429688e68043006c0138015167a00f40108af7088e06bc581818712f21af40e18032804f00f400d8027165e005459e8229005e1362013c027007a1bc458d818700362cdc29a841f0d8238244a58b31007e1b4c18a8030807f03941038762807b008457b8e31002a00bc59e8b2f0036008457b84d913c2122c019c1d1162500be010806515ed008600d802f002a2cf4378819f166e0c8c18c8b3916622184244838700422cfa017cb2f0e02006a013c0151679008600d844d09421b3c30d896b00420572011c02313c10086230801b09f60c8c192831905ea01940138021005e02a445887651cee0f3c01e803f00822cc469581a512c209a42b280328083252c36386cf0d02186c4b08b3716722cd458c837109c100fe6a88d4b1a5e351420683710ed500ce30a86131c12373c2804031846a2cdc59c8b33166a14d4206837110c226cc29788de805f11342238c20804b0d2c050402180420c8c60d801b182e3074012840d069219ec364831912963052013c4e90061009602989b915ed008600a8c208037009c0108187004a006c60f81bd0336332a013c02500a6006c68e815d1a920e3423740218036307c01280531136347200dc6f11a72006c0298a631675006e00d80250b0234740128451036231cc0e88ca30c3a079c03286cd02a2057432c8d2d00420b4c18e83931a9d009669c8b3b0de2298a00dc0151aa9005e76281088003000406b80d9022e1b4c3758765159a0bd406e82e90632379a000c001002e1b4c37580db04be38c412e801b1c860c8c20c82cb05ea36fc01384610a7614f404d8765023e00bc1718121091a091417f861703ca27dc01240278002097c00d8e43002e036c17a8dbf0da638c412e80150646106416586210bf629d47058227004e00cc3d782c704d2274406782d700e20d040bd40338fd21d0c4e884a70339009e00380390fd5009601c8289004d005e000825f1c62097400a8025002e02e4029402d851227dc01c40178002009417585fd01aa03cc12f825d002a006c72183230c42075400b82d70632160c0168e4706a2137c21b84c9023e024c047849700f217ea016c1ef041a101c2d9811d02bd00963108040800300040798621099600b2000c319013603741e982eb159a0ce42a2846100ae006c721832308320b2c3108481064a068c01c8001000e0aa43f5401b91620c3400d846109d6009400a825f01122704058803302b209dc13d8248804b006c275813301c5006e2a2830d0646097c12e86bf03fa1f7200cc16902e60442006c299035a0572003c01b0aca000400a8025001a142c00d852b000e00e40008015004a00f42b6800d08c215946c9850f09d6139c00c82470569006673582430c32006201ecd371a6a1b4c699837104050036006812d1a7900c604382e51c81009669d8d8f001a36542b286d30a1636243fa837110be0fa43d6401b8646001a00cc56503590036161815a8003001c01c8001001a006400a8359024e30ec5a28d8f1b1a111c1a782168033001c01c8001001a363400c801b00ba0bac61d8d7f057a11a400a8d8f004a118403686d31976360c271810f081200f410c852b0c22027c4108aff03d632b2012cd8d1afe11a461d80310811006e00380390002003409b846100da32ec0ed800d0da6360c17a8b451b1a30ec00d81650c2218c403f821902fd006601b804305e90036054800d0a5600640128ec10da60462012c0b711621b4c0538765017600fc6fa808301ce16642d08413004a09640f48285051a0a6200cc0a91162003429580a70106006472b8059013e104c0128335028d027e28585790399016672b876501f20cdc0128182803302a4006852b006238bc73b8971003100c617a81270825003600680310da602a406c80a70eca026c43a82f508ee1c4c70a81808063003443a854508c201b436982f501521bac72180311cae073c7138f1e806301b47218532801b00dc09386b310ea39342a2826701ae11840368599013603740f640018072001c0aa8001026e076c00a894109a606ec3f44001800200c417a400188c21e343698001001a01744a08c08806311843c686d3000200340ed8c090152005406c8621013d003611a8149187e2f8c5fd8c390a6a086c0188c3305d62be400a8199088e3102000c6d308c21e3402c8001001a0bac05f81711b01003600680bf88d614d4204400d968e032c11d40018da611840548621014e1d940418001002a036c06c8025001a0bd2000c0a90186016467b844d00020bac06f8b208003) (ReplayFast.packedGroup 6 0x1562ac8202809b02a4026405386161b7c3c583f3135203d41888f4280a303a401d4005852e00b2000c001004e00a471d80070b9e18640ea8e27018100061018045000a00040568373000e1b4c4eb8c0a809f010c1e5404d807a03b40b040438de2024a020c6f1014500fe3788144807b1bc403a40398de2029a01bc6f1011900d6378806080631bc42e3402f8de20872015c6f113ed00a63788238804f1bc44f240238de21eca00fc6f1106d0076378884080371bc440d40178de21d8a009c6f110d1003e37886fa801b1bc4436400b83c6001e378800b08c607440ed8065000e057400b802d0036143427484eb001e10d41b5800c801f1bc474989cb00ea004c018800e803739ac0054017801639ac378800b0f0e076c032800702ba0744722850b09d218644e58075002600c412f800f80ae1fdc04740078016076c0038e6b0a160f6c30c81ac800f002c73586f103b6002c0168007001b02c44e585c9002d001e37881db00160744003801f1699001e0168463000d002e37881d103b60194007801b0046002c30c80750066003400981d700b20c3c141400b8de2008c03281db03a2003c00d82030016009c009801f003a01d42d1800d00b23bb2013c6f1139638a4378806502fa0c8c0ff827d0109008e03281df03b6080c0058587064605f200ec6f1003e07bc03a81af02e61d5c00e401f885206bc1b0401b8de221840328e31001605f2007c00f03ee07440ed8e1d085610bc0698429013e3964083859b00cd003e378800f03a2076c0ef81690c16007c0d7803303de04bc0a9801b030a356465281d918e9007e378805703b6182c00780650fee062c4e5800b03a2076c0f885a3025e0a0c0d6801b1a7a3ccc662400f84120022005c6f103b6003c714800b0c32074400f80b11c4e27da00fc6f103b6003c714800b02d2080c0e881df00ca007c4fb802305ba07f413e821c80470fdc18e8dbd0682010401f8051007a00ba00fc6f103b6003c714800b02d2077c2c3807f063a0d044fb400f8de2007c4e586f103a2389c00789f6803f1bc4005820303a201940198e2702c227dc00f807500ae00c4070401f801a03b40eb854480171bc40ed81d1001605ba007c1db0425002e37881f71c4e38a44fb40079c6e1432002c14b00030004002800719b2300c0cf801519b61bc43f4843100ae03dc0cf801f12d6183c30a84231bf1001e0008005000e005466d400783a2327c2c081b118c233642358555060d0006002805d000a003c00380010de2008c00580ad00ae271a011c52b06461bc407480ad002a39dc4c2841705d6044c0ca82d7004e008c0ea805308aa071428384390685008e0ca80e9015a0dfc2b9400b815a0c8c378800b1cee00d2005c319004614ac005818f0a11008e17588ad010616642d0804d0255002e10588608003003c002800b063200046038ced0de2194a005c005001e000418c805500ae1bc417580ad001615140148acd1c760c8c19c804319d61fd41d3400b85d61e6c191886111fe06541304001815a12240008c0f088e0bac17c8449180a11a416d847b0cd61af41828de100161a8a000c023030e0be400086f106ee3c340594001830e1bc41bb802b064600dc0348e7705ae3bd42a2800103aa01b40508129014a02d426f40238046114c31284530d8e1b3c334861b02c6372c175832b19c5008e03d894a800f00e418c8ce70912008c0038c0919ee111c0c44023981233dc00e82eb096e337a007c015001e0c64677400f802a343c67c800f030e30442268ef119ca11a40a7400f800a005413a801519f20bac672832b05f2003c0118c6b04560fe2011c015031a0bac67280ad006e1fbc1ea80691e621fec1cd8cfe801f00541758ce51a1e11a460882210039001603181db009e2c9c00a8b2b004215b40118b1f00d62cb4227800500ca074400e8b11072a003c02d848f162e0f0c1b68b22800b01ac59680151656008c58f804f164e008457a816b003a00143698b2280d700545958023163e013c593802100d600740b58af500e207445884071802a2cac0278b270042008c58f8b29088e15b40b382bb091e2c5c1368b2301223762035c06500c706fc0d3871e8047008c18c8b1c809f008c1918b1c8047008c00a8b2a8047008c03282cb060601940d340238596013c58e83a5003a008c0ed8b2700420e4c2b682d480472c7418e8063063a2c7c2448b29163a01ac5918381003a01940118af480d71b4c18e8b1f09122ca458e8451003a1f3c32a8e09139d018e58f848900c5013e57a89d7163900f6261849880771bc442540338de2272a016c029002a1244311402980121414014802d006606ec3cb82f4805300b4019802900120a9417a4029805200b400a85c30b0a00cc282807900d606fc04d40338a0a387428b80b70052170c0ed8015044a161471d8435139607440f7402d805a2b3401685030a0a1bc406389cb04b6013a016c0150052140c28285c3006605640e085770aae00f4165805305d614e4038843f036600ec3f78347005900f6019815912821bd401480b9007a0cbc1bc813906ca179c4eb82788067002401480150a0614142368ebf0a3e150471d85c303b603040dc8057024a02a414a80888053140c2828087001200a42bf8033015201d40ae4033864610ea014c5050a0600a437880c70012145c4e540298afe))) (q (ReplayFast.packedGroup 5 0x24101802307ce156400586a5012a21541848697001a0be4012400b8026080c1db85590d521a2c0578e8f001a0b641858355103a0fcc02140098406001c00f8017015600042958027079616f45608022800f000c0158a7f040600041e580230ab21a9434b86a90d160f9c003852b009a02a401e8017076e004c0778bc907e60032003c003005629fc01183cb0002080c1db8005000600ac00a8013000e003418583550086014c1f98ee0800f000410183cb0ab21a9434b83e7002a121c0788161003a0a4c02b4001800a21d4000803b067a001443a800100760d1c00b83b10c321c7c025802d02c20f2c0a0801f008202ac101813d07723a92000c00510ea00b40b0805d055621d4002800300560ec401980d300e6016c1ef81e11dc600840408000800b0f2c003803b00120a54011801d000a21d4101860700c100161e5800700760a1c001802b0762050429580050c9a07ec6ee871f007e07840194005804600141e54009800e0a1c001802b07960ec40a08161001221d4005864d0d5a176c101400b90ea00ec6ee803301a6078401f400982c2001c01d805b000e00ec143800300560f2c00b820307720f944e1803301a60784014400787960a4414b8043000e21d42fa80170772080a003c0650795001635680548007006401d83cb000a058400580070c32000c43a400785220022001c3cb003200ec00281610016182c00b83bd0cca1aac2f8804f00360f2c00c803b000a0584001800b0c16005c1de83b1009e008c33286a70c06061c0078049008e10940828103001a031404b80eb06be0534100821f003e09340038c00801707dc7568009803a10040114003800a006401d8287001221d400180170c1600bc75681f6801318640044003802a0a1c0058005003200ec1e583b102820ef433286a90d6217fc018804500961c7c011802f00063ab40e582b105662b1408981150b32165c00f8281017a08c40c882a102ad00c61e586650d5617c40028019007600bc00dc3b11d5a006c02f8076800b006401d83cb0762050424d8005084e08d443a8017004616f41de86650d521aac35885ff0be200c40018ea7021a01da001c3b100de012c38f824d003e04c407d80028063006401d8427002e0a5c01c40198556016400b80630066034c0188235007e00640b981b680630aac0188161002a015c2c980230796050c1f3820280af0a5402b403180460aac069803300c60f2c03e8401046a00fc00e80311da901961db820280c70164030c05b002d0176147802280b70aac00480370065016606182ab076207ec38f8059046a00a401a81f9003501661e582030132008a02bc0310015) (q (ReplayFast.packedGroup 2 0xabc069803310ea000c01440078002008c29c8161000a030c003800d07de1fd443a85370405001e3268605051e0f8c01e8100800b0ec409f82ab000214e40b080d30066005c01185bb0d0a00dc147803f10ea0abc32486b91cee0fbc101800d0a960042001c255006900061e58003005600140008007003e) (ReplayFast.packedGroup 0 0x8051000e000429c816100460a3c2dd800501860ec409f82ab0276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21379 : (runProg 6 (evenMask 217) (s21379,get4 s21379 0) p21379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h56 h70 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u66 := (R u102 (R u86 (R u70 Z292 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5294 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,Z6416,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7227,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3437⟩,⟨⟨(R u65 Z434 65),(R Z5650 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,(R Z6603 u104 104),Z1496,Z1496⟩,⟨(R Z2671 u36 36),Z7361,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3697⟩,⟨⟨Z694,(R Z5870 u56 56),Z694,Z694⟩,⟨(R Z1892 u38 38),Z6764,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2990 u26 26),Z7677,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4637 u56 56)⟩,⟨⟨Z966,Z6184,Z966,Z966⟩,⟨Z2145,Z7078,Z2145,Z2145⟩,⟨Z3224,(R (R Z7779 u104 104) u116 116),Z3224,Z3224⟩,(R (R Z5039 u56 56) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5450,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1366,(R Z6483 u116 116),Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z7246,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3505⟩,⟨⟨(R (R (R Z506 u66 66) u78 78) u90 90),(R Z5750 u56 56),(R (R (R Z506 u66 66) u78 78) u90 90),(R (R (R Z506 u66 66) u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6640 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7429 u108 108),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3746⟩,⟨⟨(R u79 Z750 79),Z5984,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1967 102),(R Z6822 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3056 127),(R Z7698 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4883 u72 72) u106 106)⟩,⟨⟨Z984,(R Z6215 u108 108),Z984,Z984⟩,⟨Z2230,(R Z7125 u116 116),Z2230,Z2230⟩,⟨(R u127 Z3253 127),(R Z7835 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5529 u26 26) u56 56) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1404,(R Z6543 u104 104),Z1404,Z1404⟩,⟨(R u113 Z2538 113),(R Z7276 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3585⟩,⟨⟨(R u79 Z557 79),Z5830,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6676 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2841 127),Z7634,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3795⟩,⟨⟨(R u15 Z767 15),(R Z6020 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z6841 u104 104),Z2029,Z2029⟩,⟨(R Z3119 u116 116),Z7719,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4917 u78 78)⟩,⟨⟨Z1023,Z6254,Z1023,Z1023⟩,⟨(R Z2264 u36 36),(R Z7158 u108 108),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u63 Z3274 63),(R Z5146 u78 78)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R (R Z5569 u26 26) u56 56) u90 90) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1441 u90 90),Z6572,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2575 113),Z7333,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3645⟩,⟨⟨(R Z613 u108 108),(R Z5849 u106 106),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u100 Z1796 100),(R Z6708 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2930 49),(R Z7655 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3858⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6140,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2122,(R Z7050 u116 116),Z2122,Z2122⟩,⟨(R u127 Z3166 127),(R Z7752 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4975 u26 26) u90 90)⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),Z6292,(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨Z2355,Z7180,Z2355,Z2355⟩,Z3325,(R (R Z5222 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5299,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1274,Z6436,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7231 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3460⟩,⟨⟨(R u65 Z446 65),(R Z5692 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z6616,Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R Z7379 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3718⟩,⟨⟨(R u15 Z731 15),Z5962,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z6775,Z1897,Z1897⟩,⟨(R Z3013 u90 90),(R Z7681 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R (R Z4737 u26 26) u72 72) u90 90)⟩,⟨⟨(R u24 Z971 24),Z6195,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2149,Z7109,Z2149,Z2149⟩,⟨Z3229,(R Z7821 u104 104),Z3229,Z3229⟩,Z5043⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5491 u56 56) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,Z6494,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z7251,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩,⟨⟨(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106),(R Z5818 u106 106),(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6646 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2788 86),(R Z7450 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3760⟩,⟨⟨(R u79 Z754 79),Z5994,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6826 u116 116),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3063 127),(R Z7707 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4890 u72 72)⟩,⟨⟨(R u24 Z988 24),(R Z6222 u116 116),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2240 u108 108),Z7131,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),Z7842,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R (R Z5103 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨Z152,(R (R Z5538 u26 26) u90 90),Z152,Z152⟩,⟨Z1414,(R Z6551 u108 108),Z1414,Z1414⟩,⟨(R u49 Z2543 49),Z7281,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3615⟩,⟨⟨Z581,(R Z5836 u56 56),Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6684 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),Z7639,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3811⟩,⟨⟨(R u79 Z794 79),Z6028,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R Z6878 u116 116),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7724 u108 108) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4924⟩,⟨⟨(R u86 Z1053 86),(R Z6268 u104 104),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2318,(R Z7163 u108 108),Z2318,Z2318⟩,(R u127 Z3294 127),(R (R Z5169 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R (R Z5574 u26 26) u56 56) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1445,Z6580,Z1445,Z1445⟩,⟨(R u49 Z2597 49),(R Z7340 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3661⟩,⟨⟨(R Z617 u108 108),Z5853,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1817,Z6732,Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z7662 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩,⟨⟨(R u86 Z903 86),(R Z6151 u108 108),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z2131 u106 106),Z7057,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3195,(R Z7756 u116 116),Z3195,Z3195⟩,Z4989⟩,⟨⟨Z1167,Z6312,Z1167,Z1167⟩,⟨Z2364,Z7184,Z2364,Z2364⟩,Z3352,(R (R (R Z5232 u26 26) u56 56) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5308,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1283 u90 90),Z6447,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2478,Z7236,Z2478,Z2478⟩,Z3488⟩,⟨⟨(R u65 Z452 65),Z5727,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1528 86),Z6627,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2731 113),Z7387,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3727⟩,⟨⟨(R u15 Z741 15),Z5967,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z6781,Z1911,Z1911⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7686 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4781 u56 56) u72 72)⟩,⟨⟨(R u24 Z976 24),Z6202,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2153,(R Z7115 u116 116),Z2153,Z2153⟩,⟨(R u63 Z3238 63),(R (R Z7826 u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z5047⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5506 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1392,Z6528,Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z7255,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3553⟩,⟨⟨(R u79 Z539 79),(R Z5822 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1653 u88 88),(R Z6655 u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7478,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3764⟩,⟨⟨(R u15 Z759 15),(R Z6002 u104 104),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2003,Z6831,Z2003,Z2003⟩,⟨Z3087,Z7711,Z3087,Z3087⟩,(R Z4899 u72 72)⟩,⟨⟨Z999,Z6228,Z999,Z999⟩,⟨Z2248,Z7135,Z2248,Z2248⟩,⟨(R u127 Z3261 127),(R Z7848 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R (R Z5111 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1427,(R Z6558 u116 116),Z1427,Z1427⟩,⟨(R u49 Z2547 49),(R Z7286 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3632⟩,⟨⟨Z591,(R Z5841 u106 106),Z591,Z591⟩,⟨(R (R Z1735 u36 36) u38 38),Z6695,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7644,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6108,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z7038,Z2095,Z2095⟩,⟨(R u127 Z3151 127),Z7728,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4934 u56 56)⟩,⟨⟨(R u86 (R u70 Z1108 70) 86),(R Z6276 u108 108),(R u86 (R u70 Z1108 70) 86),(R u86 (R u70 Z1108 70) 86)⟩,⟨Z2344,Z7169,Z2344,Z2344⟩,(R u127 Z3298 127),(R Z5183 u78 78)⟩⟩,⟨⟨⟨(R u24 Z363 24),(R (R (R Z5581 u26 26) u56 56) u90 90),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1468,(R Z6590 u116 116),Z1468,Z1468⟩,⟨(R u113 Z2633 113),(R Z7348 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3668⟩,⟨⟨(R u15 Z634 15),(R Z5857 u56 56),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6747,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2956 113),(R Z7667 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩,⟨⟨Z941,(R Z6160 u116 116),Z941,Z941⟩,⟨Z2137,Z7064,Z2137,Z2137⟩,⟨Z3201,(R (R Z7760 u108 108) u116 116),Z3201,Z3201⟩,(R Z5009 u56 56)⟩,⟨⟨(R Z1179 u88 88),(R Z6332 u108 108),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2377,Z7190,Z2377,Z2377⟩,Z3395,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,(R Z6468 u104 104),Z1341,Z1341⟩,⟨(R Z2503 u108 108),Z7242,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3495⟩,⟨⟨Z472,Z5738,Z472,Z472⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z6635 u104 104) u108 108),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2750,(R Z7392 u116 116),Z2750,Z2750⟩,Z3735⟩,⟨⟨(R u79 Z745 79),Z5972,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6807,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z3045 127),(R Z7692 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R (R (R Z4823 u26 26) u56 56) u72 72) u90 90)⟩,⟨⟨Z980,(R Z6208 u104 104),Z980,Z980⟩,⟨Z2189,Z7120,Z2189,Z2189⟩,⟨(R u127 Z3249 127),(R (R Z7831 u104 104) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z5053⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5519 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,Z6538,Z1400,Z1400⟩,⟨(R u113 Z2532 113),(R Z7272 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3572⟩,⟨⟨(R u79 Z550 79),Z5826,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1657 u88 88),(R Z6664 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2826 63),(R Z7585 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨(R u15 Z763 15),(R Z6012 u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2024 u104 104),Z6835,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3096,(R (R Z7715 u104 104) u116 116),Z3096,Z3096⟩,(R Z4909 u78 78)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z6244,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2255,(R Z7152 u104 104),Z2255,Z2255⟩,(R u63 Z3267 63),(R (R Z5131 u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R (R Z5563 u26 26) u56 56) u90 90),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1437,Z6563,Z1437,Z1437⟩,⟨(R u49 Z2551 49),(R Z7291 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3639⟩,⟨⟨Z603,(R Z5845 u106 106),Z603,Z603⟩,⟨Z1765,(R Z6702 u116 116),Z1765,Z1765⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7649 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6128,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2107,Z7045,Z2107,Z2107⟩,⟨(R u127 Z3162 127),Z7732,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4968 u26 26) u90 90)⟩,⟨⟨(R u86 (R u70 Z1112 70) 86),(R Z6283 u116 116),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2349,Z7176,Z2349,Z2349⟩,Z3318,(R Z5189 u78 78)⟩⟩,⟨⟨⟨Z406,(R Z5605 u56 56),Z406,Z406⟩,⟨Z1490,Z6596,Z1490,Z1490⟩,⟨(R Z2645 u116 116),Z7356,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3689⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z5863 u56 56),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1871,(R Z6757 u104 104),Z1871,Z1871⟩,⟨Z2966,(R Z7671 u104 104),Z2966,Z2966⟩,(R (R (R Z4410 u26 26) u56 56) u90 90)⟩,⟨⟨Z951,Z6170,Z951,Z951⟩,⟨Z2141,Z7071,Z2141,Z2141⟩,⟨Z3216,Z7765,Z3216,Z3216⟩,Z5031⟩,⟨⟨(R u24 Z1190 24),Z6344,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2401,Z7200,Z2401,Z2401⟩,Z3418,Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5295 u56 56) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1259 u26 26),(R Z6422 u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7228,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3452⟩,⟨⟨(R u65 Z437 65),(R Z5656 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,Z6608,Z1497,Z1497⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7374 u116 116),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3699⟩,⟨⟨(R Z695 u6 6),Z5886,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1893 u38 38),Z6768,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2992,(R Z7678 u108 108),Z2992,Z2992⟩,(R Z4658 u106 106)⟩,⟨⟨Z967,Z6188,Z967,Z967⟩,⟨Z2146,Z7081,Z2146,Z2146⟩,⟨Z3225,(R (R Z7818 u104 104) u108 108),Z3225,Z3225⟩,(R Z5040 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5451 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R Z6484 u116 116),Z1369,Z1369⟩,⟨(R u49 Z2514 49),Z7247,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3517⟩,⟨⟨(R (R (R Z507 u66 66) u78 78) u106 106),(R Z5751 u56 56),(R (R (R Z507 u66 66) u78 78) u106 106),(R (R (R Z507 u66 66) u78 78) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6642 u104 104) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7441 u116 116),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3756⟩,⟨⟨(R u79 Z751 79),Z5986,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6823,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u127 Z3057 127),(R Z7700 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4885 u72 72) u106 106)⟩,⟨⟨Z985,(R Z6216 u108 108),Z985,Z985⟩,⟨(R Z2236 u108 108),Z7126,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7836 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z5066 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5531 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,(R Z6544 u104 104),Z1411,Z1411⟩,⟨(R u113 Z2540 113),(R Z7278 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3595⟩,⟨⟨Z565,Z5831,Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6679 u108 108) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2846 127),Z7635,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩,⟨⟨(R u15 Z768 15),Z6022,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,(R Z6845 u116 116),Z2039,Z2039⟩,⟨(R Z3120 u108 108),(R Z7720 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4919 u78 78)⟩,⟨⟨(R Z1046 u22 22),Z6256,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,Z7159,Z2295,Z2295⟩,(R u127 Z3291 127),(R (R Z5165 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1442 u90 90),(R Z6574 u104 104),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2576 113),(R Z7336 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3647⟩,⟨⟨(R Z614 u108 108),(R (R Z5850 u56 56) u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u100 Z1797 100),Z6711,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2932 49),(R Z7657 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩,⟨⟨(R Z887 u22 22),(R Z6143 u104 104),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2125,Z7051,Z2125,Z2125⟩,⟨Z3175,(R Z7753 u104 104),Z3175,Z3175⟩,(R (R (R Z4976 u26 26) u56 56) u90 90)⟩,⟨⟨(R (R u86 Z1124 86) u88 88),Z6304,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2358,(R Z7181 u104 104),Z2358,Z2358⟩,Z3326,(R (R Z5223 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5300 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1277,(R Z6438 u116 116),Z1277,Z1277⟩,⟨Z2454,Z7232,Z2454,Z2454⟩,Z3463⟩,⟨⟨(R u65 Z447 65),(R Z5706 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,(R Z6618 u116 116),Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R (R Z7380 u104 104) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨(R u15 Z734 15),Z5963,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),(R Z6776 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7683,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R (R Z4748 u56 56) u72 72)⟩,⟨⟨Z973,Z6196,Z973,Z973⟩,⟨Z2150,Z7110,Z2150,Z2150⟩,⟨(R u63 Z3232 63),(R Z7822 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z5044 u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5496 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,(R Z6506 u104 104),Z1388,Z1388⟩,⟨(R u113 Z2525 113),(R Z7252 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3546⟩,⟨⟨(R u15 Z518 15),(R Z5819 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R Z6647 u104 104),Z1606,Z1606⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7451,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3761⟩,⟨⟨(R u79 Z755 79),Z5996,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1978,Z6827,Z1978,Z1978⟩,⟨Z3071,Z7708,Z3071,Z3071⟩,(R (R Z4891 u56 56) u72 72)⟩,⟨⟨(R u24 Z989 24),(R Z6223 u116 116),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2243,(R Z7132 u108 108),Z2243,Z2243⟩,⟨(R u127 Z3258 127),(R Z7845 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R (R Z5104 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5539 u26 26) u56 56) u90 90),Z158,Z158⟩,⟨(R Z1415 u26 26),(R Z6552 u108 108),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2544 49),(R Z7283 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3616⟩,⟨⟨Z585,(R Z5838 u106 106),Z585,Z585⟩,⟨Z1712,(R Z6687 u108 108),Z1712,Z1712⟩,⟨(R u127 Z2852 127),(R Z7640 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3813⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z6102,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z2083,(R Z6881 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R Z7725 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4926⟩,⟨⟨(R u86 Z1058 86),Z6270,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2326,(R (R Z7164 u108 108) u116 116),Z2326,Z2326⟩,(R u127 Z3295 127),(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z5577 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1446 u90 90),(R Z6583 u108 108),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2598 49),Z7341,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3663⟩,⟨⟨(R u15 Z620 15),(R Z5854 u56 56),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u100 Z1848 100),Z6736,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2947 113),Z7663,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z6152 u108 108),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R Z2133 u106 106),Z7058,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3196,Z7757,Z3196,Z3196⟩,Z4991⟩,⟨⟨Z1168,Z6316,Z1168,Z1168⟩,⟨Z2367,(R Z7185 u116 116),Z2367,Z2367⟩,Z3355,(R (R Z5234 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5310 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1285 u90 90),Z6456,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2479,Z7238,Z2479,Z2479⟩,Z3489⟩,⟨⟨Z455,(R Z5729 u56 56),Z455,Z455⟩,⟨Z1530,Z6628,Z1530,Z1530⟩,⟨(R u113 Z2738 113),(R (R Z7389 u108 108) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729⟩,⟨⟨(R u79 Z742 79),Z5968,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1923 u69 69),Z6782,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z3024 63),Z7687,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4810 u56 56) u72 72)⟩,⟨⟨(R u24 Z977 24),Z6204,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2154,Z7116,Z2154,Z2154⟩,⟨(R u63 Z3239 63),(R (R Z7827 u104 104) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z5050⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5507 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1393,Z6532,Z1393,Z1393⟩,⟨(R u113 Z2529 113),(R Z7258 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3555⟩,⟨⟨(R u79 Z543 79),Z5823,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1654 u88 88),(R Z6656 u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u86 Z2797 86),(R Z7482 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3765⟩,⟨⟨(R u15 Z760 15),(R Z6003 u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,(R Z6832 u104 104),Z2015,Z2015⟩,⟨Z3089,(R Z7712 u104 104),Z3089,Z3089⟩,(R (R Z4901 u56 56) u72 72)⟩,⟨⟨Z1004,Z6231,Z1004,Z1004⟩,⟨Z2249,Z7136,Z2249,Z2249⟩,⟨(R u127 Z3262 127),(R Z7852 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R (R (R (R Z5112 u26 26) u56 56) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5560 u26 26) u90 90),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1428,(R Z6559 u116 116),Z1428,Z1428⟩,⟨(R u49 Z2548 49),(R Z7287 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3633⟩,⟨⟨Z594,(R Z5842 u106 106),Z594,Z594⟩,⟨(R Z1736 u36 36),Z6696,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7645 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6112,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,Z7041,Z2096,Z2096⟩,⟨(R u127 Z3152 127),Z7729,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4935⟩,⟨⟨(R u86 Z1109 86),Z6278,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2345,(R Z7171 u116 116),Z2345,Z2345⟩,(R u127 Z3299 127),(R (R Z5184 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u24 Z372 24),(R (R Z5583 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1471,(R Z6591 u116 116),Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R Z7350 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3680⟩,⟨⟨(R u79 Z656 79),Z5858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6748,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2958 113),(R (R Z7668 u104 104) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩,⟨⟨Z948,Z6164,Z948,Z948⟩,⟨Z2138,(R Z7065 u116 116),Z2138,Z2138⟩,⟨Z3208,(R Z7761 u108 108),Z3208,Z3208⟩,Z5010⟩,⟨⟨(R Z1180 u88 88),Z6336,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2382 102),Z7192,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3399,(R Z5255 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5428 u26 26) u56 56) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1343,Z6472,Z1343,Z1343⟩,⟨(R Z2504 u104 104),(R Z7243 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3496⟩,⟨⟨(R Z480 u26 26),(R Z5740 u56 56),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6636 u104 104) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,(R Z7395 u116 116),Z2753,Z2753⟩,Z3737⟩,⟨⟨(R u79 Z746 79),Z5978,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1958 102),Z6818,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3049 127),Z7693,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4835 u56 56) u72 72)⟩,⟨⟨(R u24 Z981 24),Z6210,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2191,(R Z7121 u104 104),Z2191,Z2191⟩,⟨(R u127 Z3250 127),(R Z7832 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z5054 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5521 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z6539,Z1401,Z1401⟩,⟨(R u113 Z2533 113),(R (R Z7273 u104 104) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3575⟩,⟨⟨(R u79 Z551 79),Z5827,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2834 127),(R (R Z7613 u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩,⟨⟨(R u15 Z764 15),Z6016,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2025 u104 104),(R Z6836 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3101,(R Z7716 u104 104),Z3101,Z3101⟩,(R Z4910 u78 78)⟩,⟨⟨(R (R Z1019 u88 88) u116 116),Z6246,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2258,(R (R Z7153 u104 104) u108 108),Z2258,Z2258⟩,(R u63 Z3268 63),(R Z5136 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1438,Z6567,Z1438,Z1438⟩,⟨(R u113 Z2572 113),Z7301,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3641⟩,⟨⟨Z605,(R Z5846 u106 106),Z605,Z605⟩,⟨(R Z1786 u36 36),(R Z6704 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2912,Z7650,Z2912,Z2912⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6132,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2108,Z7047,Z2108,Z2108⟩,⟨(R u127 Z3163 127),(R Z7745 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4971 u26 26) u90 90)⟩,⟨⟨(R u86 (R u70 Z1119 70) 86),(R Z6284 u116 116),(R u86 (R u70 Z1119 70) 86),(R u86 (R u70 Z1119 70) 86)⟩,⟨Z2351,Z7177,Z2351,Z2351⟩,Z3320,(R Z5192 u78 78)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5606,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,Z6599,Z1491,Z1491⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7357 u108 108),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3690⟩,⟨⟨Z677,Z5864,Z677,Z677⟩,⟨Z1885,(R Z6759 u108 108),Z1885,Z1885⟩,⟨Z2976,(R Z7672 u104 104),Z2976,Z2976⟩,(R (R (R Z4411 u26 26) u56 56) u90 90)⟩,⟨⟨Z952,Z6172,Z952,Z952⟩,⟨Z2142,Z7072,Z2142,Z2142⟩,⟨Z3220,(R Z7766 u116 116),Z3220,Z3220⟩,(R Z5033 u56 56)⟩,⟨⟨(R u24 Z1199 24),Z6348,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7220 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3420,Z5286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5296 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1260 u26 26),(R Z6423 u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7229,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3456⟩,⟨⟨(R u65 Z440 65),Z5661,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,(R Z6611 u108 108),Z1499,Z1499⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7377 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3703⟩,⟨⟨(R Z697 u6 6),(R Z5942 u116 116),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1894 u38 38),Z6769,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3002,(R (R Z7679 u108 108) u116 116),Z3002,Z3002⟩,(R (R Z4662 u56 56) u106 106)⟩,⟨⟨Z969,Z6190,Z969,Z969⟩,⟨Z2147,Z7107,Z2147,Z2147⟩,⟨Z3227,(R Z7819 u104 104),Z3227,Z3227⟩,(R Z5041 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5461 u56 56),Z88,Z88⟩,⟨Z1371,Z6488,Z1371,Z1371⟩,⟨(R u49 Z2515 49),Z7249,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3519⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z5752,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6643 u104 104) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7443,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3758⟩,⟨⟨(R u79 Z752 79),Z5990,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z6824 u108 108),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u127 Z3061 127),(R Z7702 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4886 u56 56) u72 72) u106 106)⟩,⟨⟨Z986,Z6218,Z986,Z986⟩,⟨(R Z2237 u108 108),Z7127,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3255 127),Z7839,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z5070 u56 56) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5536 u26 26) u90 90),Z141,Z141⟩,⟨Z1412,Z6547,Z1412,Z1412⟩,⟨Z2541,Z7279,Z2541,Z2541⟩,Z3596⟩,⟨⟨Z579,(R Z5832 u56 56),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6680 u108 108) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7636 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3800⟩,⟨⟨(R u79 Z790 79),Z6023,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R Z6864 u104 104) u108 108),(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7721,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4920 u78 78)⟩,⟨⟨(R Z1048 u22 22),Z6260,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2300,Z7161,Z2300,Z2300⟩,(R u127 Z3292 127),(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5572 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1443 u90 90),(R Z6575 u104 104),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2577 113),Z7337,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3649⟩,⟨⟨(R Z615 u108 108),(R (R Z5851 u56 56) u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u100 Z1799 100),Z6712,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2940 113),Z7658,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩,⟨⟨(R Z888 u26 26),(R Z6144 u104 104),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2128,Z7052,Z2128,Z2128⟩,⟨Z3177,(R Z7754 u108 108),Z3177,Z3177⟩,(R (R Z4977 u26 26) u90 90)⟩,⟨⟨Z1129,Z6308,Z1129,Z1129⟩,⟨Z2360,Z7182,Z2360,Z2360⟩,Z3327,(R (R Z5224 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5301,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1280,(R Z6440 u116 116),Z1280,Z1280⟩,⟨Z2465,(R Z7233 u108 108),Z2465,Z2465⟩,Z3465⟩,⟨⟨(R u65 Z449 65),Z5707,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R Z6620 u116 116),Z1510,Z1510⟩,⟨(R u49 Z2719 49),(R Z7383 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3725⟩,⟨⟨(R u15 Z735 15),Z5964,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),Z6777,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7684,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R (R (R (R Z4754 u26 26) u72 72) u78 78) u90 90)⟩,⟨⟨Z974,Z6198,Z974,Z974⟩,⟨Z2151,(R Z7111 u104 104),Z2151,Z2151⟩,⟨(R u63 Z3235 63),(R (R (R Z7824 u104 104) u108 108) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z5045⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5500 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1389,(R Z6507 u104 104),Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z7253,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3547⟩,⟨⟨(R u15 Z519 15),(R (R Z5820 u56 56) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u24 Z1617 24),(R Z6651 u104 104),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u102 Z2793 102),(R (R Z7469 u104 104) u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3762⟩,⟨⟨(R u79 Z757 79),Z5998,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,Z6828,Z2001,Z2001⟩,⟨Z3085,(R Z7709 u116 116),Z3085,Z3085⟩,(R Z4892 u72 72)⟩,⟨⟨Z990,(R Z6224 u116 116),Z990,Z990⟩,⟨Z2245,Z7133,Z2245,Z2245⟩,⟨(R u127 Z3259 127),(R (R Z7846 u108 108) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R (R (R Z5108 u26 26) u78 78) u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5540 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1425,Z6555,Z1425,Z1425⟩,⟨(R u49 Z2545 49),(R (R Z7284 u108 108) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3618⟩,⟨⟨Z588,(R Z5839 u106 106),Z588,Z588⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6688 u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2855,Z7641,Z2855,Z2855⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6104,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2084,(R Z6882 u116 116),Z2084,Z2084⟩,⟨(R u63 Z3128 63),(R Z7726 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4930 u106 106)⟩,⟨⟨(R Z1075 u69 69),Z6272,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2342,(R Z7165 u108 108),Z2342,Z2342⟩,(R u127 Z3296 127),(R (R Z5177 u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z5578 u26 26) u56 56) u90 90),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1447,(R Z6584 u108 108),Z1447,Z1447⟩,⟨(R u49 Z2610 49),Z7342,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3665⟩,⟨⟨(R u15 Z621 15),Z5855,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6737,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2953 113),(R Z7664 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨Z917,Z6156,Z917,Z917⟩,⟨(R Z2134 u106 106),Z7060,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3197,Z7758,Z3197,Z3197⟩,Z5001⟩,⟨⟨(R Z1176 u88 88),(R Z6322 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2369 u38 38),Z7186,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3357,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5311 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1286 u90 90),Z6460,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z7240,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3491⟩,⟨⟨Z459,(R (R Z5735 u56 56) u106 106),Z459,Z459⟩,⟨(R u86 Z1535 86),(R Z6631 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2743 113),(R Z7390 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3732⟩,⟨⟨(R u79 Z743 79),Z5970,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1955 102),(R Z6790 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3025 63),(R Z7690 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4813 u26 26) u72 72) u90 90)⟩,⟨⟨Z978,(R Z6206 u104 104),Z978,Z978⟩,⟨Z2155,Z7118,Z2155,Z2155⟩,⟨(R u63 Z3242 63),(R Z7828 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z5051 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5510 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1394,Z6534,Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R Z7267 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3559⟩,⟨⟨(R u79 Z544 79),Z5824,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1655,Z6660,Z1655,Z1655⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7571 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3767⟩,⟨⟨(R u15 Z761 15),Z6008,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2016,Z6833,Z2016,Z2016⟩,⟨Z3091,(R (R Z7713 u104 104) u108 108),Z3091,Z3091⟩,(R (R Z4902 u56 56) u72 72)⟩,⟨⟨Z1010,Z6232,Z1010,Z1010⟩,⟨Z2252,Z7144,Z2252,Z2252⟩,(R u127 Z3263 127),(R (R (R Z5114 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5561 u26 26) u90 90),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1429,(R Z6560 u116 116),Z1429,Z1429⟩,⟨(R u49 Z2549 49),Z7289,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3635⟩,⟨⟨Z599,(R Z5843 u106 106),Z599,Z599⟩,⟨(R Z1737 u38 38),Z6699,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7646,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6120,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2104,Z7042,Z2104,Z2104⟩,⟨(R u127 Z3153 127),(R Z7730 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4963 u56 56)⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),Z6280,(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2347,Z7172,Z2347,Z2347⟩,(R u127 Z3300 127),(R Z5186 u78 78)⟩⟩,⟨⟨⟨(R u24 Z373 24),(R (R (R Z5584 u26 26) u56 56) u90 90),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1479,(R Z6592 u116 116),Z1479,Z1479⟩,⟨(R u113 Z2635 113),Z7352,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3686⟩,⟨⟨(R u79 Z657 79),(R Z5860 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6752,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2961,(R Z7669 u104 104),Z2961,Z2961⟩,(R Z4242 u56 56)⟩,⟨⟨Z949,Z6167,Z949,Z949⟩,⟨Z2139,Z7067,Z2139,Z2139⟩,⟨Z3209,(R Z7762 u108 108),Z3209,Z3209⟩,Z5011⟩,⟨⟨(R u24 Z1187 24),(R Z6338 u116 116),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u102 Z2388 102),(R Z7197 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3413,(R Z5265 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5440 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,(R Z6474 u108 108),Z1349,Z1349⟩,⟨(R (R Z2505 u104 104) u108 108),Z7244,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3498⟩,⟨⟨(R Z483 u26 26),(R Z5744 u56 56),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6638 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7396 u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3741⟩,⟨⟨(R u79 Z747 79),Z5980,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6819,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z3050 127),(R Z7694 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4856 u56 56) u72 72)⟩,⟨⟨(R u24 Z982 24),Z6211,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2212,(R Z7123 u108 108),Z2212,Z2212⟩,⟨(R u127 Z3251 127),(R Z7833 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z5056⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5526 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1402,Z6540,Z1402,Z1402⟩,⟨(R u113 Z2534 113),(R Z7274 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3578⟩,⟨⟨(R u79 Z555 79),Z5828,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6672,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2837 127),(R (R Z7615 u104 104) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩,⟨⟨(R u15 Z765 15),(R Z6018 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2027 u104 104),Z6837,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3110,(R Z7717 u104 104),Z3110,Z3110⟩,(R Z4913 u78 78)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z6248,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2261,(R Z7154 u104 104),Z2261,Z2261⟩,(R u63 Z3270 63),(R Z5140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1439,Z6568,Z1439,Z1439⟩,⟨(R u113 Z2573 113),(R Z7302 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3642⟩,⟨⟨Z608,(R (R Z5847 u56 56) u106 106),Z608,Z608⟩,⟨(R Z1788 u36 36),(R Z6706 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2920 49),Z7651,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩,⟨⟨Z864,Z6136,Z864,Z864⟩,⟨Z2109,(R Z7048 u108 108),Z2109,Z2109⟩,⟨(R u127 Z3164 127),(R (R Z7749 u104 104) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R (R Z4972 u26 26) u90 90) u106 106)⟩,⟨⟨(R u86 Z1120 86),Z6288,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2352,Z7178,Z2352,Z2352⟩,Z3322,(R (R Z5208 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5640 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z6600,Z1494,Z1494⟩,⟨(R Z2669 u56 56),(R Z7359 u116 116),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3691⟩,⟨⟨Z690,Z5865,Z690,Z690⟩,⟨Z1886,Z6760,Z1886,Z1886⟩,⟨Z2977,(R Z7673 u108 108),Z2977,Z2977⟩,(R Z4622 u106 106)⟩,⟨⟨Z964,Z6174,Z964,Z964⟩,⟨Z2143,Z7074,Z2143,Z2143⟩,⟨Z3221,(R Z7767 u116 116),Z3221,Z3221⟩,(R Z5037 u106 106)⟩,⟨⟨(R (R u24 (R Z1204 u22 22) 24) u56 56),Z6404,(R (R u24 (R Z1204 u22 22) 24) u56 56),(R (R u24 (R Z1204 u22 22) 24) u56 56)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7221,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3432,(R Z5289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5297 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1273,(R Z6424 u104 104),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7230,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨(R u65 Z441 65),(R Z5684 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R Z6612 u108 108),Z1500,Z1500⟩,⟨(R u49 Z2701 49),(R (R Z7378 u104 104) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3716⟩,⟨⟨(R u15 Z730 15),Z5960,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R Z6774 u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z3012 u106 106),(R Z7680 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4694⟩,⟨⟨Z970,Z6194,Z970,Z970⟩,⟨Z2148,Z7108,Z2148,Z2148⟩,⟨Z3228,(R (R Z7820 u104 104) u116 116),Z3228,Z3228⟩,Z5042⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5490 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1376,Z6492,Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R Z7250 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3524⟩,⟨⟨(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R Z5817 u106 106),(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6644 u104 104) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7446 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3759⟩,⟨⟨(R u79 Z753 79),Z5992,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u70 Z1970 70) 102),Z6825,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u127 Z3062 127),Z7703,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4887 u72 72) u106 106)⟩,⟨⟨(R u24 Z987 24),Z6220,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2238 u108 108),(R Z7130 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7841 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z5537 u26 26) u90 90),Z146,Z146⟩,⟨Z1413,Z6548,Z1413,Z1413⟩,⟨(R u49 Z2542 49),(R Z7280 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3613⟩,⟨⟨Z580,(R Z5835 u56 56),Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6683 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7638 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3810⟩,⟨⟨(R u79 Z791 79),Z6027,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6866 u104 104) u116 116),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7723 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R (R Z4923 u26 26) u90 90)⟩,⟨⟨(R u86 Z1051 86),Z6264,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2317,Z7162,Z2317,Z2317⟩,(R u127 Z3293 127),(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z5573 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1444 u90 90),(R Z6576 u104 104),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2594,(R Z7338 u108 108),Z2594,Z2594⟩,Z3651⟩,⟨⟨(R Z616 u108 108),(R Z5852 u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u100 Z1800 100),Z6731,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2943 113),(R Z7660 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6148,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2130 u106 106),Z7056,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3194,Z7755,Z3194,Z3194⟩,Z4980⟩,⟨⟨(R u24 Z1130 24),Z6310,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2361,(R Z7183 u108 108),Z2361,Z2361⟩,Z3351,(R (R Z5231 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5307 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1282 u90 90),Z6444,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2477,(R Z7235 u116 116),Z2477,Z2477⟩,Z3467⟩,⟨⟨(R u65 Z450 65),Z5726,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z6622,Z1516,Z1516⟩,⟨(R u113 Z2727 113),(R Z7385 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3726⟩,⟨⟨(R u15 Z737 15),Z5966,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1905 102),Z6778,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7685 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R (R Z4765 u56 56) u72 72) u78 78)⟩,⟨⟨(R u24 Z975 24),Z6200,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2152,(R Z7113 u108 108),Z2152,Z2152⟩,⟨(R u63 Z3237 63),(R (R Z7825 u104 104) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z5046⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5503 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1390,Z6520,Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R Z7254 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3551⟩,⟨⟨(R u15 Z531 15),(R Z5821 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R Z6652 u104 104),Z1629,Z1629⟩,⟨(R u86 Z2794 86),(R Z7474 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3763⟩,⟨⟨Z758,Z6000,Z758,Z758⟩,⟨Z2002,Z6829,Z2002,Z2002⟩,⟨Z3086,Z7710,Z3086,Z3086⟩,(R (R Z4898 u56 56) u72 72)⟩,⟨⟨Z998,Z6226,Z998,Z998⟩,⟨Z2246,(R Z7134 u116 116),Z2246,Z2246⟩,⟨(R u127 Z3260 127),(R (R Z7847 u108 108) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R (R Z5109 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5541 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1426,Z6556,Z1426,Z1426⟩,⟨(R u49 Z2546 49),(R Z7285 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3620⟩,⟨⟨Z590,(R (R Z5840 u56 56) u106 106),Z590,Z590⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6692 u116 116),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7642,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6106,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2086,Z7037,Z2086,Z2086⟩,⟨(R u63 Z3140 63),(R Z7727 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4933⟩,⟨⟨(R u86 Z1107 86),(R Z6274 u108 108),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2343,(R Z7166 u108 108),Z2343,Z2343⟩,(R u127 Z3297 127),(R Z5178 u78 78)⟩⟩,⟨⟨⟨(R u24 Z359 24),(R (R Z5580 u26 26) u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1452,Z6588,Z1452,Z1452⟩,⟨(R u113 Z2632 113),(R Z7346 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3666⟩,⟨⟨(R u15 Z622 15),Z5856,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6745 u116 116),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2955 113),Z7665,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨Z940,(R Z6159 u116 116),Z940,Z940⟩,⟨Z2135,(R Z7063 u108 108),Z2135,Z2135⟩,⟨Z3200,(R Z7759 u108 108),Z3200,Z3200⟩,Z5008⟩,⟨⟨(R Z1177 u88 88),(R Z6323 u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2376 102),Z7187,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3359,Z5245⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5418 u26 26) u90 90),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1287,(R Z6467 u104 104),Z1287,Z1287⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7241 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3493⟩,⟨⟨Z460,(R Z5737 u106 106),Z460,Z460⟩,⟨(R u86 Z1541 86),(R Z6632 u104 104),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2745 113),(R Z7391 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨(R u79 Z744 79),Z5971,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1956 102),Z6806,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z3037 63),Z7691,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106)⟩,⟨⟨Z979,(R Z6207 u104 104),Z979,Z979⟩,⟨Z2156,Z7119,Z2156,Z2156⟩,⟨(R u127 Z3248 127),(R Z7829 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z5052⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5518 u26 26) u56 56) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1399,Z6536,Z1399,Z1399⟩,⟨(R u113 Z2531 113),(R Z7269 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3560⟩,⟨⟨(R u79 Z545 79),(R Z5825 u56 56),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1656 u88 88),(R Z6663 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7573 u108 108),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3769⟩,⟨⟨(R u15 Z762 15),(R Z6011 u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2022,(R Z6834 u108 108),Z2022,Z2022⟩,⟨Z3094,(R Z7714 u104 104),Z3094,Z3094⟩,(R Z4908 u78 78)⟩,⟨⟨(R Z1017 u88 88),Z6242,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2254,Z7151,Z2254,Z2254⟩,(R u63 Z3265 63),(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5562 u26 26) u90 90),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1430,Z6562,Z1430,Z1430⟩,⟨(R u49 Z2550 49),(R Z7290 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3637⟩,⟨⟨Z602,(R (R Z5844 u56 56) u106 106),Z602,Z602⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6700,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7647 u108 108),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6124,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2105,Z7043,Z2105,Z2105⟩,⟨(R u127 Z3154 127),(R Z7731 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4966 u26 26) u90 90)⟩,⟨⟨(R u86 Z1111 86),(R Z6282 u116 116),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2348,Z7173,Z2348,Z2348⟩,Z3317,(R (R Z5187 u56 56) u78 78)⟩⟩,⟨⟨⟨(R Z375 u6 6),(R (R (R Z5585 u26 26) u56 56) u90 90),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1480,Z6594,Z1480,Z1480⟩,⟨(R u113 Z2636 113),(R Z7355 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3688⟩,⟨⟨(R u79 Z660 79),Z5862,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6753,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2965,(R (R Z7670 u104 104) u116 116),Z2965,Z2965⟩,(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z950,Z6168,Z950,Z950⟩,⟨Z2140,Z7070,Z2140,Z2140⟩,⟨Z3210,(R Z7763 u116 116),Z3210,Z3210⟩,Z5030⟩,⟨⟨(R u24 Z1188 24),Z6342,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7199 u116 116),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3417,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5449,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1364,(R Z6476 u108 108),Z1364,Z1364⟩,⟨(R u49 Z2509 49),(R Z7245 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3500⟩,⟨⟨(R Z484 u26 26),(R Z5747 u56 56),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2775 u22 22) u56 56),Z7424,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3742⟩,⟨⟨(R u79 Z748 79),Z5983,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6821,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z3051 127),Z7696,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4880 u56 56) u72 72)⟩,⟨⟨(R u24 Z983 24),Z6212,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2214,Z7124,Z2214,Z2214⟩,⟨(R u127 Z3252 127),(R (R Z7834 u108 108) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R (R Z5059 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5528 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1403,(R Z6542 u104 104),Z1403,Z1403⟩,⟨(R u113 Z2537 113),(R (R Z7275 u104 104) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579⟩,⟨⟨(R u79 Z556 79),(R Z5829 u56 56),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6675 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2840 127),Z7633,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩,⟨⟨(R u15 Z766 15),(R Z6019 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2028 u104 104),Z6838,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7718 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4916 u78 78)⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z6252,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z2263 u36 36),(R Z7157 u104 104),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u63 Z3271 63),(R (R Z5141 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1440,Z6570,Z1440,Z1440⟩,⟨(R u113 Z2574 113),(R Z7304 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3644⟩,⟨⟨Z612,(R Z5848 u106 106),Z612,Z612⟩,⟨(R Z1789 u36 36),(R Z6707 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2921 49),(R Z7653 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6139,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2121,Z7049,Z2121,Z2121⟩,⟨(R u127 Z3165 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4973 u26 26) u90 90)⟩,⟨⟨(R u86 (R u70 Z1121 70) 86),Z6290,(R u86 (R u70 Z1121 70) 86),(R u86 (R u70 Z1121 70) 86)⟩,⟨Z2354,Z7179,Z2354,Z2354⟩,Z3324,(R Z5219 u56 56)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5647 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1495,(R Z6602 u104 104),Z1495,Z1495⟩,⟨(R (R Z2670 u36 36) u56 56),Z7360,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3694⟩,⟨⟨(R Z693 u6 6),(R Z5869 u56 56),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1887,(R Z6761 u116 116),Z1887,Z1887⟩,⟨(R Z2989 u26 26),Z7676,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4634⟩,⟨⟨Z965,Z6176,Z965,Z965⟩,⟨Z2144,(R Z7077 u108 108),Z2144,Z2144⟩,⟨Z3222,(R (R Z7777 u104 104) u108 108),Z3222,Z3222⟩,(R Z5038 u106 106)⟩,⟨⟨(R (R u24 (R Z1205 u22 22) 24) u56 56),Z6412,(R (R u24 (R Z1205 u22 22) 24) u56 56),(R (R u24 (R Z1205 u22 22) 24) u56 56)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7222 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3434,(R Z5292 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21379 ok21379)
