import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s12826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7248248888) (lf 57349) (lf 57349)) (lf 7315497035) (lf 3342661) (lf 927847081992372288)) (node (lf 11745239183) (lf 15101272265) (lf 123154966347792) (lf 1117012562409111636)) (node (lf 2214830097) (lf 7584211023) (lf 136352864600092) (lf 990907373118521426)) (node (lf 137451705688218) (lf 2023647) (lf 1116992771199516716) (lf 972854491232010252))) (node (node (node (lf 9597689991) (lf 108858631045180) (lf 9597689991) (lf 9597689991)) (lf 120960038027404) (lf 3424599) (lf 981896882375311436)) (node (lf 10805715081) (lf 51133398294605) (lf 1008918476381323280) (lf 74773770788872)) (node (lf 11678310534) (lf 204517216763988) (lf 136354475212828) (lf 630578718380752904)) (node (lf 1581247) (lf 17249018081) (lf 15033073708) (lf 990868890010124300))) (node (node (node (lf 9731907719) (lf 7248609360) (lf 9731907719) (lf 9731907719)) (lf 62127843418129) (lf 3285391) (lf 1117012567778066522)) (node (lf 1777825) (lf 778331) (lf 5637472284) (lf 122606955855914)) (node (lf 59926403964941) (lf 140754200477912) (lf 1135009369000722472) (lf 74770817679368)) (node (lf 1468229558850871302) (lf 3326221) (lf 864791189650931766) (lf 91266713321510))) (node (node (lf 13624500363) (lf 761941) (lf 3383707) (lf 1117015866581385292)) (node (lf 10478164998020239958028) (lf 6912794663) (lf 1080966172666970140) (lf 990900776048754758)) (node (lf 131954281660560) (lf 16980590812) (lf 15033073704) (lf 945830695786921992)) (node (lf 50033081278475) (lf 3309867) (lf 927851486883987514) (lf 891806189405831210)))) (node (node (node (node (lf 155655) (lf 972888576092618808) (lf 155655) (lf 155655)) (lf 6241787981) (lf 3162443) (lf 123158187900992)) (node (lf 11745222791) (lf 1794139) (lf 900819990696345616) (lf 138553498501204)) (node (lf 1581217) (lf 16040714415) (lf 963882476215304220) (lf 115455969452114)) (node (lf 68723839311931) (lf 2105473) (lf 105558753935404) (lf 891789696731414540))) (node (node (node (lf 11208351879) (lf 7248412732) (lf 11208351879) (lf 11208351879)) (lf 44535523139655) (lf 3490139) (lf 1135019269706186828)) (node (lf 5838921751) (lf 68725718556749) (lf 981863889644453904) (lf 945832893937762316)) (node (lf 57727112241161) (lf 8121147447) (lf 100059182366760) (lf 6272640657369000624136)) (node (lf 1581121) (lf 17248821441) (lf 138553498501164) (lf 972854492306014220))) (node (node (lf 1138699) (lf 50033618231379) (lf 3277173) (lf 1117024662405972080)) (node (lf 1269787) (lf 1827035) (lf 13422133276) (lf 14965932088)) (node (lf 11142328850567594852366) (lf 8389615675) (lf 1135012667535654952) (lf 972852292208754696)) (node (lf 963883583378350214) (lf 3227927) (lf 9150503894947532996662) (lf 91266444918822))) (node (node (lf 42334217707533) (lf 135804250415315) (lf 79167521783824) (lf 123159127425102)) (node (lf 1319067) (lf 1621357445551800360) (lf 918839882200645660) (lf 945866978798223434)) (node (lf 31339772796967) (lf 1007727) (lf 123159664312360) (lf 747674507715854348)) (node (lf 12175328519691929477130) (lf 3326259) (lf 1135030263882940474) (lf 891806191956049962)))) (node (node (node (node (lf 872488965) (lf 6979977272) (lf 872488965) (lf 872488965)) (lf 7315628109) (lf 3359055) (lf 1080987068757049408)) (node (lf 1187857) (lf 104576584825608357357895706) (lf 1008911879311458320) (lf 1080987070233444438)) (node (lf 319523) (lf 13577380161132323242064) (lf 113255335444508) (lf 118754504335448)) (node (lf 35738221912093) (lf 8658034801) (lf 113263120072748) (lf 76972793757708))) (node (node (node (lf 13356032135) (lf 120953527566396) (lf 13356032135) (lf 13356032135)) (lf 1071978770998051014) (lf 3162467) (lf 1117005970708299854)) (node (lf 1761431) (lf 12839492372788973043788) (lf 1008923973939544080) (lf 76973062479884)) (node (lf 90068884478223274941366282) (lf 16577650871) (lf 15032746024) (lf 747672312182259720)) (node (lf 21743960140) (lf 3252619) (lf 109962840408110) (lf 765703199876530214))) (node (node (lf 9597722763) (lf 14631485651) (lf 3539321) (lf 963882476215369804)) (node (lf 12550627467) (lf 1153045214564941984) (lf 95663149137948) (lf 122610311200824)) (node (lf 8781505959233624260750) (lf 16846119099) (lf 119860189937704) (lf 909801896486076424)) (node (lf 119310502125705) (lf 3473693) (lf 1135030263614505014) (lf 972868786225610790))) (node (node (lf 9664831626) (lf 9076798001593970114710) (lf 1116971880478375952) (lf 1008923978100293710)) (node (lf 1269911) (lf 7181262891) (lf 1116998268757737500) (lf 111057654505546)) (node (lf 1107989974220062870) (lf 2105583) (lf 131956428636200) (lf 747674510937079820)) (node (lf 981897982156300426) (lf 3506497) (lf 109964048367680) (lf 120952453562418)))) (node (node (node (node (lf 2617319431) (lf 990910671452045368) (lf 2617319431) (lf 2617319431)) (lf 121509793849485) (lf 3244369) (lf 9298276011418640646208)) (node (lf 10035389081661512728584) (lf 9224371956933029675162) (lf 109960827142160) (lf 1135039062526099568)) (node (lf 88859811084653856798556166) (lf 942131) (lf 131948912214044) (lf 122610311331932)) (node (lf 532543) (lf 17249050865) (lf 136352864600108) (lf 909804097522712588))) (node (node (node (lf 9740061023700435124228) (lf 111057922818122) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8781650092016033906830) (lf 3211625) (lf 136352864600148)) (node (lf 1237129) (lf 139103322218701) (lf 102258474024988) (lf 122606687420454)) (node (lf 11678343306) (lf 8120901689) (lf 918834384642424872) (lf 765686710423339016)) (node (lf 178126521466884) (lf 3211529) (lf 1116988373153251374) (lf 891803990382542886))) (node (node (lf 11476787339) (lf 6241820755) (lf 3416479) (lf 8855401037858544992332)) (node (lf 10478020867438799962124) (lf 942187) (lf 1116992771199516700) (lf 14966161468)) (node (lf 16174817425) (lf 8389369917) (lf 123158993141800) (lf 74773770502152)) (node (lf 118760746303624) (lf 3490079) (lf 8855301948771138011194) (lf 93463857528874))) (node (node (lf 3154255887) (lf 123709622509769) (lf 918813493921382416) (lf 981902372551442516)) (node (lf 1564823) (lf 13429788193594314408012) (lf 13422460956) (lf 122609640030288)) (node (lf 66524816023593) (lf 2056431) (lf 1135039055815114792) (lf 76969840934924)) (node (lf 1679437) (lf 3195205) (lf 1135017070146060352) (lf 115454224334904))))) (node (node (node (node (node (lf 90117) (lf 972886377069330488) (lf 90117) (lf 90117)) (lf 5167996941) (lf 3162439) (lf 1008919579114192960)) (node (lf 13892722831) (lf 16711950553) (lf 1116971880478507024) (lf 1135026961187029076)) (node (lf 4362346525) (lf 7584210991) (lf 138551887888412) (lf 1004423677276291154)) (node (lf 1126004372998013082) (lf 1958111) (lf 1135007169977434156) (lf 990868890009927692))) (node (node (node (lf 10134560903) (lf 108858899480636) (lf 10134560903) (lf 10134560903)) (lf 120960038027404) (lf 3211609) (lf 123158994157644)) (node (lf 720655664502898824) (lf 51133398294557) (lf 927820693713305616) (lf 122604674154504)) (node (lf 12215181446) (lf 204517485199444) (lf 138553498501148) (lf 630578719991365640)) (node (lf 1564859) (lf 17249018049) (lf 138546787287084) (lf 76972793921548))) (node (node (node (lf 13490004103) (lf 8117540285406610391122) (lf 13490004103) (lf 13490004103)) (lf 1513271052884099148) (lf 3482023) (lf 131956429357168)) (node (lf 1777801) (lf 778327) (lf 15032713244) (lf 122610311200818)) (node (lf 59927477723149) (lf 16712122584) (lf 109964048203816) (lf 909801896486043656)) (node (lf 118211393167559) (lf 3375377) (lf 1008911881861595190) (lf 91264834306086))) (node (node (lf 1155085) (lf 48934106587159) (lf 3506559) (lf 1135030265090900044)) (node (lf 270363) (lf 66528037642343) (lf 1116994970222805020) (lf 1004423676470984774)) (node (lf 16107700368) (lf 17181941980) (lf 131948912214056) (lf 972852293282758664)) (node (lf 12175328519692063703115) (lf 3457325) (lf 1117002671233892410) (lf 93463857561642)))) (node (node (node (node (lf 9518673074317735018500) (lf 111057922768952) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 7315529805) (lf 3195211) (lf 1080969471202066496)) (node (lf 13892706439) (lf 51133398278219) (lf 9150404794865009737744) (lf 1117024657037197396)) (node (lf 1843361) (lf 1974385) (lf 123158993141788) (lf 122609640243282)) (node (lf 33539064438813) (lf 8658067577) (lf 123158187737132) (lf 76971183144972))) (node (node (node (lf 13355835527) (lf 118754235842620) (lf 13355835527) (lf 13355835527)) (lf 61028331806795) (lf 3277149) (lf 113263120121934)) (node (lf 10256777044238822162438) (lf 51132995575837) (lf 1080943082922999824) (lf 972854491702034444)) (node (lf 57728185999369) (lf 7986667575) (lf 105557411594280) (lf 747672308692598792)) (node (lf 11806492703664705601568) (lf 3162371) (lf 1135039055815114796) (lf 972854492574449676))) (node (node (lf 2885787659) (lf 50033618214931) (lf 3309941) (lf 1135039060915486832)) (node (lf 3959660571) (lf 1827031) (lf 5637505052) (lf 122609640030264)) (node (lf 11142328850567594819598) (lf 8255135803) (lf 112163608428584) (lf 74773770469384)) (node (lf 113263121064070) (lf 3375389) (lf 981884780365381686) (lf 91266713354278))) (node (node (lf 42334217805837) (lf 119311441649815) (lf 109960826683408) (lf 1080977167783460942)) (node (lf 1319063) (lf 1621361843598311464) (lf 105558753935388) (lf 1004418179181199434)) (node (lf 104465886920854) (lf 115457138689183988937637950) (lf 1117010363385823272) (lf 7453232280287582666764)) (node (lf 120410416455883) (lf 3350935) (lf 9298239979323086733370) (lf 93465736773674)))) (node (node (node (node (lf 73733) (lf 7248412728) (lf 73733) (lf 73733)) (lf 6241755149) (lf 3408207) (lf 1117015865776078912)) (node (lf 44531361882121) (lf 121510733439179) (lf 9150449830861283524624) (lf 1135030265761988694)) (node (lf 352291) (lf 13577380161132323209296) (lf 117653516222492) (lf 120953259155548)) (node (lf 68723839311917) (lf 8658034753) (lf 13422460972) (lf 891789699281633292))) (node (node (node (lf 7305658333200028598407) (lf 7248609340) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 999912930287337614) (lf 3309923) (lf 119860189937748)) (node (lf 12282159239) (lf 123709890977997) (lf 1080987065535823888) (lf 1004413778718703654)) (node (lf 90068884532266470469812234) (lf 2039929) (lf 136347495268392) (lf 765686707202113544)) (node (lf 178126521466884) (lf 3285391) (lf 927837186387722286) (lf 765703201487142950))) (node (node (lf 10403029131) (lf 14631485651) (lf 3187075) (lf 123158993207372)) (node (lf 14698111115) (lf 1153045214564909216) (lf 864791188308672540) (lf 14966161464)) (node (lf 12953444497) (lf 2072701) (lf 15034023976) (lf 74772159889416)) (node (lf 14497161414) (lf 3490077) (lf 9298276005921082507318) (lf 91266713714726))) (node (node (lf 112159850864778) (lf 1777753) (lf 819734300642836496) (lf 1080987069696573518)) (node (lf 1269903) (lf 68727060930605) (lf 1135012667535654940) (lf 122609103339594)) (node (lf 35737953558569) (lf 2105567) (lf 136354475212840) (lf 765688906225369100)) (node (lf 113263389532298) (lf 3522881) (lf 123158725656640) (lf 108856349261880)))) (node (node (node (node (lf 4764803079) (lf 118754235842616) (lf 4764803079) (lf 4764803079)) (lf 14765629642) (lf 3162451) (lf 927853686846767180)) (node (lf 9731956877) (lf 9224371956933029609626) (lf 123158725263376) (lf 1135043460572610680)) (node (lf 88859811120682653817520134) (lf 7718199347) (lf 136347495596060) (lf 7248609375)) (node (lf 516155) (lf 17249050849) (lf 138551887888428) (lf 909804097791148044))) (node (node (node (lf 1188972292462395396) (lf 972888577434910794) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 62127843434573) (lf 3309929) (lf 138551887888468)) (node (lf 1777815) (lf 138553499295962) (lf 105557411561500) (lf 122606955462698)) (node (lf 12483649674) (lf 113643749955258445145505848) (lf 123157516566568) (lf 74770549194760)) (node (lf 1630279) (lf 3293449) (lf 1135002771931168814) (lf 91264834273318))) (node (node (lf 13624270987) (lf 6241820755) (lf 3506557) (lf 1008926176989364300)) (node (lf 10478164998020239958042) (lf 1594336947366314018) (lf 864793387331960860) (lf 909835982755938374)) (node (lf 12886327440) (lf 114852675792889672121417788) (lf 1117004865827602472) (lf 74774038937608)) (node (lf 14497161352) (lf 3162407) (lf 9150449853951027707962) (lf 972870983906426922))) (node (node (lf 5301739535) (lf 15101272279) (lf 123154966315024) (lf 1135024762163740756)) (node (lf 1826967) (lf 13429734148749316948012) (lf 119860189937692) (lf 122610311200848)) (node (lf 1531963) (lf 2056415) (lf 1135043453861691432) (lf 891789696731381772)) (node (lf 5436448843) (lf 3227973) (lf 918839882737614912) (lf 118753161871416))))) (node (node (node (node (node (lf 155653) (lf 108858631045176) (lf 155653) (lf 155653)) (lf 51132458688525) (lf 3211591) (lf 963875879145603136)) (node (lf 11745222795) (lf 16711885001) (lf 783705505637187600) (lf 131956428636244)) (node (lf 4362346513) (lf 16175194319) (lf 927853678659469340) (lf 115455701016658)) (node (lf 35738222026797) (lf 1958079) (lf 109963645501484) (lf 76972793724940))) (node (node (node (lf 11208302727) (lf 111057654333500) (lf 11208302727) (lf 11208302727)) (lf 14765629580) (lf 3359067) (lf 1080976074177642572)) (node (lf 5570224147) (lf 51133398229021) (lf 1008919575892967440) (lf 74774039224328)) (node (lf 31338833174537) (lf 8121147495) (lf 1135039055815114780) (lf 7969624018563054534664)) (node (lf 1564855) (lf 17248952545) (lf 131956428636204) (lf 76973062357004))) (node (node (node (lf 13490069641) (lf 990910672257384536) (lf 13490069641) (lf 13490069641)) (lf 12396716465226540220432) (lf 3506545) (lf 136354475868280)) (node (lf 14563942537) (lf 778319) (lf 136347495235612) (lf 14965768248)) (node (lf 1351139265865949196) (lf 17181909208) (lf 918839882200645672) (lf 74772159856648)) (node (lf 113812943986823) (lf 3490065) (lf 109963377279030) (lf 972868784883204134))) (node (node (lf 24740957921293) (lf 103367511432038939215052822) (lf 1135019264605519907) (lf 963883575726997582)) (node (lf 221199) (lf 66528037642281) (lf 1135009369000722460) (lf 122608834904134)) (node (lf 11289920813158002606098) (lf 1056891) (lf 136347495596072) (lf 972852293551194120)) (node (lf 12175256455500821782538) (lf 3359023) (lf 1135017069743407162) (lf 972870983906459690)))) (node (node (node (node (lf 1138823) (lf 118753162035256) (lf 1138823) (lf 1138823)) (lf 5436448781) (lf 3244363) (lf 1116998268757901376)) (node (lf 13892968591) (lf 104575551798932480008470554) (lf 900825488254566416) (lf 1135039055815114836)) (node (lf 15100813457) (lf 62129856946257) (lf 1080976068271767580) (lf 990910671653404760)) (node (lf 68723570860077) (lf 8658067569) (lf 1116998268757737516) (lf 972854491232043020))) (node (node (node (lf 11208417415) (lf 118754504278076) (lf 11208417415) (lf 11208417415)) (lf 100949364644900102929465358) (lf 3318163) (lf 123159128375374)) (node (lf 1237127) (lf 68725718556701) (lf 1116971880478834704) (lf 1004423672578670604)) (node (lf 1400875) (lf 16712130775) (lf 13422133288) (lf 747672308961034248)) (node (lf 11806492703664705568800) (lf 3187075) (lf 1135043453861691436) (lf 990868891083964428))) (node (node (lf 5033271307) (lf 12470512453668972429395) (lf 3252619) (lf 1135043458961997944)) (node (lf 6107144219) (lf 1827023) (lf 15032746012) (lf 118760074313784)) (node (lf 11745452199) (lf 16980599003) (lf 113263120072744) (lf 74774038904840)) (node (lf 117661167575174) (lf 3391773) (lf 1135007169977679926) (lf 91266713518118))) (node (node (lf 81000834017446539126980612) (lf 9076798002144061571222) (lf 918813493921284112) (lf 1117005965339295822)) (node (lf 1319055) (lf 7315742795) (lf 123158187737116) (lf 972888576562495562)) (node (lf 135252682399910) (lf 2105595) (lf 123159932780584) (lf 747674509326467084)) (node (lf 113813212455051) (lf 3375425) (lf 9298276008120105762874) (lf 972870985248866346)))) (node (node (node (node (lf 106501) (lf 972892974139195448) (lf 106501) (lf 106501)) (lf 7315496973) (lf 3178833) (lf 1135030264285593664)) (node (lf 10035172900632860393480) (lf 138003542139091) (lf 918844284810657808) (lf 9298276025712291807322)) (node (lf 417827) (lf 17181843694) (lf 119852807913500) (lf 122610311299164)) (node (lf 68723839311901) (lf 8657969217) (lf 15034023980) (lf 909804095912099852))) (node (node (node (lf 1122313) (lf 108858899759174) (lf 1122313) (lf 1122313)) (lf 1071978770998050958) (lf 3342691) (lf 15034024020)) (node (lf 14429642887) (lf 139103322218715) (lf 1117015862554853392) (lf 1004418176765280294)) (node (lf 102266259726474) (lf 8121032793) (lf 1116988373152940072) (lf 765686707470549000)) (node (lf 21743894532) (lf 3318163) (lf 963865983540953134) (lf 765703203097755686))) (node (node (lf 11476770955) (lf 1753299) (lf 3219847) (lf 1080976068271833164)) (node (lf 14698373275) (lf 876647) (lf 109963377033244) (lf 120959097602108)) (node (lf 16174817455) (lf 8389501021) (lf 136352864600104) (lf 972852292208787464)) (node (lf 13490503816) (lf 3522845) (lf 900825491073138746) (lf 93462515351594))) (node (node (lf 13691363466) (lf 66526426882133) (lf 864770297587630096) (lf 1117015866715603022)) (node (lf 1564827) (lf 62129722466349) (lf 112163608428572) (lf 111057922941002)) (node (lf 66524816023607) (lf 2105535) (lf 138553498501160) (lf 765688907835981836)) (node (lf 119860459298954) (lf 3547567) (lf 1080973874617516096) (lf 111055640952888)))) (node (node (node (node (lf 2617434119) (lf 118754504278072) (lf 2617434119) (lf 2617434119)) (lf 120960038027404) (lf 3195219) (lf 112163608494156)) (node (lf 9731956873) (lf 9224371956382669815962) (lf 1080973871396290576) (lf 945830694914506760)) (node (lf 100617059360903) (lf 8389599317) (lf 138546787287068) (lf 14966161512)) (node (lf 516151) (lf 17249050817) (lf 123158993141804) (lf 945832893065330700))) (node (node (node (lf 1188972292932182022) (lf 111057923014730) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 44535523155985) (lf 3178861) (lf 123159665246294)) (node (lf 14563860617) (lf 138553297944780) (lf 13422100508) (lf 1004418177033715754)) (node (lf 33538124898317) (lf 140754200477912) (lf 864793387331960872) (lf 74770817630216)) (node (lf 1468229559387799623) (lf 3326217) (lf 900825490804703286) (lf 972868784883171366))) (node (node (lf 11476885643) (lf 696403) (lf 3539325) (lf 8855419052257054507084)) (node (lf 85837127663781805736280076) (lf 7047274567) (lf 109963645501468) (lf 1004413780866187334)) (node (lf 16107700398) (lf 140754468946140) (lf 123159127375912) (lf 891787500258377736)) (node (lf 1663051) (lf 3309863) (lf 9298023806540972556346) (lf 93465468141610))) (node (node (lf 9731956875) (lf 14564384969) (lf 1116971880478474256) (lf 123159932780628)) (node (lf 1564815) (lf 13429788191944845393964) (lf 15034023964) (lf 14966128720)) (node (lf 104466155389082) (lf 2056383) (lf 864791188308672556) (lf 909804095509299212)) (node (lf 59928820162635) (lf 3260741) (lf 1008918479602548800) (lf 120952453562424))))) (node (node (node (node (node (lf 286725) (lf 108858899480632) (lf 286725) (lf 286725)) (lf 59928551710733) (lf 3227975) (lf 981890277923520576)) (node (lf 13892706443) (lf 1117015867454570696) (lf 7084369458605781860368) (lf 136354475212884)) (node (lf 1319057) (lf 16175194287) (lf 112155823800348) (lf 122609640210514)) (node (lf 35738222026781) (lf 9445859000902036996286) (lf 109964048203820) (lf 76973062160396))) (node (node (node (lf 13355786375) (lf 6979977276) (lf 13355786375) (lf 13355786375)) (lf 1695823) (lf 3391835) (lf 1117004871196672076)) (node (lf 5570453523) (lf 68725718605853) (lf 963849490866536464) (lf 891789698409218060)) (node (lf 57728185999399) (lf 8121147479) (lf 1135043453861691420) (lf 630578721601978376)) (node (lf 1564847) (lf 17248952513) (lf 136354475212844) (lf 8117540246923703418892))) (node (node (node (lf 109960827576454) (lf 118754504409176) (lf 109960827576454) (lf 109960827576454)) (lf 1513271052884082704) (lf 3539313) (lf 138553499123836)) (node (lf 118757994446984) (lf 1843423) (lf 138546786926620) (lf 122609103093816)) (node (lf 1433647) (lf 8389615707) (lf 123158187737128) (lf 945830694041878536)) (node (lf 117661570236615) (lf 3522833) (lf 1117002670965456950) (lf 990883183661121574))) (node (node (lf 42333143965709) (lf 119311441748167) (lf 131948912214051) (lf 981897974504915022)) (node (lf 86441664369572614215221262) (lf 1621361844068098150) (lf 109964048203804) (lf 108858899685446)) (node (lf 11289920815357025861650) (lf 1056879) (lf 138546787287080) (lf 74774039298056)) (node (lf 12175328513094859710474) (lf 3162419) (lf 981886979388637242) (lf 93465468174378)))) (node (node (node (node (lf 1130630) (lf 120952453726264) (lf 1130630) (lf 1130630)) (lf 59928820162573) (lf 3293515) (lf 1135012667535818816)) (node (lf 7600842263877932630150) (lf 104576584825608357357961242) (lf 864770298930003984) (lf 1135043453861691476)) (node (lf 15101075617) (lf 62129722695761) (lf 1117004865827602460) (lf 118754235899992)) (node (lf 68723570860061) (lf 8658067521) (lf 112163608428588) (lf 990868890009960460))) (node (node (node (lf 13355901063) (lf 120953259130940) (lf 13355901063) (lf 13355901063)) (lf 100949364644900102929432590) (lf 3514795) (lf 1080977173689270350)) (node (lf 1499287) (lf 68725718491165) (lf 1134986279256752144) (lf 122604942589964)) (node (lf 32438747504683) (lf 16712130743) (lf 112155286667304) (lf 7969741112153366380552)) (node (lf 140750441922720) (lf 3219847) (lf 864786791604420654) (lf 76973062553612))) (node (node (lf 5033517067) (lf 12470512453668838203410) (lf 3449251) (lf 1008919579919499340)) (node (lf 6107389979) (lf 1013431976714764448) (lf 131948911886364) (lf 122610042732600)) (node (lf 131403384971407) (lf 16980598971) (lf 13422460968) (lf 891787497708158984)) (node (lf 117661570228358) (lf 3440925) (lf 1117015865104990262) (lf 972868785957175334))) (node (node (lf 112709673787531) (lf 9076798002144061472918) (lf 79170474573840) (lf 1135020364117213262)) (node (lf 1564833) (lf 7315742763) (lf 1080969471201902620) (lf 1004423676739420234)) (node (lf 135252682399894) (lf 2105591) (lf 1117012562409111592) (lf 7969741114352389636108)) (node (lf 120410282221707) (lf 3408193) (lf 918844288031883328) (lf 118753161838642)))) (node (node (node (node (lf 1105927) (lf 990907372917112888) (lf 1105927) (lf 1105927)) (lf 59929625468941) (lf 3211601) (lf 9298239982621621616704)) (node (lf 10035389081661512728588) (lf 121510733373595) (lf 927851484065415184) (lf 1117024664016584816)) (node (lf 30239724216359) (lf 942163) (lf 15033073692) (lf 120953527591004)) (node (lf 68723570745373) (lf 17249050873) (lf 131954818023468) (lf 7969903243938975268876))) (node (node (node (lf 1188959098322862084) (lf 972888576092667978) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1071978770998018190) (lf 3178857) (lf 131954818023508)) (node (lf 14429905047) (lf 139103053766861) (lf 1135030261064368144) (lf 1004423674323501094)) (node (lf 12483674283) (lf 8121032761) (lf 109963377033256) (lf 7305676339897124077576)) (node (lf 21743960068) (lf 3178761) (lf 981880382318870574) (lf 91263492096038))) (node (node (lf 13624254603) (lf 1786067) (lf 3391869) (lf 1008923977966075980)) (node (lf 119859250946186) (lf 942183) (lf 123157516566556) (lf 122610311200828)) (node (lf 16174669969) (lf 8389500989) (lf 138551887888424) (lf 990866690986704904)) (node (lf 118760746303624) (lf 3359007) (lf 1008911882130030650) (lf 891806189405798442))) (node (node (lf 13691388045) (lf 1549304248486510676) (lf 109960826781712) (lf 1135030265225117774)) (node (lf 1237135) (lf 68726792233005) (lf 113263120072732) (lf 122609103372362)) (node (lf 66524279136297) (lf 2056439) (lf 1117024657037197352) (lf 7969759128750899150860)) (node (lf 119860593516682) (lf 3178821) (lf 1117002671636545600) (lf 5369200696)))) (node (node (node (node (lf 4765048839) (lf 7248609336) (lf 4765048839) (lf 4765048839)) (lf 13758972044) (lf 3277139) (lf 963882483865796684)) (node (lf 9731940489) (lf 1810525) (lf 1117002668415320080) (lf 1004418174752014344)) (node (lf 12215238823) (lf 1675407239156744276) (lf 123159932780572) (lf 6124949611188743929864)) (node (lf 516143) (lf 17249018097) (lf 123159127375916) (lf 972854491232206860))) (node (node (node (lf 1188972292932182020) (lf 120953527566416) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 62127843434513) (lf 3244397) (lf 123159933681754)) (node (lf 1319049) (lf 138553499295948) (lf 112155286634524) (lf 1004423674591936554)) (node (lf 59927477723179) (lf 17181909238) (lf 102260219002920) (lf 945830694041829384)) (node (lf 1468220762757849094) (lf 3244301) (lf 7527136373262611120182) (lf 91266444886054))) (node (node (lf 13624369291) (lf 729173) (lf 3359103) (lf 1080987069562355788)) (node (lf 10478164998020038606860) (lf 7047274535) (lf 123157785034780) (lf 1004418178912763974)) (node (lf 16107552912) (lf 17181942010) (lf 1117005965339246632) (lf 8117513223126915891208)) (node (lf 50033081294923) (lf 3162411) (lf 918844287629230138) (lf 93465736577066))) (node (node (lf 9731956871) (lf 16711885015) (lf 109960826814480) (lf 1080983764853276756)) (node (lf 8191210140627507527822) (lf 13429788193594314162220) (lf 131954818023452) (lf 972892974609006674)) (node (lf 137451705688234) (lf 2023663) (lf 123157516566572) (lf 76971183112204)) (node (lf 6241755211) (lf 3293509) (lf 9150503900445091135552) (lf 6979813432))))))
set_option maxRecDepth 524288 in
private def p12826 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd1c148487185020b3a401c10b05a11b360f5823486d3040c1ca81aa86230d6c1b4831088c70f141f8446180ae01d2227c44f008d117e20f83fc88b303dc063445785021156085886a87930ffc1e44453844a087c0f582ba889f008401180fe86d7039c1b54447812e0c441e3c3c7088d1136182823688930c1418a4443838609ba1a1c07b013108461088342812b040404a4441859221d221ec2c110e110d610a8802885f004c0db4133809e04ca0a5c19f029510a616386cc87eb050421e434d85820d320d6c199035904c608981308237044408d4119822204620b3c11502cd0a36160828c85230b04148422d858a08b21f9c3f507e50f1e1fa83c681cf10bc07343d3885e0f4a1f5c42f08510f1621783c487830fac1e043bd87d60ef21f4c3eb07d10f8e22183e28843113c210443388b2115a213c459084d0f6623083d8875711841d5442588c21092208c461082110c62208448885711042154419889a1062206c44d0819108e22a8422882f115420b42db88a60b6a005c4530015106e229841a86d7118c1b543d988be0daa16dc43105b50f5e21a82da879310cc16d40e787b2039a1d5c3d701cd02ae1e480aa80170eac0054883844a07d2147c2c1051d09961618264845f0b14117483f834620fa169c2c705a509b6165826c885b068c2164151834e054211cc2cd047108ce166823284630b341184237859a08da0b6c1a502d905c60d2817082ff068c0bf417d834605f2138c2cb04e109be165826e82d706940b5416f834a05ba0d7c1a1035d0a76164829c85330b2414c429b85920a6a167c2c7059d0b4616382d091030694442444b864206dc1ff844a90f7016409c48798062073a044c089010a003a43bc1a5065e02bc0b7487581a601f407f43d587ea0f52438c0cf06960924147483f869e05fa2b4c2750ad120e60d280af02d506060d18180903300940914165822a0592216c34f03010eee21d842d0775205608380c6901b068408481ae829701e40a541838346060a404c06102750b4e1d282d2876b125427a80650b1d09b6058826c82670bc41da8132900700540dc41338226013c09943ff885a0ffa3f7c0e901e2031a3edc37906da0c523afc25d0ebd1e560d083a9021e06ba366c3a905a10526181819f00f2052221fc20b036910f6025887488730b3416581ce88130ea420443e788a60f9a204c2c7021e0b4a1f2c013036a00dc144c28907f10f6e00981b4879b015c0f843bf88c20f9207ec0ef01fa028a1dcc45907990ece08483b18162031a1d7c05703e50eb61d6820304021e921d6c839042a1e52072c0e5012d0d360668290846b0b340468234868b015c0fa42118422084c3d243438f42085441f4323815e042406342d9820e028a144c45507710126024881a849f006c01d404988121d2400980491012207410081b507ee0fe41d683af07b610c41dc8439049e0a243de82d90686200c16e8323112d0d0e01881db03990c8e08a87ee85b30c5c43d428982220b7c0948019023200e444882e8849f10243a480130092202440e8201036a0fdc1d684310d9a1fbc44281150632225c16e82df100621343de41ff868a0dbc1a14049809207fc1fd83fd07620ecc21f8449077e093c40c828903ea07e4406881d06aa0c3c17c82d906450a2612783bf0812206440e8355101a076c187863b0c6e0e641a6835c849f0efc02481ff07f20ebc20b83f7075a106c21e82890526205418b824f014e1fba21ec04908121d240fa81f703f20864113881d101a1e04049830f04890efe13083be83ff06d40db81f904c2097444381f4809310243a480570f020044024843d036e07fc1dfc8711031012640e83fb07620efc204874900ae1e0403087db1106012443a880c842f0d5410b82fc90eb0044107809300d91026204881c83ff084c0ff888a90e30974440440990ee223421e83fb0762102421f880900c2015c3ed878105de050443c443d836a00543c0805310e110261768877111a2034187840905f20d5c3fd4409809210f421f83ad076210241fd81e903620a2412e887491330b6c21e84530861225e17682da911f0bb417d488985de050417d42ff86ae0bfa43bc877002a223c3c0487791121f6c43b8781013e21b243bc81d10ee050c3fd4877903a08540da83fb076210fc3fd835710ee0bfa444c81d05de1fec09f8357111206d417e889587f6224e226843e9123051c048830b02bd223e04f807090f7095440a43df90f60f7a446c201042a222e40480570f012226105880c910f20641498814910b0cc405b816e9107050440e4881902a21fe149825690fb102443dc45307ed21e617d8877861e203243ac257102921ce006804690e31b3436781b5002a004c3c0874900a221be05f80b901fd21b602a807090d70b1c16943e183fa0f82434c02d0245219e03081f290c301540a6813886c721841ed4235861208d21b0c36106da0d8a1f0c00307c12196166823490c7114c2044403875a100a003c00700020b7c08c486188a610da42fc45307bd2176202840a90b702c407f441f8766107a42cc00105ba070242bc2eb081f0ebc21c4405875e10121f0c2ed03cd0ed60f383e1076a103a42ac45307b5214e16f82ea816b02d400748518166003a427c0ad001d21360188122835706640d5409580ca0252425c203042a202a424c23b0c59) (ReplayFast.packedGroup 6 0x63c30a407f80fe00ca16dc61709de063c2ec42d180a6014407f42cd83aa076c13e81ce859703c40b742c980ee1e920c1c283117104560648182816705bc0b680b30241029e08a80a6858f207410a878085230654266428b80ce1322087c10f05710a2619b87a281c721e40ea4039803600e446240b7816e05c2070c0cd07aa0d6a06fc0df01c60382138c37906e20d7a011c02304e1096e17982f50c5109660188120849f0a2401f424b85be04641b182e884470fa419d4039877600e2110c01300720a241ed421d84320eba089c0130032046408980388397009c0e5400785be0ba421b843b10aa0ffc00381b4842f22140da42018a92065c25d4095820a0252067c0cf052107260a081c883eb040c44341e98216226a0f3c083089907861ce880c8393012c1778130805700ac07f40f3856607ac07982d101d203b414d837910c9070602f829703e904ee02a813a8367041c22088b2822721541db411180aa04e2005c8d5001503ee46481d280170dec1b9835d001603ec1aa83590db103ee38c83570dad002e088800b06e60e0419f81130d5a1c6436883370b5a03ec43086bf027e1b5a07dc6d101f60e040b886b70ba605a4361411386e60e0419f800b036623440e0800b058e044a0e0c6c50d96070414586c683831b4c005838306e61a4435d83150d9204fc18785aa83670b2434a88d10366096c3414113866e1a6a053c0a706360f5a088c00b03c2044408988d10d22070418b81c90d79070634881c9040207020e4c215002a06d41778141042a07220e0c8d10d7a0b1c164825d086a0ff42188353063d044e34881e702261afc46886bd04b210d41fe8431062e0d5418f411380162344177811303d20704381825d062e0f2421a41e780161a440f38201866e1aea0f3c141042a005446881e90e060c5c0f341e984c2085c44a843483cf0bbc08981b507ee0fec16d889305c60bea0f0c01500162344385831704ba112c19b86d283a308a400f41c9858e0b240e4411191aa04420e4c3fb11260d4c17e411985be0064094811883730cdc1fe8431064106ce19b86ca82230444031800b06f60dcc0e888d1002a084c0f081b30dd6096418b81b907ee072416d835d04461bdc1aa846483930b2c16682df05ba1acc43c86dc8367084c00a800b11a20b2c166804d03ce0724130842f08020ef4100824f0dbe21e40d986b483cf084c00a825903d221f40dc41c991a21a7c13081c903721b7c1fb886303ce08a437c41e191a2078437582ed0e15080609586ca83c30444109825900c60b1c10e865283930b2c16681c883a30e041b9833d0222002c0e88337066a1b3a0e8c2c704c21a1a088c6ef02222344381800b07060dcc16582c90e32081c37d8315061e197432c82490ca9070616582cd05be0b7435b88790dc504460318220803f007c17081c080171bf436086af03c2074438e83cd0de60804258824b00161a8c08883f70361044638e83cd0de60804176886303ce08a437280270871002e38e83cd0de6080417682cb059a004c1ed83f710c6079c11486e510f21ae408880190015078636083cd0de60b1c16681e10cd11b0612e81d08d5f0b24163867c842f050410b43cd85960b241e682530e0d0f3616682c90d821abc1e682190e2a09641b9837b06ba1c741aa82c70d111b0634886c10e3a050446a871511a60d5412d85a291ab234c16382c90575234e1bd837306bd1a4616482cd0ce301840fb435386a60aea32bc00d00e107464688706839307440e4442388460fe2258c4b107060dcc18a44b189621a4416382cb059a19c432b823b0df91a4616382cb0d2112c637e81f9058e0b2c16686710d2208fc31e84b1008a1a8c0ea88790d7200641f248d185960b2412941c9804e072244ec38f068e2272453c0310399221645382e8840b03a444241e9809a08140f448cf86fe0c52466c04d05da081c0f348cb842a06d2464c1c7039e009c0ed48a38206228a1f4c3f308a10d1610c834487af059c1f483d6918f0bbc17d421785de085a0f4c28b03d1217601c885987760ba21f0c22907c2217442c48c585ba0ba2461c289036d23060958013007710041de803a8c5b012c03642f185e2079a24dc62d047a126a213c42701b506f616e81bc868b0a4c1a248bf804e073209ac1a3034e015409a434984ce09520cdc19b06920f6245ec6430c5a08fc24d48bb80ce040406e48b9821a0b4a45bc05b00a2087a0d9c019002600ec14481b2853303541a88298916b01f403f800e9167010400748b182160ae61cd82b8812b0254231c463035910a60878428915f043443548ad80aa003a41dc3350672207a101c83b04061eaa33ac4b5047a19d2455c49f0c9208fc31848a98612023411b40e582020f141e980e486b70d1c1ad436b816209ba079c1eb01e50cae054832b06d503ce1b68371053603cc43243d587aa0372221c0b10885229e20783f8914b0a0420442b985720b42451c1ab01ba109e1e983f0812f01ec04b4413884e104a117c1bb045d221e0ca888691430e94168485b8596216a44fc38f113b06ac1ad843307dd226e13d83b085230d2c0ef829090a321440b843c7878e025a14ec3510539099619580a904c91176057816e87ab0f5422e4897804a0482072c0e501b922361d2845691170c1c18a4887871e06aa116c3010459221607980a290eb)) (q (ReplayFast.packedGroup 6 0xe1e005838681ff002c07f457d846a04e22b4c6750cc11526049820d07c914f600d83e48a6f14dc1ed453980f60c0417984468303028c0b140eb83020b2c0b7836d01d5032e08082af019500ae017802a81c30a9c07040e580ce0392277c08b001d0a66029807484370a6410e821a89c301bc05144b9821621c223ac27108bd11ce056853888870aac22142fd81160bf2231c32707b103ae07581ae807b02c401e445f87320c5204cc07b01310d76082835c845b10240b141df83be08b21a6c393013106061bb836f069a0602215c14d02b9109e2b485608847191c27e82a70c7d107e1cb833e840f03341528191040d107612e879c82fb05f40bf80e906da06ba101c1950405106e1f6835c8833109c27744178206033406d441580ca228a209c22905fe21f4466440b8ede050c3e244078352058a1a6c0e9035d08b611684130699032e03380ca880b097442143fd855a142a1a8c46304890d1645f827b05a5045e08b87be8663043425c431985260aea16dc2db063213840ca85ea8633061c19841a7866e211a042c1a7010a017c07f42ff841a00540da41fd83fa1ebc0fe820b0f450bae11e8602858b08f42ae41678632059a160c01505be085a158c47502ea11ca0f5c305039d020e04181ea853b02bc434400986320022145c28b08fd037603081388197032c0c780dc84130e8c406420780d6228a101c38f019a0a9c45141fd841a085442041b9866e1eba0b2c20b02c906c610181fd106e081c3cf4169870a0dd40d381a1062a05720b2c211041a08243d6411b837206c2004c2df02d2049c175843710aa0f9c08d800902c909b613e826c81a7034c0074277856a200a128c0d5049b0d440c0424382160b4a10dc0d5053907ae182886483cb106420341e3873622ba0dfc417081506f60a182fe8007078c00181bd0412098413b81b107ee06fc20d824c837b1c5c10581e504ee105420b870d08060fe40de81b10dc209741a48700837f0fdc1fc8403082e06f40f287170e121b9c10482610e22099c12882c5058606fc10d81eb0cc90796162820b061e090a0dfc2c30ca1000e0f182c50006083400a827708be06d41fb83f90806218c20b81bd0856090c18787090dce1bd4388829304ce0942001c1e30562000c12e845f049a004c20e841f080a0ff40d8820b03f61a9437a81bf00ae003a001c1e305620a7c001820b03f61522001c29f000606f40f282778586097c19a81b1084609da0f2c2c5068a06c41fc84170a79000e16282c1080e100c20c840d07ee090c0da830f000607942a44345858a0d1429ec243061e1c2438883490dcd0d1616282c1082a105c43183f907b606d400181e50afa0d1437483490db50d161a280c30d390ac616286b104160c3c1218415082e100c1fc81bd0362097c12e82b084f309e4204442b858a0b0429e41e38b56078a158c6a90d4e0d2435541e38d42078c389820904c20f6c1fe842b05621c6a0f1c01308be1c1412b82930de207ec1ed83f710c6078c38d45ab8e3616ac12f80c30e1d16ae10581b107ee0ff4431841b0856078c12682b10de21c143898293058a0b0416186330cce19e433e81c3838609e40e9457d84be098438686ff10fe1bb2158c2c1056106fe16282c3002e009c0df86e688bf09740db845f0499152638b86b10dea0d14384424d85820b0c18b824c8a8f014c43742b186aa0ac22a2c05100ae21920f1c2c505820bb40f141bd858a0b0c0de453d809a079229dc3a5089100ee01d81b48a73010440a45378032230201ec27f007914ae2aa804508f914a601280468937126c3114527856a10a2145c0690515091e123846388320fea196c101032e019406e4099820a118c04c403f838622a201ec32d04dd000601f8001007914962c381790b3113be08281aa8043011c0108027046d138e01380468447088c0d640e18202065c03280e089bf042c14184b9874221aa0c4c18909710d4e25d8549031e14f2198c1890a490b861a982e0816f0cc405b4023804e008a1e4c3c90c8911062b084410c1112c6184830502b910be21784df096217fa26fc17302f21722258c1770b7d10ee21d846588ca05dc0bc85bc88cb171c0b985f6875b0eb4226c20b08991186230820b042a1dfa230c813041a1e1a17cc2f9112a06c2109c21304121dfa1e4c3c90c69086610c8460889b08340fd879a88870a9433e43d587aa11060b981790b9d10ee2a1855502ea14da21cc739024e1ca221ac727024e1c7a218c52b0a6605d4294442f8ab615140ba853887d30fa43b381270e610fa609581250fa507f610781fd0f2d0f5e3a087b702521ffa1eac61302ee170a178c5470a7605d42b9404f809e0bc215bc17902ee15f2089c1290225035e15b80d6879b0c5c18c873e879309d431e437b830e0dea1b1c3630c450eee2aa85690a9d0ede40887bb02521d121cec7bd103604a43a4434186e20dfc1a04383909e031a127c3db0026093a1c0c38109ce161c0c585d487030e040c881870b090e06264818509b90dee06588a286e71e94414813d0fd50d8e424864286bb0e540d6435986e20dfc19f40f781d603dc051435386a606240ca84de86a717a40c38522867b0d1c06682a7051d0c861908189032a138a190c527030e17b218fc23d0ce50c6e13e844285970b2c0c042fd838a00ca171c81f042a1e12170c4ed0bae) (q (ReplayFast.packedGroup 6 0x5bc3ac81250f9105be09581270e59059e1cf8341062904e615b858d02e61602097c281117104361cf821c81fb0a142ca40f78b4e0c742d040f58eb21f2409287fe818b03d414d409d8a8a0e0a003c007072d006e32d86530546142a008c27307620eea003c29904090016109880f041a1e0a000c01b013e055c008825902b204443ed85ed02fe0004002818509c90016000801b013e055c08887db002205fc2f6825902b20c2c048818501ed000600d809f02ae04443ed801102fe17b412c8159061602440008185000a001c094812b0f6d001e3e4809d104d00163ac872d024e1d02000c0910402001400083bd080203f406280070f8503f6413800784160f6a002c7530eb21cb439a82df0416085c1748007000a10dc09783e702ce1cf207bc75b10661f2c062c2df0bd102861ba8385062900be01780b1039d006e00d820501fa004408380a3001601f4007409d803213ca041c36f119d00e6006813880370044022809d0142072c45f844901060d140588375073203fc0d9805f09b500460ac8039062a004404f80c500360754138848d1045006e008809f018a00e418a815703ce0564185809103aa03dc1bf8359003503de138848d0eb5031601c831502ae004404f837906fe056418581d504e2031407b813f0e9e0cfc16540f7822212343f040c58616055c0ac81e700720c54008809f04e20dfc19f81be802300e418a815902ae060c00881d503a203143c987e9027a208a062c37f067e05ba008c18300720c540ac8157061603dc1bf81d503a2004419f82710c2a123431e878880230754102838506fe0044090833f0052043429e401183a2004407b837f02e20314304401181ee05040a187e706fe02440b88011018b0d6421d40118bd61ec400880c483a3037443d821f075a028c08686228307060c0ab8039062a0dfc0ac830b03a2104c19f852a83a3225c1bf80dd06b207420c1c18302ae00e418a837f02b20d641f0418383f6060c0fd815700720c541bf8159061608a4309809105ba083c12342dd8a5617e2114c8b9013a0c541c2815706a107ee0fd8039043b0d6418a41fb82ae056401c831506160dfc0fd852b0bf208740a085dc843b1dcc16e87dc83f703741aa40b384e20c5201cc1e702b2055c185836f073e0e94114809f05de00e43ae8835100e04ac0ea855280730874048801b83aa006c0fd80b30876047c01c87c083f721041f281f903f60ebc41e421d83aa08743a642ef8452027c1cf839906da0dbc0ac81570616044417782f9059707540488549059617543f980af0c29152621d811f100a1ee400980c485f31cdc09f874e85df0c2c0ab815903ce0dbc1cc839f0452027c0dfc111012206fc30b82ee807304a401c42ef83aa08743ec813f0fed0876059843a837f06fc0ea848c837f02443a9873505de082c0df875105f208743ab40c582520312114c15702b20dbc1cf830b0452180c07b81d502de1854403416f81ee07540b7843b0e9a1e1c409801b0a91180e44b81d101ba14ac209c1930f0d074604883ad0826201c409880b03a21f02114c15702b20dbc1cf83a5045203dc0ea860301ba14f430a877b0c7b05043eb453d8c0603740ea80f70a7a18543044617803613ca29ec0dd03aa03dc048861502821ccc230853c8c2b05bc21d460383aa087c1d686228453055c0ac839f06de08a41f0c89708261dec0a187f284530c2c0ab8159073e0e941b78603045203741f086138a5618263b985dd827e1de2295c897082705b42ee43e182ae037418583a50c0605040a187e705bb0b7417f83f9081e0b9c19b8192845302441d68413112e1824114876b0efa0cdc093852a84530f840e882288c130244123c24705fd104e44b84130ee207443cc44138286104c412460386aa03742ff45dd808a10ea1aac21f075a011431141f783ee0a5c11242298ed608a40f243518272017405e424584ba1d820f2c20b06a210fa0dfc229048a06fc02741d183a208a40f242f984c20d5417c44f384160f9226dc2bb110506162ee818509b6063427945ff8bfe050c09f87748bff1e2c0a087e28bf31f643bf8141102517ae399874d02821c82272c7cb0eb604a441941938326050c09e87de832720040a087d4830b06140c984e48bbb06440cb818b0bb917562f585f9031a17522f6c39906bd17ae0c981850bc917a642c800086770e4419d45d98a8a01d22ebc2d100e9174e00581cc884f109c2b9446b820211ea19cc3371081069e41d81a685270a4c3384319857e0c6410f4335866a0cdc19c882a8073004c01c441f80d601a423543978176030407f428985121dfa19ac7ff066a1fea004c337001109ae0ea826b03b50dde1cb8377083d173e0298070872f0e5c1af448d8b9e123427345cf8326064428145c98b92064c0c8851c8b93183c0cb84ea84370154404821b03ed080610081910326131a0f2c1e5048912360cb85f8818b006416f885c817b02f406280fe8913122424f817509190a6e1be829a862f017c02d85aa85db0bb418b8899111d029e17680a68b8f034400745c3817202fc03941a5834a02bc07f45bf820e020407f407385a201ca044c08902a100b60a680dc805300b401480fe8b7b08ec2cf425b80ba03fa015c25b0c4a0bdc325400b801600aa042c00b0109151e005854685a3002c168444f8016113a2d5c00b10dd) (ReplayFast.packedGroup 6 0x6c62e882650d2505760ae84f50c3a0a8c310415d82ba18cc15284f882bb0a8415584fa8037057400d408b8466022c090418f841a0a6c252823b0965021e04384ee8317123c257819508dd05c6130817080370a3400d417184be10120aec01b05420aac28f4159837e194a092c567031e14fa077c8a9109a0232056c0ad05f500ee0c581970bc9002e086800a8033004c00c803a8017002c0d881e1001502860b8817902e61362044c4d502ea1402005c089024a2234077852d01420224092888d01de0004005813d0aaa155c2a582f7037104960a0800b0112028415f808302ca031e0b6842e8017031c005888d0349002e05080c70016020c0b682f10111002e08483a702aa1124005855281df050441c8464818f020c0b680a101120fa409b8141015e050c0b7409387fa198a044c14101420004185815b0112024c092800501dd024e0508001061607e40148092811305040ad80a1011200a40ac80c70b39049601482be811305040ad8029060e02840ae8088813b027429640ef8a5e049407741cf82d20e5a0d8c3990251028605080010b9e01c40088051072d069e2c585a702ea15fa0d2c5550aae0c742a7405980b2096a0c4c0bb05a201c209ec13d07690606246820e827b107c1454139873e04a60008266824b088425f806508f10466264818f0b0903be0778784815b22540da4093815a024c23d4113887204ac09287b48127044c077809305821caa077c721002603bc3b441138e96024c3c240ef85be085c3c240ed87be0bfa056c3b710221eec160877e8017087c005805f030d002e0ea80a1000202b4005826b031203fa063c3d7013e050c09b40ad862a075400581ea805700ac2ac409f8e9a1f04094881e80fb0a642fe402b858a11ea008c07d002202b40b18331015a03b43f7801102160694015809f015f04e4218409f80fa02b40ed8163005600440f182130b0e027c3ff402b83fe00aa056c4090021027623b8065097900ae008810b01da1e54015818100fb090c008402b80221e543f780ef021603b407f80ad034a07a41008383013a02bc000807d03c610ec01540af8486058a04ec10b05a6115c1b88545018e0762015c0110f2a076c246802b100100be0ad8029874a222a008c1ff023203b4008802f0052058c2588815053a02bc42682368053004408481af06e20ecc0178029013a14c4213813c805f004408c8029005e058c23988150162031c0ec8552818f21e40e7829c805f00a408480c7005e154a008c11901da0804123801101de03b43f78109076606bc0638371015a076c00780610ba608e2008c201023200a40eb81a702c610ac0ad8091020e051c008852d022607420d3c201005204241918011055214b402485550362069a0ebc201023203b40eb824785b2058a0ebc109018e00be01781d6840321b402a8107070504660b382008227046408942018282000401482670732076c2988201066a15520a0c3a7101903e618280010a8a01c203ec10700f903be07780f9018d048e08e815a81db03b422c406d856211f2014c1ff02d21fbc0a082470052058c03681db0b2a1fbc0b48141048e00a4091865702b605340ed843b0325091e0ed87ef1072165421d83d7091a10b41c0414182120c8c06388690766076c1e4814080fb01f41c1415985c604dc0ac821502521f02110c06b00d211a20d8c13d0232102c12382b7028e14dc06e81b083a31d2416387bd00320882089c8470eca1eac3e8853700d2044a08cc24708160adc0e8811907ba0ffc17a83da856f1c940a18754848f1ea40a1882a828305041ce415186e202220a0c15102821cba046c3090119054609381250ec5050609581250f9d04f60a881410fda04f44164141828605043f241518eee1eac09f878c811b02340a84137848e10d409581250ee103ae0a682a902b603ac09b42a9829a047a14ec15b02c602040a84037802600da123c7850e4204a43b44193832618243c3421d85e60e34070421187460e7c0b1415d843e089410e8808825f04bc16d821105ca091c2ed818f0c31056e0ae815a842304bc16d82e5064105960b282108537090418f429985d61242149c699096e08fc33b42918d0e1a141728560851b110c28b426782b6222c0b1415d80020572125c5c90b4616240ca84ca848f0c8427841cf8962073a114c0cd0519087612882ba842714b42cc82e50b2d083e04f8586841b1284327823f0cbd081610f8293044907ee28682e50a1d07de028854680fb01f427041f185860caa0f3c101083106460c8841483a304a412541cb8552148a0dfc0b50a2d062645b808e830f07dc10f4183897a155c0ca854282e313c40bb84d282b308543a6412f825e0d4c0ca81870a8104be2638189097502d615582af0d1100ce05a8267006500a614e8107005216fc09040b3860e047a026c05f03e100060ac8001025e22e402682810b0d013609780b30002013409788b90502027a097c00102b2162c23a804d000204ba0abc34f0bd904be14885a881670e94059409f8b360654264404d809a0004296804d000204bc298404d821a00040ac804d027201b6041845c809b01340ab8001061620043fb87410026082c21f83fb1126231c4478170809b0114086800102b2149404f800102ae02443fb8779041a005417f8401078201b4316804d02e31f5406e87f482df)))) (q (q (ReplayFast.packedGroup 6 0xcc0798235061218cc0f681c5001d00ce003866700660acc25c40798cfe0acc25c8636809f0fbc21983f107d60f4c1f684df000e000c0668347054e21d419e832d03ba08d4107838b009e119c305866b03320654115835b07b20c94176404f854e08fc3008195082d0106458800708de12bc03c84a900fe2294247818b009e010203fc0070931010600384af008211ba03cc00709560acc07984b9006501060038040809f0a9c027401d9162001c00e846f095e12ac06282270066229425c848f03160a7c15981f50952013e1f883d3082d007626f88b1000607e407688a50972115c14f82b30712013c00e851b0a3213ac268851d0a2a08fc0828303068e14440e18513064e13041ec817908350076027845706de0e2426f800302020074307868d0b761a3c341823f00f206b40ba845d0b9901e633781c30cf60c9c0668191060601e408083f107da0fac07383bf07b205241a581330452159c13182e500fd0076080804f08ae0db41b7838909be000c00e867f0c0e16dc340823f03ea01e4181866707da070c1df867902920c9c096819b0bce11742e580a9022a0eaa00ec04f08ae0e24066801d0c1606540f3404f8332067c2d7401d847e0d1c080845706de0e2426f8003003a16e42d985af038606540fa889d0b6a0fb41868462803b0d1c066810100f20c0c00e819508ba18042e081c3033a181200ec0cd003a079c306401d819a040400e83cb01b500761818079068e0efc21283ab07b205240a58875051e0c9c194804f003a029420680aa81db22c4003863b09f218dc01980f301b318cc10e8592818b22c400384a3095e03cc2548347018a129c0e18498818b001c25584850606067c45884af09be12b41c5846f00060c9c1ec83ed09322294020c1f5091d005e109801700ca0274062804081af0a940ef40d185aa0b9a062c2e50939028e11b80010145030602d808703e502de0b485c2815b0e6c13b4093848208f4317406f81260562028c16900de01c402885cf02d216ac00840a784c2097440b40a38b3a120411e859e8137001c0b040858462053c11940818282057a03fc39302f2088a03ec39f111500ae2b4807d02f200aa039c007018202ec039407581da0722037c0c1000e0622031c00702bd011e003804680bb0c3c0564045899a0114267888d09910116022830b00a7001c0b14045899a22942644041893e019428040378c4a125411f861a806718ac11f8498803704040f840098a0217dc32082030c99001e0b4800703fe006c05c80090102041c020800f010a07dc2d5815301a201141c08007043e0eb419a86268013006c05c8045000e000445a88b3036607fc01985ab00a6095c44b805f00ba087c08c82bd02e2153c31c85c502ee153c2d88009022e1712019c89702d500c611c882a8037001c0084017897a140417284fe801306e42a7400781860244051809b0036015409a88ad000e005c0fc800904fe09f413d80eb006602dc0888153087601d431a40098146026c00d8135000e22b405d805501d601fc0188283050a08240ad81c70afa1b341bb82190846060400440318176028c00d81350136041c45680eb00fe005c003809100620a0415c81a50222071c3ca816b0d9a06042328253006d00c605d80a3003604d404d88ad01d601fc00381f9002e024414382fd022205ac0a9813b069205ec10d8031041a0f94395874b0e861d1c39d82df014d00c61f287670e9a09141e6811a8037028c00d827b0502041c05d824702d20ae401881f905a20a0c048800f00fe1e5400b815b0302047421d83e50e8100c612d879502b500263fe87f10f8e0024417401b8146026c083809101ae0a1413e801b0342054c0f081d504aa096405d800705a2003c0fc817d1072005c018806300de168403a83e906ae160c0bb85ac80eb0f940ec406f80de044c09f83e880df0f94399813f0e99018e06c810280630244018816f006f063401b403181b2158200dc0a301ae09f4142806304e6041c000809103aa06ec00d81f900de003c018829d0232005c41c837904aa05fc03a8185025e02bc1f2874a80eb000409280f502de0634148401b8176175c03a837503460df402b835f057e031400d82e10da9049641c8091028a0a7c092824f03c505160008125031a069c0a284ed09ae05d4290414581be0f3c1e883b908420f8c1f781b1028a07d41798610831b09743fc41258122110401b4103824a1302018c031001d03662b9831d0ae9035e06b82090146026c0b4806300020e5c1bb80c901b1035e143888101ae054c0f0817d023e00ec0008553047203d206bc1690146026c0838397019202ec168800700c6000406b80d9830217cc27e810301b20ee41f781f506d21a6206bc361107e035a051c107116a028a08cc00103c209c414e40378e8200dc00988c28077046401d8503031a137208cc1190b3508e611c8552809b0a5c026425b914e02340e3424782d2175a11cc64505ca190a11bc59d0b7a1692068c0d1116508862ff8372842f075412c800a841f19b4256823f0d1507c61c681f083d7049c0f540078186001a0f8c23f0a7106760ce81f0841b0f5417841c5838a06fa100c1e102c5053e0a7887a83d70cdc42941e384c21d7a0ecc25d0e8d075e0bc8177090d0746080824100ce111a045c23504b2022a0dfc087046d06e631b82e50c71) (ReplayFast.packedGroup 6 0x177c21e862080670fac1e2803309ee13ec06784dc80670414027806706f61782018c6290c4e0c7430e401f803e1e54321401f81ce17d200cc8330ffe209c003820b0032036c3c8801f0616020c17f83fb112622243f3808101d601f40aa8003018e010c054821e803f209c00c80db0f22001c01984e3006220843e482ff07ee100c00f8227117a1e540b14033904e006406d8791000e00cc0e9802700c6051c03a87e702c6042405d803e8067030c00cc8270ffe00cc3f380eb0eb2082c3e4816f003100ce413820b0eb20f6c20083c1000e0fd4028879080470a140b340018002012c2ca400182820004010c10d00050006035819300c200040258047007200cc03e8083040a008c024400180960004010804080c30004271404180820112025c0c3048500861828020808b01ac0a0815b0026012c10a84610672012c009807d00020112025c013002a051c18581b507ee0fec42f889300c203ac02581c9037a1f8a025c061002600540da83f9081e0fdc42f88130672004c07587eb009601e40a3830b05ce0b54110813080c3004c00a8079036a0fe42078061102607ac3e640618026005403c81b507f6224c1fc840f07ee217c014807d010605540a380010616072404b80c7043e01840f587b280c3018403f80af00da01940508068812f06f43fb4079802607f4420830b019a0fec44981bd104d01a623d80650985004e144809700d201e40ff801301861c8a04bc77f0f4603fc093876d1032001c22e80bf06de020c0d7816280f30a243bf87a300d203640ff8359083a09843d0809900f1013e03380968013014c001c0090006056c01485f2801310ec004804f00d60882027c0eb010605b2004c5250a59000e0018645000605e42a94003800e0454089800902f2155c25e818303ea0fc41e980030a960abc03380de80070c740014009820a193405a8501071e06ac1f883d30012189c00182ad009e105c320404f800e013c07988aa801319341c78105016a06ac1f883d30a020abc03380cb117600242f180c9049904561cd8007100622c415a8113022a189c120823d0c9211243184115872605e42a584bd0aa2081c296411388ee05e424f40ff81fe1e8a042c00701090446454811e80930f241438048821f0a1403440ff8efe04ac3914097847a025a044c48900ce022427340fb86020e4418940e58d0a039430580e7800e101a072c8a50c6d024e049803681af187432980d7114a17ea06bc0070352194c446816281ab039c2bc80d701aa01a206bc4df0ae1035618e8562816b17dc0ca850081630abc072406f816201ba03fc091001d01de03f80fa80d700040284045808a120c035847080d31554299857301aa02d429a81550aee054c23e80770af601a42ad84c508520874088406980ee035405a853502aa07e40a9847d0aee090429980690af60bcc16440778ae60354293857301aa043c2ad80b50a6a05542bb815308fa090403b853305ea131403585650ade035c2af8257038603fc3ce40d784820c0403d80d706ca074205ac0b50ae62244446857682230acc2b740d581aa014a07fc2490ad503562b9888d0aa902d6003847c816302d40e58158815302a40074059810e003c02c886480bf22dc02cc05f00b100ee00388bc8063001c294401782821e541048017006204240d7836f0f2a082405840178022001c1048141021206bc1b7879503c200ec042800710e601c406a84230576138c1b583c90f4e005c42240b1879202c407f826e816f001c05b40d9866e0362022c06700d20112083c007031d01b603681d708fa124c0b9848a8157087c1d6803c810302040ad4099800e0842048c00d0246214201ec107007a1424048811301220ccc25f81fb0a1a026401e8509064e0cec22883f3015602641ae8110822709d42834099813202ae27480ab0a15026604c8090807b13d4285827900790446003846c81570ea422b84f4807b024401e84e881230244287403d8a1600f404cc179097d00f60f48035000e11b401e8505038613d2048c4df0a1500f6082807b012202641a1834d06ce0f0c2878411045e00f2048c227012202ac083c50b111a13d2081c109035e0dbc22e881881ff001c27183b081eb0cfc197811e81db02fc01f40e7800e080205dc0b90176004206dc00700a101e612a825704d20a5403c40d9836e112c1fc82d710ad033600a88ca818b223402940bd800e090c11640ab88da141411f850c815305a418b407382d201ca052c169017902160b4844e80ff05a442d407982d20e1a02cc16901fd013e1d282b3100501061b18001093500fe0b48059001d00ce45480dd01090076003813c8007001c458810b09be000c450829f05661e5400e80330c1e1a3c25786830726013a019c01d0f2a042c00188a105660a7c4468007093217c4319838f019a06442c9401d8006223427c40038006229427c842905660104458863b01b218da001c041003a137c45880330a361464275851d071608fc08284f90a2212e401f80f3053e144c28a8327000606b40bc84c0800714741a384eb0332000c1f683d9061a092c44f4033808222c4019860f0d1a0e5411f863b0cde12e4079829f0d06013e06681910b4500ce027803303ea182a019c041009e07d4019821d0b1100ce027804100f208fc01980f303ea181a027c041003a07e40278079047e)) (q (ReplayFast.packedGroup 5 0x6e25e800f0a9a155c00d8066804309041c682af032e02c4222845b06210046008801f8072000c00380430206042405d81af01da054200ec01705e6005200bc0030f2a191a000c00100750056000801e80270004072400f80020352006c00100f1002e00081068013000434b400580021a62001c053000311d4000800502aa085c0018001002a01ac00480e901e2017a004c00500060004035821f02aa005408480430012029403b4005805e000c0358001044a087c15d81ef000a076c021800e800b000c0358001044a0c64041826d0186000400a806e800300e4009800b01660004002845f0019004e0098001000a2204024401382820082006c6470c8a0c7431a400182720554000839f01ea002a002c3a50f2a04a2001c1410026012c0358005001a02ac0408003002a0114011802b00fe0e4c01a804f0c9e01ec04a80a280270044001800b002a09f4071400d808a0014035844c80070014006808b00060102006c03900150016002800d008a004c2c78063047a1642009c00d008a2234051400d8026001400e800d01520434022806b001604840aa8016803b00140f94017805200ac0c94005802a00e4005803d000a020c0ad8091115222040e6401390ce037400a8039029a002a004c05b00d90016440800310ee0a1c00b4003817a001402880bd00e60a0c01281e9001214ec3ca83ad0102035c00180610c3e189c01883930065002605e80730f2a002400e80128013017401b4005817a0a0c00287950011000e3ca8002800b02f40398283004a07a400280d7004e094c0568629063a189a013c0bd00e6001405380d6804b042c04280c308aa02e40858371004a06fc0138058804b0e841d4839b06de02dc025810b006e0b3c009804d057a034c0438025109605b404440878736034c01381d309be00c2040c5ef018a17f2037c0e3001500de01b801e807703bc01d405d846a026a01ec84d0221005622483a50732005407c8452802b11241d28399060a0afc2ec8305038a11241d2839902ca00f403783a706de0c6c113801505c2171c12880d7010e073c1298170802b0594022830b0f1e20c400a81b503ca00641fc80650ffa0174207833701a1017e10f805f030d01460e080c1039d00de049803704760142003c0070101022600380888127001c049402b800e00aa01bc007006d023e003809c80ff001c2b4407d800e195a03cc007052501d6003846a80e3001c038406d800e023a034c0070969019e003847680c7001c23f4061800e1252028c007092d013e00384a0808f001c23d403f800e12da01cc0c3002e001c0008162806704140d683f107d602b40ab815d0066) (q (ReplayFast.packedGroup 3 0x12006c02505ca007c140800703c200fc0328101002a003433b801d004d005600080c3011a005400c4027801a03ec33b4025850207842ba402185e6001c0238065004208740f885590ada1b342ae401f85020a142908517063a0784291401d80f60f1a00bc07d0016005c11a801f0599005e02b8070802b000400d8143026e0154038400b8006078400f801d0036154c0338015002e0e3400e800b097a03842a8802101e6152a00dc00107d2027a005c08f0035000601180db0002087c07580db00020884045800a8003036c0118007003e00b4012836f044211740004025901a000a011c7950005000642681d50001) (ReplayFast.packedGroup 2 0x8c001800b00020042001c011000607842d480fd01ed00060018281000a000414280088003030c007800d000a007c14080070186004c0328017000204da009c06906ee00fa007c10f000b007c14080050026003c03a802080270014061800d063a004a006c2f300350016140800d03c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12826 : (runProg 6 (evenMask 217) (s12826,get4 s12826 0) p12826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h34 h36 h48 h58 h74 h76 h82 h84 h86 h88 h104 h106 h118 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u58 (R u49 (R u34 Z2549 34) 49) 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84) u86 86)
  have u114 := (R (R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84) u86 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have good : Claims4 f s12826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7641 u92 92) u94 94) u118 118),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u34 Z1930 34),Z3641,(R Z5725 u106 106)⟩,⟨(R u79 Z334 79),(R u76 Z2286 76),(R (R Z4795 u48 48) u86 86),(R Z5845 u106 106)⟩,⟨(R u15 Z760 15),(R u63 Z2814 63),(R (R Z5155 u36 36) u78 78),Z6659⟩,⟨(R (R Z1496 u89 89) u94 94),(R u127 Z3258 127),(R Z5350 u86 86),(R Z6977 u92 92)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7702 u94 94) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1974 u104 104) u118 118),Z3719,(R Z5756 u36 36)⟩,⟨(R u88 Z396 88),Z2353,(R Z4872 u48 48),(R Z6019 u116 116)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R u58 (R (R Z2989 u26 26) u50 50) 58),(R (R Z5188 u48 48) u78 78),(R Z6719 u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R u127 Z3296 127),(R (R (R Z5399 u48 48) u86 86) u106 106),(R Z7018 u104 104)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z7830 u104 104) u116 116) u118 118),(R u76 Z172 76),(R u76 Z172 76)⟩,Z2046,Z3823,(R Z5781 u36 36)⟩,⟨(R u76 (R u74 Z604 74) 76),(R u63 (R u15 Z2417 15) 63),(R (R (R Z5066 u78 78) u84 84) u106 106),(R Z6340 u116 116)⟩,⟨Z1086,(R (R Z3120 u92 92) u122 122),(R Z5257 u84 84),(R (R Z6818 u92 92) u94 94)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3380,(R Z5601 u106 106),(R (R Z7341 u92 92) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R u58 (R u34 Z2153 34) 58),Z3881,(R Z5812 u48 48)⟩,⟨(R Z697 u10 10),(R u49 Z2610 49),(R Z5135 u78 78),Z6587⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z5294 u48 48) u84 84) u106 106),(R Z6872 u118 118)⟩,⟨Z1886,Z3524,(R Z5664 u36 36),(R Z7435 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z7662 u92 92),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u34 Z1935 34),Z3661,(R (R Z5734 u48 48) u106 106)⟩,⟨(R u79 Z343 79),Z2295,(R Z4828 u36 36),(R (R Z5849 u48 48) u106 106)⟩,⟨(R u79 (R u76 Z790 76) 79),(R u127 Z2852 127),(R Z5159 u78 78),(R Z6667 u118 118)⟩,⟨Z1504,Z3264,(R (R Z5366 u86 86) u106 106),(R Z6983 u94 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1978,Z3739,(R Z5760 u36 36)⟩,⟨(R u15 Z531 15),Z2365,(R Z4884 u106 106),Z6079⟩,⟨Z980,(R u63 Z3025 63),(R (R Z5195 u84 84) u86 86),Z6764⟩,⟨Z1606,(R u127 Z3300 127),(R (R Z5414 u48 48) u86 86),(R Z7028 u116 116)⟩⟩,⟨⟨Z194,Z2084,Z3847,(R Z5786 u36 36)⟩,⟨Z618,(R u127 (R u79 Z2443 79) 127),(R (R (R Z5078 u36 36) u78 78) u86 86),(R (R Z6468 u92 92) u104 104)⟩,⟨(R Z1153 u24 24),(R u63 Z3128 63),(R Z5267 u84 84),(R Z6824 u92 92)⟩,⟨(R Z1813 u97 97),Z3425,Z5623,(R (R Z7350 u94 94) u116 116)⟩⟩,⟨⟨Z263,Z2218,(R (R Z4751 u78 78) u84 84),(R (R Z5819 u48 48) u106 106)⟩,⟨(R u79 Z742 79),(R (R Z2670 u36 36) u50 50),(R Z5139 u78 78),Z6607⟩,⟨Z1343,(R u63 Z3238 63),(R (R Z5299 u48 48) u84 84),(R Z6920 u92 92)⟩,⟨(R Z1896 u33 33),Z3561,(R Z5704 u48 48),(R Z7459 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u34 Z1941 34),Z3680,(R Z5747 u48 48)⟩,⟨Z353,Z2319,(R Z4855 u48 48),(R Z5857 u48 48)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2883 u24 24),(R (R Z5165 u78 78) u106 106),(R Z6683 u118 118)⟩,⟨Z1514,(R u63 Z3269 63),(R (R Z5374 u36 36) u86 86),(R (R Z6989 u94 94) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7728 u94 94) u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z2024 u104 104),Z3765,(R Z5766 u36 36)⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z2369 u48 48),(R Z4890 u48 48),(R Z6095 u118 118)⟩,⟨Z1046,(R u127 Z3063 127),(R (R (R Z5204 u48 48) u84 84) u86 86),(R Z6777 u118 118)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u50 50),Z3322,(R (R Z5466 u36 36) u106 106),(R Z7295 u92 92)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z2130 u97 97) u106 106) u121 121),Z3864,(R Z5796 u106 106)⟩,⟨(R u79 Z658 79),(R Z2504 u104 104),(R (R Z5095 u78 78) u106 106),(R Z6480 u92 92)⟩,⟨Z1181,(R u127 Z3166 127),(R (R Z5272 u36 36) u84 84),(R Z6831 u94 94)⟩,⟨Z1853,Z3455,(R Z5649 u48 48),(R Z7390 u118 118)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),Z2241,(R Z4766 u78 78),(R Z5824 u48 48)⟩,⟨(R u79 Z747 79),(R u49 Z2719 49),(R Z5146 u78 78),(R Z6619 u116 116)⟩,⟨(R Z1392 u92 92),(R u127 Z3250 127),(R (R Z5307 u48 48) u84 84),(R Z6929 u116 116)⟩,⟨(R Z1919 u97 97),Z3618,(R (R Z5710 u36 36) u106 106),(R (R Z7584 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7678 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1959,Z3691,Z5752⟩,⟨(R Z378 u24 24),Z2344,(R (R Z4861 u36 36) u106 106),(R Z5870 u48 48)⟩,⟨Z940,(R u58 (R u49 Z2921 49) 58),(R (R Z5175 u78 78) u106 106),(R Z6696 u118 118)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3292 127),(R (R Z5380 u36 36) u86 86),(R Z7013 u116 116)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z7801 u104 104) u118 118),(R Z164 u36 36),(R Z164 u36 36)⟩,Z2029,Z3794,(R (R Z5772 u36 36) u106 106)⟩,⟨(R u76 (R u74 Z593 74) 76),Z2388,(R (R Z5061 u78 78) u84 84),(R Z6284 u116 116)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R u58 Z3087 58),(R Z5238 u84 84),(R Z6790 u116 116)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),Z3352,(R Z5492 u106 106),(R Z7334 u92 92)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z2141 34),Z3875,Z5804⟩,⟨(R Z692 u10 10),(R u49 Z2518 49),(R Z5125 u78 78),(R (R Z6528 u94 94) u118 118)⟩,⟨(R u88 Z1228 88),(R u58 Z3196 58),(R (R Z5281 u48 48) u84 84),(R (R Z6836 u94 94) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),Z3465,Z5660,(R (R Z7427 u92 92) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z2273,(R Z4775 u84 84),(R Z5838 u106 106)⟩,⟨(R u79 Z752 79),(R Z2774 u50 50),(R (R (R Z5150 u36 36) u78 78) u106 106),(R Z6632 u104 104)⟩,⟨Z1412,(R u127 Z3254 127),(R Z5311 u84 84),(R (R Z6971 u92 92) u94 94)⟩,⟨Z1924,Z3633,(R Z5716 u36 36),(R (R Z7637 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7655 u92 92),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u34 Z1931 34),Z3642,(R Z5728 u48 48)⟩,⟨(R u79 Z335 79),(R u76 Z2287 76),(R Z4797 u86 86),(R Z5846 u106 106)⟩,⟨(R u15 Z761 15),(R u63 Z2815 63),(R (R Z5156 u36 36) u78 78),Z6660⟩,⟨(R Z1497 u94 94),(R u127 Z3260 127),(R Z5351 u86 86),(R Z6978 u92 92)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7703 u94 94) u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1975 u98 98) u118 118),Z3726,(R (R Z5757 u36 36) u48 48)⟩,⟨(R Z401 u104 104),Z2355,(R Z4876 u106 106),(R Z6020 u116 116)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R u58 (R (R Z2990 u26 26) u50 50) 58),(R (R Z5189 u48 48) u78 78),(R Z6724 u104 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u127 Z3297 127),(R (R Z5402 u86 86) u106 106),(R (R Z7019 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z7833,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z2051 u36 36) u48 48),Z3830,(R (R Z5783 u36 36) u48 48)⟩,⟨(R u76 (R u74 Z606 74) 76),(R u63 (R u15 Z2420 15) 63),(R (R (R Z5069 u48 48) u78 78) u84 84),(R Z6436 u89 89)⟩,⟨Z1096,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z5258 u36 36) u84 84),(R Z6821 u92 92)⟩,⟨Z1796,Z3392,(R Z5604 u48 48),(R (R Z7346 u94 94) u104 104)⟩⟩,⟨⟨Z247,Z2193,Z3885,(R Z5813 u48 48)⟩,⟨(R u15 Z726 15),Z2652,(R Z5136 u78 78),Z6588⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R Z5295 u84 84) u106 106),(R Z6875 u116 116)⟩,⟨(R Z1892 u33 33),Z3531,(R Z5670 u36 36),(R (R Z7437 u94 94) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z7665 u92 92) u118 118),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,(R u34 Z1936 34),Z3663,(R Z5735 u106 106)⟩,⟨(R u79 Z344 79),Z2300,Z4836,(R Z5850 u106 106)⟩,⟨(R u79 (R u76 Z791 76) 79),Z2859,(R (R Z5161 u48 48) u78 78),(R Z6668 u118 118)⟩,⟨Z1508,(R u63 Z3265 63),(R (R Z5369 u48 48) u86 86),(R (R Z6985 u94 94) u104 104)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7724 u94 94) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1980,Z3746,(R (R Z5761 u36 36) u106 106)⟩,⟨(R Z536 u12 12),Z2366,(R Z4886 u106 106),Z6083⟩,⟨Z990,(R u63 Z3037 63),(R (R Z5197 u84 84) u86 86),(R Z6767 u92 92)⟩,⟨(R Z1630 u24 24),Z3317,(R Z5416 u86 86),(R Z7029 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z2096,Z3848,(R Z5787 u36 36)⟩,⟨(R u15 Z621 15),(R u127 (R u79 Z2446 79) 127),(R (R (R Z5081 u78 78) u86 86) u106 106),(R Z6472 u92 92)⟩,⟨(R Z1154 u24 24),(R u63 Z3140 63),(R (R Z5268 u36 36) u84 84),(R (R Z6826 u92 92) u116 116)⟩,⟨(R (R Z1814 u97 97) u115 115),Z3451,(R Z5633 u106 106),(R (R Z7351 u94 94) u118 118)⟩⟩,⟨⟨Z267,Z2224,(R (R Z4758 u36 36) u78 78),(R Z5820 u106 106)⟩,⟨(R u79 Z743 79),(R (R Z2671 u36 36) u50 50),(R (R Z5141 u78 78) u106 106),Z6608⟩,⟨(R (R Z1388 u89 89) u92 92),(R u63 Z3247 63),(R Z5301 u84 84),Z6924⟩,⟨Z1899,Z3613,Z5706,(R (R Z7472 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,(R u34 Z1942 34),Z3682,(R Z5748 u48 48)⟩,⟨Z366,Z2326,Z4857,(R Z5859 u48 48)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z2884 u24 24),(R (R Z5172 u78 78) u106 106),(R Z6691 u116 116)⟩,⟨Z1515,(R u63 Z3271 63),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z7007 u118 118)⟩⟩,⟨⟨⟨Z139,(R (R (R Z7730 u94 94) u116 116) u118 118),Z139,Z139⟩,(R Z2025 u104 104),Z3773,(R (R Z5769 u36 36) u106 106)⟩,⟨(R u79 Z555 79),Z2376,(R Z4898 u48 48),Z6264⟩,⟨Z1048,Z3071,(R (R Z5206 u84 84) u86 86),(R Z6781 u92 92)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),Z3324,(R Z5481 u106 106),(R Z7300 u104 104)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z2131 u73 73) u97 97) u106 106),Z3866,(R (R Z5798 u48 48) u106 106)⟩,⟨(R u79 Z659 79),(R Z2505 u104 104),(R Z5116 u78 78),(R (R Z6488 u92 92) u118 118)⟩,⟨(R u88 Z1216 88),Z3177,(R (R (R Z5273 u36 36) u48 48) u84 84),(R (R Z6832 u94 94) u104 104)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z3456,Z5652,(R (R Z7395 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),Z2242,(R Z4771 u84 84),(R Z5832 u48 48)⟩,⟨(R u79 Z748 79),Z2768,(R Z5147 u78 78),(R Z6620 u116 116)⟩,⟨Z1399,(R u127 Z3251 127),(R (R Z5308 u48 48) u84 84),(R Z6934 u92 92)⟩,⟨(R (R Z1920 u97 97) u117 117),Z3619,(R (R Z5713 u36 36) u48 48),(R (R Z7634 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7679 u92 92) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1971 u98 98) u104 104) u118 118),Z3697,(R Z5753 u36 36)⟩,⟨(R u88 Z382 88),Z2345,(R (R Z4864 u36 36) u48 48),(R Z5871 u48 48)⟩,⟨Z941,(R u49 Z2932 49),(R (R Z5176 u78 78) u106 106),(R (R Z6703 u116 116) u118 118)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3293 127),(R (R Z5381 u36 36) u86 86),(R Z7014 u118 118)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z7810 u118 118),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z2033,Z3799,(R (R Z5773 u36 36) u106 106)⟩,⟨(R u76 (R u74 Z595 74) 76),(R (R Z2397 u78 78) u106 106),(R (R Z5062 u78 78) u84 84),(R Z6304 u92 92)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z3096,(R (R Z5243 u48 48) u84 84),(R (R Z6806 u89 89) u92 92)⟩,⟨Z1765,Z3357,(R Z5493 u106 106),(R (R Z7336 u92 92) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),(R u58 Z2142 58),Z3878,(R Z5807 u48 48)⟩,⟨(R Z694 u10 10),(R (R u49 (R Z2524 u33 33) 49) u50 50),(R Z5127 u78 78),Z6571⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z3201,(R Z5283 u84 84),(R (R Z6837 u94 94) u118 118)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z3498,Z5661,(R Z7429 u92 92)⟩⟩,⟨⟨(R u15 Z309 15),(R u76 Z2275 76),(R (R Z4780 u48 48) u84 84),(R Z5842 u106 106)⟩,⟨(R u79 Z753 79),(R Z2776 u50 50),(R (R Z5152 u36 36) u78 78),(R Z6640 u104 104)⟩,⟨Z1447,(R u127 Z3255 127),(R Z5312 u84 84),(R Z6973 u92 92)⟩,⟨(R u34 Z1925 34),Z3635,(R Z5718 u106 106),(R (R Z7638 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7657 u92 92) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1933,Z3644,(R Z5732 u106 106)⟩,⟨(R u79 Z340 79),(R u76 Z2288 76),(R Z4806 u106 106),(R (R Z5847 u48 48) u106 106)⟩,⟨(R u15 Z766 15),(R u127 Z2840 127),(R Z5157 u78 78),(R Z6663 u116 116)⟩,⟨Z1502,(R u127 Z3261 127),(R (R Z5353 u36 36) u86 86),(R (R Z6979 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7709 u94 94) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1976 u98 98) u104 104) u118 118),Z3733,(R Z5758 u36 36)⟩,⟨(R u1 Z421 1),Z2357,(R Z4879 u48 48),(R Z6023 u118 118)⟩,⟨Z978,(R u63 Z3023 63),(R Z5191 u78 78),Z6726⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u127 Z3298 127),(R (R Z5412 u48 48) u86 86),(R (R Z7020 u104 104) u118 118)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z7843 u116 116),(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z2053 u36 36),Z3831,(R (R Z5784 u36 36) u48 48)⟩,⟨(R u76 Z609 76),(R u63 (R u15 Z2421 15) 63),(R (R Z5071 u78 78) u84 84),(R (R Z6452 u92 92) u94 94)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z5259 u84 84),(R (R Z6822 u92 92) u104 104)⟩,⟨Z1798,Z3397,(R (R Z5610 u36 36) u106 106),(R Z7348 u94 94)⟩⟩,⟨⟨Z261,Z2214,Z4617,(R Z5817 u106 106)⟩,⟨(R u15 Z732 15),Z2665,(R Z5137 u78 78),(R Z6592 u116 116)⟩,⟨(R Z1259 u26 26),(R u63 Z3232 63),(R (R Z5296 u84 84) u106 106),(R Z6876 u118 118)⟩,⟨(R Z1893 u33 33),Z3536,(R Z5671 u36 36),(R Z7439 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7668 u92 92) u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u34 Z1937 34),Z3665,(R Z5736 u106 106)⟩,⟨(R u79 Z346 79),Z2317,(R Z4849 u36 36),(R Z5851 u106 106)⟩,⟨(R u79 Z793 79),Z2862,(R Z5162 u78 78),Z6675⟩,⟨Z1509,(R u63 Z3266 63),(R Z5371 u86 86),(R Z6987 u94 94)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7725 u94 94) u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,Z2001,Z3756,(R (R Z5764 u36 36) u48 48)⟩,⟨(R u79 (R u76 Z543 76) 79),Z2367,(R Z4887 u106 106),Z6088⟩,⟨Z1023,(R u127 Z3050 127),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z6768 u94 94)⟩,⟨(R Z1631 u24 24),Z3318,(R Z5417 u86 86),(R Z7032 u118 118)⟩⟩,⟨⟨(R u1 Z201 1),(R Z2104 u33 33),Z3854,(R Z5788 u36 36)⟩,⟨(R u15 Z622 15),(R u127 (R u79 Z2447 79) 127),(R (R (R Z5084 u48 48) u78 78) u86 86),(R Z6474 u92 92)⟩,⟨(R u88 Z1156 88),(R u127 Z3153 127),(R (R Z5269 u36 36) u84 84),(R (R Z6827 u92 92) u118 118)⟩,⟨(R (R Z1815 u97 97) u115 115),Z3452,(R Z5637 u106 106),(R (R Z7381 u104 104) u118 118)⟩⟩,⟨⟨Z270,Z2238,(R Z4759 u78 78),(R Z5821 u106 106)⟩,⟨(R u79 Z744 79),(R u49 Z2706 49),(R (R Z5144 u48 48) u78 78),Z6611⟩,⟨(R (R Z1389 u89 89) u92 92),(R u127 Z3248 127),(R (R Z5303 u48 48) u84 84),(R Z6925 u104 104)⟩,⟨Z1901,Z3614,Z5707,(R Z7481 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z7673 u92 92),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u34 Z1943 34),Z3689,(R Z5749 u48 48)⟩,⟨(R Z374 u24 24),Z2327,(R Z4859 u36 36),Z5868⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z5173 u78 78) u106 106),(R Z6692 u116 116)⟩,⟨Z1516,(R u63 Z3273 63),(R (R (R Z5378 u36 36) u48 48) u86 86),(R Z7009 u104 104)⟩⟩,⟨⟨⟨Z141,(R (R Z7794 u116 116) u118 118),Z141,Z141⟩,(R Z2027 u104 104),Z3774,(R (R (R Z5770 u36 36) u48 48) u106 106)⟩,⟨(R u79 Z556 79),Z2377,(R Z4899 u48 48),Z6272⟩,⟨(R (R Z1070 u81 81) u86 86),(R u58 Z3085 58),(R Z5220 u84 84),(R Z6782 u94 94)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u50 50),Z3326,(R Z5488 u106 106),(R Z7304 u116 116)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),Z3868,(R Z5799 u106 106)⟩,⟨(R u79 Z660 79),(R u49 Z2514 49),(R (R Z5117 u36 36) u78 78),(R Z6518 u94 94)⟩,⟨(R u88 Z1217 88),(R u58 Z3194 58),(R (R Z5275 u36 36) u84 84),(R Z6834 u94 94)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z3458,(R Z5653 u36 36),(R (R Z7423 u92 92) u94 94)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z2245,(R Z4773 u84 84),(R Z5833 u48 48)⟩,⟨(R u79 Z749 79),Z2769,(R (R Z5148 u36 36) u78 78),(R Z6623 u118 118)⟩,⟨Z1401,(R u127 Z3252 127),(R (R Z5309 u48 48) u84 84),(R Z6939 u104 104)⟩,⟨(R (R Z1922 u97 97) u117 117),Z3620,(R Z5714 u36 36),(R (R Z7635 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z7680 u92 92) u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1972 u98 98) u104 104),Z3699,(R (R Z5754 u36 36) u106 106)⟩,⟨(R u88 Z385 88),Z2347,(R Z4865 u36 36),Z6007⟩,⟨Z960,(R u58 Z2977 58),(R (R Z5177 u78 78) u106 106),(R (R Z6704 u116 116) u118 118)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3294 127),(R (R Z5386 u48 48) u86 86),(R Z7016 u104 104)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z7815 u116 116) u118 118),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,Z2034,Z3810,(R (R Z5775 u36 36) u48 48)⟩,⟨(R u76 Z600 76),(R (R Z2399 u78 78) u106 106),(R (R (R Z5063 u36 36) u78 78) u84 84),Z6328⟩,⟨Z1084,(R (R Z3118 u116 116) u122 122),(R Z5247 u84 84),(R (R Z6807 u89 89) u94 94)⟩,⟨(R (R Z1786 u33 33) u36 36),Z3359,(R Z5598 u36 36),(R Z7338 u92 92)⟩⟩,⟨⟨(R u65 Z237 65),(R u58 (R u34 Z2144 34) 58),Z3879,Z5808⟩,⟨Z695,(R u49 Z2597 49),(R (R Z5128 u36 36) u78 78),Z6572⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z3224 u118 118) u122 122),(R (R Z5288 u48 48) u84 84),(R Z6854 u118 118)⟩,⟨Z1871,Z3505,Z5662,(R (R Z7431 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R u76 Z2277 76),(R Z4782 u84 84),(R (R Z5843 u48 48) u106 106)⟩,⟨(R u79 Z754 79),(R Z2778 u50 50),(R (R (R Z5153 u36 36) u48 48) u78 78),(R (R Z6644 u104 104) u116 116)⟩,⟨(R (R Z1494 u89 89) u94 94),(R u127 Z3256 127),(R Z5341 u86 86),(R Z6974 u92 92)⟩,⟨Z1927,Z3637,(R Z5721 u48 48),(R (R Z7639 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7658 u92 92) u118 118),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1934,Z3645,(R Z5733 u106 106)⟩,⟨(R u79 Z341 79),(R Z2289 u106 106),Z4827,(R (R Z5848 u48 48) u106 106)⟩,⟨(R u79 (R u76 Z789 76) 79),(R u127 Z2841 127),(R (R Z5158 u78 78) u106 106),(R Z6664 u116 116)⟩,⟨Z1503,(R u127 Z3263 127),(R (R Z5363 u36 36) u86 86),(R (R Z6980 u92 92) u118 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1977,Z3735,(R Z5759 u36 36)⟩,⟨(R u1 Z426 1),Z2358,(R Z4883 u106 106),Z6067⟩,⟨Z979,(R u63 Z3024 63),(R Z5192 u78 78),(R Z6728 u116 116)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u127 Z3299 127),(R (R Z5413 u48 48) u86 86),Z7027⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z7846 u116 116) u118 118),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z2056 u36 36) u48 48),Z3832,(R (R Z5785 u36 36) u48 48)⟩,⟨(R (R u76 Z616 76) u92 92),(R u127 (R u79 Z2437 79) 127),(R (R Z5072 u78 78) u84 84),(R Z6464 u92 92)⟩,⟨Z1129,(R u63 Z3127 63),(R (R Z5264 u48 48) u84 84),(R Z6823 u92 92)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3399,(R Z5615 u36 36),(R Z7349 u94 94)⟩⟩,⟨⟨Z262,Z2217,(R Z4661 u106 106),(R Z5818 u106 106)⟩,⟨(R u15 Z741 15),(R (R Z2668 u36 36) u50 50),(R (R Z5138 u36 36) u78 78),(R Z6595 u118 118)⟩,⟨(R Z1260 u26 26),(R u63 Z3234 63),(R (R Z5297 u84 84) u106 106),(R (R Z6881 u116 116) u118 118)⟩,⟨(R Z1894 u33 33),Z3553,(R Z5688 u106 106),(R (R Z7441 u94 94) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R Z7669 u92 92) u104 104),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,Z1940,Z3668,(R Z5737 u106 106)⟩,⟨Z349,Z2318,(R Z4852 u106 106),(R Z5852 u106 106)⟩,⟨(R u79 Z794 79),Z2871,(R Z5163 u78 78),(R Z6679 u116 116)⟩,⟨Z1510,(R u63 Z3268 63),(R (R Z5373 u36 36) u86 86),(R Z6988 u94 94)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7727 u94 94) u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,Z2002,Z3763,(R Z5765 u36 36)⟩,⟨(R u79 (R u76 Z544 76) 79),Z2368,(R Z4888 u106 106),(R Z6092 u116 116)⟩,⟨Z1025,(R u127 Z3051 127),(R (R Z5199 u84 84) u86 86),Z6774⟩,⟨(R (R Z1655 u92 92) u94 94),Z3320,(R Z5457 u106 106),(R (R Z7034 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z2108 u33 33),Z3861,(R Z5792 u48 48)⟩,⟨(R u15 Z634 15),(R Z2502 u104 104),(R (R Z5085 u78 78) u86 86),(R Z6476 u92 92)⟩,⟨Z1171,(R u127 Z3154 127),(R (R (R Z5270 u36 36) u84 84) u106 106),(R Z6830 u94 94)⟩,⟨(R (R Z1817 u97 97) u115 115),Z3454,(R Z5648 u48 48),(R Z7389 u116 116)⟩⟩,⟨⟨Z277,Z2240,(R (R Z4761 u78 78) u106 106),(R Z5822 u106 106)⟩,⟨(R u79 Z745 79),(R u49 Z2707 49),(R Z5145 u78 78),Z6616⟩,⟨(R (R Z1390 u89 89) u92 92),(R u127 Z3249 127),(R Z5305 u84 84),Z6927⟩,⟨Z1906,Z3615,(R Z5708 u36 36),(R (R Z7573 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z7674 u92 92),Z88,Z88⟩,Z1944,Z3690,Z5751⟩,⟨(R Z377 u24 24),Z2330,(R Z4860 u36 36),(R Z5869 u48 48)⟩,⟨Z922,(R u58 (R u49 Z2920 49) 58),(R (R (R Z5174 u48 48) u78 78) u106 106),(R Z6695 u118 118)⟩,⟨Z1520,(R u127 Z3291 127),(R (R Z5379 u36 36) u86 86),Z7011⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z7798 u104 104),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z2028 u104 104),Z3793,(R (R Z5771 u36 36) u106 106)⟩,⟨(R u79 Z557 79),Z2382,(R Z4900 u48 48),Z6280⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R u58 Z3086 58),(R (R Z5237 u36 36) u84 84),Z6784⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u50 50),Z3351,(R Z5489 u106 106),(R (R Z7332 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),Z3874,(R Z5803 u48 48)⟩,⟨(R (R Z669 u73 73) u78 78),(R u49 Z2515 49),(R (R Z5123 u48 48) u78 78),(R Z6520 u94 94)⟩,⟨(R u88 Z1218 88),(R u58 Z3195 58),(R (R Z5276 u36 36) u84 84),(R Z6835 u94 94)⟩,⟨(R (R Z1868 u98 98) u116 116),Z3460,(R Z5659 u48 48),(R Z7425 u92 92)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),(R (R Z2263 u36 36) u48 48),(R (R Z4774 u36 36) u84 84),(R Z5834 u48 48)⟩,⟨(R u79 Z751 79),Z2773,(R (R Z5149 u36 36) u78 78),(R Z6624 u118 118)⟩,⟨Z1403,(R u127 Z3253 127),(R Z5310 u84 84),Z6941⟩,⟨(R (R Z1923 u97 97) u117 117),Z3632,(R Z5715 u36 36),(R (R (R Z7636 u92 92) u94 94) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R (R Z7685 u92 92) u116 116) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1973 u98 98) u104 104) u118 118),Z3703,(R Z5755 u36 36)⟩,⟨(R u88 Z391 88),Z2348,(R Z4866 u36 36),Z6008⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R u58 (R Z2986 u50 50) 58),(R (R Z5183 u48 48) u78 78),Z6715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 Z3295 127),(R (R Z5393 u48 48) u86 86),(R Z7017 u104 104)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z7828 u104 104) u118 118),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,Z2040,Z3813,(R (R Z5779 u36 36) u48 48)⟩,⟨(R u76 (R u74 Z602 74) 76),(R (R Z2400 u78 78) u106 106),(R (R Z5064 u78 78) u84 84),Z6336⟩,⟨Z1085,(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z5251 u84 84) u106 106),(R Z6812 u89 89)⟩,⟨(R (R Z1787 u33 33) u36 36),Z3375,Z5599,(R (R Z7340 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R u58 (R u34 Z2150 34) 58),Z3880,(R Z5811 u48 48)⟩,⟨(R Z696 u10 10),(R u49 Z2598 49),(R (R Z5134 u48 48) u78 78),Z6580⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z5290 u84 84),Z6870⟩,⟨Z1873,Z3517,(R Z5663 u36 36),(R (R Z7432 u92 92) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),(R u76 Z2278 76),(R (R Z4789 u36 36) u86 86),(R Z5844 u106 106)⟩,⟨(R u79 Z757 79),(R Z2779 u50 50),(R (R Z5154 u36 36) u78 78),Z6655⟩,⟨(R (R Z1495 u89 89) u94 94),(R u127 Z3257 127),(R (R Z5348 u48 48) u86 86),(R (R Z6975 u92 92) u104 104)⟩,⟨(R u34 Z1929 34),Z3639,Z5723,(R (R (R Z7640 u92 92) u94 94) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12826 ok12826)
