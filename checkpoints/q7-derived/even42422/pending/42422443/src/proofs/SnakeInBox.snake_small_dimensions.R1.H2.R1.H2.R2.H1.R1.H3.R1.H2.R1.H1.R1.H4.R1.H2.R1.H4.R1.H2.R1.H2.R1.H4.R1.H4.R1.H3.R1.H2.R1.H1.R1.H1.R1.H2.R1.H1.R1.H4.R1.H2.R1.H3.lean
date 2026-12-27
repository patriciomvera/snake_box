import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s21474 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 819744752848519196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1117012562409111576) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 1099000917779185732) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662547) (lf 9003074060844199149628) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 1135014320695902262) (lf 42333143965709) (lf 42333143965709)) (node (lf 30240126951443) (lf 1116988373152989230) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995624981) (lf 6936714439023520940044) (lf 51132995624981) (lf 51132995624981)) (lf 139104127525053)) (node (node (lf 116558702747780) (lf 138551552344176) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279119913) (lf 9150593972437638709312) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555817045) (lf 7674647256766074994708) (lf 53332555817045) (lf 53332555817045)) (lf 3244337)) (node (node (lf 1826971) (lf 819740897712504856) (lf 1826971) (lf 1826971)) (node (lf 516143) (lf 1004410478975811604) (lf 516143) (lf 516143)) (node (lf 1941733) (lf 8707809048879858073636) (lf 1941733) (lf 1941733)) (lf 3383707))) (node (node (node (lf 1089541) (lf 878307491728326696) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1134992876326256668) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 6051162634893771505672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664461525) (lf 8707809069770579001418) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301985295) (lf 1008913531800387648) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 1135002771931398190) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470204565) (lf 6789203536828359393292) (lf 134704470204565) (lf 134704470204565)) (lf 2056383)) (node (node (lf 3959660571) (lf 6420169578360718196752) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 119854284357708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 9002893894868871446548) (lf 68725718491165) (lf 68725718491165)) (lf 3522875)) (node (node (lf 10805813393) (lf 864786790262095896) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 1004418176631062564) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7305757423382114566186) (lf 16040911015) (lf 16040911015)) (lf 819744752043212816))) (node (node (node (lf 13221798021) (lf 963865988708352046) (lf 13221798021) (lf 13221798021)) (node (lf 7315169293) (lf 7084333443002902364200) (lf 7315169293) (lf 7315169293)) (node (lf 5436465169) (lf 7305649318299359805448) (lf 5436465169) (lf 5436465169)) (lf 8121131065)) (node (node (lf 114909770817673) (lf 1008919577168183374) (lf 114909770817673) (lf 114909770817673)) (node (lf 93091568025198314593337364) (lf 7516815412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272597) (lf 8117450174931155845132) (lf 6510272597) (lf 6510272597)) (lf 8657838145)) (node (node (lf 85837127663781805736280084) (lf 7084333429808762830864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575931) (lf 1004392885984198664) (lf 4362575931) (lf 4362575931)) (node (lf 794719) (lf 6789203550022498926628) (lf 794719) (lf 794719)) (lf 3391835)) (node (node (lf 88255274414891845003001860) (lf 864791188308672536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 1099000915765919782) (lf 6912860231) (lf 6912860231)) (node (lf 16040943787) (lf 8707691962986127622194) (lf 16040943787) (lf 16040943787)) (lf 1116999919636250640))) (node (node (node (lf 756683911430455428) (lf 116561319460916) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 925743) (lf 864783494948585512) (lf 925743) (lf 925743)) (node (lf 123159329751184) (lf 9002857859474782650376) (lf 123159329751184) (lf 123159329751184)) (lf 16846315707)) (node (node (lf 12013756563) (lf 1117010368419266646) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 864791191529979958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991329) (lf 6789140490831622602772) (lf 991329) (lf 991329)) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 8265006115321614434320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107765) (lf 860278797688422412) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 7453331372673524531236) (lf 1876131) (lf 1876131)) (lf 3506545)) (node (node (lf 8486285992611741450374) (lf 117653516156952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1062972119954849848) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8707746009480191049784) (lf 1957999) (lf 1957999)) (lf 116561319460888)))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 11342749833) (lf 138546787516440) (lf 11342749833) (lf 11342749833)) (node (lf 44535388872717) (lf 1004417079669555274) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 8117477227315245695044) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 1008908582051905594) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 864786791067549742) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704818709) (lf 7674584201973245181964) (lf 5704818709) (lf 5704818709)) (lf 1056891)) (node (node (lf 5838921751) (lf 756683904919994384) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 981897974504865868) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294605) (lf 7674674278363839266836) (lf 51133398294605) (lf 51133398294605)) (lf 3375413)) (node (node (lf 1564815) (lf 85769423388696) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 1004423673115541524) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 8707628905994274553894) (lf 16443613413) (lf 16443613413)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 92369916395560) (lf 2483200005) (lf 2483200005)) (node (lf 892971) (lf 927827290380402716) (lf 892971) (lf 892971)) (node (lf 8781650092566125297862) (lf 8707493781512778776584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135041812513980628) (lf 9003074072938827055186) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892722831) (lf 1135012670153392192) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 100063074762804) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 7231952416195958210572) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1958111)) (node (node (lf 10537361547) (lf 6420223621556246741008) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 1135030259721961548) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 9003074038853966594068) (lf 139103053766869) (lf 139103053766869)) (lf 3506497)) (node (node (lf 15100813457) (lf 95665028186136) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 1099000915631702052) (lf 1663171) (lf 1663171)) (node (lf 16711999657) (lf 8707746001783609655338) (lf 16711999657) (lf 16711999657)) (lf 878307490117713936))) (node (node (node (lf 11208302727) (lf 1008913530592428078) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 783718701655769128) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 6567788562548890320904) (lf 6510223437) (lf 6510223437)) (lf 17249018101)) (node (node (lf 936836693155233928) (lf 1117005970372755534) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855654) (lf 1117005965339246644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794711) (lf 9002902897670079692812) (lf 794711) (lf 794711)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 819734300642934800) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 1004406080123928584) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 7453286336677250744356) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 1368103) (lf 954865381221548056) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1004403883919212594) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444023324234301610) (lf 9002893911361545863218) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 95668450738200))) (node (node (node (lf 92368641532038) (lf 10939662388) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583686673) (lf 927833889731887144) (lf 7583686673) (lf 7583686673)) (node (lf 120410953392339) (lf 7674737322161552801800) (lf 120410953392339) (lf 120410953392339)) (lf 68727329235005)) (node (node (lf 29139004497941) (lf 119859854573658) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813353) (lf 1116992771199991862) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 9002749779680795328532) (lf 51133398278219) (lf 51133398278219)) (lf 3490079)) (node (node (lf 270351) (lf 927820693310636048) (lf 270351) (lf 270351)) (node (lf 139101174472891) (lf 1004413776973873164) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 7305793448880598712356) (lf 1892515) (lf 1892515)) (lf 3375481)) (node (node (lf 2751782949) (lf 136347495530520) (lf 2751782949) (lf 2751782949)) (node (lf 1053962173398212802) (lf 1004413780195098684) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 8707854095871248138296) (lf 16040943791) (lf 16040943791)) (lf 123156241842200)))) (node (node (node (node (lf 1335431) (lf 89620667564060) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 783712100559470620) (lf 3959808043) (lf 3959808043)) (node (lf 59929625468997) (lf 1062972121565462608) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528305913909) (lf 9002956971651933814852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85771571798154) (lf 1116999922454822970) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089971177395601554) (lf 9150449847353957941294) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 6567788564747913576460) (lf 64327135043605) (lf 64327135043605)) (lf 2105595)) (node (node (lf 14429642887) (lf 837748699420622864) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897448) (lf 963886874261880908) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398229021) (lf 7453331363877431509012) (lf 51133398229021) (lf 51133398229021)) (lf 3424567)) (node (node (lf 2214830097) (lf 864783491727163416) (lf 2214830097) (lf 2214830097)) (node (lf 106115557171361) (lf 1004393987374891044) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547813) (lf 8707745999584586399782) (lf 16443547813) (lf 16443547813)) (lf 734172510832263184))) (node (node (node (lf 10000343173) (lf 95668450787374) (lf 10000343173) (lf 10000343173)) (node (lf 7315218445) (lf 1008892084881031196) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 6789068426640514777096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986667575)) (node (node (lf 1187857) (lf 117660831105100) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 105558217064500) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151127) (lf 7231970430594467725324) (lf 5839151127) (lf 5839151127)) (lf 8658067577)) (node (node (lf 14698111123) (lf 7822176171160722800656) (lf 14698111123) (lf 14698111123)) (node (lf 138001260044443) (lf 8265123246295321624660) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890928797) (lf 6789167521225479897124) (lf 123709890928797) (lf 123709890928797)) (lf 3359055)) (node (node (lf 417827) (lf 105557411659800) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 860290894061338662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15436906664) (lf 8707800044979138199594) (lf 15436906664) (lf 15436906664)) (lf 954870333050617872))) (node (node (node (lf 11208417415) (lf 1116999921649516590) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 1116985074618105896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096337) (lf 7674611221371986198536) (lf 7584096337) (lf 7584096337)) (lf 2056315)) (node (node (lf 5570207763) (lf 1008922877850550356) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1117012562409111604) (lf 101717107957927) (lf 101717107957927)) (node (lf 712729) (lf 9002920912068589207564) (lf 712729) (lf 712729)) (lf 3285391)) (node (node (lf 103914654638229) (lf 1116971880478572560) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 1004411577682149384) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 9002812838871671652388) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473761)) (node (node (lf 88859811084653856798556166) (lf 927847081589604376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581701) (lf 1004418177570586674) (lf 581701) (lf 581701)) (node (lf 7584194637) (lf 9002956961756329164850) (lf 7584194637) (lf 7584194637)) (lf 107214597963800))) (node (node (node (lf 11476770955) (lf 878307492667850806) (lf 11476770955) (lf 11476770955)) (node (lf 532497) (lf 981877085260431400) (lf 532497) (lf 532497)) (node (lf 8929188018558074372242) (lf 6567707499954620760076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 114852675792886373586534460)) (node (node (lf 83418980840614172431630340) (lf 123158389456992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 8265069192104676802624) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 6789167512429386874900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260709)) (node (node (lf 1319067) (lf 954842293356625936) (lf 1319067) (lf 1319067)) (node (lf 138551351550138) (lf 1099000914021089292) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990851) (lf 8707745998485074772004) (lf 1990851) (lf 1990851)) (lf 3219847)) (node (node (lf 31338833174537) (lf 1117005965339246616) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 1062972120223285308) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 8707746011679214305340) (lf 7584194641) (lf 7584194641)) (lf 136350381572120)))) (node (node (node (node (lf 1597579) (lf 783718705078321192) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 864776894657495068) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1062972122370768988) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 8707800060372300988486) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 954870336271843392) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 954858786031042606) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 7231889365801174908940) (lf 134704470319253) (lf 134704470319253)) (lf 2105535)) (node (node (lf 1677893641) (lf 1008885487810838544) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 1008923970718318668) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 9002857866071852417044) (lf 68725987057741) (lf 68725987057741)) (lf 3391803)) (node (node (lf 4362346521) (lf 1116985074618007576) (lf 4362346521) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 1004406082002976804) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023655) (lf 6936804527508742930474) (lf 2023655) (lf 2023655)) (lf 783715955024183312))) (node (node (node (lf 11074117765) (lf 878307492130979886) (lf 11074117765) (lf 11074117765)) (node (lf 499725) (lf 8043744272225569259548) (lf 499725) (lf 499725)) (node (lf 62127843434573) (lf 6567779555349635563528) (lf 62127843434573) (lf 62127843434573)) (lf 16712130743)) (node (node (lf 114908697059465) (lf 136352529055820) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299813) (lf 1116998268757737524) (lf 64325524299813) (lf 64325524299813)) (node (lf 999917328870719638) (lf 8707709956493916209164) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034801)) (node (node (lf 1286173) (lf 9297915697060171284496) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 9150593984532266614870) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 7674611236765148987428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3539279)) (node (node (lf 1466531) (lf 123151745187864) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 945860936248999974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 7231952437086679138354) (lf 16040960235) (lf 16040960235)) (lf 1008913528579162128))) (node (node (node (lf 22541666230281) (lf 102265520603188) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 7600923341861002149928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097870) (lf 6936804508817045258248) (lf 15034097870) (lf 15034097870)) (lf 16980599027)) (node (node (lf 12013707411) (lf 981902379597906006) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 138546787516468) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 8707854071681992327180) (lf 6510256153) (lf 6510256153)) (lf 3375389)) (node (node (lf 121506572181645) (lf 837748703044780048) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 1004423672310235144) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 8707691955289546227748) (lf 1892581) (lf 1892581)) (lf 3309923)) (node (node (lf 100616656707719) (lf 105560632983576) (lf 100616656707719) (lf 100616656707719)) (node (lf 663621) (lf 1004406083345154104) (lf 663621) (lf 663621)) (node (lf 15906717924) (lf 8707709980683172020280) (lf 15906717924) (lf 15906717924)) (lf 10939367448))) (node (node (node (lf 13624369291) (lf 1008913531129298998) (lf 13624369291) (lf 13624369291)) (node (lf 7583834129) (lf 819750793317351470) (lf 7583834129) (lf 7583834129)) (node (lf 5704933445) (lf 8707529812508821061644) (lf 5704933445) (lf 5704933445)) (lf 141304224522429)) (node (node (lf 954848892909928580) (lf 1135030264486920288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953542185) (lf 9150539929242110165056) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 9002776801278559600660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227943)) (node (node (lf 1826977) (lf 9150593946049359642640) (lf 1826977) (lf 1826977)) (node (lf 138551351550108) (lf 1004396185324437524) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876069) (lf 9002902910864219226148) (lf 1876069) (lf 1876069)) (lf 3441021)) (node (node (lf 3825541129) (lf 1117009263874179096) (lf 3825541129) (lf 3825541129)) (node (lf 51132458688581) (lf 1004413780731969604) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679219) (lf 7748542341442337062972) (lf 7852679219) (lf 7852679219)) (lf 878294296783290396))))) (node (node (node (node (node (lf 1106053) (lf 878301993364799516) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 123152819290136) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710733) (lf 1004417079401119814) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 7674737355146901635140) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167521805) (lf 864793393975787578) (lf 5167521805) (lf 5167521805)) (node (lf 63225610018867) (lf 7084369475098456277038) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135158293) (lf 7231862344203410636812) (lf 64327135158293) (lf 64327135158293)) (lf 9445872513900345131228)) (node (node (lf 1237015) (lf 1135043456478969976) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 1116998268758130752) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555817037) (lf 7748434233061047418900) (lf 53332555817037) (lf 53332555817037)) (lf 3162419)) (node (node (lf 1237135) (lf 864776894657298456) (lf 1237135) (lf 1237135)) (node (lf 1581247) (lf 1004411578487455764) (lf 1581247) (lf 1581247)) (node (lf 2007269) (lf 9002956954059747770404) (lf 2007269) (lf 2007269)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 963877533915988008) (lf 2483101701) (lf 2483101701)) (node (lf 352293) (lf 9150404801462079504412) (lf 352293) (lf 352293)) (node (lf 131405666967755) (lf 6272523563778688778248) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298276040563618513108) (lf 8707854105766852788298) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956875) (lf 105564055928896) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299827) (lf 9298276001523035996206) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364932) (lf 6936777489418304241676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023663)) (node (node (lf 6107144219) (lf 702640710196887568) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 1135026961187029068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 7674737328758622568468) (lf 123709890978005) (lf 123709890978005)) (lf 3350935)) (node (node (lf 12953329821) (lf 95662612267032) (lf 12953329821) (lf 12953329821)) (node (lf 680003) (lf 1004423674189283364) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 7674692304856976687146) (lf 16577781959) (lf 16577781959)) (lf 837759150552727568))) (node (node (node (lf 4765048839) (lf 963877534318641198) (lf 4765048839) (lf 4765048839)) (node (lf 7315365901) (lf 783718699239850024) (lf 7315365901) (lf 7315365901)) (node (lf 62128917192783) (lf 7674584199774221926408) (lf 62128917192783) (lf 62128917192783)) (lf 13872528070710259515448)) (node (node (lf 720655664502898824) (lf 1008919579315667022) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 136347495530548) (lf 1499191) (lf 1499191)) (node (lf 712789) (lf 8707745985290935238668) (lf 712789) (lf 712789)) (lf 17249050873)) (node (node (lf 85837127663781805736280076) (lf 783705507516235792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 860278797419986952) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 6936777502612443775012) (lf 778331) (lf 778331)) (lf 3473755)) (node (node (lf 125355601207458) (lf 954863182198259736) (lf 125355601207458) (lf 125355601207458)) (node (lf 5302181895) (lf 1004403883382341674) (lf 5302181895) (lf 5302181895)) (node (lf 16846250187) (lf 9002839868166017318962) (lf 16846250187) (lf 16846250187)) (lf 1135014318145765392))) (node (node (node (lf 79174032212100) (lf 117660831105076) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362461225) (lf 9298023796645367906344) (lf 4362461225) (lf 4362461225)) (node (lf 15034097808) (lf 7305793433487435923464) (lf 15034097808) (lf 15034097808)) (lf 16846119099)) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794649) (lf 6936714443421567451156) (lf 794649) (lf 794649)) (lf 3359007)) (node (node (lf 8117414157133615939732) (lf 864770300809052176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810909) (lf 1004400582834143244) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 7674692301558441803812) (lf 1925351) (lf 1925351)) (lf 3178869)) (node (node (lf 8486322021408760414342) (lf 119852807847960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033081294923) (lf 1099000916973879352) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 7674737348549831868472) (lf 7584211023) (lf 7584211023)) (lf 117658683621400)))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 1135043453861691416) (lf 12416524425) (lf 12416524425)) (node (lf 59929625501773) (lf 1062972121162809418) (lf 59929625501773) (lf 59929625501773)) (node (lf 2007157) (lf 8707773037675025088580) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 1008913531397734458) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 7822284274044454305838) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433429) (lf 7748371178268217606156) (lf 7852433429) (lf 7852433429)) (lf 1007735)) (node (node (lf 12282159251) (lf 783705503086870544) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1008919572671742028) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 8707691946493453205524) (lf 68725718605909) (lf 68725718605909)) (lf 3391797)) (node (node (lf 1826959) (lf 1116978477548142616) (lf 1826959) (lf 1826959)) (node (lf 1581121) (lf 1062972117538930708) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 7231925408891845099558) (lf 15906676933) (lf 15906676933)) (lf 95668450910254))) (node (node (node (lf 4630683653) (lf 107213658914856) (lf 4630683653) (lf 4630683653)) (node (lf 2885984269) (lf 954848888547278876) (lf 2885984269) (lf 2885984269)) (node (lf 8191291231262545068174) (lf 6051198663690790535176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982748884) (lf 9003074078436385194076) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11745222795) (lf 1135014321366990912) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 1116992771199516724) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653250196) (lf 7305739392490930634764) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1958079)) (node (node (lf 12550643867) (lf 756683905725431824) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 138546787516492) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 6567788577942053109796) (lf 121510733455517) (lf 121510733455517)) (lf 3522881)) (node (node (lf 15101075617) (lf 1116988373152940056) (lf 15101075617) (lf 15101075617)) (node (lf 1728707) (lf 860280998456541222) (lf 1728707) (lf 1728707)) (node (lf 16711983273) (lf 7674737340853250474026) (lf 16711983273) (lf 16711983273)) (lf 107212048007184))) (node (node (node (lf 13355786375) (lf 95668451278894) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 819747494782468136) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 8707610875103090622472) (lf 7583965261) (lf 7583965261)) (lf 16712114361)) (node (node (lf 936836693155217544) (lf 1135020368882270286) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855638) (lf 116555749425204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967255) (lf 7674755338759085572108) (lf 8120967255) (lf 8120967255)) (lf 17249018049)) (node (node (lf 103914386186389) (lf 864770297587728400) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 882810539452432392) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 7674647265562168016932) (lf 1827031) (lf 1827031)) (lf 3375457)) (node (node (lf 30239724216359) (lf 102262098051096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1004406082942500914) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 8707755013380910923826) (lf 1941613) (lf 1941613)) (lf 107214061027352))) (node (node (node (lf 92368641532036) (lf 13087146036) (lf 92368641532036) (lf 92368641532036)) (node (lf 532521) (lf 954855487496159272) (lf 532521) (lf 532521)) (node (lf 133605092925651) (lf 8707754990291166740488) (lf 133605092925651) (lf 133605092925651)) (lf 114852675792889672658419772)) (node (node (lf 46731190542357) (lf 1117012567442522202) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 1008908577555447866) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626206978123) (lf 6567788569145960087572) (lf 67626206978123) (lf 67626206978123)) (lf 3522847)) (node (node (lf 221207) (lf 79172354015248) (lf 221207) (lf 221207)) (node (lf 139100906021021) (lf 1004417075508805644) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 7453367401470543560740) (lf 1990891) (lf 1990891)) (lf 3424633)) (node (node (lf 31338833174565) (lf 138546787221528) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 1004418178241675324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 9003074058645175894072) (lf 16040911023) (lf 16040911023)) (lf 123158389325848)))) (node (node (node (node (lf 1597575) (lf 107212853608476) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 7822203199355556839452) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 1004423677276291154) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329169461) (lf 8707854102468317904964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85771370446980) (lf 105564055633984) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089973376418857106) (lf 95665028431918) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206611) (lf 8707610877302113878028) (lf 134705007206611) (lf 134705007206611)) (lf 2105591)) (node (node (lf 14429905047) (lf 864770297587499024) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261814) (lf 981901273039798348) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605853) (lf 7748479269057321205780) (lf 68725718605853) (lf 68725718605853)) (lf 3506487)) (node (node (lf 4362346525) (lf 954855485616750616) (lf 4362346525) (lf 4362346525)) (node (lf 141300197728441) (lf 1004400584444756004) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 8707755006783841157158) (lf 15369543845) (lf 15369543845)) (lf 878287698908119056))) (node (node (node (lf 11074084997) (lf 819750800632234030) (lf 11074084997) (lf 11074084997)) (node (lf 499749) (lf 1134992876326453276) (lf 499749) (lf 499749)) (node (lf 1712209) (lf 8707529810309797806088) (lf 1712209) (lf 1712209)) (lf 16712130803)) (node (node (lf 1140957193) (lf 119859854393420) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864357) (lf 927847081589604404) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 7305757406889440149516) (lf 135804116164759) (lf 135804116164759)) (lf 8658067569)) (node (node (lf 12550627467) (lf 8264898028930557345808) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1008922872280514644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218653) (lf 6936741473815424745508) (lf 139103322218653) (lf 139103322218653)) (lf 3408207)) (node (node (lf 1351843) (lf 116553870114840) (lf 1351843) (lf 1351843)) (node (lf 125358554259650) (lf 1004406082137194534) (lf 125358554259650) (lf 125358554259650)) (node (lf 136354878750888) (lf 9002956957358282653738) (lf 136354878750888) (lf 136354878750888)) (lf 963877532305375248))) (node (node (node (lf 13355901063) (lf 1135002774548742190) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 819747498674798632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223377) (lf 8707628889501600137224) (lf 6510223377) (lf 6510223377)) (lf 8389615707)) (node (node (lf 5570453523) (lf 116561319690324) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 123152819290164) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885273) (lf 8707800028486463782924) (lf 8120885273) (lf 8120885273)) (lf 3293443)) (node (node (lf 121506840682645) (lf 7084369458605781860368) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575925) (lf 1004413776705437704) (lf 4362575925) (lf 4362575925)) (node (lf 9445746397716005126304) (lf 6936804524210208047140) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490145)) (node (node (lf 100617059377319) (lf 954868679756480536) (lf 100617059377319) (lf 100617059377319)) (node (lf 4765294601) (lf 1004423675128807474) (lf 4765294601) (lf 4765294601)) (node (lf 8389501005) (lf 9003074055346641010738) (lf 8389501005) (lf 8389501005)) (lf 107214866432024))) (node (node (node (lf 13624254603) (lf 954870335600754742) (lf 13624254603) (lf 13624254603)) (node (lf 925761) (lf 1008898683024703528) (lf 925761) (lf 925761)) (node (lf 8929206034056095482002) (lf 6789068428839538032652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067180221)) (node (node (lf 117108525670547) (lf 1117015863829921888) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 927847083871420480) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 7305676346494193844244) (lf 138003542139083) (lf 138003542139083)) (lf 3309861)) (node (node (lf 1319063) (lf 8265105194513416765456) (lf 1319063) (lf 1319063)) (node (lf 1135012671898730652) (lf 1004392886789505044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 9002893903664964468772) (lf 1990819) (lf 1990819)) (lf 3375485)) (node (node (lf 3825541157) (lf 963886874261880856) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140427) (lf 1099000917242314812) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323242064) (lf 9002893916859104002108) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 136352529055768)))) (node (node (node (node (lf 1335443) (lf 107213658423336) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 85767007666204) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523139655) (lf 1099000919389798492) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905641320661) (lf 8707854103567829532742) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301739535) (lf 963877535526600768) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 9150566940944269787182) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 7305676342096147333132) (lf 134705007206597) (lf 134705007206597)) (lf 2056439)) (node (node (lf 3825410069) (lf 79172353589264) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487979) (lf 1117010363385823308) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 7674728321559367811092) (lf 53332555702301) (lf 53332555702301)) (lf 3440955)) (node (node (lf 6509830169) (lf 95661001654296) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231151776) (lf 1004410480049553444) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892551) (lf 7305739408983605051434) (lf 1892551) (lf 1892551)) (lf 878297594512916496))) (node (node (node (lf 13221601413) (lf 95668450983982) (lf 13221601413) (lf 13221601413)) (node (lf 892989) (lf 8265105201110486532124) (lf 892989) (lf 892989)) (node (lf 44535523155985) (lf 6789140484234552836104) (lf 44535523155985) (lf 44535523155985)) (lf 16577650871)) (node (node (lf 88520417976457) (lf 138551552344140) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299797) (lf 1135012667535654964) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 9002857861673805905932) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658034785)) (node (node (lf 33537050976269) (lf 783705503489703952) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1117015860944175200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 7748398213060121411620) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3277139)) (node (node (lf 1351717) (lf 7516618776) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 990896932522786854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 7305739413381651562546) (lf 16846266603) (lf 16846266603)) (lf 89619862257680))) (node (node (node (lf 1677860873) (lf 105564055535668) (lf 1677860873) (lf 1677860873)) (node (lf 385065) (lf 7896071247040891846696) (lf 385065) (lf 385065)) (node (lf 123159329751184) (lf 8707691939896383438856) (lf 123159329751184) (lf 123159329751184)) (lf 16980599019)) (node (node (lf 14161191059) (lf 1008923977362178134) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1135043453861691444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991317) (lf 9003001976861882023948) (lf 991317) (lf 991317)) (lf 3391773)) (node (node (lf 121508719730837) (lf 7600923328666862616592) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389140541) (lf 1099000913752653832) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 9002839860469435924516) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 100617059360903) (lf 1116998268757737496) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383241) (lf 1004410481391730744) (lf 5436383241) (lf 5436383241)) (node (lf 16913375466) (lf 9002857885863061717048) (lf 16913375466) (lf 16913375466)) (lf 13086851096))) (node (node (node (lf 13624500363) (lf 100066497790006) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161132302352) (lf 864786790262145070) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 7852433491) (lf 6272631652368769122316) (lf 7852433491) (lf 7852433491)) (lf 139104664527069)) (node (node (lf 116558702747794) (lf 136350381572208) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953542169) (lf 963875880890449984) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 6936777493816350752788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457325)) (node (node (lf 1269911) (lf 1116971880479064080) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 1004400583371014164) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 8117477209723059650596) (lf 7852564549) (lf 7852564549)) (lf 3473789)) (node (node (lf 92919941079177) (lf 1135023662652096536) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1004417079266902084) (lf 59928551710789) (lf 59928551710789)) (node (lf 7718199347) (lf 8707773033276978577468) (lf 7718199347) (lf 7718199347)) (lf 783715955829489692))))) (node (node (node (node (node (lf 1138821) (lf 837759151358033948) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 1117015860944044056) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132727140421) (lf 1004423676470984774) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880243) (lf 8707755023276515573828) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167620109) (lf 878307492936286266) (lf 5167620109) (lf 5167620109)) (node (lf 92487031301390908245950482) (lf 819750797209681966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820741) (lf 7305649320498383061004) (lf 6241820741) (lf 6241820741)) (lf 9445872513900345131196)) (node (node (lf 3691192343) (lf 1135043458626453624) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 1135012667536048192) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 8707664924895688933396) (lf 68725987057755) (lf 68725987057755)) (lf 3277107)) (node (node (lf 1564823) (lf 85767007469592) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 1004413777510744084) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 8707854084876131860516) (lf 1876165) (lf 1876165)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 1008898686447255592) (lf 2483134469) (lf 2483134469)) (node (lf 499755) (lf 8265006121918684200988) (lf 499755) (lf 499755)) (node (lf 131405666967751) (lf 6789032397843495747592) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982863588) (lf 9003074068540780544074) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 107215269527616) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 864791188308672564) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 8707664920497642422284) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023647)) (node (node (lf 6107389979) (lf 7822122127965194256400) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 123152819290188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 8117513229723985657876) (lf 139103322218715) (lf 139103322218715)) (lf 3375425)) (node (node (lf 15100813469) (lf 954858784151683096) (lf 15100813469) (lf 15100813469)) (node (lf 1614019) (lf 1062954526426628132) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 8707709972986590625834) (lf 16577781927) (lf 16577781927)) (lf 878304191582781456))) (node (node (node (lf 9597689991) (lf 981880387217866798) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973654683660) (lf 7600842277067709333544) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 53331750412305) (lf 8707601867903835865096) (lf 53331750412305) (lf 53331750412305)) (lf 16712130805)) (node (node (lf 936828446616682632) (lf 113260637323342) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 1008919572671742004) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885333) (lf 9002893890470824935436) (lf 8120885333) (lf 8120885333)) (lf 17249050849)) (node (node (lf 85837127663780156267462668) (lf 9150368766067990708240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 1004400582565707784) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 7231925407792333471780) (lf 778319) (lf 778319)) (lf 3490139)) (node (node (lf 1026913085091496068) (lf 100063074762776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035945575865442498) (lf 1004413778987139114) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 7453331380370105925682) (lf 16846250155) (lf 16846250155)) (lf 107212852920344))) (node (node (node (lf 756683911430455428) (lf 123156241842228) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362461201) (lf 1008898681950797864) (lf 4362461201) (lf 4362461201)) (node (lf 1728595) (lf 7674728314962298044424) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 14161436819) (lf 1008926176385433690) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 9298023804341949300790) (lf 1515577) (lf 1515577)) (node (lf 8120967193) (lf 7231862348601457147924) (lf 8120967193) (lf 8120967193)) (lf 3408159)) (node (node (lf 270363) (lf 9150449830861283524624) (lf 270363) (lf 270363)) (node (lf 8389107741) (lf 1004403881369075724) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 8707709969688055742500) (lf 1990887) (lf 1990887)) (lf 3277173)) (node (node (lf 8486322024707295297670) (lf 123151745384472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1004410481660166204) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210991) (lf 8707755016679445807160) (lf 7584210991) (lf 7584210991)) (lf 117660831105048)))) (node (node (node (node (lf 1138823) (lf 963877533110681628) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 7084306414808068325404) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132727140365) (lf 1099000918181838922) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727597867093) (lf 8707800059272789360708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702640716170477700) (lf 102265521045562) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 8265006131814288850990) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 8707601870102859120652) (lf 51132995510293) (lf 51132995510293)) (lf 1007727)) (node (node (lf 14429642899) (lf 79168327057424) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297257) (lf 113257214492748) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 7231970434992514236436) (lf 51133398294557) (lf 51133398294557)) (lf 3359031)) (node (node (lf 8191210140627507527822) (lf 92362466721816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4362575929) (lf 1099000914557960212) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 7453286337776762372134) (lf 15906676901) (lf 15906676901)) (lf 89619861536784))) (node (node (node (lf 4630814725) (lf 1116999921246863400) (lf 4630814725) (lf 4630814725)) (node (lf 7315218469) (lf 963856087936237596) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125297806) (lf 6272559592575707807752) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023543)) (node (node (lf 11745222791) (lf 113262784528460) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 1116994970222805044) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 8707691942095406694412) (lf 1761367) (lf 1761367)) (lf 9445859000902036996286)) (node (node (lf 14698127515) (lf 6862945479326081286160) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 1008919573745631310) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 6936723459416915230756) (lf 139103053766813) (lf 139103053766813)) (lf 3547567)) (node (node (lf 303139) (lf 1135002771930857496) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 860285396503117862) (lf 1613893) (lf 1613893)) (node (lf 16644882660) (lf 8707755008982864412714) (lf 16644882660) (lf 16644882660)) (lf 927831143100301328))) (node (node (node (lf 11208351879) (lf 107214061568046) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 864783491727261736) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 6789167505832317108232) (lf 5436448785) (lf 5436448785)) (lf 17249018041)) (node (node (lf 1204243) (lf 963886881576763476) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1117009263874179124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 8117477196528920117260) (lf 6510272537) (lf 6510272537)) (lf 17248821441)) (node (node (lf 103914386186381) (lf 954842291477315600) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124061) (lf 1004410478170505224) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 7748434241857140441124) (lf 1827023) (lf 1827023)) (lf 3408225)) (node (node (lf 30239321546759) (lf 1116994970222805016) (lf 30239321546759) (lf 30239321546759)) (node (lf 8486466157489704943750) (lf 1004410480989077554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 9002902918560800620594) (lf 68727060930637) (lf 68727060930637)) (lf 10939170840))) (node (node (node (lf 9597722763) (lf 138551552344116) (lf 9597722763) (lf 9597722763)) (node (lf 335889) (lf 8265105207707556298792) (lf 335889) (lf 335889)) (node (lf 8929206034056162730178) (lf 8707800026287440527368) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 114852675792889672658288700)) (node (node (lf 46732801155093) (lf 1135026965952036954) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136309) (lf 1008911876090331200) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398212635) (lf 6936723450620822208532) (lf 51133398212635) (lf 51133398212635)) (lf 3178789)) (node (node (lf 221199) (lf 8265069165716397735952) (lf 221199) (lf 221199)) (node (lf 139101174472861) (lf 1004423672578670604) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 7674728330355460833316) (lf 1925315) (lf 1925315)) (lf 3449251)) (node (node (lf 3825541159) (lf 1008919572671741976) (lf 3825541159) (lf 3825541159)) (node (lf 1053955576127045770) (lf 1004423675799896124) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 7305793462074738245692) (lf 16040714415) (lf 16040714415)) (lf 10939662360)))) (node (node (node (node (lf 1204363) (lf 1116999920441557020) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 783712104586002460) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551661581) (lf 1062972121699680338) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434528969722038816768052) (lf 9003074065242245660740) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771571798148) (lf 107215269232704) (lf 85771571798148) (lf 85771571798148)) (node (lf 8929061901273685835922) (lf 1116988373153185838) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 6789167508031340363788) (lf 121510330785941) (lf 121510330785941)) (lf 2105583)) (node (node (lf 963870385950048390) (lf 954842291477086224) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 1008922871206674508) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767885) (lf 8117414150532183326740) (lf 53332555767885) (lf 53332555767885)) (lf 3522871)) (node (node (lf 6509830173) (lf 963862685005709336) (lf 6509830173) (lf 6509830173)) (node (lf 869299194305118368) (lf 1004403882979688484) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6912794663) (lf 6936777505910978658346) (lf 6912794663) (lf 6912794663)) (lf 756694357259911184))) (node (node (node (lf 13221568645) (lf 837765199141748782) (lf 13221568645) (lf 13221568645)) (node (lf 303117) (lf 8265096193911231774748) (lf 303117) (lf 303117)) (node (lf 5436465229) (lf 9002677715489687502856) (lf 5436465229) (lf 5436465229)) (lf 16712130791)) (node (node (lf 79724190736521) (lf 123158389325900) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 963875879145439284) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 7674692288364302270476) (lf 135804116066455) (lf 135804116066455)) (lf 8658067553)) (node (node (lf 14698373275) (lf 756683909751963664) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 9150593983432754987092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 7231889378995314442276) (lf 139103053717661) (lf 139103053717661)) (lf 3457359)) (node (node (lf 1368227) (lf 117653515960344) (lf 1368227) (lf 1368227)) (node (lf 116561454579844) (lf 882810541465698342) (lf 116561454579844) (lf 116561454579844)) (node (lf 16644882600) (lf 9003074050948594499626) (lf 16644882600) (lf 16644882600)) (lf 981891930814890000))) (node (node (node (lf 13356032135) (lf 1135014320159031342) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 837761897184313384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 7674647250169005228040) (lf 62128917192721) (lf 62128917192721)) (lf 8389615675)) (node (node (lf 10134659219) (lf 1117009268907638868) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1117015860944044084) (lf 101717107859607) (lf 101717107859607)) (node (lf 794709) (lf 8707809035685718540300) (lf 794709) (lf 794709)) (lf 3326211)) (node (node (lf 103914654638221) (lf 819734304535265296) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 1004417075240370184) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564843680) (lf 7231952429390097743908) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3514795)) (node (node (lf 96218610196615) (lf 963875879145439256) (lf 96218610196615) (lf 96218610196615)) (node (lf 663623) (lf 1062972119552196658) (lf 663623) (lf 663623)) (node (lf 138554371817700) (lf 7231970454783723536440) (lf 138554371817700) (lf 138554371817700)) (lf 105564055535640))) (node (node (node (lf 11476787339) (lf 963877534855512118) (lf 11476787339) (lf 11476787339)) (node (lf 925713) (lf 1116985074618597416) (lf 925713) (lf 925713)) (node (lf 1744981) (lf 7305577262904345001996) (lf 1744981) (lf 1744981)) (lf 139105067049149)) (node (node (lf 117108525670533) (lf 1117015865977405536) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772715033) (lf 9150512907644345892928) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 7748398204264028389396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162407)) (node (node (lf 1319055) (lf 9150548910053085855760) (lf 1319055) (lf 1319055)) (node (lf 1135012671898730652) (lf 860278798225293332) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1597603) (lf 7674737337554715590692) (lf 1597603) (lf 1597603)) (lf 3391869)) (node (node (lf 2751766537) (lf 1008922871206674456) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162635) (lf 891820491177246788) (lf 59928820162635) (lf 59928820162635)) (node (lf 1990771) (lf 7453376421863937851452) (lf 1990771) (lf 1990771)) (lf 138549404860440)))) (node (node (node (node (lf 1597587) (lf 878301994170105896) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 85769423585308) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929465414) (lf 1099008066416705644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104933028053) (lf 9003074066341757288518) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301723147) (lf 981891934036115520) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864371) (lf 1008901981559586862) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 7674611223571009454092) (lf 121510330671253) (lf 121510330671253)) (lf 2056431)) (node (node (lf 3825410057) (lf 1116971880478343184) (lf 3825410057) (lf 3825410057)) (node (lf 67623924883483) (lf 1135024762163740748) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057693) (lf 7748515297854340235284) (lf 68725987057693) (lf 68725987057693)) (lf 3473723)) (node (node (lf 6509830161) (lf 819750793317302296) (lf 6509830161) (lf 6509830161)) (node (lf 1153027620231119008) (lf 1004411579561197604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892519) (lf 8707691958588081111082) (lf 1892519) (lf 1892519)) (lf 89619861766160))) (node (node (node (lf 11074183301) (lf 107214061273134) (lf 11074183301) (lf 11074183301)) (node (lf 892941) (lf 8265123215508996046876) (lf 892941) (lf 892941)) (node (lf 6510223439) (lf 6936714436824497684488) (lf 6510223439) (lf 6510223439)) (lf 9150697582724241866934)) (node (node (lf 114908697043081) (lf 954876383787122766) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 119852807847988) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 7453367388276404027404) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658034753)) (node (node (lf 51131384569877) (lf 6715398548333900709904) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 1135030259722092640) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 8117333094534983532580) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3342675)) (node (node (lf 3557105701) (lf 136347495333912) (lf 3557105701) (lf 3557105701)) (node (lf 1630279) (lf 1062954526560845862) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 7674674294856513683506) (lf 15906726091) (lf 15906726091)) (lf 107212048302096))) (node (node (node (lf 92918464454791) (lf 107215269134388) (lf 92918464454791) (lf 92918464454791)) (node (lf 532527) (lf 8043645199630836695080) (lf 532527) (lf 532527)) (node (lf 14027440272) (lf 9002839845076273135624) (lf 14027440272) (lf 14027440272)) (lf 16980599003)) (node (node (lf 12013723795) (lf 117658683834454) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7600923349557583544374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696345) (lf 9003074034455920082956) (lf 696345) (lf 696345)) (lf 3440925)) (node (node (lf 121508719730829) (lf 7822284257551779889168) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 1004384090159480844) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 7231970443788607258660) (lf 1990885) (lf 1990885)) (lf 3457393)) (node (node (lf 6715398561535624495238) (lf 113254932774936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565257) (lf 1004411580903374904) (lf 565257) (lf 565257)) (node (lf 138554371817700) (lf 7674728341350577111096) (lf 138554371817700) (lf 138554371817700)) (lf 113262784528408))) (node (node (node (lf 1155085) (lf 107214598438966) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 954858784151732270) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 6567779557548658819084) (lf 5704933397) (lf 5704933397)) (lf 139104664527037)) (node (node (lf 116558232961156) (lf 136352529055856) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023605) (lf 9150548936441364922432) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 7231925398996240449556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178801)) (node (node (lf 1269903) (lf 1134986279256981520) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 1004403881905946644) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 8707773020082839044132) (lf 7852564517) (lf 7852564517)) (lf 3506557)) (node (node (lf 11342766245) (lf 1008923970718318616) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 1004423676336767044) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 9002920938456868274236) (lf 16577896691) (lf 16577896691)) (lf 89620667072540))))) (node (node (node (node (node (lf 1204357) (lf 864780749122306076) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 136347495825432) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162629) (lf 1099000917913403462) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315699) (lf 7674755369545411149892) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 963877535123947578) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 837765195719196718) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433477) (lf 7453223273088327909388) (lf 7852433477) (lf 7852433477)) (lf 9445872513900345000124)) (node (node (lf 5838675991) (lf 702640708586242064) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 9298276011418640646208) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 9002812830075578630164) (lf 53332555816989) (lf 53332555816989)) (lf 3309875)) (node (node (lf 1826967) (lf 954848888546885656) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 1004418175557320724) (lf 1564855) (lf 1564855)) (node (lf 1876133) (lf 9003074047650059616292) (lf 1876133) (lf 1876133)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 1008913530189774888) (lf 4630618117) (lf 4630618117)) (node (lf 352269) (lf 9150449837458353291292) (lf 352269) (lf 352269)) (node (lf 114912858267791) (lf 6936606350433440595976) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982863572) (lf 8707854109065387671632) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745239183) (lf 1116999922857476160) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 963870381587218484) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 6936804511016068513804) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023615)) (node (node (lf 10537361555) (lf 702640714223419408) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 1117015860944044108) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 9002956945263654748180) (lf 123709890977949) (lf 123709890977949)) (lf 3408193)) (node (node (lf 12953329809) (lf 1008901980485435416) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 1062972118612672548) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7674728333653995716650) (lf 15503777959) (lf 15503777959)) (lf 864780748316999696))) (node (node (node (lf 10134560903) (lf 981891932828155950) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 8264925063722461151272) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 9002749773083725561864) (lf 62127843434513) (lf 62127843434513)) (lf 16712130745)) (node (node (lf 936836693155233932) (lf 113262784806990) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93694038668630720082395158) (lf 113257214492724) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 8707754992490189996044) (lf 5839167513) (lf 5839167513)) (lf 17249050817)) (node (node (lf 85837127663781805736230924) (lf 9297942718657935556624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 1004403881100640264) (lf 4094124085) (lf 4094124085)) (node (lf 1843423) (lf 7305712384087305895972) (lf 1843423) (lf 1843423)) (lf 3539291)) (node (node (lf 125355399856260) (lf 1116992771199516696) (lf 125355399856260) (lf 125355399856260)) (node (lf 963883583311200390) (lf 1004423674591936554) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 9002857882564526833714) (lf 15772246187) (lf 15772246187)) (lf 107213658325016))) (node (node (node (lf 92368171745412) (lf 123158389325876) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583834159) (lf 92366493548584) (lf 7583834159) (lf 7583834159)) (node (lf 102158438002440724053245970) (lf 8707745983091911983112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727329366077)) (node (node (lf 1220629) (lf 119857707090010) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1008906378532192310) (lf 35737953558581) (lf 35737953558581)) (node (lf 991257) (lf 8707601874500905631764) (lf 991257) (lf 991257)) (lf 3440927)) (node (node (lf 270359) (lf 9298023783451228373008) (lf 270359) (lf 270359)) (node (lf 106115557187741) (lf 1004410478438940684) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 9002857874867945439268) (lf 1892547) (lf 1892547)) (lf 3252619)) (node (node (lf 1384489) (lf 7516815384) (lf 1384489) (lf 1384489)) (node (lf 50032947060747) (lf 1004411581171810364) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449731119) (lf 8707800052675719594040) (lf 7449731119) (lf 7449731119)) (lf 119859854393368)))) (node (node (node (node (lf 1204359) (lf 1008913529384468508) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 756690506821730332) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1004418179583852624) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727597867061) (lf 8707809066472044118084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79174300680324) (lf 107214866874426) (lf 79174300680324) (lf 79174300680324)) (node (lf 1089973376620322978) (lf 864786793483468846) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 9002749775282748817420) (lf 64327672045589) (lf 64327672045589)) (lf 115457138689183988937637950)) (node (node (lf 12282159239) (lf 819734300642705424) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 1135020364117164108) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605901) (lf 7305757411287486660628) (lf 68725718605901) (lf 68725718605901)) (lf 3408183)) (node (node (lf 2214830105) (lf 819747494782369816) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 860278799299035172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 8707691956389057855526) (lf 16443547845) (lf 16443547845)) (lf 107212047581200))) (node (node (node (lf 9463472261) (lf 1135014319756378152) (lf 9463472261) (lf 9463472261)) (node (lf 7315365931) (lf 981870486714155036) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092566125265038) (lf 6567707497755597504520) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8121147447)) (node (node (lf 13892968591) (lf 116561319460940) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 1135009369000722484) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 9002839847275296391180) (lf 5839151175) (lf 5839151175)) (lf 2105473)) (node (node (lf 12550627475) (lf 7084306408210998558736) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 8265105231896812109908) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218709) (lf 8707610890496253411364) (lf 139103322218709) (lf 139103322218709)) (lf 3178821)) (node (node (lf 319523) (lf 100059182432280) (lf 319523) (lf 319523)) (node (lf 5704884293) (lf 860288695038050342) (lf 5704884293) (lf 5704884293)) (node (lf 136354878750888) (lf 9002902914162754109482) (lf 136354878750888) (lf 136354878750888)) (lf 927848735286345744))) (node (node (node (lf 13355835527) (lf 1116988376039227438) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 92366493351976) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 6936741458422261956616) (lf 62128917192781) (lf 62128917192781)) (lf 1153058410315284664)) (node (node (lf 3422724115) (lf 981901280086278228) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730988573316399126) (lf 1008923970718318644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991319) (lf 8707773006888699510796) (lf 991319) (lf 991319)) (lf 3260675)) (node (node (lf 88521223348365) (lf 79172353818640) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107771) (lf 891817738707189768) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095471648) (lf 8707664933691781955620) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440993)) (node (node (lf 56628540153895) (lf 105558217064472) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436399685) (lf 1004411580500721714) (lf 5436399685) (lf 5436399685)) (node (lf 8389533805) (lf 9002920932959310135346) (lf 8389533805) (lf 8389533805)) (lf 13086654488))) (node (node (node (lf 10403029131) (lf 837769597188259894) (lf 10403029131) (lf 10403029131)) (node (lf 925737) (lf 963862686750916648) (lf 925737) (lf 925737)) (node (lf 8043744303020015894674) (lf 6051198665889813790732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 114852675792889672121417788)) (node (node (lf 46732801187861) (lf 123156241973344) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558569) (lf 105560633081920) (lf 35737953558569) (lf 35737953558569)) (node (lf 104575551798932480008470554) (lf 6567806583544469602324) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 927820695592353808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 105565801365660) (lf 1062972117002059788) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925283) (lf 8117450188125295378468) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 2751782921) (lf 113257214492696) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173196812426) (lf 1062954528037240892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1076488969238724782) (lf 7748515319844572790844) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 13087146008)))) (node (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 1335435) (lf 1335435)) (node (lf 129205167022219) (lf 837755296490618908) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468941) (lf 1099000918718709842) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676543674628493180980) (lf 8707773038774536716358) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 927848738507571264) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 8265096203806836424750) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319301) (lf 6936741460621285212172) (lf 134704470319301) (lf 134704470319301)) (lf 2105567)) (node (node (lf 31337759285257) (lf 963849490866044944) (lf 31337759285257) (lf 31337759285257)) (node (lf 136352328261800) (lf 981902372551442508) (lf 136352328261800) (lf 136352328261800)) (node (lf 53332555767837) (lf 8707709960891962720276) (lf 53332555767837) (lf 53332555767837)) (lf 3359035)) (node (node (lf 2214797329) (lf 92366493253656) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231151800) (lf 860290893927120932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1958119) (lf 7674647268860702900266) (lf 1958119) (lf 1958119)) (lf 878294295977984016))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 892965) (lf 954848890426392604) (lf 892965) (lf 892965)) (node (lf 53331750412365) (lf 6272631650169745866760) (lf 53331750412365) (lf 53331750412365)) (lf 16712130775)) (node (node (lf 114908697059469) (lf 13087146060) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661720085) (lf 105560632983604) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 7748479264659274694668) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658067521)) (node (node (lf 8043618171440365453450) (lf 9150341744470226436112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1117009263874408532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 7305676355290286866468) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490127)) (node (node (lf 1400995) (lf 119852807651352) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 891817740720455718) (lf 125357547602052) (lf 125357547602052)) (node (lf 16644866216) (lf 6936804531906789441586) (lf 16644866216) (lf 16644866216)) (lf 1008895936393117712))) (node (node (node (lf 1122313) (lf 107214597963828) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 864783492532666408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085573265) (lf 9002812823478508863496) (lf 123709085573265) (lf 123709085573265)) (lf 8255135803)) (node (node (lf 10403094675) (lf 1135023667417153620) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 136347495825460) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967253) (lf 9002956940865608237068) (lf 8120967253) (lf 8120967253)) (lf 3293461)) (node (node (lf 103914386137229) (lf 9150404794865009737744) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 1004418174752014344) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 7674674287159932289060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539297)) (node (node (lf 127005338443943) (lf 1008911876090232856) (lf 127005338443943) (lf 127005338443943)) (node (lf 581641) (lf 1099000916571226162) (lf 581641) (lf 581641)) (node (lf 138554371817700) (lf 7305757431078695960632) (lf 138554371817700) (lf 138554371817700)) (lf 107215269134360))) (node (node (node (lf 11476885643) (lf 1008906383028650038) (lf 11476885643) (lf 11476885643)) (node (lf 7583637521) (lf 1134999473396514856) (lf 7583637521) (lf 7583637521)) (node (lf 6241820755) (lf 7748299120674179547148) (lf 6241820755) (lf 6241820755)) (lf 141304224653501)) (node (node (lf 85771907383428) (lf 1135030262339436640) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 954868681635692608) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 8707628896098669903892) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211559)) (node (node (lf 1564833) (lf 1008885488885170192) (lf 1564833) (lf 1564833)) (node (lf 138551150198940) (lf 1004393986301149204) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 8707755005684329529380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3416479)) (node (node (lf 31338833158153) (lf 116555749425176) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921869) (lf 1004411581708681284) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679251) (lf 8707755018878469062716) (lf 7852679251) (lf 7852679251)) (lf 138551552344088)))) (node (node (node (node (lf 7158066364012550996100) (lf 864783498371137576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1116978477548339228) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 5460866824533992112136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205973) (lf 8707800062571324244042) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301723143) (lf 1008911880586788928) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834789) (lf 1116988373153480750) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206549) (lf 8707628891700623392780) (lf 134705007206549) (lf 134705007206549)) (lf 2056415)) (node (node (lf 1269787) (lf 6198808649475800924176) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 1008926169741606988) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51132995575837) (lf 8117450179329202356244) (lf 51132995575837) (lf 51132995575837)) (lf 3506491)) (node (node (lf 6510092321) (lf 837765192095219736) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 1004413778584485924) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 7231970447087142141994) (lf 16040911047) (lf 16040911047)) (lf 107212047810576))) (node (node (node (lf 13221666949) (lf 927848737299611694) (lf 13221666949) (lf 13221666949)) (node (lf 7315365925) (lf 1134992876326748188) (lf 7315365925) (lf 7315365925)) (node (lf 7583965263) (lf 7231862342004387381256) (lf 7583965263) (lf 7583965263)) (lf 2039929)) (node (node (lf 114909770817677) (lf 963883583041880142) (lf 114909770817677) (lf 114909770817677)) (node (lf 93089501971846011145191444) (lf 123151745384500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 7674728317161321299980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657969249)) (node (node (lf 85835946946058649289785356) (lf 6862972500923845558288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 1004384089891045384) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232471708) (lf 8707628904894762926116) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3359067)) (node (node (lf 55528894308389) (lf 138546787024920) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839118407) (lf 1098983323579875366) (lf 5839118407) (lf 5839118407)) (node (lf 15906726059) (lf 7748461271151486107698) (lf 15906726059) (lf 15906726059)) (lf 1116982327450206224))) (node (node (node (lf 92918464454789) (lf 13086851124) (lf 92918464454789) (lf 92918464454789)) (node (lf 385041) (lf 8265006128515753967656) (lf 385041) (lf 385041)) (node (lf 123159329751184) (lf 8707709954294892953608) (lf 123159329751184) (lf 123159329751184)) (lf 16980598971)) (node (node (lf 14161207443) (lf 117660831318102) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868889) (lf 6272631656766815633428) (lf 8120868889) (lf 8120868889)) (lf 3490077)) (node (node (lf 6936696433977169445004) (lf 7896071233846752313360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094074909) (lf 1004392886252634124) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 7305757420083579682852) (lf 1876163) (lf 1876163)) (lf 3482023)) (node (node (lf 8486322024707362447522) (lf 116553870311448) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 663561) (lf 1004418177973239864) (lf 663561) (lf 663561)) (node (lf 16913375460) (lf 7748515317645549535288) (lf 16913375460) (lf 16913375460)) (lf 116559171977240))) (node (node (node (lf 1946296333) (lf 1116999922186387510) (lf 1946296333) (lf 1946296333)) (node (lf 32439284441139) (lf 95665028235310) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 6789140486433576091660) (lf 51132995625029) (lf 51132995625029)) (lf 139104664395965)) (node (node (lf 954848892909928580) (lf 138549404860528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339638497305) (lf 1008911877164236864) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 7305712375291212873748) (lf 1810525) (lf 1810525)) (lf 3211569)) (node (node (lf 1564827) (lf 783712100156669976) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 1004406080929234964) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 8707800041680603316260) (lf 6778560549) (lf 6778560549)) (lf 3539325)) (node (node (lf 101716168335497) (lf 1117010363385823256) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 1062972120760156228) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846332147) (lf 8707800054874742849596) (lf 16846332147) (lf 16846332147)) (lf 107212853116956))))))
set_option maxRecDepth 524288 in
private def p21474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe147594e9f87063a7a1cec1ab07393a960da8ea49d530e947544ea1836e3ab2746c3851d413a0e2c28e829cfb069c7464e73875239ca1d8c6091cf90e861d083b09caf012c72b4e6586fa3992080c1b30201387e1d48e1e876f0e941db4e49874a3922129c38904a509661c48258838706cc0e144318a9a10c210cc1b7043108760db821c843706dc10d44f58a9213d21dac3a507690eee1d283ba87670e941d943eb87520faa1f4c3a907d110ae2a6842a88531534214442f8a9a10ba16ec38705b90b861c382e085c70e1c171446d875611b219dc38506750cd61c2833486670e1419941e3836a078a0f2c1b503c9087e0db821e851b06e4146429183720a42239c3ab08e511be1d5846e87970e9c1e544bf8a9612fa25ec54b097912ee2a584ba85b70e1c16d42df870e0b7a6edc3851bb50a3e0dc828e852706e41494221836e08821e6c3a707990f261d383c8878b0e9c1e243c7874e0f1a1f6c3a907d90fbe1d483ee896f152c25b44b98a9612e21cbc383072d0e661c18398872b0e0c1ca45518a8e154227ec54909f913e62a484f889ef152427b44fb8a9213ea2a9c5470aa53aae1d38ec09d470eac75145758aea3aaa745c5910389397e0d18e8a9c9f06e472f476d870e393a2d0c03b1c75095601f83b883bb07740f185a104a9018612880ad014e0182372c6e502dd1c463b687109d8b068c1cd4ec38b160eea127c6ad049e0632760c0550b4e0f3275fc0ad0156007a75ec00b0abe1cea75dc52f0aa125a622789689d7309b41378962891711ec24584871a3911c61d584709d6f064c1a1812102813ad62c085b28dc31cb43704eb38cbe0cd2262c4df09ae13144fe476b8eda1daa758c59d0b5d3a4e2c98e929c23348423e8e1088e318242384eaf87560e94254447181ca11c2756c3a90b8e15da755c5670026078a19bc385066d3aa602083ba9d4f002c0098060852b0a5400f821302660ce2752c04903c53a8e2a4854b08d916962d285a10d590a160d882849d43197c19b4e9f8d8e0e620efc1b50b3a077a19cc38506713a76358860f0cd9095e1c482569d370e0c0d18394838f06cc2c881c6993f327c64b82291971327e11d8225193d354611c8d50999b17ac2f485769983047408c8c72873b1b341ce4c4d989a333466083fb19b133366268ccd07f2330a666c3ff189b333c666841119792cae626811919e12aae4e08b2b1d362a941828aaa9d370bc417b8ab8965727044de89af05e626c2590cb21165614145924e9988020ff47094e9583663a5274bc6270c02129236bc7490dad3a5601c81c69d27010439d4e078b4e381a32cc5810b3a1962748c3830d9a06ac1cc4e8f8d9a06ac1cd4e8d814e031a745c36d1d131b1c1cd4e878d6e0e3a742c1a707353a0e2c385811ae13a062f88d6c9cff196436186ac812b06a404a45558d9a15523b7c6470c9a1ab2381c76f0e05032e2e785d1165103160658175018907160d9803d038915562a381ab0aa939f6072847285970dfc1654e7b898213344ef4e798b0e1cea73bc3a7009e02bc1e64e758b0e00e439d4e7380e60faa738c54b0bbe007c093818c92d3115422189689cdf1d3432dc7770db5196632d86590aed38c60d38095814e0322048c091000a02520f0c1b503c1387e03983ec9c0f06d47184ccb87061b2c185839c997f332c7068cbf1c0d332e66583fd07f6334a665ce1f082a332a736c383073939ae09184f0997f100c1fd8cbe9cd31ca43a9c7550ea5399e01b80d5003d399632b81250645398e2a483850cc61ab21dbc03f076d398630e86869cbf182407282909cbb029c0d380c29cb700dc07b4e5981b200dc0ab80f69caf157c2ac83c8829f022c0a4814f03193956023804500063944729c32b031939460aa80bb0115393e31d811305bd3936006800500c5392e00c8005076d0ec62bd802b09220ec2322c6450c921ab2724c03b076d391e0ba817304ae1a8c17041018b0e070a07dc101000e03ea610cc21046e08d46144c21984208f4622406b80e2022a034c06b000601a2722c5470aa9035e1d480d69c87035407b40d78b8e01ec1f640d581ae03540c64e418712095271fc54d0bda10c258dc1b9163510b62a6842c8e7706cc0e243b9874a0ee2368c6d10e751c1636887049c7b164c71a46f78ee21bda1dcc58f077138ee1d28585076d0ee625083b884a30e241284e39874a0eda71bc5870b0a320a37ac76f0de938d60d981c68bbf0434088801e8bb7177c2ad85da9c67043c085801e87370e0c1cd4e3180aa078a6edc36703460e6a571c7170f021dca315c05d00be007a313c62b0aba189a4e0cddb15c60c0c17689c095c7376c57182eb13b5376e17e82e705f6271a6dbc237046a088c64f4c8f9b0e08f46474d51847a089c6d24cbb89b2135c26089fe96370364301829092db27a459384cd16350a2e0da856505160792426cd51109a25b2651cca319020a9c65d484d909a359c14c8dc69aa336dc1578297055635426e1c6990d2204ac19b484d853a0acc6a1479b8f3622943d4826910711e6e3cd884d04ca1ef24b6c96d1b6f36dc15182b91a8136de6ad829f1b8525b66a98db7054e376a226c44d08a7112c228843f161511362268b2508a625aa226c449089a10d44b6479b84ce09e43cd4e2f809a01440c64d25806e03fa242c479090a3492716c19f071d) (ReplayFast.packedGroup 6 0xa3c2fa86030c2a2efa17ac385070e0334067828d17590bbe7a58383175e263417782f5136126364c682f114993d2e7a28bad1e962e3c7458bbf05521e0c5ba4f4b9e8a2eb41c383831e930a647a34e8b9e8a2eb41c383831d162dd414d8f4786222eba7a2c385070e0a3c1468eed0aba180c0038b750e762efc15e8b8e9e870d5c3a44607836e06d412946058c0e18127a0c62f04fe0bb41644f3f8caa19ba79ec4571e771a547224f398b7e1752564c0a115913cde3a987230642059427846c38d8618743274f358a6239463648e509dc306ac7704f338d6a14141904f3188ba3912797c63102120b32796c1a71e470c3c7914f2b84ae3b6c34a8dda943f0d941088a1e9e5314740a14f278e221c6a792cf0901251c6638c87588f0b1e143384f238d9639b2769c3511da5399e03881b71ccd3c8662d81191a153c7e11e823718fd2cf665682351ab1032e0658b3d0ba62c9278ecf1b140a27f626789fc9e3713442738b3889ab138426a89f89e33173c3c34f1189c63c4278bc4e30992265278ac5cf0ce112fe08984be9e27194c3c34f1189c213244ff4e09989a100c70484151c453c3e272896c81c7038c06f818c9e1b000c00680929e1706641ab86b705f60e3a784c38502560632771c1091dc503560a880d49e0f01c4782c5bf043916de0958e8c8b6b16d42ac85b69e0700bc0454f0188ba3b962f68ee49dff09440c182e29dfb1b342a84efb8b8a087a3aec75d0be53be6074818f02813bde0ca844f14a13bd6329866e9de709441098e329de31b4c0314eef85123afa732c27f1cc93bb606c828c9dd7044c25e47878d6a1e1a774c25703aa076c18a4ee79d7e095a27bc3ab075213da772c0af04ad3b8e31882ca8e73003c07b46e78dce1ce2098c13103193b8636685529dbb0c2473686930d2a3b7276fc77f02853b4e09086551da6050a36dc51d0db53b560e9825304a21a8c76a4edd83a6095c76ac18305c1391e0578e469d6700ec7594ed182fa03221dac03507693ae606c80fc9d13163471a4e878e821d3256bc6df0e512ae62c085d88a4b149455c827315ad14fe3628e868a4b14fc2928e8e993b022473849bd824226f2094c1270252007a56dc12f031926f61a889bc95ab069c7444ad183fa3a2a566c3e31593179c20f46058c0a1ab2561c03d1c692ab634a825694a3147435a8320943f04844dec655064925462df821a8f1308d464e47278eca1c9a292cad7159214944a886cd137a06942a885250a621e224a8cad70a4a2b54228895106da2b224a8cadb15aa2b5c5618ac90a4a0cf41b38aad0caa3ae2292cac31da22b5c50f8a5112a23b5456a8ac3010a1b140d485d10a4a154c340852f19a62b341d78e0d00760ed2292c525159309cc55c45259daa2b544a88457159229445618a1f010a0cf436281a906d22ab44de818f0aa2048427f852502862b4436c873f1db13b6e12882570bd2087a4a8c95115ad3b6632b83e309e13b5e33184fc94a3294429fced515a911a627e84fb08d214fa76ac4e313793b060e98aaa950300dc0464a5194a21b341bc4a5195862b6c56b85cd1d82287c528833d06f2176c1bb8085035639b418489511daa334c1308a81012a029c02f81ff0126084c128495184ea254276acac3143e115c5648ebb15a2198c09a8ed509f613e406b8e4f06753b564de85230f113aee2e686b30a42048c32983e30cde3aec27846e58cb61b92769c66f0eff1b843bf4ed188962b5a767c24119393ae675c8eca9d9b01240f04ecb8d6a14642e987878f0e0c82764c59d03c13b1e09684fa9d87169c1e54ec195ae112c5614ebb8e461df2528ca5104de2b5a75cc19b13793a660538e409d0f14cc7284e7980661cea310c6210d0539a673483209cd704840a14e618352154272ac1a91c8939460d2855080cb1b4c0324e478bda3902716c59d1d4938462c283b28f13137456647878cde1e163b2874c873b0e0c1ce4783807a39e2369c045008e06322abc6d30aad1e060b786ea8eef194c3a24775806639e2304c7210ead0396072860905250a560dc8294849f0e24127414f806e053a3b8c00d1ca907760da81dc8ecf122c708475f8a8e3aea3aac26b1d71100e2018e988cb306d432c474986f63a1a3a2c5431cd51cb60bb8e468a9f00bc72845418d863982190c5410a9d0b361bf82cc83a306bc0e842cf86fe0b3a164c37f05910b1e1bf82c683830df419041ad835a0702143c1b1050d119e1bd8e2c871f0dec1c743a38746119a277c54309dd13c62a184f0883f151420f46e78e5a1b9a395c72d0e551c8639687208e2b1cb438a416f8eaa05ba36fc7550dbd1cde3aa87368e471d543a240018e460002369c7490da51d763af875c8e6b1d7c39a46fb8ebe1bea3b2c7770ee91d063bb87408e331ddc38c470b8eee1c2a36ac7810da91cfe3c0873e8e631e0439847178f021c5a386c7810e191d6e3ad87648e031d9c38046ff8ee21bfa347c7890d1d1d663c1868e8dd71e1c34746e98f0a1a3a2abc7590aad05be374816e8dcf1bac0b746e38dce05ba36ac6e302dd000636a80008da71b4c00046cf8d9e000236dc1950a82153c3a687770db604840a087750caa19b43a587810e2e0aa4191403f807e12741dd431f86fa0c7a191c37d06450c961be8324883b151420e44218a8a1082242c48909093ace1d28ec29d5b)) (q (ReplayFast.packedGroup 6 0x13c0c64bb183b20b82104c2090ee91f962a680a903191f8e3f187e50aed27f631f8f1b13f92ce665d8a051976131c59c42c184fe0b025d7c1ab1df92eb6038821e826315240984bab83460e625c7c123147706540a14a39857a0aa45c94a2d8a96152428d8507162d140e2a3854b0a9228b451c850314752de6300847296eb0c9c16f4b6196c22e4c15b8bca96c30a941508b988777163c24d83ba8f03152c2a6878088b7151c2a6845a969f10f45694b4b82ae2a0229bc1590a6d2d0e038821c8beb17d414c82ab179517d65ec829f179111fe23f83f90be9162e2c58e48963b0a4419d46d789261b5a55ec01501fd2abe06c80f6954b11645fd45938b263aa2526c6810a75292e22c8c088a73056c2a38549093e14e2510c5bf043d11be24a846e8f032e447558b9c8af7180c24f857a8dcf19fc31444ed8dce107a275c4ed09d61e0250dc04900cd28662a5854d17823aac60340db8a96152406d450d8a8e15242868517163d285e1138b7893df036414949dd89d22c5c58f89bf899a278a368c67d1e711b3e36886ce936f030c22d49af87360c5a4c7c54b0a9a1a8224cc5590931263655f8a1b0a0e2af24bac6650c4914e633f853892e713244dc4041808238f24b6c4370886279a3c1c9dd089e27ba2c8c5911d291d6e2a5854907611c9e193836e8e330b8c18947079cda2702380c54b0a922c5c2828b1c8df3152c4f946f78cae1c6473246f380e216fc2ed8369043d1b8e393866c81b7036c239446f8a96152423746d78c023a8a237c0db08dd0ec61d583b08d4f163456145bd8a9215342de83e88d43012c1e3438580aa3b0a1a2c38506891a6602181d08cf708ac62946678cce0a9c1548c2a8ccf30bc15e8c388bf7166c1e445f589d22c4a2e5c5bf0bb10ce609684fc85a30b440f1407980f201ec19c44bf8c7612fa2abc7010df1073e00a8092839b1bdc37741af835e07340e785568b4f00bc049457b8cf6162431444f9802a0232256c6810bb90c6e2c085ac83bf097c1388a8e805700ac18d84ad03bd0bd60ab809283bf0e1c1c481df04060bd45fa83d7169512b61c3838903be080c17a83dd07a22d3a250c7110dc512662b185d4892f056c07c44838ad6189218dc58506350ee61dc8b191e1e27821dcc4ad12da132c26989e4863700ac18d8e3887470a9c0d6438589a613944b9434592ea24742668978868712bc4ff416f8a8a02840b7431b870e0e24001859d03c90bd61c383890b4e01540f2428d8b0a0eda0e3c063001a023201fc585007d05fe02583ca806b161401a413b96060bdc57040f1870a0e24131402b838e2dd409d8bb105ea03c45c7802b040e08245d78b4307060e3408b89b08277071c09d80f1171e0a140bf86a1070a1a641c18e9506de16440ae868282ff2dd40788b8f00560a340bf8207175d0a365b080f1171e00ac14680b304122d0a146c0f1171e00ac104828d175e2dd40c481771686030c08b890c851b03c45c7820700550a161c2838306e105fe1c2838705360ad418d413b870a0e0c1468371051a03c45c7825516c22dd41c2817702fe0e0c5d8815f02760a1417ac385070e0d0a146cb7501e22e3c1c28387051a2ec417a834385760a8418dcbbf175a180c14742f581e22e3c12a8b6116ea0a345d8813b02ee05fc0af838305ea2862146c255070a05dc0bf83830d020a3217ac0f1171e09541c2817702fe2ec41ac815f0682285a12ac58d1d29071e0788b8f007a071c7448bbc838f09540e38bbf070e0e147768bad0d421a641c185cb05ea2ec434282a30cce2aec5108343155d0bd612a838507060dba12ac1c7070e0e147768bad01e22e3c01e86a10d320e241c18e350ab6163410d8bbd175609540ad868306e109562e58bbf0d420e1434c8bb10d0a0a8c333831b155d071e0788b8f037f00f40e340f1837e2eb40788299054e2ebc5df864b037e2eb40788299068a2eba078c0f10056082c5a18023037e2eb40f382f5074618fc3258bbf0afa17e412a81ac874703c41a2c38707060c4a17ac2f5176a11d470842f581e200ac10583dd16850bbe0ac8d24851b05841b742859432285c1a28a2084c701c410c41858bf6034c1d140f1975e00ac0f38185070e1a9c1c18aab04c60a142d4828d176a15fc1ee83d1035a2d0c5db86f300960f2c36b84bb01e22dd4018849901b603f2078c2f502361224078428d8b060ecc1c3838315561a8434c817702fe128430e849b092e2dd45dd855109f2046c4dc89b70a0a26fa142c021005a00a45da83b916e9098e1c38383175e2aac34c86a70c9d06fe01581e7070a0e1c1c1828f1c9e3bb43018bb916ea2efc24182bd005215f40d686f10eb617d431f831315562eba015c02b175a3d140df42558c2a1d6c378402b80562e3c1c383831e9206fe1c382ef07062a94525838904c500ae177838707120e0c4c7828d175a3a4c5da81bf05de0e1c1c18bbf0f062dd417a802b0922095455285f9050a1c1c38186d70ec603c430a83051e8d0a361c28387051e0a342ae80070e7509567a282a9175906fe0df8bbf0afa15ec4c641bf935e2e3c2bf81bf176a09545ba49af85de0e1c1c48383131f3a2c5528a4b04c7098c53c41bf949a2d0c17783870232263c0df89ae949b15e473c8b8f0afe2ed401ac0351c7126365c78e9317690bbe1c3838306220bba2fac385070e) (q (ReplayFast.packedGroup 6 0x3a04547826b15fe138c4ec4a8f94e6138c4cb46219e52281c59b84d91675145634e869514c229cc53384670d82067c3948753064213fc28a851914d6188453b43fb87f635f46b883f91b0929265478a6104ba29224b1c0511d4505562c380791ca605544b185ab1f05381e2f68f75009d258e03c85871c0d05562c28e530ab6156470385ab040205541c889630aaa3db47a949638ab2258c2f6804f089a11846ba41558b0a15640ef85ed1e26310411e85fb009e000c0aa8f8598420f7471b4e078b0a394c2ac8d2f126a0e442da8c410616381c0274f8392f6139c48d4f818c3e265c0768a6a9d033a042f88f129d03310c6bf83dd0b0a3a02646cd3f044e323277bc0ab1ded3dfe535826d12e13df66228f7b845230da7bcc23d045231ea7bbc667188d25be6bf896b047a092c5a18c8892d735fc1148d38888311044b7843512d535d66218d751ad91106138844115e53dd62fd800302a92bee57f89d9099a2bea794cf291406135c4fb4f2989ca137c599494382fa3ca412849359eea24d412d89429eeb097c1368a489ee7246c12f89a894ff253c12f8a7e9de70efc70d4eef9dde060c7794eef8d561aa4351818d1dde0b8a7b8c271129d39de2708a0689ab138c26a4a9d95fe097454e4ad395a6138c4dd496384be2a7c4d484e51539077e0ef896304ba250a547c26b04b62a3a697cd2f0eaa24d21e6c4e50a49014e2f686ab0d520f3473b800d00a53dbe2f6845893fb27f459a4f6d8bda11742aa4f6b921a3da62738524809f17b40274f6788ae28fa7b2c0a70bda068422c80c89ec706a422c4f61800a00340334f5f82160a4a7aec5830d2a1a8c32785b49eb70c9c5d64f5981223d5e0ae8bae9eab053404544f9806e13e27a4c4570aa92ace2ad85591565394e2c2855b0ab23c4c7298f491ea717bc7a8c42518813d267898f511ca717c42c28f4880a7014c76d8e5304a1013e5da83c5001a02b40278edb065609427a8c5ed08b93d2e03386ab0d5200343698f4b123d3a8e16a81e29ad33a8c7414c419ad230fc1e88c409ad30f5c1ee8d689e9f109402a83c89e9b01bc0a680929e970cac76d4f4998860f747404d7587a635d27a3cd71041a31141e983db1aee35fc2128f4580aa17ea51fc1a90ab6156404a8a3e9d470f641e88ea31afd3ca619580771db50ca635586a905220a3c19480dd03193c960ad80fa9def01c4128415582ea055403582509ddb068c0484d7b8d561aa40ab8e42960b2c146b7c18301852ace7188a3f8192259e05485ee8e33029c48f80c9175a0c9c0b987188e4f069c73644f982ae13e407b4685923e029c061831302e6068439382e288e3143c1f18e2280f3156c34e869508e228fc11d82290b0e3a4c6a98d330b0601c43428d67043a092c69681ed12ce2acc03c85ab1ded01e611d82291a66156c7498071043a092c69681ed00f12ace34a839714c216ac776496784760e5c2f8827304ea173c5598d6312ce02f45de4a3f8b0628fa582c55b0ab21aac71280c30fca029c2f74a3f847628fa1fdc3fb1ade0ffc6b543fb87f610446bd4a3f8b0e1a7434a86850b0a35747498a3f16093c5600180531e492c1634a8b0507363b140d38090960b1a545598f1514ee09ac5824f158d2a2acc2e98aef04d63b0a77ec04b0bf534be138826d14c12ace13982750b9e09bc49c8e8514c528fe105866987ba30f2238c55b0d3a1a5477e85830d0a19a41cb85871ab2361c1c682af08e208947498d3f00e208742f6824b177a2acc51f8275129610fc05e8d7e88e33bf42c186690b0e35641c68d870d2a0e5c34e86850abe156c1128e931a7e01c45d681e1043a34bc2f6824d03da11c453046698cd2161c1058f13988a1614787c3dd1ae1247e05382508cd31a7434a86851dfa157c2ad82250b0e3a4c6c38d3f00e22eb410e85ed049a28fc238c2251a7e3a4c03886ab0d3a1aa434a827304ea09bc48f8ec50256295c06b892f14c6296419b8d7d0112068433483e3031a361452e85df09fa14ac23847518eba1d4277ec5871ac93bde77b82fd05f6281a77bc525060a26ea776cb051606183c55b4eeb9dd62c0c12e8a9e9dd709cc1308a909dd301c40474e2582e205f4061458f9c2a38941fe8cdc80f3156c34e86951d86299c3428e93047608a42c78d5d1a660fec2038bad1ac201e46b14ed9988a108e05e83ed805e023a03cc69d084601e41f64ec394ce174c53b4ea980960f2256cc703050d28fe51f836106b60d9450e8ec5156d28fe56c835f06a628fc7628b049d47395c6bb4e939d2608ec11c8c8c9d27320411e8d649caf109472b41e18ab615640f0491f84e609d4749839b034e24e41b2891e9d27298c1b28a0c9d1706840614cb5996a08f46ff41e184960784744c00d043939e6125821a9c9f02b47744e498a0a3c4a71ec6b31e2932ee0ca8f288db70d2c36d4b3984be32ea262c4c516712e3e2838b8e82df0e040b74acd81422b3271cc1251db12ec60878bb08a1b147c2864a51832a29423afc6c50ebd119e36084669b4705c40be80c69a4b08cc1118da2903f097412d881e9977096c3ca477180e201140248771185f3b6c10c4bfb8c763baa5fac5970b321ab25dfc62f05952ef62c3820c80db01c40368e4097771afc2e687851ded2ee62b3855f0b592ede1058068976b167c1e4404f8d561a8c2a58111097a) (ReplayFast.packedGroup 6 0x299c6fd83e314e204d427d8527012600bc01b899718be046468b43a1948217b42ad869d04e629641d080bd18be387c52b8dfb07c6297409a84fb0a4e024c01d851587ba37c21d0ca410bda0e846ff4295948201e414a89350a2a09ac530c1bd156d283662981e11895145603c8a41052a24d42f6823300fa29845348a73141e067c3608a670a3610dc19085150e9a196c0a282b1149d24d62f682370bc209cc137893514be283435f819514ae146c3a84c5b87a6364a62bc55903c23d3c62989919b520f4c6d6493584e635b214ac1551482029c2f68079044608dc119855f0ab61564355869d0d5206840438089024e387c14a81db125605340ae818d09f62edc49a899103e607a46c7499194d2299c53984371a5d24d6139826f14be29644c88a6314ba110c49a429581120684053855f0aba156c34e86a91b4a2eb4784812b066e037414a80471ec907060498f4d00e2070448f4c358d2a069c1cd855b0ab2021c0a6815d16ea3b8422b85ee8ccf06ec3338c35054a315a621c695034e0e6c393802f01263d3403881c100c12dd60d386950e4e029c0e08f2a95df02f47224a559bce02f462d492b814e157c2ac86ab0d5206840438089029a0dac0c68127125524b60d48f3a92572edc76d47518ea20c820a2c14502ca051a36ec60f0d661b7436f876b0efa3a74345864283b7029c2af81a1010e022418881278d561aa47198f09031a3b6c09381db003d055603c8155125607a411b8db7046a0784649492b8b06093c102866b846e36dc11a866b064e33741538ca48cd715742ad82371b6e08d410f8cdd002a0a9c1498ca4840b0814527424f846608dc11a8cb882ab055403c41c18d3a1aa434a86a312c6093a0aac155038206f436d41c184de05560aa875509f224ac4968a4f046e088c048860b067a156c1b6836714ee2eb452a8cf70caa3e0415281c114ea1c5c35887730cd524b6495860b02aa1d5427c855b040a08dc111827501220cf41b6836712722eb449686b319ee1954152866b15c60702495c15509f2156c4958a4f046e088c4b7c96f057a0a946da8f5b1ba525be6948cf7054e2eb41938d04925724ac048494f8a3a29447378146925708140aa87550ab60d9c0ab8bad046e088c67b82bd1b691b6e136894e840b09d449541558eaa1a547628090819b1ad436d40798d2a1a8c03c8155040a2bbc0668e6d0e4e05cc2c3896f191a3b0c5ba82e10b5625225bac55b0ab21a8c024824b1cf22dd40f24b3b9c9a11842f6821c9293252413a894092df1a544b740cd840a03342c38d6916760f643ba4b3b9c6e3a0a56cc55f0aba1a8c39682e11dde3d7c16e40cd95de08140aa80790ab600bc2c38ad9017a02d405d85830b0a16ac10180cd0e5e2d0c4b583d916751cbe4a1872f15552b6603c8e5304092a7e139827512b92926139827512c924be1148d308ee304bc315472f8abe156c6218ed4815700bc055802f1dd209421d0c27304de10fc52c40cd805e157c2ad86ab0d5235646ab8d5b1aaa08a42038d31175a01c43b88319064e007c7338d41019a33842fc83a105522b64397420582aa01e42ad85590d2a1a8c102892f1cda05cc5248bbd0b0e32341258e79043a0c9c00682df03c9255e54f825f12f525264ab8949121a0bb4487494985ee0c0c4a4495792ae1494175891c949324bc34a87270b0e308476181f9149204744cb4a4983f209d408e8908926f24dc13a8a74860f0c1c48d492f8ab2292473e8bbd0b0a161c6108f4f125e0f4c71b8f46995f32bc11e8dea9cfb29243aa8b05035239f2761cf1f1ab139f67b78a40949303143aa81df177a092c2c38c8c840b055434a820512df39b43938eec9243248448580e9127525064a0852515520bdc4dd494192820c0c17689c492832ba41758a06926309d41378930840b05542ad855915de2ef42c2858712823d3c4b78b43040925be2ac8f4f0b0e161412582049283161c2c2855b12de250452481de9283092c7be83db1675077e0ef827304ea09844a04d6d94b2110c52f4bb780a2078a577c1551eb9294e4cb8a6105e2294a102cf7d16760f4c761415580f205541028aef072235b45db89671ad3395c6b44c8d9ef232326b6c07915de05540178391041635b2577c155040a2bbc1058a410bda3bf46b4c92f1ad20f4471bc23d1c6d2bbe0aa820b14821d54577807898873bbc5d64aef8416310a2abc55704f5259e2ad85591cfa259c0634a9395de09745494ef19e223c6c5014b3b967635c2761cd37045235da550caa104be25f2751c06f1ea93a065d6836700d536166c28d709ca739340178f551c9a1aac354802f0a9e3bc26c2c23d190534be4cb8a771d8629cc538893583363922497cc85047a35da494c93504ea098413789288eab34bc3aa827304ea24ba6b6c6ab0d52019c7a686d29887029c05d802f14363d2a59bc555089902ae055808e8eeb35fc11e8c88840b08143ba41558ab615642c381550b0a2cdc2f78f51149316142ad80c516863df44b58a4907b62cee1148d34966f01e42c3815516762cdc10085ab0ab61a8c0628e310e3130fe62183df07b230fa621cd6d07ba310a524ce83188a0f6c6bf4a41949209cc130826f14812cde2c2855b0ab22cdc7a98b37167716142ac8f13188208f47a7804f017e3e1259bc55b018a2cdc5a18f7d07be25aa59bca3f1c62)))) (q (q (ReplayFast.packedGroup 6 0x29c2f6824703ce157c2bc86ab0d520e841e18313092a0b4c2ca810f1cce199a1e0c2010ab616ac2c286a30e320f0462f83db1be102e605c8c6c852b1d242b080210416076e2ad85590bde15840228079046a088c11b85850ab6076c5a180c518520a5466141db98a6076c6d483d31b6210946d6474983c2158403c8235044608dc022802109c624ac220c5590bda06ec2ab8ea9048e079c2bc85830b0a080c3a4844103521a54577492b8d2a158402287270ab615642f7869915391d262ac85ed0376155c754824703ce15e42c1858504061d24220cc93195a337412784408e9306ec2ab8203123e160c02e80a70ac2157c2ad86ab0d3a1aa405d8ef7175a399c315812f031a037419b896f15a5155e10685850496156462981db1b5236c41e98f4f1b5907862b080210b5607842b08079044608dc02280210aae1a540d3839b0ab6160c1058b05156602dc7b4872f92de1bb601b8d7a8aaf138c0f0827304c2158403c8235044608dc1198021008a160c2c2820b0402155c2f686ed0626029c48f81e70ac2157c2ad85790ab21a7435186851dee2eb41e080bf092a05ec0898e3305a6043c1e58037066e25bc1e1ca6318ae319c635802d07851bb62198a3f087e2bc2342c68519711656053891f0ab615643518bad078202fc24a8113021e0f2c62b44958d561aa435182e3065f0cbc0c643c18e3237fa0f0c561004216ac2b0804504e6098403c8235044608dc01086950e4e138c2ac858503c2080c1e085950bda3aa424a8de107a2379224ac4e30d2a1a8c08d84e71602137426881a91c8a154457c8afd017a12dc24a8c788d33115c72a466b814e1a543938561018e1cbc6ff45958d2a1c9c2ad85590bde2a345488a830152115c0d482f7018e2d0c6ce43c180be1a5439385610d460b840bd8ad90ab615642f783c11519078634a8727037608340e485570bda075412581e1176a26422abc55b0ab217bc7b38a8c878306a479e40e181c206321d7c3d118d10e8678a85fa849f00b40128cc2808b01e401080450742156c34a83c10bda08dc6db823503be093c10d821d1bb60c9c0028015194a29fc07b83ae878301e402281bb046e08d41e04441998e0acc1e1c053039b07340d643c18ab2161466183c108ba334a1e0c3db18423aa41e78cc6876b044c17043a18b56160c13a824f0cd63daa14ac42503a30f4c66341559bca190470e40479926331c1e183c103a1011603c80450ab615640238233046e088c0aa85ef1686314c0ed82951b61076e1ed81da82ab17b422e85ed008e2cdc0aa41e198a6092c62540478d2a394c7268ec51e05011603c802103c20ed40ef8233046e088c02285ed0d5207fc1d0804708990ed611182370466077c2f6845d03be17b4220815483c3077c2f68079044608dc119802104e609d44ad843f03c201141d0c55b03fe1aa472980471bfe2cec6d241e18bda256c21f845d02ab15646368dff1b62092c2c28e07017338341e98e1880a7165434c4045805e157434e86a31ca6018c726800f008a07545d88f031db604ac1488336808f00bc0318e4d008a011c7818edb034a3c22021cda71b560f4c628402180f2055402983a1004208d411b8db703c2324c0f481a712ce2c1472b8cc70086165434a839b067a10cc1c580b10ab6156405c82470bde086c22b836906ce0c9c5398a77141e293c6528195054a253a05cc55703a1008611a82371b6e078464981e9034e259c5828e57198e010c2ca80b904c2074437a86ed0b6a078434a81a707361c9c2ae855b0af20c2c1948ca50042019c7a58e888043008401881ad075f0a9463c43a180a6055403c869d046e36dc11a824f1482078412685ed1286324c06b81e9199e0e845338a6907c629c427d8a410bda299c0938a8f0a4629ac1da83af19850e8611a82371b6e29042f680d7199e07a4126869d04e6296452b843907c6334c52e84fb024e116472b8523198e0ed41e88cc28383064c1ae8748824f030c7b180c480a7055403c8559046e088c029812703d207d450681c11256310a0e0c55b0ab22d0c7668d88824f1a540298155034e0e6c3938079046e156c2ac8127186a3d242f78c430382000c01d8bb518b5049e029815500f2088c11b855b0ab2049c5398a67125a17bc5a183a1017a11246d843a1834e0e845594295884a0a52496c695034e0e6c3938223046e156c2ac8a4f1256070401b858312dd24ae34a81a70736021c0a68b74824f014c03c8223046e05542ad855904c2049c2f78b43148e290c2278db1017a0e862128c53052b36b41e981db8b0a36a2093c695034e0e6c2ac8127005e310c7a6808716e9049e2f681a708b22aca029c07900a609ac1378a6080a7055414a81a9148217b403c8223046e08cc2ad85590742014c70f8a67024e24b405e8934824f029c2af869d010e022409381db125605340ae8a7709f629c4529850f1bd1014e0aa8079046608dc1118295074229042f6855b04e6296470f8a570872014c682802f017a024c0388db09a0b06a40538559019224d649a891f009e01c4049803b18b7315c63583d118cd315e1ee83d71c09298e6c88c5b189524d62c28c5680a717b452c81a9014e157c2ac86ab0d3a1aa40438089024e24ac0a6815d14c6063427d8bb70bbe29740298a5b0a1e3bca1d0ca410bda156c34e8da5175a01c41d08a691c3e) (q (ReplayFast.packedGroup 6 0x2c32245c7670916122423c8d2695f3114c5928af188a6112421a8b2c8a23144428d8b30953b2ba46d840c5818a389453d8a9c94df265c2668a6e8ea31afc3a84ae995d208b47674ae9991208c469c4ad38462090c69941cf800e073a522c25d1489165e2cb85810b61260603780928cf730a433d8c44890f121c70a847b1c1d121e23c84871c511aae0dc86aa8eeb1dd411b8cd3046a1dd2493c50716251dc64938770927332e46d2822b1ac9249e18289808e93002400b80928b3f1a8c2cf811115191a3e49c868e89ab13543a4892713e9288e43c88c3101e22d444588e50c5e14443ac493995a60c1449c46fd8caa048437e866e8ee3288c178898a8e430eac00583a5003a1c5607b84a48c13294430489bc8d1f1dc43f9437d86fa18bc176827f0d1e1c543908ae5977e05ac1914403989a382420184170826382a56cc625095125962e68f3e927b259449e414781d2051a55dcabb05da2b924b2cae904f22b62355c6ab003d0bf657882fd12ca0c0c48942fd85f60bf448e4af18a4a252c182890c95d32ba45704aef805e018a49ec953127a2552574c26915052b8e3dd82670f4d2b661328a84927b099c49e498193060bcc4c04ad392720bcc3e84771914e0bc443f46ab8d561aa406e80e08d7b13844dc413382661dc21c7c6bd071d2b2e2e68e489567180c148442b815210aa09dc9c505e6276202bc05702752a763f28458951b167c1e24a7b82e635ba508c897086a2252506c173141927f67888f1c898b131426a89fc828f0d545088ad7028d29e6795809083c31aac354824b049a0782342c685188917062e0821c94ef01dc0c64a75846e3692538c149012529ae0b88ed094d334946b182251a71287e0be833a936305cc4d849a18a3a287c534871f047a1b7c02345ef8bde097c13889a094d30d9450f8ae31e7d299e03e8e2494c70bdc53c4a6199be08a4673497795fe09c44bb4a5d8042259a52bc237046a31e252acce9046e34a2529c52f175d293e72f87c4948f00e40354a43845234ca51fcd51193d28de78f8b3c943b08dc1118cf692731f5c17b8870904313943c747978f2e2294135882a8f2f09bc139882086271e5c13a882a84f706dc0da81b91dfd0816102826f04f50a56189829487870f0c1378275127124c64988f7e942b165c2d84a1183260d541c74a0f836a06cc10647598a8a38e432b8758941b060c06449b18306031a4c8c171073525ae010896a92fb16e42eb496f8b822d0a3acc7410eb125ae2cb85ac92cf16e42ec495b8016006404944b783563c8a1e4c75f06f1044625d84b702220f224a7c3ab074e12da4a2c27d066d1cb61848edd03a61cb24a1c02f00cd24ee0db81b5123d24de33f8626926b00842ec46ef8dde25aa496ca7b04be252a495c5d30929249e26d8a048f0b01d410e477f839633aa3a4c4dd09c6139c59a46ef846e1bba397c0ed01d6284238cc60d0c1e26ca37fc653024619b437ec77f02811bde30985248deb184c69446ef9b62088c6bf46ed934e13844d546db843a01d406146858446314a335c21b0ccf36dc64645ef9216097448945958d82066428c8e691e1514b62968ec68af30c9c10d45598a860e8a2abc11305c5125635d860f0a3a29441b1878488833bdc76d43c394ee09b44be43c187860f0450e43c381d203ac56543c181da28da1d1c37f0ded0e86130827512750ca61368976862709bc49b42d38cce3dda14aca7504da25ea13dc6db0409093e1278c7f04463252127c235044e34c2123c92704be28520edc2271905073613082751289055613082751279043e72f85da816309ac4ec40218b02008203cc9d904e2246a02bc30505e22ba2027c105177d011e0ca834d1cd501163608e6908cd008e029802309c62a72011c26104e6138c54640218ac20114011804f00421a5405840238ab2013c2b080450042043c2f68ea9048e008c03c8235044608dc11981e70af21a8c2c185850b56082c101844104e627444ed843f02aa0efc4ea83b500ae32b412780471382073202bc05f00ae02f405d866b14a9043e2b08021008a013c011869500a602c6105872680a7014c13082731341014e4ec825d1351013e2b08079044608dc022802103b6029c05881a71cba156c34a839b00a61bb412381e70af215642c18585040225bc02783c28163158403c8021046e088c0ed8053046a08cc02286a3016216ac087868483c3250c0c6410f8ac2008403c80450046076c05885ab0b0a160c48f82370446029c2f682470466079c2ad85590d523bdc5d6810f04f602fc0f0804f0ab615e439783c284f728fc73b8a02821f076c2b0804500f2008401180b1123e156c5d68ef70b5616142c182370446014c05385ed04661aa4139810f017e078448f855b175a0c9c05f8433014e0c4c4d886ed0b2a199a0f0c58518be37c41e983a11bed043e1398a3f13ae13844ed40b1846e088c10080538376155a011c56100f208d411b8045016200840f3855903c21d2414a82470bda043c1c5827b0dfa1bfc37a86ef004607fc75482d31926014c66342d383fe017c0538ef71e56024a011c55d034e029c184869507360ca412381e70af215642c185850402013c531805318d638746e580230745043e14a856100f200840228233046e1d2410580a70bda049c1e080bf0ab610cc100891f175a01c42d585850b06) (ReplayFast.packedGroup 6 0x3262b2855d0b65031e06389db019209c448e40c9874628144f4844914160e8c50286dd018e276c1ad83a3140a031c4ed80a712d6095c022826b1d822662063ca0b074628144b583890fe61fc437c891d014e069c12b8e41059e04c432886550ca6273450082130a9204d40c681451316294421980c70b4e03220a2c051034e029c1c48367072a0cdc16a80dd062a04540ff8c9d1cb904c64b580a71c82083c2928257034e282c50283610d1604c44c587190ef21dcc3888717028a10cc38181c902ce059419289cd06ce376c1ca86971b860b94784827d05b20b1c4e3414592d6029c12b81a707121fcc3f880c7019201b404480491ce227f2098c36112d6029c720820f04ae072435a83890fe61fc428e8a510cde10cc3bc877d0ef6031c06487110dbe1bec03e806d005e012465d8b8f028a091400f816b14020a9415882c7026238cc4e342cf8df224741d18a0514161d3c3a687110eca1c144c582cf0e33149450586b506c21a2c36e866e859f194432a89cd02560d9c4a282ce8e0b1d343b2874b0e2e1d3c388896b0df224740538e41041e149450583a3140a1ad428e89bd06c627343458ef50cde280409a8705059d1a2e2e989e8859f25ac05382570392069c1c4868b0ca628042a4818d02060b3c4e38edd133209bc5034705941614941b183a3140a14743a6865b0e0a051404289e88e0b1d343b282a91c7a281a381cecb13d10e8e1d1891d0df309d450343a3940e0e8c74786f087470e8c378c27313b50e8e5058a070d6614944b5839d1c9e1b3419e80a71c82095c0d48547071209bc4cc872d03fe271c7188e5d08ae01b44f880d715fa15142f186ad0c5a1bc41b3815d1d8e27341d18a008de327a419e8a0b13160ddc0e78ebb065628040c684fd096604520b4c3e30cae049471c82ed0e8605a439a841e8dbb14644f44671871614945558f428c870ddc1cd462f80ae281a278c44f15950c8e1918a0313ca10e44f6432392da1e0a176c3211d0e13c2166c68b064504fe4fb813f04ea245209fc2cd027e083c1768617814e25ac72046158d662592166c2cd13ed04fe09f82ed934a09844fb413f827e1cb430a413f93ee04fc166cf2d04de264a09fc1a7059a27ec36389f91cda0b944e182ed139226cc13f8617130e04841a6831f0e361c445df81670e3a1bec38f86df0ed61ae4317864313be02142e88245057a04fa176c2cd13f61b1c0d3836907350b3637c89f70d66270c0d38617130e0e0c3ef87e106ca173c13782611326269479680a713f225ac4d9862f05da17e430782571392072436e86710ef21c44166816702d61bc40a1813314cd1be630b89870a42277a378c10302121be40c646178346185c4fc8f230c291b46053891f1c8206342f58bb68c2f18fc72f89fb1366189c38c83610c2e270c2fc89c906ce27dc2e785db1c01185e4fb826f13261cb413089a48c2b264c13789f68bf30d2c3b445f78d962cda03ac21900ea29da2eac8951126007a2d7c7db0fb2007a2bec5a90b5615da1e2c5690ac216b20ddc1bb15f237241528d20870f159c2af85ae85eb15bc2b085d484b315b42af85d4835b158c2ad85ac821706dc12c40e1870e042c070863905bd033e01880fc805306b45fe80291746082406742878b0e2b0a0d6c02900822e8a068c54b0a9a0f12067c0d116b100a62fc80cf0052162411986d117d903462a5854d07a60f1460240298052033e1118bc6805300a411a8b6c805300a411b858b183100a603880d117fa00a45e98327144217e2014c2f51836033c2fb85f909220af4014857d14420c6414387050e061bc43b181ad0c2e18540f386650c7e2b9624c8eb485eb03445c4823516da01c401b82f48bf308dc60c40d184662fb2067c0d1019e2b922fbc5f90bee2b965e9875b18252446487891104fe24323b4c2ed04fe18bc32a86b10c1e2b943b4864295cb1c3438b8ae48c3f05cc736461b8c3e186c2bb43c58b360f1259ecedf0cd92cee0d38394966f0c2c5d5414785f6051a59ac59b02fd2cc609a8ed6885f02a42174abd800a2af201cc0390115067e2b185d8808b067c0224b2d870e18e43564b0d8c5a1a8c16681c904ad2c1671781e495f32be415e82a719f92bf61968efa95f333941548d4495e3158c2ad85b28def181414746118dee235c482861110d91bde37b88d50c1e2182574c2531c8202b40f146f78c1a1bda569ccd119b6331423f8cd6953f081c08045ff8b3a078a2fec5ff0bfa1ab249bc64b126d03ce07980f51d7d18d631a86330aed2a763658726951b2fd42d64385870a095c2f68a8c92f7181c00f8ebf0092095a12cc1b504b124e62558b79094911b6300846c8ecf24e41388766927324e44ae497184e225ea49cc27312e11d9e54f8af68ec3292458146e38986235232ec65d156e09d44a5465d84e63dc22f9c3570d6e1b8c78545b78b76175a296c6c91c8913b62cd85b082db0f8c2f186b30b9a143c32985f30ec21c8c39b84f102da107a027c2f7009d13ae32e852c876b18ec1da445386d616da212c54309d5101e2a284ec87ef10945da43f5997e08fe11f8407081e0fd465e43f18352154a116c22d127108be5748a9d19a608ac6bf422d845e08b211fc23f07ee1024705423f99860fc4667422f848608bc11f8c7a845b114c640822d192d114e1208ad2887b2be42298af1087a))) (q (ReplayFast.packedGroup 6 0x397c11043879cbe200a189c0470ae2157c30483130c7e189421d83870e5a09d443e4387860618fc2af800b1c6a3a9c1c3881d062a01640de8c3a870f0e9c1d584bf0c8601641c346438c1e157c0058e350ae200746238361037a31843fc815b06ce0a4c169443b874e0eac44084bf08750c4e304855f001638d4023860d1d4e0c4c440882f120a06f402c82ff061630ea306c72d100621fc250c1a31e450c4e0238ea70942016418944a18abe002c71a80190ada09b43fc882d103a17dc0ae83670bae128441546098abe002c71a8047003215b41d383ab0ffe21b442b84bf0e5a218c753881b00b2134c29285f702ba0d9c2eb886b0943087c2e7867a8877134c471422189a62032013c703011a0884013438789a6208a082c10506fe1b9477c41698a8a1f720a1c4e30fb9009e02384ff06620e1c3968275004d01fe2e7860c804f01fc09c83a90756231c480887d08760d940a188e9166205a444788f10caa009c114860882870dfc04d85450322048c0a186d90daa04143f74387870e011a21dc43b116d0e1e13a826d10550886381808d02720064005808b04421284321830b070d190e75e86c70ae2007400980190ada159c14881e30e0a3b6c10f81750cce1a041cd44a18ae200742af80190ada002c39682911c6a1c1410f85d90ccd088609c80190016022c363855f003215b40058221072d04b61d28cc30752333c1d584a1119e0f8c45e4047808e1ee436683310f5e157c00c856d00163a3c09687930a66376c0ae8762825b3a3c2af80190ada002c09c808b025a1f0c110c3690d02087c38c412d801604e4747833d0f7a15c400e855f0ada19942e7812d0bae1ec43cf80ff0c5203bc37a41698d9a06ac321412d8a461eac75d87b4808f1ef411087a50d7e13fc0968793032a0cc43d7844306421d3432d8169008d0886096879306621ebc22183ab07522cc43da81230d7e13fc0ca83210e9a196c3cf84ff06be28ec0b4c0850f5504b609688210f8104b627f812d03463c8c2af800b0e7615c400e82910d960cc43d783a90f7a178c35f84430442114c27587ab0f4a05a43da42218abe00642b68ddb1d8a175c10f815d0ccd04b60d1812d19961f02096c3a7075612fc26587b2811b1c0c04683310f5e1ef41108baf0f721e3c365844303361dac0968e5f1bb63b143da87c30f4a0cf432b85051e311dae3c784d90e421ec2110c7c1175e20843dc408d8e06023472f82208e9f1d3c47a86bf11f91d3e35c86bb11e108863a781a31e46142c1104763843e175c38cce350ccd18362e888ba8a1715c42af83a507561894251440383460db474f42218e9e04b40d18e5f1e4615c42af8623003215b41d2800b07520eac04785dd0442100c45988bb1172142c3068e2b047a2b4a046c0190016023438c4761899a1f123a7c26d0625197e00c856d0d3a197c10f8e408e330e941d482750e321c762af856d0bb11c6620188b68e0b1b1c1b489911d191c0e45282750f511be6293812c8ca3228432884e1114d194626482c9113513de00e80130032002c276c3e30ba90cc62f683a7075202bc21842d982f605cc0b142c98c6e253a096c12d09ed08861d283a9080622ba0bfc4e5099a05fc46a8637119905fe266894f1199044e6e18ec481830ff445740b1861618e416f81731995012e03485b50b3605fc1108efd1dca38b42d180af1c8e17b42768f610ab6087c08985810df20e244c7804b05920fdc4a182d9018209bc11086f909da16042da859b02fe3bf47728e2d0b4602bc72385ed1ec2156c10f804b131e0b241fb89430712044c16c80c10162138c32840c181822a3a16cc7e505b20cc43b782de8183030432884510ee91be602586f88df73b945da825689ab12ac26a46f18a4a1af627386bc87ef069c665422180d216d41108a9d1481088627685870b021bc42d180bd0182012c1fb898f0c9a29041c1839b0d5a3d8411086668df300cc03340278a3a06543c34025804a321c0138d6a804b00940168cbc8b47168c31b817e8443171419682208de3012c5208383034e250c6d189b10fca3bf20ddcaf9037516ee2dc85bb0d590cbe520875512d60c92124c24915b6288216cc2d9065d1b761e0898901de26ea345c6390d8519be2dc85bf1d31194631d8aff04de297a31dc26b04e629ca2e1c4e5144d120e2ad84828acb2bf41c986ac85f70bec2b282f105d62ada086c10d063d169e6ab82371bcd15964dd82e713b1155e3b08a4912e1035e77280d689e71a5474c42fb9552271417d8ae0894311e466a4449804225f21f7c06d01250e8e09f89d2864b029c12b431f8c6e12ea16ac1950a0e0c820b6c43902d90b3e2df8bac85931b2434c42c7867a08cc74942458c76155a0ddc1bb1ae5084e1a5827f1cca3c9c771420f8b8613cc1f7416b8092080c0334167854e0ae415e8cfa82cb059415282b71b8d059668c829f1a0d051608284a1009d04c674b8624818f281c0a28165140e031c0988ad50de104c64b580a71c82083c12b81c9140e031c1c4833d04de26640e989c702ce397c39383690262262c29282e503fe2734090827f1cba0c7c036871b15fa1c443568f2f0a9627fa0b3c6f1140d059650380c70d8e1bc20a2c275123904c619e896b014e39041078257018e397c3938369131614944e6812105ca072431682d7138e09fc18f8f270591) (q (ReplayFast.packedGroup 6 0x15b41d584af070e0acc6458d3b046212b46c04387874a0eac1e88dde86e70b0c1d383ab08120e1c1b8849f082a0acc1b94415874e0eac6e884af1b9910261a885710abe15b42b387e2870f0e9c1d5836b06e20ac41b9cdbb095e36fa1b8c3a7075635342578d4686a315c42af83391d5e182c33f862509a20d421b5c3a70756340c2578cfe86a30b0c19e84ff0ae200741d483ab06a20a44149868b1662238c46c86530be6011c1b3880d01d2063c37f86b5073a236a1a8c2c3074a0d446a28db91b920ac40898cfc86a30b0c19e8351101a3cd40ad852b11b622c446c819b0a6a238c1b58ca118e20ac463e436b881210547244351803a002c1d3813901d203dc1e88cfe85870b0c19cc15b02d90b0e19c82d105850ce62b8855f0cfe18941648863062713443e742d188ea00741d2800b07560b4424b848a85a311d42b8855f0dcd0b0e7578860845f056c07b4113893e044a110c63905b907fe095833283f70e6434741e18d963a120b6c01d001603da09bc0f7095104b607485ae822700740058496811b1b2c1cb40838d361a443274047808e194203fc7450d120b52023c0471156020c38140478ca2011c404808d0a6201fa046c8950cca023445282590b9a011c40486f9113a143c01383a91c460f8c44b84570f35023602388090df2227444a850f034a19941d383a90aa61a5445282590852173470d88971c4e106c7114047914a011c4508195112a148401388390bca17342278750808f009c41c83a707520eac0238351110a2cc40898897114a09a404687a88227227444a8521004e20e420c83e30eee1d0c39a8a111599011e44a88a5004e20e41d383a904d21ea40238897011b115c2154047804e20e42e685e50d6614841d483ab1d7610e444e8b31110a18543ae877a804f009c023808d022621740138047011a044c1d583a9025a2cc444e880911560d8c1988897003a004c00c800b114a3aec2ea412d808e009c0468113101222ac1b1855f003215b400583731c6a087c2eb895b0459044e0d381130e5a05b474c8137014e0e24096839506560782096c113014e05b4096825683c300740d380131cda1a4c34b81fb0319044e053816d04ae002c50d811282db004c005895b1cba019c0d38695073605b40f086a3003a004c39681fb929e04520b6c95b0abe25f40058718826f069c00c856d06ee087c279839a811b011c01380a70abe00642b6800b07520eac0468ad51c6a197c1b4821f0e3a04dc27e8f4d0ccd04de56a8369003215b410f8e990d52029c76d86c70e4e069c1c4801d0ace04dc0c68963025b07fc089c95b1cb90236328802701071b140d485510a5e01fe44c84dd0fad011e0138047010622ac03f8331112e029c2af80190ada002c45285d70b9e044c0e9891f064a3b6c3518e35011a0c9c16e830d12d5044e01380470f2d020e2af856d0bb20cc40138047112e225403f80a7003222942e8811306d61e5c0e98eda80ff01fc01380470662225c2af856d114a020c44a85d90ba2044e1d484eb113a22541f18dfb0752157c11c8233199e3a546be4083804e011c452807f0abe15b445585d7004e011c19888970b9e0ea41d58083069e2214598889d02da2252041c027008e0cc444b80190ada0ea41d58dfb0226087c74c869d0672020a089c331004e011c44b801d0026006400583a907562cc4276889c811b00642b683a9075602346b28dfb0446044c6d2408d87520eac119834f1afa02344424113843e0236598808389ee227203fc027008e1e5c013804710e2157c00c856d00160ea41d5807f043e2cc41b5889d10ba38d4013804711560cc444b81a1014e157c2b688a50bae173c041815d01861f5c175820b146d020e1d48471112901fe01380a70ae2007474c82510d3a020c03f812b1639020e0d0855f0ada057406181fb095a199a03fc027008e22141d483ab1d321a7419c889d014e09440e48695067a21c4198889710ba0dc4732871b0e3e1c443918f41114e01fc30e8899112a142471c407f8abe15b42ec8682808f06840538571003a00642b68f2b008e0a442ba80831e4601fa023c0190ada1cb41fb804706ce01fe10f8616808f029c00c8f2b0342004c2b6856707360e5434a82d11d32020c10f40278e06023401382210626011c03f827510d501fe2b882c3003a0a4403f408386ce044a03fc55f001638d403f8331003215b40418453043e117c2ec808f045d020e03f80470662157c2b685d700320e9400583a908be023c1fa8275116d01fe02383310ae2157c00c800b0a4e14c4299862904b2023c03f88d7115e234c2e78083025901fe12c83a5075201fc48088b70c26174c2c7407f80fe0e941d584868627011c409831304ee1fe2189c571003a157c1d2800b07560c4c18788150f8a03dc27284df101e202c2978ad886270e7440784e30f890886013870304420232117c3a507520fd411788b512d222da110c55f003215b4005822106261f141c3843b02ba0d9c3b1443b8ae2157c0058e350fa21cb418587f70f9e1f1c3f9862506c2183c0de8d66870f157c2b685d70abe002c71a80190ada3a6c0ae8367043e199a189ca4f0443011c18982210c1a3a9c21d860906160e1a304c55f00161cec00e84030ffe03dc3fc805905fe30c461d82b7057a316433f8c5c8877397c40a422186260e9c1d58387097e) (ReplayFast.packedGroup 6 0x99c45f843707c6011414c8d608183236c2b8855f0ada159c096407f8ae2157c2b68567022601fc06080ff101a078429888db02a604b609688e082a70784458853111b605b447185710abe15b41d285670756218c18984a902a61f8c0e582670b2a10dc45f41cb8ae2007400983a50ace0ea40138047108617dc365839910ea0a440f2830f1046072c6c58d8d07fa3242189c8630a5613fc305822b03d3011c3658ec483c323342b8855f0ada159c26e87e283471734243416d8ae2157c2b685670a6a14fc1c040ff818207a407f801d0026006400588b5099a16ba07fc0c103d20e1c1908113018207a407f8313099e068c26687e1022603040f480ff06260c8426781a3099a1fcc1908113018207a407f83130f9e15c400e816d052217dc02383570fed05b61b8816d0572127c20a41a391ea23e44338357008e07840d18f230f72209c13b88f0864303040f483130a6a1022189c761101d07a60f482ed89a2130c3f04137874e0ea41d5813683d314c426887c4826f38842578e1681ff04dc0f483fd05d9030607f80c083f7236c096c4e50fc503fe31f8bb8818301fc08981fb0182238436480ff119a14bc29188b111c623640968293852622fc75d88de85270cc434c88430f6609a446f412d86c6218a07fc1390ae20074009855f0ada159c005847501fe04b4013804710863a44187830b0fc603e441181e310c621d4148835081ff11d400e83a500160c8420e80ff1a1904b61aa8862818307ec08980c1025a0a4c1ac8046852704e42b8801d00163a4418980ff02da0a4418586e282db0dac15b8370825b03040fd813900fe044c2978359008e3a440968363062504b62b8801d0016241418587f710da03dc14882928183044c00e80130032002c09b81e905da0ff4060816d093e217c09683a7075610aa060c13905da107406081368857343c2578d12883b007400583ab08ea0c8423c80ff1a2510261c388d1071f05fc3f043878982131c3f54381919a236c26c87e286430e941d5847d091237ba0b6c3a5075612a409c816c85db0e941d383ab1bde12bc6f641fb80fe07ec46d82d189a21faa133c3311086099c46f41fb80fe07020f4c3a7075632cc2578cb6838313240afc5710abe15b42b384e30fc504de1d383a9075637d42578df88143048c0ca81370ae20074009855f003215b42b3800b0fc616bc1f1843701421f2c01386c106420bb43a5868d0e621cfc20e84af09dd02861f18381159a179c0508733080e1d0425884ee826f04e400e83a500160eac26688e10c3a04da03fc11309fe0e9c1d483ab097e253c25c82c90c5a1a4c34d86a3020605ec0b9818309fa10c40fd837305961c4c386872502be1fcc47588c905a220540c7812302de214401381c1120a07a445c88f507c610dc03f42d185920e9c1d584b903060ea44a786a3086223240bd869b09fa23ac3f9862d02060dcc16587130ea60b0c47a853109ba2352161c4d9033605fc29a88b9120a10dc799415f82260e9c1d584bf129e12e40b9818307521a8c218817b0d3613f42b8801d0026006400582c3071e139426b87e70fba1f8416887c502be16bc24f8291070e1f3a168c13905a10e3e08982c3129e0e9c1d584bf097205cc0c183a90d4610c40bd869b09fa1fac47288c309be23441688571003a0ea40af88b5093e0a44433838787c6373c6e282b91a910b0e4a783a7075612e40b983a902f61a6c27e801d001607a416183870a7a03f40af43878a62139c3e242c3929e1a4c1d383ab097205cc31684bf059207ec081837305961c34392871302f60ea434d84fd03061a8c1c383a7075210c400e80130032002c2d788b3115a063c09182c302de20f20f4c52f03d10e1e4a78693074e0eac25c81731c8a10cc31684bf059207ec081837305961c3439287130e6e1c8c0c183a90d4610c40bd869b09fa13fc1c787e70fee0e1c3ee438f874e0ea421883ab09fa063c161838f08120704214ce8f008d10264658acd11d90e3e42a883f108e0e1e1f1877686e70e9c1d582c9097e1f44273887e83f70b940fd407f8ea61c8c03f42d1845e0e9c1d584b903060ea44a786a3086205ec34d84fd097e1394407887911ca230c0c7812306fe013c17b8543028a1c34050872510920b0e0138359071d08be16487f309c21faa0f4c2c903d207d626e84db0fe507a616488d509ce1f82089c4ff074a0e9c1d483ab067a0b441618113097e253c25c82c90d3605ec19c84fd03d219fc254887311aa1f84467804f02fe1c4c46886df0a7e202c0918ef883d315c42af83a507561894254887311aa1f8446788d70c22013c32986b10cda1d94387411385a2044c46684d10fc1044e00e800b045e044a0a0c3a907563adc0a08887166223620c9c1f503d231220a0c19302460502089c1130ae2157c757867f0c9618921a8c0e90efd0a4e40b88e301d20daa115c5710abe15b42b387e311b2238c32985f282270b0c2b8855f0ada159c1a883730fc615c400e8293064e0e9c204867f02260e1c214842b045632ac1588c748857366c1588cf2870f157c2b683ab095e0e1c2158c8b1a7608c42ee8d8088570eac1588c77045633d2204c571003a0a4c19383ab081210ac2578cd71b0608ac6d9442b874e33246bc822b1b5d10261d3840908520acc655822b1b3510a61d384199a6e089c64244098abe))))) (q (q (q (ReplayFast.packedGroup 6 0x17145a1404780fe011c1ec83ae80ff011c63183d518c9011e1eb83df07ba380a013c1b9036e198c19d40258c720b8200ec2e51cd9006636387268027337c67782a719f1002e1b381fe800300741d2800b0756000400c8027071e129407380f7075600041d280190026009c1c784a50592009428540278032004c1648080804b004c16483a7075612fc0008571003a0e9400580fd0522128c229860b004a0b942018aaa804b00641d383ab002612e40b98001129e1a4c2a886a30752060c21880a10d3613d4081862d059212fc01287f310fe23ac29288910336049413f82cb0e261c3c0b7870b10a20b0419f8026804b00641d383ab002612e40b98001129e1a4c2a886a30752060c21880a10a8a1a6c27a81030c5a12fc27286bb0fa21f9c3e787d306fe195c13f8bbf0e1e1c4438586e90582179c19f807e80330e9c1d58013097205cc000894f0d26154408182c9097e00741d2800b0fd623d443c84df05ee009425184a50c16039c58d801911f203dc4338453111609fc5df870f0e160b0419f8e5f008d006600083ab074a004c1d384b902e6253c34985510fd60b2447a84df004a128c2b8855f12e9004e00085710abe15b42b381c100261f8c46d80190a7e394428588e109be233200cc001003a0e9400583ab0e2a0704009880d0ada159c2af85710fc6000400e83a500160eac46680f901d6121468f84771a39004e00080130e420bb2009c0010026006429f850b013d004e0008e5105a10006000809d0992004c00082d1013902860a188c280270004009809c813f133c3714001800204e405080cc813b0274000c95b00010276089800102ba10a400085710abe15b42b387e3013a056404f80c109ba2332060c4ff0a563abc431860b0455027e0b6809d8182238c04f809d11b5027e406856d0ace157c2b887e30332000403e84ff0d82027a060c80d0ada159c2af85710fc60664000807d09fe1adc04fc14710c50276000853f12b5020626c812c800300042af800b1c69006626788f480030204000801905a10206264800080ff009c3e540198002004e267807f0d920bb4297852304b2004c26887ef0fee1f9c2e6813707c61f7419886990f9609a43c74013803a004c00c800b09a216ba03fc4d10fe500060408001003a004c00c800b0b5e0b2427388b8804b05fc4684001874e02044a786a307520eac25c8183086205ec34d84fd06e60dfc08182c9097e01fc27f839f074a02743a7809f01fe054c0c780c111ea23ac46488fd089e0b541f1874b004a1cfc00040c1831e04e41d483ab09fa09f41cf83a509ca239446188f102460f8c21c85e3004a00045118747066e1b8419e8ef910cd027e1648140813b020416485710abe0e941d5809d013e096406087c50fde1fdc29885cd0fc2188c24340c18592034c27380c081a709642b8855f074a0eac23a84df0c4624140d188fc813f14fc29787c509ba202a04ec081059201fc13e815f09ba034c040807f04fa057c26e894f0d260e9c1d584b902e639140818373059213fc04e809f031e10cc1bf839f074a0ea41f1802500021d0c39a8ac909ce241442888fd1d760d74013415f82720e9c4a786a307520eac25c8183086205ec34d84fd06e60dfc31682c909fe00741d2800b0fe61f9c3ee87ef0d72178c3ac87d3066e0cf475d87f70a5e19fc3f080f90915034e29784e711a9027e1d383ab097205ec1d4894f0d3613f416484e711d502761d3894f0d460ea41d584b9030610c416484e71191000609181b10e8a13bc34680d3030a101c39e809d013e00020a9c1b1073e0e941d487eb0fe61f9c3ee81690d760654091843707c60b54012874b0e7e1b54277809d013e034c3678184828313743f5812d89ae1fca07fc3a7129e1a8c1d483ab0972060c218817b0d3613f41b9837f020618b416484ff01fe1fac3e287e10fe61f9c3ee81690d7614d421b83e30fee194c79b87130dd6179c3e5802705e62c3207fc3a7075612e40bd894f0d360dcc164827d0ae2157c1d280ff09ca203c46885350c4a219c254827f02b60cdc44540ff874e253c35183a9075612e40c1843102f61a6c27e82c9097e235447a881511d623240cd8535058610dc1f189050e961d5c398872b159221443388026819b0b2411784e309ce23d2050c2c90142030427387c50a621f82060c8d50a622052050c2c903e902060f085710abe15b42b380a10182033447081fb11c61ac419e84ff0a62148c40688b111b2194c09180ff0f6606440408b3d0c1e218a07fc8b111c60e941d488df04b23aec1fa8457117d033605080c111c60cf406688db0a621b24291880d11620a4c46c40cd81420304471833d0ae2157c2b683a50ace0ea43f1819b0672218c757860b019a203429588b10bba23642e9823f1c9103360cd86b509fe0ea41d580e90dfe236459888871162048432a80cd0dfa103c59e40c1874a0eac33f83390951028605080ff11c5028605080c1101a01fc13e88b10cca23842b8855f074a0ea4431862506c6183c6518df307fa37f207fc0a111c215c42af856d0ace14bc0fd40a18182203427f863f01fe011c09688e30a5e14a446d88d90142099c45f412d8ae2157c2b6856706ba218c3f180e91e162b5c0a0411382be236a07fc15f1d1e236a060c07f09fe05b4298852b11c6236c45888d90182218c0f483a906ae) (q (ReplayFast.packedGroup 6 0x10442098b6e805b151c2a4802d146a28c42848a3c805b151c2a4850d005a2c52013ca2d0a05006e01780648023161c09a4009878a009c00d801100120c3c0318a0e8283160c314407b80f6171c10e41379e2e14fc5364135840e0712099c9830b862892037c06f14e104b62ce81b50b06192432285fd0b8a034a000c0011dcd04ae000857c8253000430d4125800225ea079c00101e5048e0008c9c82430004094411f800218d2089c0010d55042e000813282130004733410580023332081c0010cb103fe0008e7e81f3000471940f78002177a06bc0010c55007e000801e81a700042bb40a1824209fc15f87090e1a1c5c05040c1839a255a04fc09f04461e2204fcd39044e322204cc099191d026e11a82371985026611a823719b9025e40f8012811701c457e406187161dc202cc6b51341011628c8bba805b147c288400b801600b2013c013004e099413488a2804f2b8c0094017815210b2005c0170016397c01381b9036e002c756804506a62162022c341004f06e40db800b1d5a220c1a3885a803715842b485b0802f06e40db800b1d5a01643a480c08017004c0058211002e06dc17a80271b49002e00d800b002609744414027836e06cc00b8013042208dc699401b803606e40db833302561d2200dc0c1002f009c00581b9036e0d6c1b280ff03fe201a005c0170016004c12d88288017002c7968e8f0035009e00b88fe8037005c3f688fb09ca23ba00bc2610025002e00981b90ac215bc0db80610136025c00d887b002e002c43785d70b9e0d3c1088da4802f025c00d8061013620040d98561002e15bc0db80090bae022c1b2822c8037006c013801b0ae606e40d98561109a023431240279d2221941cb86cb01f1006e04b8061061e009c00d879d04d2004a00dc061012e0c3c2b085730c4a009c00982690372006c0db8009008a1efc3b4860f0f46027c00580f6804f21a43dd8013013206e40db87ed11f6065c2fc888d004e002c19988e71022047c2a1851306c6041204bc09700c1026e0dc81b506120b7416d869302e60e6204bc7f5012e240c74784e511ed025e187808c80c32ce40094045837206dc3ce834b06c61e8c00587908027004c0da81b7123e011202cc059068e0d7c402405990b20d343fe4045808a004c06b80d308bd01160098061008a24ec0818097088a1eea022c06100b2004c02281b5036e24ec12887950f7605d404d8f230f1a13943df409b84e61e9a022c059008a09d4414404580260184022809b09c61f5204dc1b7036a09440ba8f23013503e61e687cc8137026c13a88fa8137139413a87ec808b004c030810b04f20c641c5809701f2026c0ce81b5036e181c12886a30bc21a740be818304f621ec02282f10fd90116360837b08ce011439484ff0e6e108420f83bd07c212f427d88dd11ce18c408484248217004c13c81b9036a06dc30382510d3a287c446409781ae2312030c0d30026035c4608059104a23bc2f18545037206d40db893b0c0e09443db81030d461a5434e809702fa05d413d833b10ee22241bf8279113e0e6c791833d0fd223cc43281970d720df413f8d97063a051202cc01301ae24ec085805902061eec22288c480b306e400986070d3a06dc0da825102fa0cec351827b1276079c0d9800900c2016413b87a30f421e7413f81931a9501660dc87bb111a21ec3f6805910d1042e009893b01a623bc13b87b680b309fc02c8c548207034c00980d70216040c3db410b81a6004c06b8455088e2302081c4430f5903fe454834f110503e645183411119035e05785ed0215034e009893b0c0e06d477281b704a205d434a8f308027004c4258273106d00b60db802d01a6088c53a40d3836606dc066ca431ac903060d981b7009e019e64082271a65013e1118235192d00b62b0856f0bb1004e41880cd01a620cc3e48067109e0bdc0608013005a20d413f85f9009e214c387836d0e161fec07482c0819b034c41980c1005a20d40dc81b3036e20c413f8d4304463652033c06710323cb43cc82751095019e0698833005a20d403380cd1061019e06b81e700ce20c206bc1e701a620cc016883510620c5406640d38f9206e40da82451082034c18584d3109d034e0dc81b505ba0b6c349861e819b09fc06640c1805a20d441883490696030442940139062004c429860f109e034c187806681a720c400988530c1e213c0168835037206cc2b0856f036a0884419827f1096175c2e78dc10566353a066c1b903660ba40de8d4080cf20640de802d106a06e400881b3036a0024185883304fe34ac0f780671871004e00980c19cbe1fea009c8310f9204e430581b9003606cc0db800901d203dc00980c1044e1d2463740c1836e06e430581b30446004a050c2cd059500b60dc81b700161fec418802d01d21f2204fc1b9036605946b3402d837206dc005809f1d5a0ccc0b8817d03020cd434883990182214c05081b502f61a6c17188330ff620c41b18027108a144c01640c187060024721402d90621e2c2b981b90366158400b81b50012345468c8cfb19c633b4107862507760a0c140883b1a220c3c68683e507ce2064016857f035d02863fd883106c606e400d81b300121f2407b80e902ce338a04fc1b9036e002c1b481b3036e1d2417a8666804f04d4013409d81ae247a040c59d04063a9203fc3370666) (ReplayFast.packedGroup 6 0xbe418086a50d2e193c09c8aae82832e84257878082730074014869702f2056c1cc89da826f036c09b8b4103e21e0400e802902c611bc5d0830105fe0b9434b854b0d4a193c1a14137856607dc5ad40db81b6058c00e8029026e2ea41578b9902b605843c0846f174204d417286970a961a9432784af0c8204e45a0811d13fd04de06d8163003a00a40b082e50d2e1a941598a190c9e04dc24e83d1180104e60188aae826f151c2a584c4826b04d409c8bd681b7058400e80290dae0b940c3854b0d4a05ec16f82e10c0604dc07382b102862e843c0867f023612bc0a089950936080c06d413785ca1a940c3817b05be0074014813716e6127c29c80d90af62e641778ba704862d7a09bc54b0a9a0b94352818702f60b8475582df0c06007401482ab02fa04dc0a0849f09362e0c1e88b80826f007401486d70a9619fc0a18be717d6127c257813701f505f6155854b0a9a0b94352818702f60b8475582df003a00a4101817d0cfe2d241eb8be682fb180c00e80290282127c24d8107170505ee0b0854b0a9a054c0b68eab010205ec5c183d7167d05ee0b0815302da0204158878102df0f5c5a0416d96ee0ac45c8416185ca007401481870d4a072417081610286058c33f816d05620a645bd85830c0618a4148849b001e2e0409e83d1170505b617286a5030e072417081610286007401481630cfe2dcc14d8b930c060a44007814109362e6c0b4c13d02cb0f445ce416382c62ea415a8b7282c70ac41598b8c82c30b94352818703920b840a986970c9e0b94352818703920b84172869702f21c1a0afc01d0052127460083d101a2301a0a9c2e5003a00a458d85390bea2e4c14b8b98828b16445b14143828605145be82ab16fd051615882b717b1050e5ca8b73055a2e6209ec54b0a9a0f1a09cc2b3172504d614e82991751032e0658bf3053e2f5a083c3d707a22d3207ac3d707aa2d5206dc78116820f4c5cd40cb854e0ae45e540a18a92152c0ac83b102ce2e1a032c11902362d1a016cbd1095e2f3a013cb71054e2d8a00ec0650a8e009c59281530a9601942a380271632279408380cb0272050c59285e302ca00b409a80e709fe1a7c34b8163003a036c35c8b270c3a15043418369027a1a9c57589ef01422f8c5e482a7172902861af830f0616299457381bd0141036e2a3835f0a922c7c2a58b190d3e1a941dc86c30a820c2c1b48ae715d618c42ac4027819604e40328549004e141c4df40cb80ca151c2a481450196036c590816d0a8e054a06dc145026a057c07a84ff00ca1a7c34b85470a960ee430e8683027a38ec06d415f80ca032c0af854b1cf6278426c8b1082bf151c592815384e62bb2065c54700ca057c2a48b1f0a962c6434b81791cbe176c0658b29157e0d845f8836715d6054c73682e50616084c573415f80ca152472f816c828b01944c280650a8e28c42668502826b019427f8179030204d40b08169004e05142668984803b1a5c0bc801c828b13fc0c08179026a05842a4806502d2141c0a2815f02c505a60a284ff030205e409a816100ca151c518816301d227920b2c0650a8e15240b28b29163e144c518416582d228cc2828a2e828b04d45ae81450b0217642df8a16828b08f45c54135828a04d40b2869f0d2e13fc341859116e608dc5c54165826a05145c580650a8e152459080cb0e02173c26689ea828b04d403284ff0a8e05143ad816502de032c55f8bd502f60a942c88ba682f72f541548c1c82df152403284ff026a05140b2816d8e0213344f5850513c505a6283851d1645059634f86970a961524341846d0c3a054e2a3854b077105160a285490a9a39cc34f81350d2e13fc60581530d06164411b8b9e82a715242a68e7300ca151c0658b210b9e2c3c2218c0908be02f40a98b52828b04d40a280650a8e152c2a489dc82bf03a44f1414589fe1a7c34b8c1502be0514341416380ca151c2a4898c82bf01942a385490a9a032c59085cf161e110c607845f017a2d5c0a9c11913d505162c88237174104d62a4854d1ce6019427f869f0d2e152c2ed81350d0e05141b6825502be05641d881531d66058c0b38165181a0af45cf4167982e0af45d0416589d2120458941638a922e145c3847f170105660ac8b8d16e60a9c5bd415f958209cc558415994722f5c1528ba882a713fc09a84a6828b04f409a84ff0a9615240e78473094e00b60328549005a051428b8926828b28bc2808a2a827b15ac2ae85d8826b176c2a484ff0a9605e40c085890cfa17640b1856b0b7e073c23984ff02f206040b181cf0a921534739813d0269050e03285470a9215345848b0b0a0e28a209ec06509fe151c2a58549027a2e1c2d084e912722c5c73d8b1e827b13fc0bc818102c604f40a18026827b01942a38549163e28c4274813d17d5050e03284ff0a9615242d089391cf504d65f482251789036e25580db0945019603285470a9a050c1f983f9154a04d403281430a8e153422c840107e6051209ac13500cb15242a685bd00ca0fa20a1c5470a9a050c5fc84051495050e2a3854d08b2050c604858b081a2da20a3c119064505162c58b6a826b04d42d0814518160fe45ff414588220ffc5fc41438286102c1ff8c088287302c1f98c10826b04d45b78401181504d620b83ff16d101962ad85490a9a39cc1f58e4b00ca2ffc20b8b6680cb))) (q (ReplayFast.packedGroup 6 0x56611b82291a7904a655a89b505e22a9a088c6370221009e094802681b7036c148415382a610fc5a74153958e1144562414f829e0ac414c8d00829f34241528dbc828b05141e88de30236348a0a2cddd0236346a072c32701c9050e028804d0051050605f80d08207160408185b68037006c08e811919c1006e61d811b18550046008801a825b0044096413d80221bda09bc011049104d600885ba821300442b24075802201d2083c0110da1038600880e081ff004454640fd802217f207ac0111609039e0088b2c81c700445fa40db8022181206ac01101a903660088f0881a3004408440cf8022038a064c0110da502ce008814e814300442d2406580221dba024c01101fd00fe0088644807b0044721402d80221ab2014c0110319009e08f864e802300441ec801107a2009c2a68efd180615342a38458803b01241018ec88023004401a80268023009c008854b0a9a1a845fb801d0992138c4da4027805200b45a680d1004e03d45a8402d875a0f4401640278316151c0bc854d004d00a60c5854702f215341eb83df005a034460180278b4226da00ec0110a8e152c2a68ac5077e2b3a008c027153e019400880d117390046008806501a200fc5c182bd180d00460088065007a00740148f25093a00b2032c06500220074014810707ae384424e803f16b60af459f4065802205ba016c0d116a20f745fb4011805a0324032803f002202845c6847b006a12a40594011807a004400e80290a9615340ad80311e4a2abc24e8bcd07a21a845e7402d80ca00f4008801d0052152c2a680cf02b600c45578139078e00b2067c0c9007e153405084af1dfa2e0a064c065007e153407381671dfa00d425480c9095e301c15e8b9c819300fc032816708fa02ce2a58547165e138c4f9403f807e009a01ec027007a00fe32585470a9627f201ec03d0022007401480b317522f5c5f982b7171a036406480cf16b60f7401f8c00819302cc01e8ba917e60adc0af8b8c816702cc0088bcb007a2e6415e8b7f01b20074014854d019200c477e8be701fa12741e88be4819302cc01e8b99057a2dfc00e8029019200fc5f240c981660f745a440b3807a0ae40598b9b0a9a032477e816481930ae401e8b4101660f745cd40b385720aec1468b7280cb007401484650dae11bc050403d953e009e06d802717c600f45ec82b905762e541438b7c807b036c0598be100ca2f0c01e823116c900f606d803d172a00445e4802717c60af472c8b7c8167036c00e8029004e2f8c01e8b95057a2df40ad813480cb036c0138be3007a2e5415e8b7d00222f24193801d0052056c34b81791cda0dba01ec0db00222f24354818b0b0e00f419381011c6a07f40028257043100f606d85871d2a2f0c06d822716c9009e06d801d00521534013849b17b600f477e83d117b900f61ee8b46804f036c2a4854b00222f241d88bdf004e2df423e85830c06007401485470c5219fc0a1820900ca27d426489f2804f036c0088bc9003a00a406c857b007a127c1778be1172a09045b2401181b6004415182a1053e02cc0138b7d037e2e52059c1371719009e325833d0d2e05e40138207135d009e325801d0052151c2a58b73093e1312008c27d01b60044154802717b22d845f9864b040e1a5c0bc89ae804f004415280db004e2e5406d8209168e03441eb8bdc804f004454f82a501ce09f400e802902b219fc32585830c4a009c0648b5f0c96062c2a3854b02f22d0408c80c30166032e48c891709962472013c01d005219fc2a3854902ba14ea008c27d01b6007401480cb00222df454f81590cfe24dc3258583093618945c080270193082c064402787ba2cfa008c0db004e00441438b9480230074014802702b60044792849d173605a409cc0030e7104de5f180111751009e00e802902b614e413e82a71e4a12746008137004e396c007813d07a2301a09bc01d005214e40ad85470a9214ec3408241183904d600e80290a8e152452640cb81b62f645bf8135019600445cc413596fe036c5ec801d0052151c2a5849f0c96131201ec03d093e3ae206dc69702f20b9473680db0412062c0c386a5026e0504061815305be04d459f8b5d0272047405982e7121d04d60c382e50d4a0b7c09a80db04120a6c0a28b450166045c48782e71225054e06d858702a607f40e14153826a180c0bc80db0412062c0a080c3030e0b942a386a50a9a0b84148800f027a116c22680f51805050609a859101b504e659f817905ca1a5c736818b0a8e152c5ae80c3016625844af84cd122504de34b817905ca39b409a80db04120074014818b0a8e152c01e849f1d7204dc14b838d168a04e40618b63016625744b084c112bd04e600e8029093e151c2a48536826f00f4568801d0052127c75c818b0d52095c17286a5030e0b8429c82090a8e15245d98bcb058a14dc34b817905ca39b40c580c3127904d60bc818705ca1a9409a81c905c21a5c736864f138104d606d858702022b0c0fe8bc1056a2dda06dc01d005204d436b80db05ca061c2a586a50a9a04dc09c814102c20aac0a9853917d60b842578eab17cd058600e8029026a1b5c09b80db02720504158854b0a9a05b47558b87095e2e0a09cc54d03e207ac5d08b41095e3bf45ce413781b60be417f82e50d2e152c0bc8e6d13a904d60b18135026e00c417280db05fe) (q (ReplayFast.packedGroup 6 0x2e0278067001602cc0388017011e08ec00e8423187900760278067001602cc00e808f047600fc0bc408f80ce005c00580b300e2013c76c804f00ce002c059801d007e3c3a02ac1e3024203e4014401d80ce005c05e804f003a05ea01bc9cf04e6279a00ec067002e02f4005804f0476015200bc067001602cc038801d005e005c047400f801e049200bc017006e0074033800b016601c4053844104ae00842f580f10b6100de033801d005e05aa00ec00b00ce013c01b823b187a358c1ed801c806f31141ef8d7e8017019c00b800b1dee01fc0558037019902be4b382528017005c00580d30b0201dc4b38e471d32117201bc5db08c611740478091034a14cc72380af006e0b6406c82ce81a70334033801714ba01b41f6806d005e04941c480bb1d320b3c09b812f01ba3a342ed40cd80ce162c0278c3e8167013c06980cc80ff029c33780e080df02fc0374067809e019c74940778b0216fc03f404f802e08cc1118237046a013c65c8da500e2043405380b304ae30bc0108a1500ee03c634e800b005e02ec02e810b02260cda059c10d046e08cc0278235197202cc07880bd040637fc02583cf1bed043611b82330446013c6d28235197202cc0b480f187ba317a037c037028201bc0a140ed822a00a203fc5d70712092c2ce807e81c324d412b407f8b5a047c024404f814a005c03f82330446013c2c58d9f002e391c22e8a6907b60f3c6278efd1b41036e33785d8819f033c4b3806c819f00ec047407f8cde24d474c4055988a0f742d08d70803b16846ae4017802e036c03f801d0b02033a00ec055002e036c03f85810039036e02a80171d260384112823b1a7e2e9406d40e180aa3a4c00b8b971aca08a469980db92de2d0c2b1855b0b8a01942d6407f802e2904105805501c2089406d8f070b1601fc61b40e1802e29041058055187a036c783858b00ff0f7403f40db80aa019e2c085cb00cd035e549827304c22a2201fc03b1dd1007600e803f00cd034e112823b1a7d019e0338225047231ea03fcd5d044a34d202ac0170466088c11b823500aa01fa059c5a11be1015602a80170b0202cc067c1a715aa0e6c24c864d0b5902ce1118233002e02cc783858b1b3e2904105816c8167160411985cb009d015611a8237044608cc00b805500ff36945f78cb912de2d0c2b1855b0b8a01942d9820b00ef034c62f4055802e077c01f85810466013c00ec5bf04363c1400a89291e720c3c184896b003900fe0878090803b0e0c36380db0e09005e067807f007e05ec02a807b007e01fc6b0807716760074076800b019e3c1c4b78b4300e202ec05e80b51aca005c2b18d631d5217c46af841b029202cc0b380d6819f015403f80a51d2501fe02a803f046e01fc0b18f0718be3c1c069407f846e01dc59d805500f600fc00e80ed0016058c0788f0712de2d0c03880bb017a02d46fd80170ac608646ff8ea91bee106c0a4805d0166035c08580e1019e01fc014810d0265058e11b803f046a32e4052805480ef015401f8163125208340b780771d2605ee61e85a102f30f746ae416f80ee08dc11a8cb918be01dc069c5a10a2901de2ce800b1e0a16fc2c0800d00ee086c069828b0cc20cda0b1c1df02c6015474d8e4d1e0a3c0c7494169805e3ba20b1c03f00aa08dc11a81df1d3639347828f03197105265228a5880ab058c01f8d33044e32041148d650b163574334803f02c634cc1138c8100aa02f46b182291aca162c1ec8d5c80ab058c01f8d330452359402a816902c600fc6998227029232020b1c03f044608dc0278da50b16367c0b1816d87ba313a0b1c163007e088c02782371b4a02f4534858b07b2367a0b1c03f044608dc6d2805502c605a6106859d03be0e5c365831a82c700fc0278149805e077c74d81c6807f08cc112823b047200fc69f8c7b0292162c69a8163017a0f7461b41638b1634d41ec8d3882a716040cf85ac829308e41128233007e31ec0ef8e9b012100fe01f80a58b7e2ae2046ca9104c22c0a01fc03f00ab24a459d8a4080a3132452d403f858e01c410c8b430b8a158c4b780ed046608ec03d803f011a2cec059820d188a014401d8f0e80a308ec1198d7d058e0e340a480a503b2015402884311aee054c06c809282a702fc6bf841b15ea2b7417b89d08293002c00f81e5025e0a2403f40b380e208645a1800b005e017408580b300fd0236163807107da0232059c1631555023604682c700e208645a18563047608cc5d280ed0016083462280b30bde045c6738a81006e052403f814302c603d2059c2c700e208ec1198ba5071a05cc0ba80b319ce0ab4496408d858e01c411d823301da3a6c5408f0319ce31141568117121a097c4cd403f807e02340ef403f847608cc5d282c701da2cec01f8d87055e054c622811d00a5054e05d80bd016a14b421681531afd059e07082fa81db03b41198225047608e46988d591e0e31fa00ec0ed03e607b40fc8d2d003a30f2076cd53044608dc11a8d991bb23c1c65340eb82ce03ac48680ef120d03ae07580ed1245059e48a894d01d22492094c973025105962928a631335058e1448217003d058615882b5191d057e33980e282b709c413a8ab682772a742da413381ba0452095c2e50b521f344dc812b004e132423586cb02510186030813280af015c09d862e804b009417085990b59) (ReplayFast.packedGroup 6 0xde00b802300de199c0538389032e001c53d8c211d16030c0d480370b56049c77285ed0402074c0968a37023a0f7404d83b3076e02cc0b08129071216ac2d48637063e0124095821506e900de00b8023014e030c0d48e8b00de30844b583250402074c51b806100ae09cc078805704e6001c19e811d006e031c04285d10a36190466c8099008a19fc0a0406f814e08240fe8ee5024d014e08c83dd01660edc04d40238366001c029802309ba06a43648e61020e14c41e44017832e001c03782090406082c02e805f017602f405a80351e9a005c1c4891f013a3bdc772832508821bec01480d10126044c34a80f701f205741f8843d012a169c01b8129029e0fea04ac43d0289005e03780bd0176005c2968022802f01bc06b8053017a082c101820912d63bac00b81ad076a2d0c59a81910dde10bc18281b480df01bc2d580950d923a540db409580de16842d585a90372029c1c48197000e025405f84591dca17b40fe81d503620e1431b8049033d025603785a10b563a540d2406f837225ac19281fd00de02542d084571e8a06c2037c1b912d60c9474c80a7071206bc03780bf0b4207540eb81fd032e001c0d685ad175a06c42c1832b070a05bc0cf84b5024213520d7c1b912d60c940fe81ae837b006c11b81331e4106e608781b300461b240dbc5a1000e06c473086990bf6057478641b38366014a0dac43508962bca0d9c4e71dd5013e51b8197000e193c01386190c060de4110804f05f602cc139811b09120e8a08bc1710322045c06941b1988208dc62d41af92d60c940eb85ad0b0a069200bc96b035a0c945a18017032102e605c82371ae9069661f8237034a319c1ec8c6c834b0f741ef8e0c83470f7404d40c9805e3a8c72680c915dd065e0098261032d067e1bc82850247021c091419d946e066e181818480b326244e589a91406016450441898b8a0622064c54f0191066608d86ec81ef042c07b8028832f004c12e88a2832710641118235193506460c88d9d044635620c8c237125d01ae035807106ce0862008c02f1d4600420a4c149044608d464c4189865a086a0bbc1770312030a0c3c5f9030e256412f8a86830f09d4130893e82ab05540c3418f8182139c0c5418d954209d4130894683173dcc13a8261121506161d08a7e81d3061453f8f7301d2091a0c3c95504be2a120c2c27504c224820bcc0d302e204640bc82611412281c4e589bb0bf227120bcc179133506062ed817101a604640bfc17f13ce282450389bb131224ac501417f84c2268c4d689a71356266c4bf85d1092905f60cd84e5152a2a8c2788a9a82f729f40748a1282f326ac4ce89ad0bf2267a083c10715ee097454c41718d0a08dc7bd41218cea04820b7c0bf016e00a2083c27304c22a2a050c0070cce2d2c069404d800e041c36386730712094c720804d0141041e24c844915d101e61b3809080070e24053891f034e39740ee81070006053403c416d829609bc194416b8c1e02620acc15904da09bc48d416984da09bc18340cd9ab203346854167879638fa0b1c379000d056e0e78e5a82b3242413a899682a318ec52f40a18142078a0a5c93304ea29ca0a4c1db1a6902ae055848f091a385411b8d72815705640558e2a801f000c007414195762c1a078cadf01e22c0209bce990d2a1c9a099c11d023630ca097ccc10236307a076c0ed195d049622e804681db03b41548dc1047a3282075c03f01d6155a090c67900590456086823d1e4104366608c2481db31cc11e8d0a81d7139403340e181c22cac08c822718490386639822719e10376396894881973bc413a8345019503660b4825281ab11842268774806700cc07d80b280ff01fc48640d3943a2982033c97704e6019a04dc09b1b0903361528dc08167295c637823d19cd02ae248848f1c25027e2ab84e7007d0236723844d08c2027a03fc2751375019e13a8960809f03540a8814b01d900ce075827500570f0436e813e80171bcc74c4007801604040058041022a01fc0198a3f0b0e08240fe82071c6a00ac0018005000e08742b185c500ce037404683d3021a03842fd83cb084e0ed405581711c4a0e540274067822a00cc0058209008208ec11c8cc307ba30a2019c07f022a002c020858d1c6a00140198f05016603341ee80668167045403f800b0b1a38d40028f0500660104112823918460f7464c407f822a002c02080d300fe03742c3820903fa38d40468ee5000617ec1e980e080ff002c2c68e35000607f477285fb024202cc01980d3008201fc09280d881a704540058041047608e40698cc30b0e08240fe8e3518523b9400185fb03a1034e005858d1c6a000c0fe8ee50bf60484059803304720454020807f01a60496092896704ad04960c18025009d0486103800a822b002c087c5871d2904360058209011a32d41ed804101b903c617b89d681c337dc11e8cb281bb37c411e8cb081b331646ea83d31bad034e6128ca907a632aa066ccb1044e367a00bc01700a502ce1ca839702ea2ab2055cc2f043a0cdc2b58290811f00fc2ab82fd0606056a046cc5f047a309a03cc9811c49019e6278227184d00ae015823b047232b2027c2fb007e09cc13a895305d6252a01fc03f04e601e201fc91304ea2762015cca7047a376200bc05704e602341308016803b0724015802901f203d200bc2f71505)))) (q (q (ReplayFast.packedGroup 6 0x1ec2e084310b4600b2015c02304160824017802b146d00be0018023041608240ef8007005e01ac0c8802b800603040cd818a8047000c0ef802b061e062c01c80230072000c0ef802b031616ac18780488073000c0ef802b031616ac18784a10b52001c01c820d037a2d2c72c800d0162079201cc00303be1b2c00485910072291c039864f01061a8c2e4811e8057000c0ef8383000e00ac025820707220e4c333801d1cbe0da403a82190306001401e80e9016500760018185018225ac0ef8383031a00740b5404b8056000c060818b033a000c0c5802b0b0e0126561801e8057000c06081df000e00ac1038309030a13e40aa804301a603a4022ce5f06ce061c0c64043800e000c27c81850182077c5a182630ab615ac1b383690c4a03a40c6860f14a900ae001818b0006001c01481fd037a2d2c0388171023a0642014c20d177a3a52011c0231841004e00180290026138448e825f1355004e00180128053139c02d84e312f1008e08e8a36803f007c08a40139232097c4d3400b8122000e003800b0006008401180131481008e1c18a9d0d96191c02440218b022b947588677065e0e0c01040038056002c0118029014e006412b859d1d4a0fdc00182090cce012c0038f6115fa039c364804e8053000c01182090cce00ac0058007148206241c18a9d00320192011c0030046029c005801904ae16742d885870b0a068c6104023800605dc015800b000e29040d38a9d01862a7c32380a30cce1704084402180462b92009c66f1571000e003800b0042004c01480a7008a01541b4805108820fdc021824b0102000a02ac0070016008400983170032010a027cbfb009e09ac1378afa809f013c0a8404387123a640458064805324ec05383890342021c0a68089008600a479580f90621011600980a70042002c0038f0d02c601441fb85ff008901464b5806d014e0e244b5831504ae3a6416b8108809f01441398a6e80270084005800714820e0c1c9802b0c8e004c024c1351571004e015800b14820084323864b000e01240278e5f02b639d4069801314a629041c180070032048402a404f8056002c010864b000e290432380490bb6013c0ae81571ca2015673a80d31482168425580ab027e138c5998261152d013e0058a411cea176c00380210056191c024815b01a6004c1bb8f0d0c960e4c00c85a11286398c25581b70a7501261c1807112de0422015c00b0b69008e0af8eb480430084005813a8043008c05383890016025c003802b00420684043814d0112010c022c01904ad010e2ce814300a900ae053859704ae01dc74c40218046029c0058e75000e006412b8e990b3a16c42ad858500da087c1f78f0d064e00bc0f1876d079606c200cc0211429005e73a80d302360642005c0171e5a25ac00c802b00160e0c003804306ce0a1c00381ad006a19aa021c017034e3cb44b580190056002c1c18007035a00d41438667043a1e14002803c8033001c005815702b5002e00580171e5a0e0c0038019073a06b401a80428033005c00580190416011200fc12f047a04ca00cc0170032176c796896b001600ac00381ad008a082433380b3146e15e400f4045834e0e0c0624043802e3cb44b5802b034e081c10586db0ccd00ae72e82030649007e0cc89fd04c21db44a0400b802e3cb40a9800a802700ac130801302f604fa009c72f12fe03bc4cd400b8026005c00580070726082c10381b68027004c00b8f2d02a5004e00b8f2d12d6002c10083250612001c10582070026397c1b3826302f100762c180fd0c49004e00b8f2d12d6002c10083250612001c1c9820b040e0e0c0098263027a05c42d081b107ba166c2d6858303761bc2009c0171e5a25ac0058201064a082c103800706d200742198181003a1684003801706d23cb44b5800b04020c94184839307060cf4045807102122d0c03d832b01c615ac241816f0c7a12cc23484a90025007600b800b0416081c0d3838314d628343f2801d02e2034c0a386ee803b005c0058f2d12d6080419281ad1685004e2458621027e09840be8a968017005c796896b034e0e0c00380190026029c49d872d026e0c9403681fd0102075400585a1003a05341b3808900522eb400f848301be12a424581bd027d007600980170e5a3cb44b5832501021684003800b03ae07f409b801906ee0c9c1ce81bd018e16b42c186bd05a60f740dd4013802e0e740d38f2d0706007402e80b513fa0f1409180171e5a007405a81ad168608240038383006a034c05e86ef00260e740c887270d5e006403e811b0089004e10180171e5a0e7400381a7070600d410489fd076a064402f87270d22250413085f10026059407b810b05620ad400a833b1566361a00ec017073a00640d38007141e043c106859d0086021c0a683670112176c131801d022e02dc05483230ddd010e0878017073a006479685db037a010c219817e8087001c00b807d034e00641ce87270d5e043c79685db037a01141068693070629ac50687e500860b7c19383230301011602c804504c2269c4d6899f032a14742e78ed2808b0164130897e8087167407a40379aea088c02140358b020c6c24c86770ce603fa00bc0170b02036c0114017832e005c0118389014e01bc01b82030416017401a8ee5064a026c3518695004225ac2f585e9020a193c02786010221) (q (ReplayFast.packedGroup 5 0x2ebc3af80690786308408c80b3093e05ac102401f800605b200bc0230022003c001839d146e05a40a54013801e0402008c00f0006001c73a8013003a0e2400b84f9003e034c0118391002205c408c8158803f001c001838900e2022c032824b049a29e43aa4017803e003c00180070026007401186cb1cda05640ba8389001a01c477b801703ba3964058401f801e000c003801d02b20e2473a8b4b003e06f2011c00f00061d52009c96b001e39d40018007004600a41c183910022004c0368b4b02b200ac0b8811901a500ae5788003000e01e45d64013800e008c0148003001e0e0c1c880111cea2bc45a1817101223d5c0094029801e0c5c011c96b001e39d40018007003a0e240368b4b003e06f40ac401f8a9e004200ec00f000624a2007c01f0b560074001800f040e082c100864b061e0c3401f865d0046014c61040238006001c77b84f9004600ac0b881190141008e16983dd0b4206ea007c0230052199c00f85ab0b5200741c48003001e0e7479186cb01aa05d42f68ee503aa04b432786330c6e3a840b3400f8052008c51b801f0b5616a400e8003001200fc271811d023613740338c2101661d9c3648e4d0062009c03185e9001d00a600f80290942002a014c003007e001c00f8003003a0e2406480230b5616a400481bd1696055c0368abd0d2a17a401340238006002400e801f0b5607f40118f2302ea095c08285e90d463b941ce84610d9608242d4864f004e18042c9859f008d007e00f801d000600a41ce855504023c02014c029003e25ac00e80030012001c2ab803f005a137c3b3802f146e082c1008c2104ae04640ba80b30ebe03cc1bc402f8006023a016ca9f0b0e08240244029800e000c00f8f590006027a00fc003003a007c1008ee5040e00a406a402b864e0a3c2b58bac8053001c001801d12d6007c1008257015a094c772820b040e06b42fd8461089a00a4740803b0171007e00f802b0052000c51b80dd003900ae4b5801d000600ac10180d88057007c001801d00521cb44a48191000e25ac0368b4b037a00ac03f802d175a15ac14780cd046e3504488827f04ea272a016c00300f2001a014c00301d5007e4b5801d0006161c10481fd1586095c12981750306008c3968e6d0d261b1c01480411292000c003801f00fe032c25d80e501da189c24981308057000c4e28275121d008e10485871586000c01f801f041207f4014401d8006077c01184b70d9a0e740d580c1040e0c240c28155005603a401680330ebe0072016c003000e13e402180d28057000c0ef8045000d008e00181df0706001c011820900563c8c3658e4d02ea032433380d50312) (ReplayFast.packedGroup 3 0x4e001818b0036088c595811b023a30b2002c00d0002160400181df000a080405740058006077c0068e47007e002c1068f451c8e00042c08003002600140c983d1076e0522009c0cf024900464a8836903bd002e006800103fa1604057800d0002001c0fe8a9f0b02000c0c581df070600d479184a102e600940aa800b153e000c00086a701c2003e1758184801b02940004005803608d4097810c8003003c0018009000e004400e80230026040433380170c8e0c2c00c83890212001400680150bfe000200bc023001e0e7400f800309c60562009c013004600440078003000e056414a84df09ca24c400b8391003e))) (q (ReplayFast.packedGroup 2 0x2410182090316002c79180c902e6093c012800f02a9002e001818e8013004479c4005801600042c08003000e00340028383006a12dc187820d0012391c0468461089a3d140678036801300040058005000e0e0c01a830f041a12842d4800d0002040c36585810006002400980fb0272009c0f285b901cd) (q (ReplayFast.packedGroup 1 0x140018007000200843aa89290d9639b40ba8e410d46112433e864e800b000400280090406160400680ae80130014105800303be0e0c00380010b02) (ReplayFast.packedGroup 0 0x380030002160400289290eaa008400680090616259c0264009801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21474 : (runProg 6 (evenMask 217) (s21474,get4 s21474 0) p21474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21474 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4138,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1005 116),(R Z5049 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1933,Z6568,Z1933,Z1933⟩,⟨(R u113 Z2946 113),Z7732,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,Z4468,Z262,Z262⟩,⟨Z1238,(R Z5429 u90 90),Z1238,Z1238⟩,⟨Z2143,Z6906,Z2143,Z2143⟩,Z3223⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4728 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1409,Z5748,Z1409,Z1409⟩,⟨Z2349,Z7100,Z2349,Z2349⟩,Z3547⟩,⟨⟨(R u79 Z750 79),(R Z4908 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6132,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7281,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4212,Z35,Z35⟩,⟨Z1075,(R Z5114 u90 90),Z1075,Z1075⟩,⟨Z2002,Z6714,Z2002,Z2002⟩,⟨Z3008,Z7806,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z320 15),Z4540,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1294,(R Z5507 u120 120),Z1294,Z1294⟩,⟨Z2182,Z6959,Z2182,Z2182⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z621 15),Z4753,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,(R (R Z5808 u102 102) u120 120),Z1469,Z1469⟩,⟨Z2368,Z7136,Z2368,Z2368⟩,Z3596⟩,⟨⟨(R u79 Z786 79),(R Z4955 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6212,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z7435,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4346,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1095 22),Z5211,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u36 Z2037 36),Z6755,(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u44 Z3087 44)⟩,⟨⟨Z397,Z4634,Z397,Z397⟩,⟨Z1311,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1311,Z1311⟩,⟨(R u44 Z2243 44),Z6997,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3274 63)⟩,⟨⟨Z694,Z4802,Z694,Z694⟩,⟨(R u22 Z1502 22),Z5964,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7215,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3735⟩,⟨⟨Z888,(R Z4980 u76 76),Z888,Z888⟩,⟨(R u36 Z1771 36),Z6292,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2739 113),Z7576,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z4044⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4396 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z5265 u120 120),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6838,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z449 65),Z4688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z5605 u120 120),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7041,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3458⟩,⟨⟨Z719,Z4855,Z719,Z719⟩,⟨(R u22 Z1518 22),Z6038,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2529 113),Z7240,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3831⟩,⟨⟨Z966,(R (R Z5023 u76 76) u102 102),Z966,Z966⟩,⟨Z1871,Z6488,Z1871,Z1871⟩,⟨Z2806,Z7650,Z2806,Z2806⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1012 116),(R (R Z5055 u76 76) u120 120),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1937,Z6604,Z1937,Z1937⟩,⟨(R u113 Z2958 113),Z7744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,Z4498,Z284,Z284⟩,⟨Z1273,(R Z5455 u102 102),Z1273,Z1273⟩,⟨(R u44 Z2151 44),Z6910,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z531 15),(R Z4734 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,(R Z5791 u102 102),Z1425,Z1425⟩,⟨Z2353,Z7111,Z2353,Z2353⟩,Z3563⟩,⟨⟨(R u79 Z754 79),(R (R Z4918 u76 76) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6156,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z7305,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4242 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z5157 u102 102),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2024,Z6729,Z2024,Z2024⟩,⟨(R Z3016 u90 90),Z7842,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4550,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R (R Z5518 u90 90) u120 120),Z1298,Z1298⟩,⟨(R Z2186 u108 108),Z6972,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z646 79),Z4769,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,(R Z5813 u102 102),Z1479,Z1479⟩,⟨Z2380,Z7172,Z2380,Z2380⟩,Z3618⟩,⟨⟨(R u79 Z793 79),(R (R Z4963 u76 76) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6232,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2682 116),Z7451,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4356,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5219 u120 120),Z1167,Z1167⟩,⟨(R u36 Z2041 36),Z6766,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u116 Z3108 116)⟩,⟨⟨(R Z404 u88 88),Z4644,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1363,(R Z5564 u90 90),Z1363,Z1363⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7008,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u127 Z3296 127)⟩,⟨⟨Z702,(R Z4813 u90 90),Z702,Z702⟩,⟨Z1506,Z5988,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7219,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3756⟩,⟨⟨Z917,(R Z4995 u76 76),Z917,Z917⟩,⟨(R Z1814 u100 100),Z6404,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2750,Z7596,Z2750,Z2750⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4410 u90 90) u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1192 24),(R Z5289 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2110,Z6849,Z2110,Z2110⟩,Z3196⟩,⟨⟨Z471,(R Z4700 u120 120),Z471,Z471⟩,⟨Z1396,(R Z5650 u120 120),Z1396,Z1396⟩,⟨Z2300,Z7052,Z2300,Z2300⟩,Z3465⟩,⟨⟨(R u15 Z728 15),(R Z4868 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1530,Z6072,Z1530,Z1530⟩,⟨(R u113 Z2533 113),Z7248,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3858⟩,⟨⟨(R u24 Z971 24),(R (R Z5027 u76 76) u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1918 u102 102),Z6504,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z7683,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4178 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1025 22),(R Z5088 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1941,Z6648,Z1941,Z1941⟩,⟨Z2981,Z7758,Z2981,Z2981⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4508,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1285 u90 90),Z5462,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z6919,Z2156,Z2156⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z556 79),(R Z4739 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5796 u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2357,Z7120,Z2357,Z2357⟩,Z3575⟩,⟨⟨(R u15 Z760 15),(R Z4926 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1644,Z6172,Z1644,Z1644⟩,⟨(R u113 Z2576 113),Z7360,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4314 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1086 22),(R Z5161 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,Z6736,Z2029,Z2029⟩,(R u63 Z3037 63)⟩,⟨⟨Z353,(R Z4600 u102 102),Z353,Z353⟩,⟨Z1302,(R (R Z5533 u90 90) u102 102),Z1302,Z1302⟩,⟨(R u44 Z2193 44),Z6982,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z657 79),Z4777,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1493,Z5843,Z1493,Z1493⟩,⟨Z2387,Z7190,Z2387,Z2387⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4968 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1737,Z6250,Z1737,Z1737⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7472,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4364,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R Z5233 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2047 36),Z6786,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3124⟩,⟨⟨(R u1 Z415 1),Z4660,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5579 u90 90),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7015,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3324⟩,⟨⟨Z709,(R Z4824 u90 90),Z709,Z709⟩,⟨Z1510,Z5996,Z1510,Z1510⟩,⟨(R Z2503 u108 108),Z7226,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3761⟩,⟨⟨Z940,(R Z5004 u76 76),Z940,Z940⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6428,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u22 Z2769 22),Z7622,(R u22 Z2769 22),(R u22 Z2769 22)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4428,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5304 u120 120),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2133,Z6888,Z2133,Z2133⟩,Z3203⟩,⟨⟨Z483,(R Z4712 u120 120),Z483,Z483⟩,⟨Z1400,Z5728,Z1400,Z1400⟩,⟨Z2319,Z7070,Z2319,Z2319⟩,Z3493⟩,⟨⟨(R u79 Z742 79),(R Z4886 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6100,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z7255,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3868⟩,⟨⟨Z978,(R Z5034 u76 76),Z978,Z978⟩,⟨Z1925,Z6528,Z1925,Z1925⟩,⟨(R u24 Z2875 24),Z7695,(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z5104 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z6696,Z1977,Z1977⟩,⟨Z2992,Z7780,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z4528,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1290,(R Z5491 u120 120),Z1290,Z1290⟩,⟨Z2172,Z6936,Z2172,Z2172⟩,(R u127 Z3252 127)⟩,⟨⟨(R u44 Z580 44),(R Z4747 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1447,(R Z5803 u102 102),Z1447,Z1447⟩,⟨Z2362,Z7127,Z2362,Z2362⟩,Z3591⟩,⟨⟨(R u15 Z764 15),(R Z4935 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1655,Z6192,Z1655,Z1655⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7423,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5178,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2033,Z6751,Z2033,Z2033⟩,(R u127 Z3051 127)⟩,⟨⟨Z386,(R Z4616 u102 102),Z386,Z386⟩,⟨Z1306,(R Z5540 u90 90),Z1306,Z1306⟩,⟨(R Z2237 u108 108),Z6990,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨Z671,Z4783,Z671,Z671⟩,⟨Z1497,Z5858,Z1497,Z1497⟩,⟨Z2397,Z7195,Z2397,Z2397⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4975 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u100 100),Z6270,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),Z7568,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z4036⟩⟩,⟨⟨⟨Z158,(R Z4374 u90 90),Z158,Z158⟩,⟨Z1181,Z5260,Z1181,Z1181⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6818,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z440 65),Z4676,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z5585 u90 90) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2255 44),Z7032,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3451⟩,⟨⟨Z715,(R Z4846 u120 120),Z715,Z715⟩,⟨(R u22 Z1514 22),Z6016,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2525 113),Z7236,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3773⟩,⟨⟨Z951,(R (R Z5009 u76 76) u120 120),Z951,Z951⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6452,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7641,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4456,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1202 24),(R Z5418 u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2138 44),Z6899,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3219⟩,⟨⟨(R Z507 u76 76),Z4720,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1405,Z5736,Z1405,Z1405⟩,⟨Z2344,Z7081,Z2344,Z2344⟩,Z3501⟩,⟨⟨(R u79 Z746 79),Z4899,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6112,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2541,Z7264,Z2541,Z2541⟩,Z3876⟩,⟨⟨(R u24 Z987 24),(R Z5040 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1929,Z6540,Z1929,Z1929⟩,⟨(R u49 Z2921 49),Z7706,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1006 116),(R (R Z5051 u76 76) u120 120),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1934,Z6576,Z1934,Z1934⟩,⟨(R u113 Z2947 113),Z7734,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4470,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1239,Z5432,Z1239,Z1239⟩,⟨Z2146,Z6907,Z2146,Z2146⟩,Z3224⟩,⟨⟨Z512,Z4730,Z512,Z512⟩,⟨Z1410,(R Z5750 u120 120),Z1410,Z1410⟩,⟨Z2350,Z7101,Z2350,Z2350⟩,Z3553⟩,⟨⟨(R u79 Z751 79),(R Z4910 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6136,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7282,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4232,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5125,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2006,Z6716,Z2006,Z2006⟩,⟨Z3012,Z7813,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z328 79),(R Z4542 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1295,Z5508,Z1295,Z1295⟩,⟨(R Z2183 u108 108),Z6960,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z622 15),(R Z4754 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R Z5810 u102 102),Z1470,Z1470⟩,⟨Z2375,Z7138,Z2375,Z2375⟩,Z3613⟩,⟨⟨(R u79 Z787 79),(R (R Z4957 u76 76) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6220,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z7437,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4348,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1096 22),(R Z5213 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2038,Z6757,Z2038,Z2038⟩,(R Z3093 u52 52)⟩,⟨⟨(R Z400 u88 88),Z4636,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,(R (R Z5557 u90 90) u102 102),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6999,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u127 Z3291 127)⟩,⟨⟨Z695,(R Z4810 u120 120),Z695,Z695⟩,⟨Z1503,Z5966,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7216,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3738⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4984 u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u36 Z1772 36),Z6304,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2743 113),Z7577,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z4048⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4400 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1187 24),Z5267,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6839,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7042,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3460⟩,⟨⟨Z720,(R Z4856 u120 120),Z720,Z720⟩,⟨Z1519,Z6052,Z1519,Z1519⟩,⟨(R u113 Z2530 113),Z7241,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3842⟩,⟨⟨Z967,(R (R Z5024 u76 76) u102 102),Z967,Z967⟩,⟨Z1873,Z6492,Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z7653,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1016 116),(R Z5056 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1938,Z6624,Z1938,Z1938⟩,⟨Z2965,Z7746,Z2965,Z2965⟩⟩,⟨⟨(R Z294 u86 86),Z4500,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,Z5457,Z1274,Z1274⟩,⟨(R u44 Z2152 44),Z6911,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z550 79),(R Z4736 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,(R Z5792 u102 102),Z1427,Z1427⟩,⟨Z2354,Z7116,Z2354,Z2354⟩,Z3564⟩,⟨⟨(R u79 Z755 79),(R Z4919 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1606,Z6164,Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z7322,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4244 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1082 22),(R Z5158 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2025,Z6731,Z2025,Z2025⟩,⟨(R Z3017 u90 90),Z7851,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4552,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,(R Z5519 u90 90),Z1299,Z1299⟩,⟨(R Z2188 u108 108),Z6973,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z647 79),(R Z4770 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,(R (R Z5815 u102 102) u120 120),Z1481,Z1481⟩,⟨Z2381,Z7175,Z2381,Z2381⟩,Z3619⟩,⟨⟨(R u79 Z794 79),(R Z4964 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6234,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2688 116),Z7454,(R u116 Z2688 116),(R u116 Z2688 116)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4358 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,(R Z5222 u90 90),Z1168,Z1168⟩,⟨(R u36 Z2042 36),Z6777,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u116 Z3112 116)⟩,⟨⟨(R Z405 u88 88),Z4648,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1364,(R (R Z5569 u90 90) u120 120),Z1364,Z1364⟩,⟨(R u44 Z2248 44),Z7009,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3297 127)⟩,⟨⟨Z703,(R Z4815 u90 90),Z703,Z703⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7220,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3758⟩,⟨⟨Z922,(R (R Z4999 u76 76) u120 120),Z922,Z922⟩,⟨(R Z1815 u100 100),Z6408,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2753,Z7603,Z2753,Z2753⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4412 u90 90) u120 120),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z5295 u120 120),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2112,Z6854,Z2112,Z2112⟩,Z3199⟩,⟨⟨Z472,Z4704,Z472,Z472⟩,⟨Z1397,(R Z5676 u102 102),Z1397,Z1397⟩,⟨Z2303,Z7055,Z2303,Z2303⟩,Z3467⟩,⟨⟨(R u15 Z731 15),(R (R Z4873 u102 102) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1536,Z6076,Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z7249,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3860⟩,⟨⟨Z972,(R (R Z5028 u76 76) u102 102),Z972,Z972⟩,⟨(R Z1919 u102 102),Z6512,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z7687,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4180 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,Z5095,Z1063,Z1063⟩,⟨Z1942,Z6660,Z1942,Z1942⟩,⟨Z2984,Z7764,Z2984,Z2984⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4518 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z5478 u102 102) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2168,Z6930,Z2168,Z2168⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z557 79),(R Z4740 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5797 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2358,Z7122,Z2358,Z2358⟩,Z3578⟩,⟨⟨(R u15 Z761 15),(R Z4930 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1645,Z6184,Z1645,Z1645⟩,⟨(R u113 Z2577 113),Z7368,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R Z5164 u102 102),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2030,Z6746,Z2030,Z2030⟩,(R u127 Z3045 127)⟩,⟨⟨(R u24 Z365 24),(R Z4604 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1303,(R Z5534 u90 90),Z1303,Z1303⟩,⟨Z2231,Z6983,Z2231,Z2231⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),Z4780,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R Z5847 u120 120),Z1494,Z1494⟩,⟨Z2390,Z7191,Z2390,Z2390⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4972 u76 76) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6252,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7478,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),(R Z5244 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2048 36),Z6791,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z426 1),(R Z4664 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R (R Z5581 u90 90) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2252 44),Z7020,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3325⟩,⟨⟨Z710,Z4827,Z710,Z710⟩,⟨(R u22 Z1511 22),Z6000,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2504,Z7227,Z2504,Z2504⟩,Z3762⟩,⟨⟨Z948,(R Z5005 u76 76),Z948,Z948⟩,⟨(R u36 Z1822 36),Z6436,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u22 Z2773 22),Z7632,(R u22 Z2773 22),(R u22 Z2773 22)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5307 u120 120),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2135,Z6889,Z2135,Z2135⟩,Z3212⟩,⟨⟨Z492,Z4714,Z492,Z492⟩,⟨Z1401,(R Z5729 u120 120),Z1401,Z1401⟩,⟨Z2329,Z7073,Z2329,Z2329⟩,Z3495⟩,⟨⟨(R u79 Z743 79),Z4890,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1549 u90 90),Z6104,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2538 113),Z7256,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3873⟩,⟨⟨(R u24 Z981 24),(R Z5036 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1926,Z6532,Z1926,Z1926⟩,⟨(R Z2880 u52 52),Z7696,(R Z2880 u52 52),(R Z2880 u52 52)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4200 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R (R Z5106 u90 90) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1978,Z6700,Z1978,Z1978⟩,⟨Z2994,Z7792,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z309 15),Z4532,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,Z5501,Z1291,Z1291⟩,⟨Z2179,Z6937,Z2179,Z2179⟩,(R u127 Z3253 127)⟩,⟨⟨(R u44 Z581 44),(R (R Z4748 u76 76) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1452,(R Z5805 u102 102),Z1452,Z1452⟩,⟨Z2363,Z7130,Z2363,Z2363⟩,Z3593⟩,⟨⟨(R u15 Z765 15),(R (R Z4952 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1656 u88 88),Z6196,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7425,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4334 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5179,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2034,Z6752,Z2034,Z2034⟩,(R u127 Z3063 127)⟩,⟨⟨Z390,(R Z4620 u102 102),Z390,Z390⟩,⟨Z1307,(R Z5541 u90 90),Z1307,Z1307⟩,⟨(R Z2238 u108 108),Z6991,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3270 63)⟩,⟨⟨Z688,(R Z4799 u90 90),Z688,Z688⟩,⟨Z1499,(R Z5869 u120 120),Z1499,Z1499⟩,⟨(R Z2398 u102 102),Z7196,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3703⟩,⟨⟨Z864,(R (R (R Z4976 u76 76) u90 90) u120 120),Z864,Z864⟩,⟨(R Z1763 u102 102),Z6278,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),Z7569,(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4378 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5262,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6827,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z441 65),Z4680,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z5586 u90 90),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7033,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3452⟩,⟨⟨Z716,Z4851,Z716,Z716⟩,⟨(R u22 Z1515 22),Z6028,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2526 113),Z7237,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3823⟩,⟨⟨Z960,(R Z5010 u76 76),Z960,Z960⟩,⟨(R u36 Z1831 36),Z6456,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7642,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4458 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1207 24),(R Z5420 u90 90),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u44 Z2139 44),Z6902,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3220⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4722 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1406,(R Z5740 u120 120),Z1406,Z1406⟩,⟨Z2345,Z7096,Z2345,Z2345⟩,Z3531⟩,⟨⟨(R u79 Z747 79),(R Z4901 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6120,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z7268,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3877⟩,⟨⟨Z999,(R Z5041 u76 76),Z999,Z999⟩,⟨Z1930,Z6544,Z1930,Z1930⟩,⟨(R u49 Z2932 49),Z7710,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4142,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1010,(R Z5052 u76 76),Z1010,Z1010⟩,⟨Z1935,Z6588,Z1935,Z1935⟩,⟨(R u113 Z2953 113),Z7739,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4472,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1259,(R Z5440 u120 120),Z1259,Z1259⟩,⟨(R u44 Z2147 44),Z6908,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3225⟩,⟨⟨(R u15 Z518 15),Z4732,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R Z5751 u120 120),Z1413,Z1413⟩,⟨Z2351,Z7105,Z2351,Z2351⟩,Z3559⟩,⟨⟨(R u79 Z752 79),(R (R Z4912 u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6140,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7288,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4238,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5144,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2009,Z6719,Z2009,Z2009⟩,⟨(R Z3013 u90 90),Z7817,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4544 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,(R Z5510 u90 90),Z1296,Z1296⟩,⟨(R Z2184 u108 108),Z6969,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z634 15),Z4761,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,(R (R Z5811 u102 102) u120 120),Z1471,Z1471⟩,⟨Z2377,Z7159,Z2377,Z2377⟩,Z3614⟩,⟨⟨(R u79 Z788 79),(R Z4959 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6226,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z7442,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4350,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1101 22),Z5214,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2039,Z6762,Z2039,Z2039⟩,(R u116 Z3099 116)⟩,⟨⟨(R Z402 u88 88),(R Z4638 u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,(R Z5562 u90 90),Z1343,Z1343⟩,⟨(R u44 Z2245 44),Z7000,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3293 127)⟩,⟨⟨Z696,Z4811,Z696,Z696⟩,⟨Z1504,Z5980,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7217,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3739⟩,⟨⟨(R Z914 u90 90),(R (R Z4988 u76 76) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1812 u100 100),Z6320,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),Z7580,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4406 u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1190 24),(R Z5281 u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2083,Z6841,Z2083,Z2083⟩,Z3177⟩,⟨⟨(R u65 Z452 65),Z4696,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z5607,Z1394,Z1394⟩,⟨(R u44 Z2261 44),Z7043,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3462⟩,⟨⟨(R u15 Z726 15),Z4857,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1520 22),Z6056,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2531 113),Z7246,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3847⟩,⟨⟨Z969,(R (R Z5025 u76 76) u102 102),Z969,Z969⟩,⟨Z1879,Z6496,Z1879,Z1879⟩,⟨(R u63 Z2815 63),Z7658,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1017 u88 88),Z5062,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1939,Z6628,Z1939,Z1939⟩,⟨Z2977,Z7752,Z2977,Z2977⟩⟩,⟨⟨(R Z295 u102 102),(R Z4502 u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),Z5460,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6915,Z2154,Z2154⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4737 u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1429,(R (R Z5793 u102 102) u120 120),Z1429,Z1429⟩,⟨Z2355,Z7118,Z2355,Z2355⟩,Z3572⟩,⟨⟨(R u79 Z757 79),(R (R Z4923 u76 76) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u24 Z1617 24),Z6168,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2574 113),Z7324,(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1083 22),(R Z5159 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2027,Z6733,Z2027,Z2027⟩,Z3018⟩,⟨⟨(R u79 Z343 79),(R Z4592 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R Z5530 u90 90),Z1300,Z1300⟩,⟨Z2189,Z6980,Z2189,Z2189⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z648 79),Z4772,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,(R Z5832 u120 120),Z1482,Z1482⟩,⟨Z2384,Z7177,Z2384,Z2384⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z7459,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4360 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,(R Z5224 u90 90),Z1171,Z1171⟩,⟨(R u36 Z2043 36),Z6781,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u116 Z3115 116)⟩,⟨⟨Z406,Z4652,Z406,Z406⟩,⟨Z1366,(R Z5570 u90 90),Z1366,Z1366⟩,⟨(R u44 Z2249 44),Z7012,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3300 127)⟩,⟨⟨Z705,(R Z4819 u90 90),Z705,Z705⟩,⟨(R u22 Z1508 22),Z5992,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7221,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3759⟩,⟨⟨Z925,(R Z5000 u76 76),Z925,Z925⟩,⟨Z1817,Z6412,Z1817,Z1817⟩,⟨Z2767,Z7604,Z2767,Z2767⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4420 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5299,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2130,Z6867,Z2130,Z2130⟩,Z3200⟩,⟨⟨Z475,Z4708,Z475,Z475⟩,⟨Z1398,(R Z5721 u102 102),Z1398,Z1398⟩,⟨Z2304,Z7057,Z2304,Z2304⟩,Z3488⟩,⟨⟨(R u15 Z732 15),Z4879,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1542,Z6088,Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z7250,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3861⟩,⟨⟨(R u24 Z975 24),(R Z5032 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1920 u102 102),Z6520,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z7688,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4184,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R Z5099 u120 120),Z1064,Z1064⟩,⟨Z1943,Z6668,Z1943,Z1943⟩,⟨Z2989,Z7768,Z2989,Z2989⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4520 u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1287,(R Z5479 u102 102),Z1287,Z1287⟩,⟨Z2169,Z6934,Z2169,Z2169⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z562 u76 76),(R Z4744 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5798 u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2359,Z7124,Z2359,Z2359⟩,Z3579⟩,⟨⟨(R u15 Z762 15),(R Z4931 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),Z6188,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2610 49),Z7412,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5174,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨(R u36 Z2031 36),Z6747,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u127 Z3049 127)⟩,⟨⟨Z380,(R Z4608 u102 102),Z380,Z380⟩,⟨Z1304,(R Z5536 u90 90),Z1304,Z1304⟩,⟨Z2235,Z6985,Z2235,Z2235⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z660 79),(R Z4781 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,Z5848,Z1495,Z1495⟩,⟨Z2393,Z7192,Z2393,Z2393⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4973 u76 76) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6254,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z7488,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4368,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),(R Z5255 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2050,Z6811,Z2050,Z2050⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z434 65),Z4668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R Z5582 u90 90),Z1375,Z1375⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7025,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3327⟩,⟨⟨Z711,(R Z4835 u120 120),Z711,Z711⟩,⟨Z1512,Z6004,Z1512,Z1512⟩,⟨(R Z2505 u108 108),Z7228,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3763⟩,⟨⟨Z949,(R Z5006 u76 76),Z949,Z949⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6444,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7633,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4448,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z5310 u120 120),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,Z3213⟩,⟨⟨Z503,Z4716,Z503,Z503⟩,⟨Z1402,Z5730,Z1402,Z1402⟩,⟨Z2342,Z7076,Z2342,Z2342⟩,Z3498⟩,⟨⟨(R u79 Z744 79),Z4892,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1550 u86 86),Z6106,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2539 113),Z7258,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3874⟩,⟨⟨(R u24 Z982 24),(R Z5038 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1927,Z6534,Z1927,Z1927⟩,⟨Z2912,Z7697,Z2912,Z2912⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R (R Z5112 u90 90) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1998,Z6712,Z1998,Z1998⟩,⟨Z3003,Z7796,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z315 15),Z4536,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1292,(R Z5503 u120 120),Z1292,Z1292⟩,⟨Z2180,Z6939,Z2180,Z2180⟩,(R u127 Z3254 127)⟩,⟨⟨(R u44 Z585 44),(R Z4749 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1467,(R Z5806 u102 102),Z1467,Z1467⟩,⟨Z2364,Z7131,Z2364,Z2364⟩,Z3594⟩,⟨⟨(R u15 Z767 15),(R Z4953 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1657 u88 88),Z6200,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7432,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4336 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5183,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R u36 Z2035 36),Z6753,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3068⟩,⟨⟨Z392,Z4624,Z392,Z392⟩,⟨Z1308,(R (R Z5554 u90 90) u102 102),Z1308,Z1308⟩,⟨(R Z2240 u108 108),Z6993,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3271 63)⟩,⟨⟨Z690,Z4800,Z690,Z690⟩,⟨Z1500,(R Z5870 u120 120),Z1500,Z1500⟩,⟨(R Z2399 u102 102),Z7198,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3706⟩,⟨⟨(R u22 Z875 22),(R (R Z4977 u76 76) u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1765,Z6286,Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z7571,(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨Z173,(R Z4380 u90 90),Z173,Z173⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5263,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6828,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z446 65),(R Z4682 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5600,Z1389,Z1389⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7036,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3454⟩,⟨⟨Z717,Z4852,Z717,Z717⟩,⟨Z1516,Z6032,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z7238,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3829⟩,⟨⟨Z964,(R (R Z5021 u76 76) u102 102),Z964,Z964⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6460,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7645,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4460 u120 120),Z247,Z247⟩,⟨Z1235,(R Z5424 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2140 44),Z6904,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3221⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4724 u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1407,Z5741,Z1407,Z1407⟩,⟨Z2347,Z7097,Z2347,Z2347⟩,Z3545⟩,⟨⟨(R u79 Z748 79),(R Z4902 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6124,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z7270,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3878⟩,⟨⟨(R u116 Z1000 116),(R Z5043 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1931,Z6556,Z1931,Z1931⟩,⟨(R u113 Z2940 113),Z7711,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4134 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1011 116),(R (R Z5054 u76 76) u120 120),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1936,Z6600,Z1936,Z1936⟩,⟨(R u113 Z2956 113),Z7741,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z4492,Z275,Z275⟩,⟨Z1260,(R Z5451 u120 120),Z1260,Z1260⟩,⟨(R u44 Z2150 44),Z6909,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3226⟩,⟨⟨(R u15 Z519 15),(R Z4733 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z5752,Z1414,Z1414⟩,⟨Z2352,Z7106,Z2352,Z2352⟩,Z3560⟩,⟨⟨(R u79 Z753 79),(R Z4914 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6148,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7292,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5146,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2010,Z6720,Z2010,Z2010⟩,⟨(R Z3014 u90 90),Z7828,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4548,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1297,(R Z5515 u90 90),Z1297,Z1297⟩,⟨(R Z2185 u108 108),Z6971,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),(R Z4765 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z5812 u102 102),Z1478,Z1478⟩,⟨Z2378,Z7162,Z2378,Z2378⟩,Z3615⟩,⟨⟨(R u79 Z792 79),(R Z4962 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6228,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z7446,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z5218,Z1129,Z1129⟩,⟨Z2040,Z6763,Z2040,Z2040⟩,(R u116 Z3106 116)⟩,⟨⟨(R Z403 u88 88),(R Z4640 u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1362,(R (R Z5563 u90 90) u120 120),Z1362,Z1362⟩,⟨(R u44 Z2246 44),Z7007,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3294 127)⟩,⟨⟨Z697,Z4812,Z697,Z697⟩,⟨(R u22 Z1505 22),Z5984,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7218,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3741⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4989 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1813 u100 100),Z6336,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),Z7587,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4408 u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1191 24),(R (R Z5282 u102 102) u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2107,Z6846,Z2107,Z2107⟩,Z3195⟩,⟨⟨Z459,(R Z4698 u120 120),Z459,Z459⟩,⟨Z1395,(R Z5621 u102 102),Z1395,Z1395⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7051,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3463⟩,⟨⟨(R u15 Z727 15),Z4858,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1529,Z6064,Z1529,Z1529⟩,⟨(R u113 Z2532 113),Z7247,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3854⟩,⟨⟨Z970,(R (R (R Z5026 u76 76) u102 102) u120 120),Z970,Z970⟩,⟨Z1880,Z6500,Z1880,Z1880⟩,⟨(R u63 Z2826 63),Z7671,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5070 u120 120),Z1023,Z1023⟩,⟨Z1940,Z6632,Z1940,Z1940⟩,⟨Z2978,Z7757,Z2978,Z2978⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4504 u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1283 u90 90),(R Z5461 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6916,Z2155,Z2155⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z555 79),(R Z4738 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1438,(R Z5795 u102 102),Z1438,Z1438⟩,⟨Z2356,Z7119,Z2356,Z2356⟩,Z3574⟩,⟨⟨(R u15 Z759 15),(R Z4924 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,Z6170,Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z7341,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4252,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1085 22),(R Z5160 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2028,Z6735,Z2028,Z2028⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z346 79),(R Z4596 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,(R Z5531 u90 90),Z1301,Z1301⟩,⟨(R u44 Z2191 44),Z6981,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3264⟩,⟨⟨(R u79 Z656 79),Z4773,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,Z5839,Z1490,Z1490⟩,⟨Z2386,Z7186,Z2386,Z2386⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4966 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1723 36),Z6246,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7460,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4362,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1174,(R (R Z5232 u90 90) u120 120),Z1174,Z1174⟩,⟨Z2044,Z6782,Z2044,Z2044⟩,(R Z3120 u108 108)⟩,⟨⟨(R u1 Z414 1),Z4656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1367,(R Z5573 u90 90),Z1367,Z1367⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7014,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3323⟩,⟨⟨Z708,(R (R Z4823 u90 90) u120 120),Z708,Z708⟩,⟨(R u22 Z1509 22),Z5994,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2478,Z7225,Z2478,Z2478⟩,Z3760⟩,⟨⟨Z926,(R (R Z5003 u76 76) u102 102),Z926,Z926⟩,⟨(R u36 Z1819 36),Z6416,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u22 Z2768 22),Z7611,(R u22 Z2768 22),(R u22 Z2768 22)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4422,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),(R Z5300 u120 120),(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2131,Z6884,Z2131,Z2131⟩,Z3201⟩,⟨⟨Z478,(R Z4710 u120 120),Z478,Z478⟩,⟨Z1399,(R (R Z5722 u102 102) u120 120),Z1399,Z1399⟩,⟨Z2317,Z7069,Z2317,Z2317⟩,Z3489⟩,⟨⟨(R u15 Z741 15),(R Z4880 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6096,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z7253,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3866⟩,⟨⟨(R u24 Z976 24),(R (R Z5033 u76 76) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1922 u102 102),Z6526,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2855 u120 120),Z7691,(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1069,(R Z5103 u90 90),Z1069,Z1069⟩,⟨Z1944,Z6672,Z1944,Z1944⟩,⟨Z2990,Z7774,Z2990,Z2990⟩⟩,⟨⟨Z300,Z4524,Z300,Z300⟩,⟨Z1289,Z5490,Z1289,Z1289⟩,⟨Z2170,Z6935,Z2170,Z2170⟩,(R u127 Z3251 127)⟩,⟨⟨Z579,(R Z4745 u76 76),Z579,Z579⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5802 u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2361,Z7126,Z2361,Z2361⟩,Z3589⟩,⟨⟨(R u15 Z763 15),(R (R Z4934 u76 76) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),Z6190,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7416,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z5175 u120 120),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2032,Z6749,Z2032,Z2032⟩,(R u127 Z3050 127)⟩,⟨⟨Z383,(R (R Z4612 u102 102) u120 120),Z383,Z383⟩,⟨Z1305,(R (R Z5539 u90 90) u120 120),Z1305,Z1305⟩,⟨(R Z2236 u108 108),Z6986,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3268 63)⟩,⟨⟨Z669,Z4782,Z669,Z669⟩,⟨Z1496,(R Z5850 u120 120),Z1496,Z1496⟩,⟨(R Z2396 u102 102),Z7193,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4974 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6258,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z7567,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z4034⟩⟩,⟨⟨⟨Z141,(R Z4372 u90 90),Z141,Z141⟩,⟨(R Z1180 u88 88),(R Z5259 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2065,Z6817,Z2065,Z2065⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z437 65),Z4672,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z5584 u90 90) u120 120),Z1376,Z1376⟩,⟨(R u44 Z2254 44),Z7026,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3418⟩,⟨⟨Z714,Z4836,Z714,Z714⟩,⟨Z1513,Z6008,Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z7231,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3764⟩,⟨⟨Z950,(R Z5008 u76 76),Z950,Z950⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6448,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7634,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4454,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1201 24),(R Z5311 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2137 44),Z6895,(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3218⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4718,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1404,(R Z5735 u120 120),Z1404,Z1404⟩,⟨Z2343,Z7080,Z2343,Z2343⟩,Z3500⟩,⟨⟨(R u79 Z745 79),(R Z4898 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6108,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),Z7263,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3875⟩,⟨⟨Z984,(R (R Z5039 u76 76) u120 120),Z984,Z984⟩,⟨Z1928,Z6536,Z1928,Z1928⟩,⟨(R u49 Z2920 49),Z7703,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4210,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R Z5113 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2001,Z6713,Z2001,Z2001⟩,⟨Z3005,Z7801,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z318 15),Z4538,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1293,(R Z5506 u120 120),Z1293,Z1293⟩,⟨Z2181,Z6944,Z2181,Z2181⟩,(R u127 Z3255 127)⟩,⟨⟨Z618,Z4751,Z618,Z618⟩,⟨Z1468,(R Z5807 u102 102),Z1468,Z1468⟩,⟨Z2366,Z7133,Z2366,Z2366⟩,Z3595⟩,⟨⟨(R u15 Z768 15),(R Z4954 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1659,Z6204,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z7434,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4340,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1094 22),(R Z5191 u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u36 Z2036 36),Z6754,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3071⟩,⟨⟨Z394,Z4628,Z394,Z394⟩,⟨Z1309,(R (R Z5555 u90 90) u102 102),Z1309,Z1309⟩,⟨Z2241,Z6994,Z2241,Z2241⟩,(R u63 Z3272 63)⟩,⟨⟨Z692,Z4801,Z692,Z692⟩,⟨Z1501,Z5960,Z1501,Z1501⟩,⟨(R Z2400 u102 102),Z7200,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3733⟩,⟨⟨Z879,(R (R Z4978 u76 76) u90 90),Z879,Z879⟩,⟨(R u36 Z1770 36),Z6290,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2733 113),Z7572,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4042⟩⟩,⟨⟨⟨Z179,(R (R Z4388 u90 90) u102 102),Z179,Z179⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5264,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6837,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z447 65),(R Z4684 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z5604,Z1390,Z1390⟩,⟨(R u44 Z2258 44),Z7038,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3456⟩,⟨⟨Z718,Z4853,Z718,Z718⟩,⟨(R u22 Z1517 22),Z6036,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2528 113),Z7239,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3830⟩,⟨⟨Z965,(R (R Z5022 u76 76) u102 102),Z965,Z965⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6472,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7646,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4464,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1236,(R (R Z5428 u90 90) u120 120),Z1236,Z1236⟩,⟨Z2141,Z6905,Z2141,Z2141⟩,Z3222⟩,⟨⟨(R Z510 u90 90),(R Z4726 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1408,(R Z5747 u120 120),Z1408,Z1408⟩,⟨Z2348,Z7098,Z2348,Z2348⟩,Z3546⟩,⟨⟨(R u79 Z749 79),(R Z4906 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6128,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z7276,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3879⟩,⟨⟨Z1004,(R Z5045 u76 76),Z1004,Z1004⟩,⟨Z1932,Z6564,Z1932,Z1932⟩,⟨(R u113 Z2943 113),Z7716,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4136 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21474 ok21474)
