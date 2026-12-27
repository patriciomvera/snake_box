import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s15887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 524340) (lf 57349) (lf 57349)) (node (lf 66524816023607) (lf 846758101054357524) (lf 66524816023607) (lf 66524816023607)) (lf 1957999) (lf 3539327)) (node (node (lf 5570453523) (lf 119860995244116) (lf 5570453523) (lf 5570453523)) (node (lf 12027664488512300269574) (lf 91266713714726) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712130777) (lf 1116988373152940048)) (node (node (lf 100616656707719) (lf 891820484734795844) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 936856481612562500) (lf 1744981) (lf 1744981)) (lf 3211529) (lf 102258474123292)) (node (node (lf 131403384971431) (lf 747687700647411724) (lf 131403384971431) (lf 131403384971431)) (lf 16980353243) (lf 3293511) (lf 136350985551916))) (node (node (node (lf 7158066364012550996100) (lf 954863182198341686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916399648939) (lf 7453232293481722200100) (lf 103916399648939) (lf 103916399648939)) (lf 7584194665) (lf 13087653934)) (node (node (lf 1220745) (lf 138554572243056) (lf 1220745) (lf 1220745)) (node (lf 15772246155) (lf 7453331383668640809016) (lf 15772246155) (lf 15772246155)) (lf 16846315739) (lf 100062001020944)) (node (node (lf 7046766629) (lf 972892974609006674) (lf 7046766629) (lf 7046766629)) (lf 14295916693) (lf 3359007) (lf 6442975260)) (node (node (lf 4362444841) (lf 882806686598234124) (lf 4362444841) (lf 4362444841)) (lf 1925349) (lf 3227987) (lf 100067235512366))) (node (node (node (lf 2617319431) (lf 131953878499386) (lf 2617319431) (lf 2617319431)) (node (lf 68723839311925) (lf 7674692301558441803812) (lf 68723839311925) (lf 68723839311925)) (lf 16577880243) (lf 13087014976)) (node (node (lf 10478164998020038606860) (lf 990866691188293640) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912858300615) (lf 909828286778523704) (lf 114912858300615) (lf 114912858300615)) (lf 1007735) (lf 14227767312)) (node (node (lf 101166412513416) (lf 738665112659066888) (lf 101166412513416) (lf 101166412513416)) (lf 53332287348821) (lf 3309867) (lf 94569274638376)) (node (node (lf 102816619585683) (lf 936856480001851404) (lf 102816619585683) (lf 102816619585683)) (lf 7315693637) (lf 3342691) (lf 1135002771931004974))) (node (node (node (lf 24740957921293) (lf 1117009263874179136) (lf 24740957921293) (lf 24740957921293)) (node (lf 581699) (lf 90167202086948) (lf 581699) (lf 581699)) (lf 8121147447) (lf 774711497837576208)) (node (node (lf 88255274414894044026257412) (lf 909808494965243924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033618231379) (lf 882808888037507132) (lf 50033618231379) (lf 50033618231379)) (lf 8658034801) (lf 117654187327504)) (node (node (lf 59926403964965) (lf 7674674271766769500168) (lf 59926403964965) (lf 59926403964965)) (lf 120960977617098) (lf 3522875) (lf 783720897457799212)) (node (node (lf 93694038668630720082395158) (lf 7231952420594004721684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 13282160193960349040680) (lf 3375481) (lf 8855401021365870575662)))) (node (node (node (node (lf 90119) (lf 138546787123252) (lf 90119) (lf 90119)) (node (lf 66524279119913) (lf 8117450179329202356244) (lf 66524279119913) (lf 66524279119913)) (lf 16175194343) (lf 117660831105040)) (node (node (lf 115460667506835) (lf 138552693194836) (lf 115460667506835) (lf 115460667506835)) (node (lf 1035945575865442498) (lf 7674728333653995716650) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16711884985) (lf 4295393296)) (node (node (lf 8486322024707295297670) (lf 107759119622212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 8117540277710028996676) (lf 51132995625029) (lf 51132995625029)) (lf 3260685) (lf 131948911951900)) (node (node (lf 15973343398) (lf 891802890870751244) (lf 15973343398) (lf 15973343398)) (lf 778327) (lf 3244363) (lf 1135001672419639340))) (node (node (node (lf 1409392645) (lf 116560447045686) (lf 1409392645) (lf 1409392645)) (node (lf 137451571470514) (lf 7305676355290286866468) (lf 137451571470514) (lf 137451571470514)) (lf 140753663541456) (lf 1135014320159031342)) (node (node (lf 1515657) (lf 1135020364117311566) (lf 1515657) (lf 1515657)) (node (lf 14832771275) (lf 846777891995222072) (lf 14832771275) (lf 14832771275)) (lf 2072701) (lf 12482723856)) (node (node (lf 3825541129) (lf 747672307484426248) (lf 3825541129) (lf 3825541129)) (lf 14832803989) (lf 3195173) (lf 14630469660)) (node (node (lf 7583834157) (lf 945857082320945164) (lf 7583834157) (lf 7583834157)) (lf 1925351) (lf 3277145) (lf 9150404811357684154414))) (node (node (node (lf 13355786375) (lf 13825065024) (lf 13355786375) (lf 13355786375)) (node (lf 68723570810909) (lf 846766897147379748) (lf 68723570810909) (lf 68723570810909)) (lf 16712098005) (lf 16107724912)) (node (node (lf 778263) (lf 107758515421196) (lf 778263) (lf 778263)) (node (lf 114363102478534) (lf 936849884811231288) (lf 114363102478534) (lf 114363102478534)) (lf 115457138689183988937637950) (lf 16107044880)) (node (node (lf 90068884532266470469812234) (lf 7231871349203642138632) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 12691900407449987498068) (lf 3244337) (lf 8855220874082240544808)) (node (node (lf 1089973376620322978) (lf 990907372917112844) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1876133) (lf 3260777) (lf 119858445107246))) (node (node (node (lf 9887652997286160605188) (lf 1135024762163740736) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1630403) (lf 7969822193439333613606) (lf 1630403) (lf 1630403)) (lf 16712130743) (lf 1080956277062172688)) (node (node (lf 1026915284316102818) (lf 990873288258060308) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 102158438020456222074355730) (lf 7748569363040101335100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8657838145) (lf 131948912312336)) (node (node (lf 7315234853) (lf 846751503984590856) (lf 7315234853) (lf 7315234853)) (lf 1810525) (lf 3440961) (lf 94562295382060)) (node (node (lf 101717107957927) (lf 7969822183543728963604) (lf 101717107957927) (lf 101717107957927)) (lf 7315742795) (lf 3539321) (lf 1080959575597514798)))) (node (node (node (node (lf 1106053) (lf 16643981364) (lf 1106053) (lf 1106053)) (node (lf 16711622825) (lf 7969939277134040809492) (lf 16711622825) (lf 16711622825)) (lf 16040943791) (lf 136352529055760)) (node (node (lf 10182981046450943836164) (lf 138552827412566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8486466157489704943750) (lf 7453313365971596410930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389615723) (lf 117653515960336)) (node (node (lf 57727112241189) (lf 990902975072010314) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133264076821) (lf 118754504409176) (lf 51133264076821) (lf 51133264076821)) (lf 3227925) (lf 102258876825628)) (node (node (lf 3154485265) (lf 90167201529868) (lf 3154485265) (lf 3154485265)) (lf 12987084341976450695248) (lf 3359055) (lf 11677368366))) (node (node (node (lf 4630683653) (lf 12482773050) (lf 4630683653) (lf 4630683653)) (node (lf 35738222026805) (lf 7231952429390097743908) (lf 35738222026805) (lf 35738222026805)) (lf 17181843664) (lf 107214598045750)) (node (node (lf 6107144219) (lf 981902372954128470) (lf 6107144219) (lf 6107144219)) (node (lf 13960298692) (lf 7748515317645549535288) (lf 13960298692) (lf 13960298692)) (lf 14020102025498287898684) (lf 1135009369000722448)) (node (node (lf 101716168335525) (lf 6124985639985762959368) (lf 101716168335525) (lf 101716168335525)) (lf 48934106587207) (lf 3326245) (lf 16912449564)) (node (node (lf 7583637521) (lf 101162317971468) (lf 7583637521) (lf 7583637521)) (lf 1925283) (lf 3375457) (lf 7896044228741662457902))) (node (node (node (lf 9740061023700435124228) (lf 786496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16912982188) (lf 891802893421166628) (lf 16912982188) (lf 16912982188)) (lf 16711983317) (lf 100059182235664)) (node (node (lf 352291) (lf 115455096930316) (lf 352291) (lf 352291)) (node (lf 62128917192783) (lf 945857084065988664) (lf 62128917192783) (lf 62128917192783)) (lf 2056439) (lf 963883575726948368)) (node (node (lf 102815948431499) (lf 7969741112153366380552) (lf 102815948431499) (lf 102815948431499)) (lf 14564384981) (lf 3522869) (lf 11274813480)) (node (node (lf 33538661834773) (lf 120953527566348) (lf 33538661834773) (lf 33538661834773)) (lf 6912794663) (lf 3244397) (lf 138550143057966))) (node (node (node (lf 1140973581) (lf 138546787385408) (lf 1140973581) (lf 1140973581)) (node (lf 1459221260487139394) (lf 846767996390572070) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16577781943) (lf 1080958476085461008)) (node (node (lf 1368103) (lf 882795693293994020) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 936852083834486844) (lf 133605361361107) (lf 133605361361107)) (lf 3187075) (lf 11274616860)) (node (node (lf 59926403915789) (lf 972852293282758664) (lf 59926403915789) (lf 59926403915789)) (lf 68725718605853) (lf 3178821) (lf 11543248940)) (node (node (lf 101167352135846) (lf 7231970434992514236436) (lf 101167352135846) (lf 101167352135846)) (lf 16040943787) (lf 3391869) (lf 9298276001523035996206)))) (node (node (node (node (lf 1204359) (lf 138546787385396) (lf 1204359) (lf 1204359)) (node (lf 94902964506261946789871642) (lf 990873289130475540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 8855513644349823500462) (lf 107214061076526)) (node (node (lf 14295408773) (lf 16107044960) (lf 14295408773) (lf 14295408773)) (node (lf 12175328513094792527882) (lf 936846586007912498) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980599027) (lf 138546787024912)) (node (node (lf 57728185999399) (lf 972891875097378896) (lf 57728185999399) (lf 57728185999399)) (lf 14564368595) (lf 3375389) (lf 1135009369000722460)) (node (node (lf 7583686697) (lf 972870983906312204) (lf 7583686697) (lf 7583686697)) (lf 876647) (lf 3211601) (lf 95663954493486))) (node (node (node (lf 13221568645) (lf 1080966172667019322) (lf 13221568645) (lf 13221568645)) (node (lf 68723570860085) (lf 7969822192339821985828) (lf 68723570860085) (lf 68723570860085)) (lf 2023667) (lf 113262784528448)) (node (node (lf 51129237020685) (lf 666607518017028104) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695823) (lf 7969885253729721565240) (lf 1695823) (lf 1695823)) (lf 141304224522429) (lf 131948912050192)) (node (node (lf 828755251310133384) (lf 6125057697579801018376) (lf 828755251310133384) (lf 828755251310133384)) (lf 135254427492562) (lf 3309863) (lf 138546787385372)) (node (node (lf 11216124835161132302352) (lf 972880879511109644) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 1876069) (lf 3490145) (lf 11677466670))) (node (node (node (lf 2885787659) (lf 963883575726948416) (lf 2885787659) (lf 2885787659)) (node (lf 516143) (lf 972867686445547556) (lf 516143) (lf 516143)) (lf 136355684057300) (lf 117653515763728)) (node (node (lf 1466531) (lf 7248535564) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756686) (lf 990893080071340088) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8658067577) (lf 963886874261880848)) (node (node (lf 3020251173) (lf 765686710423339016) (lf 3020251173) (lf 3020251173)) (lf 51133398278219) (lf 3522871) (lf 11275075624)) (node (node (lf 33538661720085) (lf 6936723450620822208532) (lf 33538661720085) (lf 33538661720085)) (lf 16577781927) (lf 3457393) (lf 8043735274921919152174))) (node (node (node (lf 5435957257) (lf 131955220676686) (lf 5435957257) (lf 5435957257)) (node (lf 15369674949) (lf 909818391173873702) (lf 15369674949) (lf 15369674949)) (lf 66527500640313) (lf 954858784151683088)) (node (node (lf 88859811120685952352403462) (lf 90167202013220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 133605361344659) (lf 990895279094595644) (lf 133605361344659) (lf 133605361344659)) (lf 3318163) (lf 837765192095219740)) (node (node (lf 12617883812) (lf 846758097832804364) (lf 12617883812) (lf 12617883812)) (lf 68725718556701) (lf 3293509) (lf 117659287601196)) (node (node (lf 1515577) (lf 7748479269057321205780) (lf 1515577) (lf 1515577)) (lf 13429734148749317144620) (lf 3539325) (lf 12482723892))))) (node (node (node (node (node (lf 90117) (lf 116553870213172) (lf 90117) (lf 90117)) (node (lf 66524279136297) (lf 7674728321559367811092) (lf 66524279136297) (lf 66524279136297)) (lf 7584211023) (lf 13086457872)) (node (node (lf 12013707411) (lf 14227865684) (lf 12013707411) (lf 12013707411)) (node (lf 12027736546106338197510) (lf 7453313361573549899818) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712130745) (lf 1135002771930857488)) (node (node (lf 100617059360903) (lf 909834883244310596) (lf 100617059360903) (lf 100617059360903)) (node (lf 51133264076883) (lf 936856481880997956) (lf 51133264076883) (lf 51133264076883)) (lf 3293449) (lf 4295393308)) (node (node (lf 11745444006) (lf 765702099425329164) (lf 11745444006) (lf 11745444006)) (lf 16980353237) (lf 3342663) (lf 138550008840236))) (node (node (node (lf 872488965) (lf 963870381587300406) (lf 872488965) (lf 872488965)) (node (lf 138001394393267) (lf 7969741127546529169444) (lf 138001394393267) (lf 138001394393267)) (lf 7584194641) (lf 963877534318641198)) (node (node (lf 1515669) (lf 138555109113976) (lf 1515669) (lf 1515669)) (node (lf 129207314800843) (lf 7674692312553558081592) (lf 129207314800843) (lf 129207314800843)) (lf 16846250203) (lf 1080963973643681808)) (node (node (lf 31338833158153) (lf 990907373118521426) (lf 31338833158153) (lf 31338833158153)) (lf 14832836821) (lf 3440927) (lf 131948912050204)) (node (node (lf 3020234769) (lf 891813885987192844) (lf 3020234769) (lf 3020234769)) (lf 1990885) (lf 3277139) (lf 7822239238048180518958))) (node (node (node (lf 4764803079) (lf 136351925076026) (lf 4764803079) (lf 4764803079)) (node (lf 68723839311917) (lf 7969840206738331500580) (lf 68723839311917) (lf 68723839311917)) (lf 16846315699) (lf 136352529055808)) (node (node (lf 221207) (lf 81370235961356) (lf 221207) (lf 221207)) (node (lf 131405666967755) (lf 909828287046959160) (lf 131405666967755) (lf 131405666967755)) (lf 1007727) (lf 14362001424)) (node (node (lf 101166412497032) (lf 6272640657369000624136) (lf 101166412497032) (lf 101166412497032)) (lf 66526426882133) (lf 3326251) (lf 8855211866882985787432)) (node (node (lf 133603213631667) (lf 108858899480588) (lf 133603213631667) (lf 133603213631667)) (lf 7315693605) (lf 3178857) (lf 113261375242286))) (node (node (node (lf 9887652990688889487364) (lf 1135023662652096576) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 614467) (lf 765703203097755686) (lf 614467) (lf 614467)) (lf 7986667575) (lf 783718697226534928)) (node (node (lf 95119098552453) (lf 936830092729516052) (lf 95119098552453) (lf 95119098552453)) (node (lf 102158438020456222141603906) (lf 7674737350748855124028) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8658034785) (lf 1080981565829988368)) (node (node (lf 59926403964941) (lf 7969822176946659196936) (lf 59926403964941) (lf 59926403964941)) (lf 137453719216338) (lf 3350935) (lf 95669054717996)) (node (node (lf 93696104730989123407855654) (lf 7453313349478921994260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13282196222757368004648) (lf 3424633) (lf 9150548926545760272430)))) (node (node (node (node (lf 286727) (lf 14227767348) (lf 286727) (lf 286727)) (node (lf 66524816023593) (lf 8117504222524730900500) (lf 66524816023593) (lf 66524816023593)) (lf 16175194319) (lf 119859854393360)) (node (node (lf 1220629) (lf 14362083414) (lf 1220629) (lf 1220629)) (node (lf 963883583311200390) (lf 891806191956049962) (lf 963883583311200390) (lf 963883583311200390)) (lf 1153058410315055288) (lf 426000)) (node (node (lf 1384489) (lf 107759388057668) (lf 1384489) (lf 1384489)) (node (lf 51132995624981) (lf 107759388131396) (lf 51132995624981) (lf 51132995624981)) (lf 3293453) (lf 138546787024924)) (node (node (lf 130853629149350) (lf 936838887815544844) (lf 130853629149350) (lf 130853629149350)) (lf 778319) (lf 3260747) (lf 819750793317351470))) (node (node (node (lf 2483134469) (lf 12214599734) (lf 2483134469) (lf 2483134469)) (node (lf 137451571470506) (lf 7969759141945038684196) (lf 137451571470506) (lf 137451571470506)) (lf 17181843694) (lf 13086752820)) (node (node (lf 1777801) (lf 963886874932985940) (lf 1777801) (lf 1777801)) (node (lf 14832722117) (lf 846777892263657528) (lf 14832722117) (lf 14832722117)) (lf 68726792364093) (lf 963872580610506768)) (node (node (lf 7046897705) (lf 828737101985054728) (lf 7046897705) (lf 7046897705)) (lf 14295802005) (lf 3227941) (lf 786460)) (node (node (lf 7583670289) (lf 972878680487821324) (lf 7583670289) (lf 7583670289)) (lf 1990887) (lf 3391835) (lf 9297978763947629002798))) (node (node (node (lf 13356032135) (lf 14227767360) (lf 13356032135) (lf 13356032135)) (node (lf 139100906021037) (lf 7674728330355460833316) (lf 139100906021037) (lf 139100906021037)) (lf 16980533461) (lf 117658683703382)) (node (node (lf 10551960982613441822734) (lf 108858027065356) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 130855844045002) (lf 7969939296925250109496) (lf 130855844045002) (lf 130855844045002)) (lf 2105595) (lf 16643981328)) (node (node (lf 102816082665643) (lf 7453232278088559411208) (lf 102816082665643) (lf 102816082665643)) (lf 1549291054346977364) (lf 3326257) (lf 11274715176)) (node (node (lf 1089971177395601554) (lf 990910671452045324) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15369543845) (lf 3309929) (lf 11677728814))) (node (node (node (lf 3154255887) (lf 119853210615872) (lf 3154255887) (lf 3154255887)) (node (lf 1663171) (lf 8117396146029278461990) (lf 1663171) (lf 1663171)) (lf 16577880279) (lf 783720896249823248)) (node (node (lf 8412490009117514285188) (lf 81370840555540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410953392339) (lf 7969930291925018607676) (lf 120410953392339) (lf 120410953392339)) (lf 17249050873) (lf 136347495694352)) (node (node (lf 4094009357) (lf 7674728314962298044424) (lf 4094009357) (lf 4094009357)) (lf 68725987057755) (lf 3506497) (lf 11543150636)) (node (node (lf 135802102669491) (lf 8117396136133673811988) (lf 135802102669491) (lf 135802102669491)) (lf 7315742763) (lf 3187075) (lf 1116988373153349678)))) (node (node (node (node (lf 1138821) (lf 16912449588) (lf 1138821) (lf 1138821)) (node (lf 136351858475176) (lf 8117513229723985657876) (lf 136351858475176) (lf 136351858475176)) (lf 16040911055) (lf 138551552344080)) (node (node (lf 10182981059645083369476) (lf 14630518874) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663051) (lf 7674674294856513683506) (lf 1663051) (lf 1663051)) (lf 8389615707) (lf 119852807651344)) (node (node (lf 3825541159) (lf 111057654505546) (lf 3825541159) (lf 3825541159)) (lf 48933972254741) (lf 3277077) (lf 12482723868)) (node (node (lf 7583686701) (lf 846767993437601804) (lf 7583686701) (lf 7583686701)) (lf 12987084341976450662480) (lf 3457359) (lf 927837185984856110))) (node (node (node (lf 4630814725) (lf 954865381221597242) (lf 4630814725) (lf 4630814725)) (node (lf 35738222026781) (lf 7305739405685070168100) (lf 35738222026781) (lf 35738222026781)) (lf 1990771) (lf 524323)) (node (node (lf 3959644179) (lf 1117010363385905238) (lf 3959644179) (lf 3959644179)) (node (lf 14765654218) (lf 7969876246530466807864) (lf 14765654218) (lf 14765654218)) (lf 16980598973) (lf 524304)) (node (node (lf 92919941079177) (lf 6789068426640514777096) (lf 92919941079177) (lf 92919941079177)) (lf 119311441748167) (lf 3162407) (lf 113256140750876)) (node (node (lf 7583834129) (lf 882808885621522444) (lf 7583834129) (lf 7583834129)) (lf 1990851) (lf 3408225) (lf 837765194645454894))) (node (node (node (lf 11342520455) (lf 16107044928) (lf 11342520455) (lf 11342520455)) (node (lf 532543) (lf 909817291662245924) (lf 532543) (lf 532543)) (lf 16980418773) (lf 102258473926672)) (node (node (lf 1351843) (lf 118753631862796) (lf 1351843) (lf 1351843)) (node (lf 53331750412305) (lf 8117540271112959230008) (lf 53331750412305) (lf 53331750412305)) (lf 2056431) (lf 113256140750864)) (node (node (lf 129205167038635) (lf 8117315064743311228936) (lf 129205167038635) (lf 129205167038635)) (lf 16711885015) (lf 3359031) (lf 1080956277062369320)) (node (node (lf 29140480991253) (lf 6789140490831622602772) (lf 29140480991253) (lf 29140480991253)) (lf 16040911047) (lf 3309933) (lf 927837187193028654))) (node (node (node (lf 1140957193) (lf 1135039055815114816) (lf 1140957193) (lf 1140957193)) (node (lf 1459221259480481796) (lf 846767996659007526) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577650871) (lf 95661001654288)) (node (node (lf 88859811120685952419553314) (lf 909817291058266148) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410819158163) (lf 7969939299124273365052) (lf 120410819158163) (lf 120410819158163)) (lf 3219847) (lf 11543085084)) (node (node (lf 103915460059301) (lf 990866691792273416) (lf 103915460059301) (lf 103915460059301)) (lf 68725987057749) (lf 3195205) (lf 1080958476085624876)) (node (node (lf 135252279746738) (lf 7305757411287486660628) (lf 135252279746738) (lf 135252279746738)) (lf 16846250187) (lf 3416479) (lf 100059853537332)))) (node (node (node (node (lf 1335431) (lf 837769590544482358) (lf 1335431) (lf 1335431)) (node (lf 94905178124558541550665770) (lf 81371109064724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1974385) (lf 878301994572759086)) (node (node (lf 116558232961156) (lf 16643981408) (lf 116558232961156) (lf 116558232961156)) (node (lf 12175328519691862294538) (lf 936846586276347954) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980599019) (lf 100059853537296)) (node (node (lf 57727112241161) (lf 990906273606893648) (lf 57727112241161) (lf 57727112241161)) (lf 14832804051) (lf 3391773) (lf 524316)) (node (node (lf 4362461201) (lf 93465736462348) (lf 4362461201) (lf 4362461201)) (lf 942187) (lf 3244369) (lf 1080959575597154350))) (node (node (node (lf 11074183301) (lf 1116994970222854202) (lf 11074183301) (lf 11074183301)) (node (lf 68723570860061) (lf 8117396144929766834212) (lf 68723570860061) (lf 68723570860061)) (lf 2056435) (lf 117660831105088)) (node (node (lf 51131384569877) (lf 846751503112175624) (lf 51131384569877) (lf 51131384569877)) (node (lf 100949364644900102929465358) (lf 7748542339243313807416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980353213) (lf 136347495432208)) (node (node (lf 101166412513444) (lf 6789140484234552836104) (lf 101166412513444) (lf 101166412513444)) (lf 135254427492550) (lf 3326247) (lf 1135039055815114780)) (node (node (lf 11216124835160998084624) (lf 990895278289027084) (lf 11216124835160998084624) (lf 11216124835160998084624)) (lf 7315726437) (lf 3514795) (lf 963865983540789294))) (node (node (node (lf 5033271307) (lf 113256140750912) (lf 5033271307) (lf 5033271307)) (node (lf 4362575929) (lf 972867686713983012) (lf 4362575929) (lf 4362575929)) (lf 138554707312852) (lf 6442680336)) (node (node (lf 1351717) (lf 738671709124853780) (lf 1351717) (lf 1351717)) (node (lf 16174948559) (lf 990893080339775544) (lf 16174948559) (lf 16174948559)) (lf 8658067569) (lf 116554675683344)) (node (node (lf 3020251149) (lf 801715507442368520) (lf 3020251149) (lf 3020251149)) (lf 104576584825608357357961242) (lf 3359035) (lf 131952670539816)) (node (node (lf 11363464596172608782372) (lf 747678908983590932) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15503777959) (lf 3482023) (lf 954858784957300782))) (node (node (node (lf 1204243) (lf 136353267253326) (lf 1204243) (lf 1204243)) (node (lf 1026937276495052932) (lf 945847188192903206) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13872528070710259417176) (lf 963865983540641808)) (node (node (lf 100617059377319) (lf 936846585403932722) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056162730178) (lf 990895279363031100) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3326211) (lf 95661806960668)) (node (node (lf 1433647) (lf 936830091722391564) (lf 1433647) (lf 1433647)) (lf 12839492374438441861204) (lf 3342661) (lf 119858310889516)) (node (node (lf 35737953558581) (lf 7969840197942238478356) (lf 35737953558581) (lf 35737953558581)) (lf 13429788193594314407980) (lf 3359103) (lf 102261024309300))))) (node (node (node (node (node (lf 155653) (lf 6442975284) (lf 155653) (lf 155653)) (node (lf 35737953542185) (lf 7748515297854340235284) (lf 35737953542185) (lf 35737953542185)) (lf 7449731119) (lf 13086654480)) (node (node (lf 14161191059) (lf 131955623329876) (lf 14161191059) (lf 14161191059)) (node (lf 12027736550504384708614) (lf 7969822195638356869162) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17249018073) (lf 100059182432272)) (node (node (lf 8486285992611741450374) (lf 936856481008582724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933972369477) (lf 7969939303522319876164) (lf 48933972369477) (lf 48933972369477)) (lf 3326217) (lf 426012)) (node (node (lf 130853629149350) (lf 828752495148040204) (lf 130853629149350) (lf 130853629149350)) (lf 794719) (lf 3162443) (lf 8855419034664868462636))) (node (node (node (lf 2483101701) (lf 100062001102902) (lf 2483101701) (lf 2483101701)) (node (lf 103366643826858) (lf 747687705076613156) (lf 103366643826858) (lf 103366643826858)) (lf 7584161873) (lf 107214061436974)) (node (node (lf 12416360585) (lf 954876377143345230) (lf 12416360585) (lf 12416360585)) (node (lf 8634058124478159274122) (lf 7969840217733447778360) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846250171) (lf 1116992771199516688)) (node (node (lf 57728185999397) (lf 120953527591004) (lf 57728185999397) (lf 57728185999397)) (lf 14564368581) (lf 3490079) (lf 138546787123228)) (node (node (lf 7583670313) (lf 909828284765110284) (lf 7583670313) (lf 7583670313)) (lf 1876163) (lf 3424597) (lf 7896026214343152943150))) (node (node (node (lf 4765048839) (lf 954865382027067450) (lf 4765048839) (lf 4765048839)) (node (lf 68723839311901) (lf 8117414159328276348964) (lf 68723839311901) (lf 68723839311901)) (lf 16309182643) (lf 138551552344128)) (node (node (lf 778267) (lf 91265840758796) (lf 778267) (lf 778267)) (node (lf 131405666967751) (lf 7969930289725995352120) (lf 131405666967751) (lf 131405666967751)) (lf 1007711) (lf 14630469648)) (node (node (lf 1400875) (lf 6789149491433807593480) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 3359023) (lf 783718698434543656)) (node (node (lf 133602945163411) (lf 990906273405468684) (lf 133602945163411) (lf 133602945163411)) (lf 6778560549) (lf 3211625) (lf 116559910174766))) (node (node (node (lf 9887652997286160605194) (lf 117654187327552) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 680003) (lf 7674647266661679644710) (lf 680003) (lf 680003)) (lf 16712130791) (lf 92363272028176)) (node (node (lf 125905692598437) (lf 945837291984273428) (lf 125905692598437) (lf 125905692598437)) (node (lf 102157552558725185994768402) (lf 8117477222917199183932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8658034753) (lf 1117010363385823248)) (node (node (lf 4094009381) (lf 828737105206640648) (lf 4094009381) (lf 4094009381)) (lf 137453719216330) (lf 3375425) (lf 8855220876281263800364)) (node (node (lf 93696104730989123407855638) (lf 7674674278363839266836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925227) (lf 3449251) (lf 9298122879135705120814)))) (node (node (node (node (lf 155659) (lf 786484) (lf 155659) (lf 155659)) (node (lf 12416639145) (lf 936830093333495828) (lf 12416639145) (lf 12416639145)) (lf 16175194287) (lf 10939531280)) (node (node (lf 29139004465171) (lf 131955757547606) (lf 29139004465171) (lf 29139004465171)) (node (lf 1035941177349128326) (lf 972870985248866346) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056315) (lf 113254932578320)) (node (node (lf 2751782949) (lf 936857580520210502) (lf 2751782949) (lf 2751782949)) (node (lf 46734814781461) (lf 972891875701358672) (lf 46734814781461) (lf 46734814781461)) (lf 3326221) (lf 100059853537308)) (node (node (lf 3154485289) (lf 972867685371379724) (lf 3154485289) (lf 3154485289)) (lf 106390194929471084095537232) (lf 3293515) (lf 837765192095268910))) (node (node (node (lf 4630618117) (lf 131953610063926) (lf 4630618117) (lf 4630618117)) (node (lf 137451504287914) (lf 765702103854563364) (lf 137451504287914) (lf 137451504287914)) (lf 16175186128) (lf 100059853537315)) (node (node (lf 118759605043336) (lf 1080980466318442580) (lf 118759605043336) (lf 118759605043336)) (node (lf 14832771269) (lf 7305793459875714990136) (lf 14832771269) (lf 14832771269)) (lf 14020102025499227553852) (lf 102261024309264)) (node (node (lf 7046766601) (lf 846751500762972168) (lf 7046766601) (lf 7046766601)) (lf 8117540287063797563540) (lf 3260709) (lf 16107044892)) (node (node (lf 4362412049) (lf 990893079265738764) (lf 4362412049) (lf 4362412049)) (lf 1892515) (lf 3277149) (lf 102266258800686))) (node (node (node (lf 1122313) (lf 14362001472) (lf 1122313) (lf 1122313)) (node (lf 12685099180) (lf 882795693897973796) (lf 12685099180) (lf 12685099180)) (lf 16980582629) (lf 117660831187030)) (node (node (lf 303139) (lf 111057050353676) (lf 303139) (lf 303139)) (node (lf 130855776895174) (lf 8117513249515194957880) (lf 130855776895174) (lf 130855776895174)) (lf 2105591) (lf 16912449552)) (node (node (lf 96218878664843) (lf 7674593206973476683784) (lf 96218878664843) (lf 96218878664843)) (lf 1549304248486510676) (lf 3375413) (lf 100066832859176)) (node (node (lf 1089973376418857106) (lf 118754504278028) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7047274567) (lf 3342697) (lf 131953073193006))) (node (node (node (lf 5301739535) (lf 131948912312384) (lf 5301739535) (lf 5301739535)) (node (lf 1728707) (lf 828753597881057318) (lf 1728707) (lf 1728707)) (lf 16577880247) (lf 94562295316496)) (node (node (lf 1026913085091496068) (lf 81371108990996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605092925651) (lf 8117504244514963456060) (lf 133605092925651) (lf 133605092925651)) (lf 17249050865) (lf 138546787385360)) (node (node (lf 7315365933) (lf 882780300735184904) (lf 7315365933) (lf 7315365933)) (lf 53332555816989) (lf 3522881) (lf 819749694476828716)) (node (node (lf 135802102669479) (lf 828743702276407316) (lf 135802102669479) (lf 135802102669479)) (lf 7181262891) (lf 3219847) (lf 1135002771931267118)))) (node (node (node (node (lf 1204357) (lf 113256140750900) (lf 1204357) (lf 1204357)) (node (lf 1531963) (lf 8117540251321749930004) (lf 1531963) (lf 1531963)) (lf 16040911023) (lf 11544059948)) (node (node (lf 83418980840616371454885892) (lf 131956025983066) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12175328519692063694914) (lf 8117396152626348228658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8389615675) (lf 6442876944)) (node (node (lf 2751782921) (lf 111057922941002) (lf 2751782921) (lf 2751782921)) (lf 51132995510293) (lf 3293461) (lf 102261024309276)) (node (node (lf 4362461225) (lf 91266444738572) (lf 4362461225) (lf 4362461225)) (lf 843877) (lf 3490127) (lf 954858784151732270))) (node (node (node (lf 10000343173) (lf 963872580610555962) (lf 10000343173) (lf 10000343173)) (node (lf 68723839311931) (lf 7453313358275015016484) (lf 68723839311931) (lf 68723839311931)) (lf 7718199347) (lf 548928)) (node (node (lf 6107389979) (lf 1135024762163822678) (lf 6107389979) (lf 6107389979)) (node (lf 14765605060) (lf 882806689282687032) (lf 14765605060) (lf 14765605060)) (lf 139105067049149) (lf 117653516058640)) (node (node (lf 101716168335497) (lf 6936642379230459625480) (lf 101716168335497) (lf 101716168335497)) (lf 1108004270019068102) (lf 3211559) (lf 116554675683356)) (node (node (lf 11216124835161132335144) (lf 936852081955274764) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 1990819) (lf 3440993) (lf 9150422825756193669166))) (node (node (node (lf 11342520453) (lf 16643981376) (lf 11342520453) (lf 11342520453)) (node (lf 516155) (lf 936838889426518052) (lf 516155) (lf 516155)) (lf 138555110080740) (lf 4295196688)) (node (node (lf 1368227) (lf 120952655151116) (lf 1368227) (lf 1368227)) (node (lf 62127843434513) (lf 972878681561825336) (lf 62127843434513) (lf 62127843434513)) (lf 2023663) (lf 1117005965339246608)) (node (node (lf 8633913991695749628042) (lf 747672311913824264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16711885013) (lf 3424567) (lf 116559507521576)) (node (node (lf 33538930286613) (lf 6936714443421567451156) (lf 33538930286613) (lf 33538930286613)) (lf 16040911015) (lf 3342701) (lf 9150512897748741242926))) (node (node (node (lf 44531361882121) (lf 1135043453861691456) (lf 44531361882121) (lf 44531361882121)) (node (lf 11953940565910645915652) (lf 7674728331454972461094) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9150697582724241866934) (lf 95661806960656)) (node (node (lf 88859811084653856798556166) (lf 936838888822538276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 8117540273311982485564) (lf 133605361377491) (lf 133605361377491)) (lf 3252619) (lf 95661001654300)) (node (node (lf 103365704237220) (lf 74774039298056) (lf 103365704237220) (lf 103365704237220)) (lf 53332555767837) (lf 3227973) (lf 1116987273641459756)) (node (node (lf 135252279746726) (lf 7453331363877431509012) (lf 135252279746726) (lf 135252279746726)) (lf 15772246187) (lf 3473789) (lf 12214255668)))) (node (node (node (node (lf 1204363) (lf 12214337590) (lf 1204363) (lf 1204363)) (node (lf 94905178124558541550665754) (lf 6789149506826970382372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129856946281) (lf 878304193596047406)) (node (node (lf 3691175955) (lf 16912449632) (lf 3691175955) (lf 3691175955)) (node (lf 14698537163) (lf 990889781536456754) (lf 14698537163) (lf 14698537163)) (lf 16980599003) (lf 12214255632)) (node (node (lf 3825541157) (lf 114356189388880) (lf 3825541157) (lf 3825541157)) (lf 121510330785941) (lf 3490077) (lf 116553870213148)) (node (node (lf 7583834159) (lf 936846584397053964) (lf 7583834159) (lf 7583834159)) (lf 106994141370981130044981282) (lf 3293521) (lf 1135002771930906670))) (node (node (node (lf 13221666949) (lf 116560715481146) (lf 13221666949) (lf 13221666949)) (node (lf 35738221977645) (lf 828752498369429540) (lf 35738221977645) (lf 35738221977645)) (lf 1990867) (lf 119859854393408)) (node (node (lf 51131384569869) (lf 882780300131205128) (lf 51131384569869) (lf 51131384569869)) (node (lf 100949364644900102929432590) (lf 7969903268128231079992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153060609606779068) (lf 138546787123216)) (node (node (lf 92919873962120) (lf 6936714436824497684488) (lf 92919873962120) (lf 92919873962120)) (lf 135254360342726) (lf 3162411) (lf 6420241649148895789096)) (node (node (lf 1466419) (lf 103361072824332) (lf 1466419) (lf 1466419)) (lf 7047258181) (lf 3539297) (lf 95663954591790))) (node (node (node (lf 5033517067) (lf 1117005965339246656) (lf 5033517067) (lf 5033517067)) (node (lf 11806492703664705601592) (lf 990882084955062308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 138555109966036) (lf 136347495137296)) (node (node (lf 88255274378863047984037892) (lf 846758100181942292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16107839694) (lf 101162318364728) (lf 16107839694) (lf 16107839694)) (lf 8658067553) (lf 1135023662652096528)) (node (node (lf 7315234859) (lf 6936804508817045258248) (lf 7315234859) (lf 7315234859)) (lf 121510733439179) (lf 3391803) (lf 136350717116456)) (node (node (lf 11363464596172608782356) (lf 6936741465019331723284) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1108016365720617126) (lf 3424627) (lf 9298113871936450363438))) (node (node (node (lf 3422724115) (lf 138552290541646) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 972868785957175334) (lf 1630279) (lf 1630279)) (lf 13872528070710259417144) (lf 95663954444304)) (node (node (lf 96218610196615) (lf 882806688410271800) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929188018558074372242) (lf 103361341620284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3350935) (lf 11677319196)) (node (node (lf 3154468903) (lf 972858889278226444) (lf 3154468903) (lf 3154468903)) (lf 12839366271999406669852) (lf 3162439) (lf 11543511084)) (node (node (lf 66524279136309) (lf 8117414150532183326740) (lf 66524279136309) (lf 66524279136309)) (lf 13429788191944845590572) (lf 3383707) (lf 1080966172666970164))))) (node (node (node (node (node (lf 286725) (lf 131948912050228) (lf 286725) (lf 286725)) (node (lf 66524816023605) (lf 7969876226739257507860) (lf 66524816023605) (lf 66524816023605)) (lf 16175194347) (lf 1597456)) (node (node (lf 14161436819) (lf 136353669906516) (lf 14161436819) (lf 14161436819)) (node (lf 127008023109831) (lf 8117396148228301717546) (lf 127008023109831) (lf 127008023109831)) (lf 17249018041) (lf 102258474123280)) (node (node (lf 8486322021408760414342) (lf 990899676537126980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972369429) (lf 8117513256112264724548) (lf 48933972369429) (lf 48933972369429)) (lf 3178765) (lf 6442876956)) (node (node (lf 15973343402) (lf 846766893925957644) (lf 15973343402) (lf 15973343402)) (lf 778331) (lf 3195211) (lf 1080958476085887020))) (node (node (node (lf 4630585349) (lf 1135007169977516086) (lf 4630585349) (lf 4630585349)) (node (lf 1126003273486450858) (lf 747687705345048612) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 111225898279995991999184976) (lf 1116999921649516590)) (node (node (lf 14563844233) (lf 963883576398102606) (lf 14563844233) (lf 14563844233)) (node (lf 14027415749) (lf 8117414170323392626744) (lf 14027415749) (lf 14027415749)) (lf 16846119099) (lf 102258876825616)) (node (node (lf 57727112224777) (lf 7248609375) (lf 57727112224777) (lf 57727112224777)) (lf 14832804037) (lf 3178789) (lf 14227767324)) (node (node (lf 4362444817) (lf 936849882931986444) (lf 4362444817) (lf 4362444817)) (lf 1876131) (lf 3178841) (lf 819750796135940142))) (node (node (node (lf 11208302727) (lf 1135009369001033786) (lf 11208302727) (lf 11208302727)) (node (lf 68723570810925) (lf 846766896878944292) (lf 68723570810925) (lf 68723570810925)) (lf 16980582643) (lf 1335392)) (node (node (lf 188431) (lf 103360468844556) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 936849884542795832) (lf 131405532717255) (lf 131405532717255)) (lf 909407) (lf 786448)) (node (node (lf 90068884478223274941366282) (lf 6936723444023752441864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526963769429) (lf 3211569) (lf 95668786282536)) (node (node (lf 837769598262853778) (lf 114356189265932) (lf 837769598262853778) (lf 837769598262853778)) (lf 1876165) (lf 3228009) (lf 117659421818926))) (node (node (node (lf 9887652997285959254020) (lf 1080981565829988416) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1614019) (lf 6936804525309719674918) (lf 1614019) (lf 1614019)) (lf 16712130775) (lf 11274616848)) (node (node (lf 774711505958748292) (lf 972858889748545556) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 102158438020455122562727954) (lf 909830485801779260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8657969217) (lf 1135024762163740688)) (node (node (lf 3020201997) (lf 846751503716155400) (lf 3020201997) (lf 3020201997)) (lf 137453652033738) (lf 3408193) (lf 819749693805723692)) (node (node (lf 93696104730988573316399126) (lf 7748461254658811691028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7449976939) (lf 3506553) (lf 981880382721572910)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711622839) (lf 936830093601931284) (lf 16711622839) (lf 16711622839)) (lf 16040943823) (lf 13087014928)) (node (node (lf 46732801187861) (lf 136353804124246) (lf 46732801187861) (lf 46732801187861)) (node (lf 1035945575395639430) (lf 7305739413381651562546) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389615731) (lf 116553870114832)) (node (node (lf 31338833174565) (lf 936859779543466058) (lf 31338833174565) (lf 31338833174565)) (node (lf 51133264076869) (lf 972891875969794128) (lf 51133264076869) (lf 51133264076869)) (lf 3178773) (lf 12214255644)) (node (node (lf 4362461229) (lf 90166933094412) (lf 4362461229) (lf 4362461229)) (lf 12987084341976450695256) (lf 3342667) (lf 95661807009838))) (node (node (node (lf 2483200005) (lf 136351656640566) (lf 2483200005) (lf 2483200005)) (node (lf 1548349) (lf 6936804524210208047140) (lf 1548349) (lf 1548349)) (lf 140753663541456) (lf 100060054945846)) (node (node (lf 3959660571) (lf 1135023662652194900) (lf 3959660571) (lf 3959660571)) (node (lf 120960239354052) (lf 7674728341350577111096) (lf 120960239354052) (lf 120960239354052)) (lf 14020102025499227422780) (lf 1116994970222805008)) (node (node (lf 57728185999369) (lf 74773770108936) (lf 57728185999369) (lf 57728185999369)) (lf 1761367) (lf 3309861) (lf 16643981340)) (node (node (lf 7583834153) (lf 101162049536012) (lf 7583834153) (lf 7583834153)) (lf 1990891) (lf 3318163) (lf 7822257252446690033710))) (node (node (node (lf 22541129293831) (lf 14630469696) (lf 22541129293831) (lf 22541129293831)) (node (lf 16912982202) (lf 882795694166409252) (lf 16912982202) (lf 16912982202)) (lf 16980582613) (lf 3489890320)) (node (node (lf 319523) (lf 114355585286156) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 945857083797553208) (lf 1712209) (lf 1712209)) (lf 2105583) (lf 954876376337989648)) (node (node (lf 129204361732267) (lf 7748380183268449107976) (lf 129204361732267) (lf 129204361732267)) (lf 1549304248956297302) (lf 3424565) (lf 102265856147496)) (node (node (lf 33538930286643) (lf 120953259130892) (lf 33538930286643) (lf 33538930286643)) (lf 7047274535) (lf 3178861) (lf 136351119769646))) (node (node (node (lf 5301985295) (lf 136347495694400) (lf 5301985295) (lf 5301985295)) (node (lf 1613893) (lf 7674692302657953431590) (lf 1613893) (lf 1613893)) (lf 16577781975) (lf 11543085072)) (node (node (lf 1026915284114751620) (lf 846766896274964516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211795902611) (lf 936852083566051388) (lf 118211795902611) (lf 118211795902611)) (lf 17249018097) (lf 1135043453861691408)) (node (node (lf 7315234829) (lf 945830695518486536) (lf 7315234829) (lf 7315234829)) (lf 51133398294557) (lf 3547567) (lf 9150404810258172526636)) (node (node (lf 135801968418983) (lf 828743702544842772) (lf 135801968418983) (lf 135801968418983)) (lf 16040943819) (lf 3375485) (lf 9298239972726016966702)))) (node (node (node (node (lf 1138823) (lf 117654187327540) (lf 1138823) (lf 1138823)) (node (lf 67623924949019) (lf 990873288862040084) (lf 67623924949019) (lf 67623924949019)) (lf 16040714415) (lf 13087637548)) (node (node (lf 14295408787) (lf 138553095848026) (lf 14295408787) (lf 14295408787)) (node (lf 12175256455500754599946) (lf 7674728338052042227762) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8255135803) (lf 131948911951888)) (node (node (lf 7046766631) (lf 945870277333106768) (lf 7046766631) (lf 7046766631)) (lf 12544200349672429731860) (lf 3326229) (lf 1080966172666970140)) (node (node (lf 3154452497) (lf 891806189405683724) (lf 3154452497) (lf 3154452497)) (lf 876645) (lf 3178833) (lf 963865983540690990))) (node (node (node (lf 11074084997) (lf 102261024358458) (lf 11074084997) (lf 11074084997)) (node (lf 33539064504349) (lf 7748461263454904713252) (lf 33539064504349) (lf 33539064504349)) (lf 13651140118578511626290) (lf 1597504)) (node (node (lf 33537050976269) (lf 74773166129160) (lf 33537050976269) (lf 33537050976269)) (node (lf 14765654212) (lf 7453376419664914595896) (lf 14765654212) (lf 14765654212)) (lf 17249050813) (lf 6442975248)) (node (node (lf 101716168319113) (lf 666607518621007880) (lf 101716168319113) (lf 101716168319113)) (lf 118761685926086) (lf 3227943) (lf 117654187327516)) (node (node (lf 11216124825265393434640) (lf 945859281344233484) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 8929278100447367282850) (lf 3473761) (lf 9297996778346138517550))) (node (node (node (lf 92368171745412) (lf 16912449600) (lf 92368171745412) (lf 92368171745412)) (node (lf 516151) (lf 8117540260117842952228) (lf 516151) (lf 516151)) (lf 138555110080724) (lf 229392)) (node (node (lf 1400995) (lf 6980100108) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 972878681830260792) (lf 62128917192721) (lf 62128917192721)) (lf 140754267586798) (lf 1135020364117164048)) (node (node (lf 1417261) (lf 747672312182259720) (lf 1417261) (lf 1417261)) (lf 136354006221012) (lf 3506487) (lf 117659019165736)) (node (node (lf 31339638464533) (lf 6789149498030877360148) (lf 31339638464533) (lf 31339638464533)) (lf 16577781959) (lf 3285391) (lf 7896161322331974303790))) (node (node (node (lf 5435957261) (lf 13825212494) (lf 5435957261) (lf 5435957261)) (node (lf 11953940565910645915652) (lf 882796793409601574) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2039929) (lf 11677319184)) (node (node (lf 88859811120682653817520134) (lf 90166933577764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092909203) (lf 972880880853516348) (lf 133605092909203) (lf 133605092909203)) (lf 3285391) (lf 819750793317302300)) (node (node (lf 11611226276) (lf 828743699054886924) (lf 11611226276) (lf 11611226276)) (lf 68725987057693) (lf 3260741) (lf 116559775957036)) (node (node (lf 135252212596902) (lf 7674692292762348781588) (lf 135252212596902) (lf 135252212596902)) (lf 1126030764498567338) (lf 3506557) (lf 102258876825652)))) (node (node (node (node (lf 1597587) (lf 927841584031465526) (lf 1597587) (lf 1597587)) (node (lf 94905178124558541550600218) (lf 6936723459416915230756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62129722695761) (lf 107214061174830)) (node (node (lf 5838921751) (lf 136355548954736) (lf 5838921751) (lf 5838921751)) (node (lf 15772278987) (lf 990889781804892210) (lf 15772278987) (lf 15772278987)) (lf 16980598971) (lf 963870381587218448)) (node (node (lf 2751766537) (lf 114356457824336) (lf 2751766537) (lf 2751766537)) (lf 14295916741) (lf 3522845) (lf 119852807749660)) (node (node (lf 7583686673) (lf 846777889042399244) (lf 7583686673) (lf 7583686673)) (lf 1892581) (lf 3162451) (lf 819750793988456494))) (node (node (node (lf 13221798021) (lf 12483035194) (lf 13221798021) (lf 13221798021)) (node (lf 35738221977629) (lf 828752498637864996) (lf 35738221977629) (lf 35738221977629)) (lf 1990835) (lf 6442999872)) (node (node (lf 10478164998020038606868) (lf 936823495659749384) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 100949364644899552838074382) (lf 8117477220718175928376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1056863) (lf 13825064976)) (node (node (lf 828755251310133384) (lf 7969732104954111623176) (lf 828755251310133384) (lf 828755251310133384)) (lf 1777753) (lf 3195179) (lf 774711499179786280)) (node (node (lf 32439284441139) (lf 103361341259788) (lf 32439284441139) (lf 32439284441139)) (lf 7047258149) (lf 3162467) (lf 1080959575597252654))) (node (node (node (lf 13624500363) (lf 116554675683392) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 990882085223497764) (lf 565315) (lf 565315)) (lf 8121147479) (lf 138546786828304)) (node (node (lf 88255274414891845003001860) (lf 882786897200971796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728595) (lf 7674728343549600366652) (lf 1728595) (lf 1728595)) (lf 8658067521) (lf 981902372551442448)) (node (node (lf 24741897609229) (lf 7231952413996934955016) (lf 24741897609229) (lf 24741897609229)) (lf 1126020867820241098) (lf 3440955) (lf 138549740404776)) (node (node (lf 1499191) (lf 6936804515414115024916) (lf 1499191) (lf 1499191)) (lf 108807751488355205487820840) (lf 3252619) (lf 963865984212058158))) (node (node (node (lf 5570207763) (lf 117661971955796) (lf 5570207763) (lf 5570207763)) (node (lf 12027736550504854511682) (lf 990883184466690086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13872528070710259286072) (lf 1080959575597105168)) (node (node (lf 127005338443943) (lf 909830485197799484) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206032956583854226) (lf 7674737355146901635140) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3178761) (lf 1135002771930857500)) (node (node (lf 91277957943849737030778894) (lf 81371108376588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14832853205) (lf 3227975) (lf 131952938975276)) (node (node (lf 35737953558569) (lf 846758100785922068) (lf 35737953558569) (lf 35737953558569)) (lf 13429788193594314358828) (lf 3408255) (lf 1135009369000722484))))))
set_option maxRecDepth 524288 in
private def p15887 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x135a202c4050575110622084d6973b00ec0774b9b87c62e662798528972f15ac2dc8392969308ec5a44b9586ee1374142422b8296132c1154b93892a087a5c2c3c716352dce2e0856696ab14c42bd4b5380de0af25a7c4a706cd2d2624a837709ba2a362d985c1095d17e60a581868a3f147c2fc40b5816a125c10f4999933205c45464b4382aa05da59fc29d06c90ff659c83fc8c03130c10f45ff806e03b22fecb4705090d6e058849305c20d6a2fdc40d030d17ce20b81868be3045c4a045ed8b8216ca2f5c01516e5150e2a185228bcb14942d845df89ba0ddc1c745dd881a06122edc5610b791766043844503990b0e13582c28b77138c5aa45af83422e1224dc49b168506660d881988b2b094c5a9427784be09da2b7c25f16910e461f68b4e85c7033459f414781a2051a142c385072109fe130827e81ef098414240cf819e03da079c0cf01e503d606780f481f3033c07c429984c60a620f3c25703cd078e12b81e283c3095c0f0421b84aa086a0bfc25902fd037e06680de81c30334070425d84a60972139c25f04e509c612f827085030984140428384c20a0a132c26505c50ba613282e885cb099417242bb87160aea2b6c56f0ad915862b785608ab315bc2ac45518ade1542065c5bb019514762dd851c8ac716ec2ca400f8ac6003a2a5c5630a9514c62b185308a1b158c28645058ac614122cec5af0b39142e2d7850a8baf176c2ec45938bb6164a21bc5e5086d16962f285a48a9f17942a745c18be617c22d5c5f30b5515762f9855c8a4b17f429244fb8bfa13ea2c8c5fd0b21156e2fe855a8aa717f42a945ad8bae16b22d4c5d70b51166e2ef859a8b13177c2c445498bbe15222ccc5ed0b31151e2f68546873b17ac1ce459f8bd6167a264c601099116fe2ff84c88a4b17ec26444378bba10da1cec5bf0739148e2e0839c8197149406545218a46032a27dc5210195003e27d800e97230e141c885b30be617c424a84ae971f0a9416082b68433095410c421d84aa087210fc255043d0d6e1c3835a857f0e2c15f42bd87160af214bc263052d0a6e131829a852b098c14a42e784ca0b9a1c7c385071d0e361c2838c96270c4c589427b84ce09ea5bbc4d316ed2dee06b8b7a96f309b45bc4b6187da2d82599c3c316652d1612a8b44967b098459e40ed81a603b2073c0d301cd03a606980e8854b09ac15242fb84da0bea083c0d5020d042606a8108838f03640e341cb81b2072a147c269051d072606c81c8839b03640e6415581ae0552148c26905210a36134828c851309a4144428b84d20a2a17fc26d05fd2e261078b88969b0f245a64b5f81a62d7a5a0c0d916812e3601882748aab17942aa4b8b881a10aa13ac25f04e92e2623481f2970f0e14274838e970b068c0d286b885fb09b417e4b7f89c60d1c1ba8b7f0b7a02fc28fc56f0a3d0e4e1c2839284f700e413d4b838812101c1db4b818b6a178e2f285e296ff0e141ba838e96fb259c49780b7126d0bf6222808705f92dee13583f5076d150e2b1854296f3021417f4b77899e12f21ecc3d907aa135a113c14b044d2dd624f8228968713b45a14b7384da0bf25b8c5cb0a0716bc2814b6f893e08aa5b3c4d9095d03be06983c901dd05265b3814896db06145b5c41508220eda1a6c33106990526068805902910b0e15282c3056d2da63e7885503361b2a5b3c53d0a0d24ae03b807912552d9609681151329255e4ab811712e92d8e016827696c3034402e814884ef0f0413b45798b5e15e25afc3cb007e03b25aec3c908a92d6e29680928a2b16bc28a4b598646115a28bc5630a2d11761ed845c96af023c05f4b55868e0e3a5a9c4df04b92d4612f83c104e5126624c84eb09ad2d3e02e8146969b034c01d80ec833306640d7867483cb095c0f245018a0215ca5a5c027004627025a4c02704e5071601081c503e515162fe85448a3717cc28d4499893612641db40eb81a603aa082c0d50209117606a845c85e312841788362968f15ac2dcc5bb0b712d1624b80b5043912962528b43880e135a5a0c445010e072a232c439076e119422c4b3f877e037a59ec3d1008a0a1259dc0dd00a214a4280c5ed0a010ee61dc8ad496732ca429545d1824e037227ac4f50ba20fe259bc0070ae12cd60908a3896670334015817101c12cc620f8b2f87d20fe2596c3eb02c60fe2595c5751653177c2e844f988420f821dcc3b907920f1c51c8ab304be00cc594852f09f215e41394b29879228e41e38ab300660ee459383c9147205a456b4b2782420372592c47303e516162c285eb0ae12c8e2ba84f50ba22c5e21083f88a4f16142f585268b8b11cc19c45a3812a14b629685138bae144a218c5850bd6141a1ffc40d03110fee24e8362872f0ffc1cb83fa885b10b426784308b030e641f04001879e00041f185338b4614ca166c417059914ee06c8b1689fb13f429d457d8b5e1602278c5eb0b09001e278857c8003001c00083cf01e9168e2f585c28a7b17ac29e44f789ee168a279c4f30b892c861e58b188b1b16242ef85a08a8316342a04b1f87fa16142f585ce8a6b17b429a458d89f2163258ec5eb0a652c6e133827a9633034c077445d8096041a22bc45d0746115a4cdc16902ce05644cd498d94b605bc4c64add884a108c56e4b17810610fc0e540dd819a037258ac20d01592c4e182830f1425) (q (ReplayFast.packedGroup 6 0x2c0a3b7c7750edd283e5868421161d28360d581a90d651dd6212842314351dbe5078421141906960d281ab035219923b6c4d908fd179e3b6876f03f61dd22bec5630bcd14e629c857d16790b16162804b051917a62f4856d04b91db60fe82070ed92e1e5c381b30cdd2e1e62f866c968f2e1c5a38bf6990b13a45cb8bf696e32dc4028450180861402641cc83033e06743364c838ec206cc3354069825a255a032c0fb1855000e034800300c9140601385009903069c0d187528e7f1cfc33681af0cc11cfe0d881b30e7d140602885010add1d960cd876498ff091c42b4c7d8ed61dc4120878298f7060420c4c79804e01046218c4b00a131de024828c98eb105c6324c73805a30a6614827298e30f3c1f04a49949205b40b589909493261c0b78a4881cf00ec0734c49812a00340334be7835a1dca2b9cbd5079e15cc2894bad877a2eb25adc02b16b50fb613183ec97772f9c5dd4be396d62f8a065c38901950b0e1f782c2838b0ecc0e24b9980562e62609c3bb182516ee26c85ba8a270eec2894b55878a2d5203ec02f00f92e4611c8b90983300ac60c4b8d877a2e32598c02d04e90dbe1dd8b3086b70dbc1ad4bdd878a312202cc16300b1174601285d084f70f1c13d4b6384762f721c8c381167d097e12f8b6281a303441c84bf789d20972190c32117ed2f561de856e92832f5408e812b1281016602c83eb028d31be01d809a98db11cc19d45bb868e16ea635c46103c931a6142859305790bde00c82f698cf0fbc1524c6587a60a32631c10103e931860948bd498bf06ac0d9877098b70f3c07a4a13868a316a459c385071222ca170c2e106de284a0eec1bf03b9317620783b697b30b4c5ec4c5b89c62f4262cc5e308fd168e21f845481bf00bc2d180de973305c45cc4c57879204c40764c558952314e23b845485cf0d641738c1697b7052c5ed448987921222628c0830135313e09985fe989b04cc5fa4c4b963a13fa607c3bf0242303a624c03304e530161df803304e615ec298812118092c8e1dd802d164609ca623c10b169931162bd850d17352c9e01583bf02ce2c9a621c3cf0082046c07a45d1877e1742620c3bf01b930fe21f8c3d81060732613c43f184d30ee01b8b189873161413b4c3787d20d6414a405f80be0fd41524c35887e07322aec4970aba2d125b9c4e909260dac1208bef16e612ba145c049051512c626e84b098670fa460ec3c1183930c606a80d3027516ee1c283730b7630be5c0847e84f70c7c13d4c2d89de122a615c20d03e930a62b983e087c711e408c83e28a2704b427c439b808a03d2173c39b05cd14262898508982b174c28a8090885313542144b99877630545cc80dc80c7016c0314c2784420732612c05b18490a0e1e68043050530961f4829896b72d6c5994c2388e60cf258fc05b07d22c7c14c45378a9214da5bcc35d16f112262448458984315b42f44c1f87d60fe260ec27516560fe260dc17d036930660b880dc982f016c1ac829a96732ce41fc4c15879a304e20f83e0982301445b883e0981f10941f04c0d8322069c3df4c0b879a0f825b0c4f307c115e60cf81b30f71150e2bc80dc87db0fb42a18b608e7b1cf40cd873e85f70d7417d4c0980e60142603c3af08a930160b480dc9737016403142e387ea017c0aa4093877e2e6c171407d80fa074c0494c0387b6012c0844ba980b62ea213fc3cd04fd3006024828e80bb01741f6829a97ff016c0334ba98a5e142c0334b17807e0f2c58d479b900e066c3cd47ff87762c5a385c2330ffd1c0e02c80668e0300f45d445798a5e15e4139452d8e061c0411a870a8127024c29682e297f700bc5fd4bfd878e0c9413d4ba9878e2ea25fdcb5b01bd2fe61e3827a97ef10f45bc4bf5806e2fce1e480ec97e310fc0e44bef848216525f6c255092a14925f5cbeb100208d43fc4beb847209044184be9846a027c23181bf03f607942ca85530ac90b465f482d110ee0b5436342d185ae0b4435f4be98d9221e4169889896ab00cc1388b5501b90bde1d5828d05ed2f9e06b80d503090bde17b833c888713bc2154441888611025f2c461037e07f40f14bbb977600825f1c1870312053c07f83b6880b01bc2024be1899a13542154bdf86d6124c26e8b9504922a321b1c4a706c52f1e26e8bc697bb02bc24a821c97b7092c5b74bd989ba0dac1424bd78aaa157a2aec55d0b7d2f565ea812d023e28f25eac965024224ea5e9c16f02d226124e6c9b102ce28fa4bec0bb017a25f24c6c98d02d2059c4e64bd188be11fa5e0c09f17812f3e2ae8566975b2eb4139487b8d960b4c43d4b5783f61a922abc0b106de2d5a065c09f08c6032c2ab81e4979b040c0c44097812e02640104bcb85d60ce25e4c417031116de5a081c908860d8a2c9c5930b6d2d160df8b44978b027c5e24bc7951a0e3a5e2c38904aa118c0df81e50ab213225e1c06d00d61f525e0c46303c92efe1a8833a976b133c5da40c18a3e03025dec5b30b8212c25c8c37717212eee0a681869773164415d829306c92ede07d8182976b03ec0c44bb387b6012c1474bb1829617ca5d7c50d0af52eb61f1857389e615ca5d5c2cf085917b62f6838e967f127459f4ba986562c6a5d3c3a1075e1162074c3c901d12e960a881c100412e4e057823b17252e8e26684d10979175628685d4974313b42154b9f88d6) (ReplayFast.packedGroup 6 0x15f45a9400b84c20ddc1248b950b6617045b38491091e13045de85b50bc613745098a2d079a0eec60585c3000e0e7400580f687db138c641817f8e7a16d2067c3e9079a0eec29183ed09fa05fc02280ce904f0b4c3e147ed8cba1bbc43d8b948f5721c40cd87ec8e4b209c0cd87aa8aa315440ed4653846e08e43924641847e08c43294625848208e441d460f8c1e18940cd864090eb145c2e64799900a066c3cc482589ca2a723e6c06d00d61f4a3d3c82503361e9a375c7cd0dd521ce124884690d313641038bef18422f423b0c7610ed91f6e0cf87da8fdf1e6c0cd87ee8fef07f440e47f3901207f441346618fe619843fb42c5867e102c20484d5085a006c07282c50676325c0cd8c9490c7218c17688688fbb1f9417687dc8d632e5c64286b10d3208d434347f189c60e4c2da85e3191211fa1c7c4e30fe21af432a838f0d11219e1208c848d6332145f782310d611fc63218c848fd3066c64282310f69189e35d8c4b0d5d04260a1813b00a60422308c6270c211f863f8819b10e90bfe04382fe8f83066c10382010f151ef60cd81fb0f511c8e39189910d751c8e391820704021a12391cb5710211bee391819f0df51e6e439819f0f81150e1e285428cbf0b4c43e464f89ba31a2321c6430482091432746438cbe08fc34c46278c86066c313460d8c1a183c5c146218c42066c31b44e189ca138435c46e98dd219ca3c7c79b0366067c3c746e98d2e067434446b58dd21ad433d46e38f7a1b8a374c6e9033e066c43347bd8fd206cc3de46e98f7606cc3f046e399661ba235ac6b5033a1b8a3e5c19b0f95006e1a38cb50336325400d884a996b0d1c64b801b0f8921be36387eb868a0d1c361801b0d811f3e42a819b0f9d1f363f5819b10dd15e665a85790f991fa6436819b0fd132d636486b3033a19da3dec19f0f7932ce33e819d0d6d07162ec8c3f0659007e26a81c503e6007c5c14cb18f96066c36347cd8f9a066c4294a9d89b221c252ec2371061285e50b8a5d03a62a72273c4e704b932be09b813303e932b6272825c99571c8441b823b10e1007e00f81cc99472e946518ca8907310fc0e547098e12201c41c82370e452cee56b842115a92c460128b3a8a030f042804a0f941e10942118b1099530fc40aa4ca786da0dd44404ca58026038c5a14ca3803a0732650c3d30511327e0258c64838b318c0e24719846208fc1208718993b035c06981769937081c4174c9989ca139c44f4c97868a1f1a64ac3451099324e38d88570b562142648c6710e091ff611f87308f1b138c20584d3099e100426a84bd08b210f41b4833d071a09f42da85b10bc6164423f84610f3e2d4c40f471784661e3237cc23f04621be2384c7170e1208cc3fe4717847e08c438b46ff8e76067411f82410dfd1cee11f82410e7504f626984cf0279322e116824e827b050c09e820d1915323e16182b496bb10fc5ae4c8d837e2f02645c3d902112f1624a8bc510c918f6136826b06ce18f2644cbd108c21a7a5ebcbd704312f4e13e8b52939b12542f283928c3b0dfc1b1461b89c60e1430e86610c350bc61bf82f08c2f2f4c4e646158c2e18541db401b8812102c26a82ed06a209a419d8b8300360a32643c23f04b91d8e3b1877099070b4c1c9467586e619d25c0c20717012666610876c8b7f30ec0a0451f86f2147a2d5c4d9071f09241bb8999071d0d6e1c4835b092616ac2df4c5d88263172640c2cf057931d6274820118c30d141c98c590b690bb61a882ec98bf09a41db4c598bc62f42134c26d04d20cd2625c2311909310e06c826d088a0eda59acb3515a930be21e845885db0bb419c4a2b84fa31a24a0cc611281063e617818f145530be3dc81910d652d1e1088c2c8ec72d1c3b14a25944a2fb40c8818f0d652fb65128771168f066c3374a25944a0f442068a2b8cee069c3dc4a2587a210343b14317811e0c5a4cdc351179526662da85b30bc6170423f876189822d9a0acc15914551cf62308c588a3f12bc28f80be82b305644cc467584822d1a336c121021a255206fc07f01bd0b161628c77027919ae0968115023e289229bc99b0a6d19862308bec8bdb1e9c0df87b283c3154c2ad81e102fa086a0c6c5ed0cc219ac0d0818d0ce919ae33681950cd519862f686610cc6063c33245ed8bda068c0d681970ec117b639e81a703221d12258c5ed09612ef62718377172a09245de455d84ae15725f3c0fb027514e629c839a8ecb13741b9838e8ce30ddc1228b468bfb13a42fe8bf6835306a464186710eca1dca049c3cd01252e1e5b88c0a970308fc5a34b7f80f21b222a1c0330a850f462d78b7e87370f441cd4b7f970e1dfa586cc4b18852b7612285948a4f149c14d4ac9805e0372563c2bd14b709f419d4a2d972a2e0423e4743815e023c5bf473f82d2059c4df41a5834a1cfc3a18be70ce1286e26e8b90941b24e40258c7493231a6c0fe8688930704ac0898a2492cb2b745648421158d25164c18965022e25124c1c12d022a29b229bc983132106e662d8537037116be5068a1a83532c340d481930f7106960d285ae9273012c08245f18be224e2515ca5b02ba28aa4c8ca2d02b62642606c12d0a670f3c621853307c1260e0b7815d13052cf66178392961f11842dd45518aa21322586cc0d0d72063c33f4a1b8d92069c42945af990216bc33447758842))) (q (q (ReplayFast.packedGroup 6 0x183c13040cf8af22eac2bc80cf144a002c12584cf193a1b5406d80f709a6102c27184bd06d21f84400826d0b6a178c204840709aa07842a282c50f1909b60fe863104c321745c141e18816284c4118859058a0fb207bc4e3099e134c12584bd06d2066c3e08bab050a16d42de85e30ada078464380f70ded0786271878b01ef1184162847e81b71f3c067c00b0af2289412586d508161c8c5b480cf0da61adc33e86a10d2a183432d84e50c12118421e8c8701ee15a44378c590dc1033e359868b099e2894005857904961b545b484e30e46134c25e83690c120a142da87eb0bc62e04328847e8017289426a800b0c26033c1068b5d03e5033e512800b0c26036c0f085790816100413086eb104a1eac3cc87a708c207f421682cf04da033c41b885b04721bfa136c7a703fa1eac41284010a9e2f1441b4261944a002c30980e503c215e42048407193a100426a8551065e0984136827d071e151422f81fd09911516176835118bd117e22f84c99036208411c84950e2d117e2718385161e180c419438f89c6102c26a87250cbe1fcc32284611706218c1a38b3c84fb138c1c2840b0802135430c88090cc22e0c2d882ed0fc20dcc401426d865e039420084d503361f045d5826d04fa09045f78b73190a159419f83470c360ce45c182f505da1f6213ec4d50f6e18a41188b83190a0d1c3ee426d8f82066c26a86190f161e745c18b0f05da1e52130ca250c2603942bc840b193a1354308887b04c213f45e188110c4a2e0c26e838f05da20ec430849506e61cf2005c1e10af2102c51284d50016083461581f318c609f413686110c32181430784d308020e1427184c90c7618e431e86450c3e117c2498bd904b21792264c19b0c52188c178c34510d109f60e18c9d0991033e20587cd080213540cd8bef0fa615a42b585e30ac61db419f833b085a09f4640400b801621440f087cb00170bc40f08579081628942a8860b0dde182c27182150816055c085840109aa1974400800b03fa1e7c40f862d0c5e01ac386824906ee2e545de8c690b6a16c42d9827d0bc615142c885c1067610145b3833f0982123c067847a8017200420d810b08021354339806d00161c342308b0f0cb21c7419f8bcb06761c7c13e836b0c9d002e2718377001519ce20588488cbb215c305c40b03361f04413840b080213543e8860b04822fbc642856b067e158c19d827d0f8601b415e460b89c6100426a878b0f262c3c036879506a21bd419d83771455154617881e10af2102c2a888010dde182c411846103fa325432cc4e31679182e3fb87a48aa307842bc840b0336209c0f082f10f8228942bc85510c1609041628c848c17102c3cb455190ae102c32f879a871f100426a87bd04822fdc642856b067e158c56342f18f9e07862bc840b144a100426a82f103c2083461581f3037a1764302838f0c26036c30586d3104a1bb435b86950d5a1b841c58253040e090424a845f0aa1182e2bc84d503c230ac178842d059e0e3c205820d03e61764302860b0d99184e12781788c17102c35984d30802182c103824116e61e945fb86df0cf61b44355856500de1f541b48bb88c17094c27183850d221a1c1a2845f13990e3e2bc840b05e21bac130887b071d181626a8c9f06790e3e26e86af10222e4432e41e185e210040f0838f0d7a1adc35386890d3613641c2860384721bea1c7c2f103c215e4205840109ca0e3c36986ed0d421a54356838b04821bea1c7c2f103c21c8c512857917561394358824f0daa21ba0f0c7230dd6098434086bb1022189435786a517ee12540df85650ab6030c0f042f18af210242038a25193a134c26a82f1041a07cc0e1838f044205dc072860d076e310c216826b0c2618143018367059e2f7c305438f8daa168a178c2f10d65002e0058c6885e30bc439187e50af20e3c33e8bab0d42118434a840b0da6139420084d50cb6321c2b4856b0bc6158c23f8b53067e296a1c7c2f10e4615e41c7822f17562fdc2b585630b72102c20084d5190a0cfc19d827d0cb22e5432b46598d062d4c36b438f944a32742bc87e50e460bc432c8409080e1b543f58bab10ce135430983b705da1b741a3838e8cb3102c20084d50d321a34342867300de2c3c347835117960cec349842d04fa0dac167864e85e31acc36385790fca1a2c3918409080e289464e860905e208bc6568c850ad60d142dc86e7172a1962178c6d505e118265d5857885e31e9430486e70d3e0edc5878b730db20bc436f47e58af2102c5128c9d09aa18443f281f90e4607cc0e18c6309931fbc2648b828fcb204435d826104821bac5fb856b0b721fb23d2c4e318c1153e0cd854f0f561e9c3ef8be90f65153e0cd879b17de09042b48c850a9e0d140ed87b1037e1e923cdc19b0e4a31d43f2479783361e5c3c9878b05a631d237fc38b0df7125412a45618fd61fc22acc79b0dfe092437d44c981ca05da12ac25508c207f40df84c90ab2158443ecc6b0187030c10e485d89a610fc11447ef838632741108ca301c605e23cdc7ef03661e6a3f0c6ef05091f5624a84df0e7b2a341424717868e0dcc5e3462b83361c5c64246198c32066c31546ef85a6212236ac0e502f1194623086508afb24ac4d3807312c1148e35e82490d1113f636a87d503362172130c7e10ddd03de20084d506720cf419f827d08fe) (ReplayFast.packedGroup 6 0x58412a841d012213d4288409d892a13640df81fd055e17bc25684af08c2178423e83bb0a9a07743b68311067e076c01780c30b2a15540f18c6b178204441e780c9013a0954200841d07ce0b64066802f10be21b431f88650856133419c8bcb05be21ac21b8371073a143c04842d986220ddc048887507c10abe2a9855b10f90a8e1bb8bc684d3114422483b681b70e141c580db10ed030606084ae81b70e1415180db099e0b3c16540db8b3609a406d838506fe220a134c38504d20a8e1c3889284d309a406d8385053a0d84175888284d309a406d8385071222ac1c388b1059e0a741b0831f055d09a61c4838501b622ac1c3837f1161036e13484770602115c1c383850712036c4588381070e0e141c48b3f116109a606d8301098a0e1c06284bf07120e14458864d0c9622cc39b8817011e09a4117851f116a127427d844d09760d94151846509ad09a61c480db070a1cdc40b808f04d2237405086e1117601d446342c7894e08a2134c23f10c9036e2cd82cf059609a42cd80db06660b64163836107022d6216cc35304d1036e16780da852b163414b42698b360b3c1658269053a0a52134c5b1087a1354134840f082616741db4295878e0f2414a84cb12060b6448444cb8a9e157448988f3083e132a2a7c4f10ae2161c2cc854f17ba23da14ac3c9122a0a5449345b189aa0ce22cec3850c8d0b2e14e82ca8947128425183b68b370e1c1c288928b2f13b421742d9883e0b622c9c15709f90df62d6837c852b0a5447c4591805a0a5c2b6c58504e50b661c583850aba0b642cc85868ac316a42e4429587160e1c1c2842505b2165c2ce84f10b960a541cc8c0e8a9f0e2c1c2854e852f0e2c1c38296863b0c745bc40a5814a23f22aec38b070e0fa414a427f87160e2413f429780b60a5a2a8c387071201fc172454f883e0b622a2c385071621da140c0430501132e1c58385099514961f4829a89fb00fc590445f86a6117a27dc447089a3172269c46909ad110602583db051906d622081c882cf059c59381210a5615240da44cb97ba0b642cd8574887310ec21c84d688b70f2422d438d89ba0dcc24a8a8d0719132610781f4897b018c2188c2488ff084409d446b88d2019222fc4670675111617c8366833b06743a4866903361d4a204c3d709ad101609b8b5e87fb1e3c374419d87fa06cc0ce866287fb1d140cf866487e32ecc0c4841719410fb6086811d14d90e3e1c7875e848731f411ec23d1002090c409423d847a31fa1eac6c1110a06cc425438f8e961d5c3ae88690ea1030e2b485650aaa156c06181e48687134c265842a868301fc5fd4323808610841dd812d170d05a61f481690ffd033e0678caa857b0fc415e426d878a09b217bc46b05ed0bb61e18c1885a711ac17642c588e607d211ac3db1271080e169823511360d0444741ff858a07fc101820b10390bfe1ea8a0c83ff20bc0ff885485eb0bd4092811914450bd652c810f14f908d6169834704690b4e4418887068a21fa164c04918c90b163a8875d04021d3215ec3d518f50a161f483eb150509f6335866d0be109b61e083bd14c109861df83c3078a2c2a12cc11b18f108d61a1888a842f1d743ac83450ead07861e183bb14b1070e0b883fc82ff111417f41758a6e2fb209ec5930809042644f8201105903de23081e281b70a7416440cf819e08d41228714819f211c119873880df052c1258174803f2e542ed8b92803720040cd8790802f038c02a8142801715e42038a25193a135400b820d03e6318c0058ca50036007c00e8c3480370e9400d400b802e083426a81f30016289426984cf0496070c36a84bd02f211641948caf06462c5200dcc9d074603946518176802f01bc00d87a70f32033c2bc840b01b6289400b8c9d0c1e2e0c42881fd08c2100426a819b09ca1ecc3e985ed04620e2c12e855d0ad21f9c2aa85e317821f7c17a847f067e0ce200dc0db00de033c00585790816289407b86ef144a15e4067806f01b6002c07b8801003607f4512857901ee207200dca25193a15e4067806f01b6005c00580f71002102420384d50212151400d878d045e04f440d88210e861c3209ec4e302fe0e4a084cc9509c60e4c2da810904b201ac40e84e3072616d42d883850816078404f813d09f507861f68858827b1554200846118d6149410b8c591069042662c87ba81ef005c205819b0f8203dc4138409080e327426a81090a8a1be45fb8c850aca0cfc1a3855b04d20ce43d187af168a2e0c17a87d8821304241a283470c461f5c2258b828213138c6428393046216d462c87b081ef1f040cd840b193a135430c879317060b4c3cb82ed0f2a0d1c31586f481b701bc067857908161bac43d84fd1786204442a840109aa066c3de87b50f521fa40df8231067e2fdc2b4856b0aaa158c5e082bd14b61f8a037c0cf0af22894391806f01b61adc35086950d5a13942308231002e03dc437847e81ef13942f440db8d6601bc39180cf0af228943458bab09c6102c2048407193a100426a80170ac21514320825d190a15ac19f83470ac60cec33c8bd30d9d005e204840701ca05dc0848155002e02a409e406f8e46033c2bc840b0802135437584fd0d021aec40886af0d4a21ec03784e9037e08c4313825d067e15a42b585550ac62f0415e8a5b0dc9033e0058579144a327412586d5019e)) (q (ReplayFast.packedGroup 6 0x132e52c812f127d11d60d181f288730d4421c847489130fdc0f2448789a20fdc0d1422d894e08b20c7c3dd03c90146028818e835720fc41581ab1019120e21c8459073e11d2236c1a309ad0fce0f684d6872b2d0419b4259973e11bc0f241fd88c207f432c423d8e2e13042dd41ab813a226a028c5af08fa01440ab8250834f0c64244405f80be0e0415b41a388e211b40f241a189460d920c9c3f309ad0646241848709ad014602881a082db04b42994051831e01440b685af171613bc5da8723034e20040b2c81d03fa2152028c19102f6055c0b284fd021604c409b8051099506460ab85af04b208f20b7c883194e1c9a028c16f00a206ac0c8416f92d205bc496405180a20e5401189b2832326f40c889b280a301041ca8051161a2b820c8c1a303260642265c99302de29ca12cc4ed144a10aa0d5c16f00e625a20b6c1ab02da05ac4d841ab933e05bc55541a18342132a0d1c191035609620d0c1a103461aca27fc03302420f3429943958082009c02884ff0a0a2c742bd80f5072a15ba299c3bd1851064602083cf025a009c1de819087c30ef463941918a660f840c88b708c5f01041e78c1082cb29240b2873e8c5b020c01040c18162124c060414982922e6a2f3c5e70ece1da41008810830b06140d4462b805214542858c488c5301fc5ad4627959a02e44d4452589e2167c292800d05c91896361819b1099149e1508020832b05c41f481da82c70fa4293410d9472043453441618cee1acc0ca866682bf058c0b089c302be2a2a0b0c16102e2265a311c3f30549188637786b28c3f261451d80b913a5058e4c48a5102c628a230ec7810ef20d143be436b86ee0dac394413d827a2e5230dcb7b05611866187834a8c2b09142fe42e789e2167c1734613868a2242308c4d5088510be24c842e890b28545898a0888130bac19b43df892a12120adc049089101660ad83df00b10f4e1e98408888f081c4cc8bee84cf099c22344cf84ce133a21bc267086d09a613382688947099c25141dd84ce0772307c267174918361338c5c8c17099c5dd409784ce025a304c26716d512661338b8288cb099c24c43b784ce1192010c2670041079613383b6830315a42b285550ab607920bac18102ee05d210ec2450439157e019855e8c0f036c471460581b62412301c0db117d17c606d891c8bdb036c48d45e981b623ea2f2c0db11e9178606d88ce8bb7036c48f45cb81b6243a2cec0db122d166606d890c8b2b036c48c41b9822e06e2065c25701951216057851e876b0d1c3b243b1856212c415b43a7876a034c1d383b1075a035c29b8c9d0c2908761b8859883cb08740f244818902121426b4451913a1cac1b88892889300e402b419d936a2bb405c89f6833306640ce43b384ce11242288be284cf099c303859d0c420bfc32443a588d207d2133c26707660e9422c455380c22722135cc2306ad099e2a9826704d616522e4c241040e2fda2dec20b0ce116c61838b0686070c0c502459d836618da2ccc49309be12ba1f3c30b062a2c12174c389070e0ba2171c3e705c516561c182b4804b00941e18b3901b9163625d832c8b0f0ca415a455f878a03722a9c3b3074a11522a6cb491729147e047851e8a2327d44fe835913f113d62ec83fa899f0e7c1d581dc8997199c0d38750883b19bc0d6877087cf09141f3441b8242047456742e387ce1c64385423585c608d4220829985b610b211ac23500920a62200c71b10ae007c41843e5979e2b7217fc4ef17150b8e11a8049053208d45d9845d0a9a0bfc0d285f9083a02ac2ec833885332f246328188835f06bc36481ad10a509860a58612835f06bc0d886b2846b153c0cc84cf088608d40248057006e153c0c681790836154c0ab80370072132c288826102ee100417183e5075213d41fc8c7700b60a642e74553831a08d42a7804900ae00dc1f682130a9a07dc11081768a9f199c3a8819b0e8d15361eb84731801151e1a8833889630e0415243ed87da260c258429989e20ae414c44cb8a8e04342654547932a04844c044cf88160b22245c3a1180d09b626a84cf09150986130826d149e0eec5264447888e11341db453f8a7e10943ba453f9602108c585453582e603ba0aec4bb08b5051e0ae817d07d6316c00481468a5b04dc5fa45118a22045c0908a268a2329840868a808a1f01dc05b800289f7119c19c44f589ea04840868a7889eb294c08b8a20886f0ebc21b44cb822e263a0ccc1990996065c0ca86b8899719fc0d687be81d704cc07544c9877a0f3c61444b187da287408b8a3c87db04841f6400b881a002a214c4cd085112b6095811d14b112762338353067111f62768b8a82cb08bc0b28a48886f053c5b643e3879e0f8a1efc53f0a8e06da079c117084205bc1e783bb05b205f429f853509e6151c07983df0402306a20ec0a903e5032601180c888270b04220440f88d21322200c013006e2d0a1f3c52d0e32194c388436186ba0c8216cc17d00b10abe175861c84ab286c4084219815e086210ec4c10439027611c809c84372ebc00141e395662b2c18689e883bb2e0c2154067805202dc03341db87862ce4176419f80b22e6c0cf8c1e819301cc19140b389ba12c204ec1fd037e118424a84d9055e15342f085ef03ba076c3b6847d095e12b40178311077602742af8b63043a086c06280b307d6) (ReplayFast.packedGroup 6 0xce217ac5ab0df909b600d81610af21844136819b0422126c61687d1067e0d541a982410f8a19d41b981fb178e1e842468493092a2e243e487ad085a0bf41b382a906c509b62bc83a704da0bd4366426d8af20e9c00d82410416110c2168407059e09b42fe837304d21b02136c579003610b43108443059e101c10584a9074e07e40fd826d0d3a09a419f8b890d820e3421f86a908b618ea274c1fb0d39006e00d868a857b0af40a043d78c6e19444d680b713d50cde19c833707ae0a32272c4e717ee2262271c4e909c6139442844e9913613a442a42d790a20b5c42943c5878a29541de8a4a878b0efc1e28b0083b704ec02b41c383b614a41cc8b6082c7016c176816307d205c4232837103850a3e021828e89ab0cc443f42ef85de134426a83f704b119963ed88ac827f00ec1948c5081cf04fc073411182222e622dbc25906690d1636586c3068a1b1a147c051023e2c420b6cb25051d009e013816c84e70f04139416d88420eec028816d073209ca1dbc4d709022e9c1db44cb89960b32232c02b1752198a200cb4106c616da1f2c2e307ca17f420040d581aa1192241c4570966120a0dac4d703d606d2331c02b01b9198636580610e5d19763bf866f05ae1df2312c0150032015a12bc6250f8d094e12b82531039186e396865703661c6a2a3c61b0f0d0fce5e4841707e501a603485468ca7194c0968117128d186e64287728bab17544be861a8bab27ec4dc80b915e90c1e2ea825083c70c1c0f141c38786070c176464787a60a3a119c2330cba08fc32344dd89ba108450b465f93b629ec1868a768907120c26b433d84b20cf2162c43f0589142628480908cbb297438d454792ea045454044cb9766062c2658ca088df0a2c63b846f0a8d196e128863b049d137652f8a1903a62a7a1c9c4dd0725148e291812d022e254a177c2ef06710e5663683948cb303ec5e44271877a09c232ac38507120e2c453465392ce04545384127926a27fc09389d4828f045c0a34303867e0c0a2a0c3a70a81082e1d6820a886f0e9c21b462d81b218b221cc4cd0871120e266848281830dc4060416d804e05b231bc651017a02ec4bb419d833a18da328c9df154e02e44cf464d944a0612162cb6f039107d607d82c482072f3408184d503e90ff60238448833b0ff40ce455987660f52111c1eb0446135a0a6c14d0305148e4b9811514fd0ff605d80bd12f508e605c80bd13fd08de11c823710e508261fe85590a4506be0d7820884671fe440082330e0918f631e88008c97204c4008c91101911062f984410305192634588010366203a196c53b16820cb220cc41909ad191e118871283ef07dc109441987b21062322c0b7139d0966266825884731ce411c871488eb00b44c5425989a2135412c43f9948a275405c898684e709cc1fc439f873e0ea41d58c3d08e918c639a80610db5007e3ac874f0ebe007c37844a389460d9a277c1410c6213bc3224631828218c4276864597160582318c141085a2f8416781f503fe2514299c6310a65190603984bc8c7f2574039899e8c4301443b1420182ca20443fa82011001148e32185230ca9141624285048b6300b460e45af87d630722a7c62110a109ce59582728a3f112c22981e482c305842a74299881a147a102c2050ea21d2c103875c85132acc2a18a388413199c3a881b30eb50636220828881cf069414c8be1185a082405680e7031a110419d8217131a1d022c3c32b0b0d082605680e712810816102885504122002144c2c505120f5c0fa44cb882e062a091c5af09960494091448985421222091c12312e1121e2e2845d066d1216243885704921c6a181cb13090a0c441814485962616c42424309940e28441848a14890f09043fe418f8c12062c0a781a3031d017e02f82b087df1354243418d834a0ffc0c6426184c205da0c9c3ef0325188e3118c6709a505261f5814888cb113423246398c7630d231bcaed138a02dc505461b939602dc50a460b87520e8430d44ad895a2cd22a0c6090311147e5e6860a81a3068c0fa405d81a2150402e431786f20c5a1efc23907bd0ece1d383b2886f0e8421b44a180a21ffa0ddc051037506de02881b6888b1284222450f8492147a0b5c16b0a1d076e0b881da871b08e41c6460f81b2183a183c63713c20c1c5584489874e122231bc3050626279a30dc3af0c3505860b08197035a1ee2122c6370c720904122870685c70b8c5f588568c7b213c38d8bdf10ad18ee0bb822102f118e640282490e4118de39c8871047e20622c6c24b0bb216320b2c16503f6326a2eac173191514ce29987590bfa1d42031c0630baa2cba318c6f10ebe09143a845bb8e0a16ec397417d82fa016217bc1c705ee07221f2c89d0e5621441f2872b172620fa0d5c1ab113918be42a83471095122624c84888b771c4c398809d0e1d0956451872f04aa210a282c7051002091440944cf8ee21e04103876a893730c417ac4ed17c2133c24d826684b3096426b420b89de133a086c2f502190816102820b102104be282812f148e048c4b3412f824a04bc49e4505955228bc093895c821f043c5178a1f0232291a087c505024a043c53845af94722b5409389628adf0d8c17e822c88a31dc4642877c86d711441b5873106da225a299c75f0eb20ddc378450594ce044455442f985f20fea08dc11b0c5d)))) (q (q (q (ReplayFast.packedGroup 6 0x23540be830b062a2344464843d066617ac06e4197832a2354469831102f906562f08195055a23220cac03111ae17841de82a911b223342b6855c8237046c5c64187987215720bec385110505b61c583850caa0bac452416b8be6199208bc1171221054e0b88b1e82a3046c5a841498aee02e41be412b964e1792093c2970b0a2cc208dcb3704fd045e0288640822b0eec00184f882230e2c1c482808203108427f401b803604040398111146228cc2808a3e8223150c55a8aad07860a3a080c95f0a8624ea07cc00d00dd03ce5128187035103a600e8ba708b20be415240dd864a2e12034c7770ef20b843bd4067841e11a45128069185a019a04ac03518a101a6240834300cf069423581a8801b04c4136400986ee1852001c0090006042c3128165035e002c2ee814b186a2f8417f81f68013042c1f68bf50007042c13e8051020203cc01680dd0222000c08b800900d210842d780e91285002600181170202044406e80f3005a014413e810b0ca601a4210825f186615ec2ba894b0a1a2ca41cb84ab169a148c498816b05522532001c11101ba03cc080827d022a255c3298955005a0144085825f0ae215ec58e85170a1a2d345f9893716fa00540338003001200340cb81b1012a16c40e8839912b603e40ef8838822b09f4088895501ba03cc080810b00d2097c2b8853d05b22564074c17301d1044606e810101e600b4028827d021604b4039811501d204440b98a8114c6311412f4111825a04540398c4713b6014432980b71502086c12f40dd820209f40858111025204b408a894501ba2d344ed40dd84de022c189865f01ba29f2088c10104fa04444aa8113128a311c49b8313061a25c406e896e8223040413e810b0256045c4a28111169a24c2088c313061a254406e894e820309f40858101025a04545af8a76820309f40858101022e2d7c4a4410184fa042c5af896c81e72d944978b65022e24a206ec43d034d035e06b802102a22c6202cc43f08aa1264221404b809614fc088404b973a2abc025817313822b7c12d80dd12d601cc02c8a97039e1a2202ccb4d173a00ec1e480d3087e30f4080853a80972abc5a6810b173a055c544853f13822c0c079896b169601cc0be805914ea05ec580832315fe012c1ed8c0302da10fc61e8215029103ce6268b0101e629d2080c60f0202054a088c03b0a5a315c580896b14ea2c0c1dd8c0d02f6002a06ecb4d074e04dc216853f155e096c06e8a97039e201a06ecc4d169a04dc5ce83c9087e30f40a9853a804b27fc08d89d5059627c450080dd024e04444fe802513ee25e40b182a713e9009608d89d501ba24d401280510ba1009608d80dd024e280449a89d5083e14a42798c13073201440124111853627dc08d80dd024e280420f811b13aa0b2c4f88a01055627d40ca897881bb25e450081bb13ee107c08d89d5078600ac0b881110216070c06e4111837627dc08d89d5059627c4500815b07fa27cc08889d8823727fc08d89f7053725e40dd893514020eec02882cb13e2008c153806313e906ee50084210776014416589f1054e0ab44fa897907d22cbc02d85cf09e20a6c13d851082370b2c4f883cb023617fc08d813713be0b7c4ec8117059e10b450084210776014416589f107960e9c63885c30b9a171c29e8b1d0a962ca40a3836f13ba27d41fa80d112f201dc0dd86a303f61a5a08dc2df13b2280421083bb126a01e408d802312f10b7e167842d140210846268b7f12690b2e4ff8a01059630144ea42cb859624d462682de85e314f458e814685bf27fc4ec83cf1402108408b83e112f10b2e500802713fd0abe21286c8854725e44c381d7133d09b60a5818284930dc424985670b822d9a0a9c15301a108960a58224817702ec3794247848e092400140bd863e30ba05dc0bb140225fc05e8a18817709b405d80b713a109b64df80b915f5018e210807300c5095e12b80bb017226f212bc64515f1063e1b583e4831b212c3aa81ad0d810596028841d0e81058e1e1816282c30f04597413d86aa10e2044c2f3011103061d3818e81670eb41cf406b86060c2200dc9850a862682005c26d027a15e40b0800b031a15e409e8b6901820cfc35988510f72138c00d806b0e3618d431983770bbe092415180b30b6a13042618491091e178c23d84a1077610b42e782cf05b60e7442483cd0c9d04f6060885102ca15e422185050e36006c2058849085a0b3c19f88570f720e4c09e85b50b660a4c2d2851b143620c41aa884b062e155c16f8b4f109d05962bc81610422126a060c2f110a215e40b0800b018205940c640c18af2058400580c1031b2e8442b40c182c208340608b690f72006c2bc84a90e3618f450d8b95106216d425385a5085a0b6c424818d027a31b41498c9506ca2d3c1bf82df062e212a060cb690af2058400586b300360b3c03b859710ae13642a784850e360304165884e82cb09b41788b690036207404e883102ca2144587884b095215e45d587a504ae0abc31e42f182c215e43088b4684db32c400d81610af209b40058b69040e0bd41a986cd048217241788b730ad215ac2b382570d8a178c2dc85c1076a1b0417583630bfa1d84167833f08520ce21b1c3770cad0d4e5d0857885eb15e40cd82f517421f4217ac19b040e0904178823d16e6095c3e287c905d615e417a833f17c2) (ReplayFast.packedGroup 6 0x17642e280bf039a0064148824d018215e205ec0bf087e029c0e6801d097613d405e40c594722b4c56b89ab02c62af205fc43f078e12dc06c81dc814f029c21f83c701b212645d040a7814e00541e38b1b017e003c25d80a7010e070400c824b09fa08841e3822f01b2113c19280c501b20acc06785370bce197430e80cc819f096414f8336819b283c2a340c5854e0b7417784cb035102fe21f84bb014e021c1fd801d017b0f1c06c860d18ce0b7415940a7817e10fc1e380d9017a183416e80a6817b029c21f81cb04420f1c06c80bc817f029c21f81cb04420f1c06c8499017b003c15383ee814f10fc1e384b701b210bc25d843f03960acc053824b078e02fc01883fb00ce02f205fc43f0396092c110800f03de0612053c3c7087e12ec25b84b301b2029c1ec81ef03ca003c252860d05ba02fa053c24b096e12cc05383d308e228941ee40a7887e0f1c25d80d903ca029c05fc2a10565029e06c843f09660f1c11080a703ca0a841fb860d05b9029e24481e4814b12dc25980d907b207bc0c9851e81370f64082408b803a0a9431183a101d10206306829f08d9018606c829f034500c621f80d90586319c1e3860c800b0014290400f896e12cc26b400780a21bca002c387070a224c0408005098a0e2c06284bf070a01841b482a906fe0e040458b4f0062001c45288af0136211416d80b70db612bc2f7855b043e05140b5400780c20204154800f000a001c47088ed052e0fa427885cf094223aa003c031011601841c0800707120e14047830d062624845ac849d102d022e018843d00c20e041bf808105520da40028007005a036c26384c5097e0e14045816d115e0b6c36d8631115a06c45aa809b016e12bc2fa85d7014a061c09383bd084d029647f815d11e5026e0078005000e00b4470818711d9022e0308381098a031425f8385113a143c406406180c20e2c04082db014d01860408061053a0b72030c00704de0ad2007c0a50b3602041c2808b087a021405f845b019a0b6c00782510c720944127822d02961b8a007c59b0116001c21e80a5017e116c1c2800f058e14ec6288457006a028c033824502ae23bc0978542801f026c003826f056a02fc1c28061019e0014003802d001e23fa066c0bf07160e144548385014a0e2c45284c5018a12fc399850f102902fe2cd809b000e09bc1c082b48117026c003826f056a166c04d8b4f006201862cd838106d2029404d808b000a131406284bf070a033405f85190a3a156c2fb84af108e087c376814500c21e241c0817708b6111463740cd8b360e041c282370ff6166c1c28381046e08ec40c40a58b0e026e2a2829d0b35023601d81428103001c2ed83c1013602343038005005a2d442c885710b96167c06685e901020292066c5f10bb60014003802d16a215ec298809b011a181c09f812a814b0d842ce409b800e09bc15b408d800a001c0168387070a176c04685ed062a052413b408d800e176c1e0808d0b3a00141c3831b0136165418981270b960d74440409b8bb617c404d8599011a167418d8007087a09bc19982fb0561026e0028007005a0542046c005000e0c342a884f70aee097c2ed405b89e2173c250404f80a22ffa007c0510119001e003800f11be001402d804f120d016e1c3838511260dfc1c2800f000e237c3958883011e2032007c00f000e016a046c29708622ffa02dc00507160a9c156805b0046023401880b9022e2492046c2ad054e0e2c47488ed11c20a5c2c584f70b5216b4018808d02fa2c5c1bc88db0786054a046c3c7070e0e241c28301063e0c941bd88e511ce12a413283490866314a02dc2ad054e0f1c1c38389070a016c45c88e911c22fe45fe827b052e0c0447388e50b1613dc2d485ad04ca0d241bd843318a9016e15682a700b62fe402788c080b70c0418f80310172248c48882950aa1003e00380050c0a181c00785ed009f02e4018c3850e55003e303802907160c9c15585cb0bb6098c02d82970b1e14342988b1717f2179430180cd02e22ccc1768bff097a0234027800e800f001c3808604800f0014003838707120e1438080a506521514160803111e2034c01d83c91126222c14384a3010a026a053c38510ed00c601881570652001c38082c11206242c01584c50716031425f83c30aba2c7c0be858f0a1a14c45ff850f01c1029600280070e020e2c1c282b5058221da018c38500a21df2003c0070e022402003c7010062242c484827f000e170c2c18531079a0eec05388f102e2198c09280a4814f2424626811480631c04484827f000e170c1e688bd0a26242a002c0311186001438088c8800b029c00288d5061e0e241c286190b5215dc13888d6800b029c1c3838911ae0ef408885a70b5213c42cf8577023623441828275000a0b9208dc031118610f418e8196822300c44618329014e0e241c2834b069e0c1423b88d106420e0422b4081886a020417440a791a600c446180a70bc2235c46c8bd50ae615c4462800709e204442ae88cb08262332053c0a7116d00c646c8195119200c408d830107120e1413b85710aee167c2d4855111a20c641a588d2832b046c180831f11a215442d08589032a065e466855d11b1065615385e08237235c0ca88d5032e232c0d288c9062a046a0d2c5e107162fe445b82a705062364466857f0b1215720cbc197032a)) (q (ReplayFast.packedGroup 6 0x2acc2568542805b00a40118963004e029c08583fd0219009e2168026805300a40168026805326ac59d8ad515ae00b40268029150901361dd802312c60ee459685cf05e2313c534402d95ae26ac216804d005a2aca026c02312c61c0402740298046258c01b83b901da05cc55289ab02ae014c384814b01ae082403d84a916ea0e5c04380830ba6018c0278515005202dc0f18090805b0f04016815716a215ec2ba850d1652019c5428173154a2cec0b0804d072e2af456982a9158a10b403b82470d2d019e2ba8b290af614342b8853d02ae067a026c02d02ae2d44139857507d62ca4542839702e612ac5524027958a2b5421280a51355008e56a8023158a26ac03a842d055d008e0338157009a009c5598b1713560c0415682a700462b4c55e8701063e018c0558aca809b0134091806702ae02f2033c079059e2cec51280510efe2e840334079958a01e4028866e817b0a2409180a7855a0a9c0624027804e2b5a00dc617003501fe07d843701a203945f3405982f2059202ac6cb0d9a1b1c35985bd0cad013e01c8063055a03745fc827b06020a9c02c80a70052013c02880cc809f09ec01c8063009e2aec55f8ac100a201fc05c842100aa12841cb8285095614d4550405580523052027c063005209ec01c83e9009e2b6402884a10b9e174c29e8b1d0a1631345ff8a6b07ae051c0778173150d013e1f480290172013c05e807f0b26015205ec4a1159d013e2e9850b009d029e4d689a5136226a44d589af07d20d6425085cf09e2149461b832f06620ae414589a280b30a9c5fc830104f60ab40318617014e00bc06683c300b2056c0858ac90a562ca405e80c1134902f603182ad04f60f1c5fc8301054e185c053802f019a0f0c02c815b02162b242958b290072037405f81d303b202f45488aa1002a168c27d8bb308fd02f61e18163017a2cba066c9b115862b4456d80ab80fe02aa02cc2ad04f62fe418082a7014e00e406e8059135a26944d489ab13460d6419885250b9e03060b489ae80b30ab413d8bf906020a9c05383c30c2e018c02c86271576106c2324059855a09ec1e38bf906020a9c05380630c2e02fc0ec81d300520f0c01c80dd00fe03040668055157a2adc5488aa10662036400a85a3072a033c3818a83184e08843128bf100b20e9407d86b4819f00a428440cd957e11940908ad88183018c0e983d701722a5400a865a817f018c01483c301c214bc31586290c4d029e0538a36817b108456c40bb80522ffa055c0b900a9029e031807f0c2e28ec4c2861f146a00a402a406380c6029c4f280ab055a2782055c9ef12ee27b403180a713ca014415489e307d22c8a031c9770176029c4f282a713c627bc02889ed01560eec499802300c502ee4f080bb13de02f44f68003004e313449940bd93c227b44f78977005a02ec01384211266313426489d68177274c02889ed024202ec2a189e08177274c4f6812112ee27ac05389e513de058c15389e2814f0b3c05340ab93da27bc15382ad13c627ac1f484a10b9e13c460b827b13cd029e4f689e5084a10b44bb80a580ee1b2204ac0510efd022e20b844105920af2040c2ff001501ae26884670c8d01a621b80d080cf090c228406180a205e405d405585ce141c5ff403183d607bc09c40158062005402a824b00cd015603080d9087e00c422684b709660054269860d0976113c04582b4802b00c422684bb0966113c21f81cb002a2c6c5f8824b01de12dc00c8081168213ec3238221080214ec02a83030eee057c26a816f0d82154c3934055803a056464786f3032202b4312810b014900c604084bb096e10fc01881cb0802007402a8459174e0f1c15a8b8f05860e5424140558062020425d8061065900c604084bb014e00c400781eb03de015422983c905fa0fec03580e7012a080c17e898d0de61ddc3b5808f00d102963bb877d06ea0292035c43f0976029c02a845305fa0fec1e483c70062003c0f5808102ae092c61f81cd015a18940858203014a05bc1f3806a814b2c242a18a5680ab0184018800f01b212ec040843f08b2071411083ef038202ac25b84b303de07ac05280d908da16fc073805500a6149a052c43f08b202ac0b24031814e10fc030803108b202ac512403180c212ec22982fd07f6029421f81cd003a00c415a40ab8102092c61f858c814f11cc00780810b8a02942ec408180c210fc25d82b5056e02041d080a717e2072c200824b0442007405e82a4814f0204229844d00c212ec15b82b5014e0e44160817f04d5029e040845300c212ec15a84b70116092c11080a70446003c0f7818b015613bc0d440a78976018415a808108a60294045c4bb096e10fc0e684f5011502961258a248103018425d82b5096e12cc21f80d9014e0204052846909a6064c30484990832103a052c0d9087e12cc25b84bb00c20ad40538081056e029424c82dc814b12ec03082b5096e029c06c84b3001e07ac21f84590102029415b82dd015613ba053c06109760adc15a843f096e12cc06c8bf1039610041258221003a0b0c00783b7014e02f616d80f2814f0ad400e82c3054a0ea409e4061887e029c0e6801501ba029c05e84b7096606d461f80ad087e029c0e480bd001e02fc0f784b7096606d40e68019002a076c1e380d9163205cc03083ee817f10fc05381c9078e02f4007847103de) (ReplayFast.packedGroup 6 0x1bc30d801510a621040168cad015e0a4c2b2855b043e02d4246889507020d7c13d82b4802b0f440bc861b05ba1dbc04780b907aa0e0c00a84dc805b1b244298879108201c465680af0ad615942b1855b0c020aea015c61b05ba25ec4e3898b011e005403e899c8027004c004802e802700241e8800b002600ac5d88033179217cc1198c4d026205cc554863f15561084364402b80120b72009c00907a2002c1d38013005a2594364857d000e313415b82b1029a10dc5e484b080270e9c07c8131029a10dc5e483b104de2c5c1c182d1056600ac15284f5029a038c0c1808902e62ddc009403981ca03ec034402d80fe0802004c00b081a00245d0800b05fe00b2004c00b17c2019400582ff081a2e8400485f903550026005840d17420bfc5f0842d059e17e4100800b05c600e4024804b0012010c4184009801216ea025c8571146184c642403985c6080401c8857114622241a38c84809308044cd8049028a063a01cc2010096221c01c8854809708f4405883d013a20a2024c441177e115a021c801103a027442a404184060d5c011403f8d3a1b2c34586a9013a1b32015c70100350096007862c803710b429f89c1001605ec580802b0036010c2208025007e05cc09b813115be25ac53a8bc900e6010402f8643037100fe00d802b0882052c021810b138205ec5258179164e14ac2a481b700e625ac09a8bc900be093a012c00b00562c044e0844107e2010c0bd8aaf011607d401f8a4b028604ec0b3804901fe096c56f8025003600ac220814b049d00960128108807f006c0b98aaf15be096c01f8806808700ac11a875b025a25aa01fc1d50096280a015c00b02f600ac0218b03007e04dc0988b010a7e25ac53a83bb181900fe0158043007e14b44b5403f960210b401f4043955e010c4e0804d12d604a40398666809b010c015804f155e044c6268a7480872bfc0bd802b16020f3408589c1008604cc53a839b163a170c08a8b0280872c0457f896b01922c0a015ca4b138200ac0268043023e02a44b5404396060bb4297850315fe02a44b580431811013e216853f0eb501365258aaf023a00ac57f805116020f14620852909e614fc605403f8a7e04b43ad401b96062c04216801a800f0f2c01f8b1b079617fc27e8007076610b42bc40078796001c626844b0a82002a003c3cb0b46115421d8007060e08a2022c2551135001e1278006807b052c116403b90a60b54359400785c6001a01ac24b044d00ce1028659040100be0bb864c804317e4208841504d1006e21080948027008407e818880231a2c27486b2801f003c01d80450065003e01d803302f2092c00784ed02ee004c23e8ca90855003e0178035001e2f2416e400f807600cc008803504c205e400d81ed02ea003a01ac011003608340cc402f8022006c019803b007a004c0bb8179005e052c005402f8c160adc127815500be12d425c83f2802300bc00d8011006a07c40f984cd09a2026c5c581ae806b00bc0d78033007618ec01a84ef005e006c019803b002202cc082840d008f2e84130404584c2002a00dc0a3003500e61b985fc803700bc0d7803b006a00f4008803909de041c22e8941041607fc00d40398102084a019c09907a200cc5128ba108ad00ce019821102c900ce0b2802f806a0232015c02f006600ac4e0402f88ea292a016c0510de6133c5d587830efa00243b8402589d601ac06a400797f20c9c1958025000e101402c817900a2042c379806104ae0fe41e18ac90a5614a459484f308420f0c2c084a0800f2ff4003802d005e0b745f08c2c805f001c016802f05a210a4616402f97f2001c18f846f15d62fe4016832b004a2bbc18f8ae915e211dc180802f15c631341e6834d0ac20452016cbf90656001c5fc8045007200b41e38bf9063e0c9c02d8301009a015c023810f042e019a026cbf9005a0f1c18f832700b60094180810b00ce014c02782a7009a01d2033c02515ee290c0118af30baa078403c404d88f200b402681790cc21872029c00700a600ba02dc3a7066a019c2db402d805a001c5fc804584f611ba016c02d000e002c62683ff05b900b6626805b15e22bbc5758ae3154600b453783bb079a0f8c08c80450b862c743658855033603d202dc00700a710b4168402d805a2baa003c007055a014c57c8053000e0a9c15c8afd137a2b9c61280510b1e14340508025047202ea029c007055a0a9c15c805b00a601dc02881790de602e4380802480f3075c06f407797f2001c15382ad05b60ae402d805304f226fc1d38051084205e43c386f303520db41668bc90f0a0f6c0d0405b95f626ec57283e900b6309203acafd137a2b9c57c8163148d019e5d1848a800f001c029cc4d1792002a003c053055602840288179000e0184211842d0efd014e5fc83270565001e0ce8006805f2bac0168aef14822b8c551805303ae00bc049405395de29040928aa2809b26f44cf8987024a0efc3808bf904f600941518301068226da01bc037007602b2016caa308f22bba014c20d035d009e365889f03662152011c3b90046258c0148027005a011c02680530892042c05340538772008c4b18029005a013451c802715662b5456b8051095a2cec080855f157214ac2098b2902c22af2026c03701d500b6016802902760592016c02312c600a41dc8c3a8053055c0148a39005a))) (q (q (ReplayFast.packedGroup 5 0x1aa40a280290d3a004432481bf0462009200ac00d0c9206bc00581b3006200ac00a814508d608c441681fb037e009630d82190ab6159427240158c9200c401581b3001a06bc00584410be62edc43c882d00da07ec396882d037e02bc021400d87a206bc005802501f609b400581af004a03ec00681b30c92009c103802b046232b42b2855b002a22840c1814517261cb200ac00b035e009400a83d0804b00340d98649004e081c0d7810b001605ec4168033005608c40df809d195a22842b48565002615542ad861b17ca323410c80250a7205142208a8e80670034018c1b30c920f44005803317b61cea006c649004e081c64c83d1001600c45ed86cd0482003401e861b0d8a0924643400d801606bc1e88031006a003431d4035804e192400583d1040e00c45d886c905ba2592018c02700521a743248207193206bc00586a9007e08c40df80130c36321c0578181005a027c36182dd05a20bdc5494029835e0f4400583a7005201fa012c1bd036604244168c99004e002c1d38649168208fc64380330ad200ac0e481c70aaa02bc64683ab075e0e8c00c802d111a0a3419e4015874e03ec32c820d00ca07c40a68437007200c40818025002900ce1e881af0366002c0a584410c3600cc5db882d0092225401e8bdb0c9206f445081fb09be09742b48555178200d2024c61b00660f440d9800b074e02c402482250496192445084df0926143c01083d48093186c05881b3035e0f44005814b00662edc4168bb110f201b422081bd0c9207ec021c0cb006b117c44640338366203c64c802700160f440a58441035e06cc1038c870ad2159c2aa85c1176e20b401988a1093e092c1628034806711841038447043a0cfc44a803d037a0e545e0888c805f03e40068260802700241e8800b01f208cc0fc861b02f601440858211004e004c34e86b309c21aa423081bf04ba02bc01685690ad6159406181810d7e15542b1855b0986125c063809f01ee086429c805d057d004e004861b03f20f4400580f90422009c1298233005602bc009881d037e00b4424802f00da31ac002c555000900be004861b03f20f4400580f90422009c01580130466207405781bf005a027c42682f7109200ec42982dd1536108454c402d979217cc078814517ae03da009c0090c360f4400580f9005607e41088027046606cc656882d0ad215940df85550ab603dc10c80f1028a004a015c8310366210200ac00b002a08441d3813b01fe099a00ac0090c920f44005810b004e00b40fc80f9026a08cc009814502f20b4400a802a805b04ec004861b0c92002c1d380fb01fe0804031808f0a3e0f5200ac00b07a2) (ReplayFast.packedGroup 4 0x9c0068029103a1acc324885105ae001419f81fc800b003435982d710a2000401482010c920014013881d0016008c3178c9505a6001c41881c9037e2a4c16e861b046602bc0164007801a00040138851000a00a41008023192a18bc35982d707a2002c0a58bdb0882102431e40058002009c0068029103a0f440d7800b0c92004c42b809d005e20c2000c00d000e20c400080f10052207412986b30016186c0578011000a06fc4004011835e0f44005800101fe053c1d382670c92003430d800710620f440d7800b0022215c26d83df0ab1001622085f308be2124426806d08c6027c00281e6800f0044006800b07a206bc5d888490806052c2208029103a094c1d38649000e005c22f80210c3621341ea808f17b6118c42b84db06b6213c01e856f168231445a782a90edd001e10881ae800306bc10881af07a21924006800b1792212401d847700522074085817b028204ec1368831037e0b74003801b002a2a6453283cf077a00045d640158052002c1e8826d17e10046429800d87a206bc00583a70c92003400a8025029611045db869d00222f6c366824117de15a42b585550a3a008422f861b07aa1b0c2ab8bc10d8a06f401e4025802a1b240068649035e002c3548231004a11045db869d0022139c2b48555191a117c3614025802a)) (q (ReplayFast.packedGroup 3 0xd1c0c685fb028a063c4cd8345035a3252007c00100161034004804702c90016000800b000a0ffa006c00100121b1c3ac81ad10a10016002808100010016002800b000211f4006835108ad00360008009040a00140008009001611f419f838f000f192c02a81ad19262152002c00b000200241d382ff000a007400c8625015a025c0428205090e0102002c00b00020bfc0048165000e00340ff8023000a085c0d68344800b1174002400d800200240b2842d059e10345d082ff0532003c01b80ad0bf617e411a814518da007c0d683450959001e21682cf081a2e8442b88510e3617e42a68830800b2f8419d40018002) (ReplayFast.packedGroup 1 0x1001610345d0800d000200240b2800b000a003c21682cf17c20d0c5c582ff042607e42998003000e07a4183822b008a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15887 : (runProg 6 (evenMask 217) (s15887,get4 s15887 0) p15887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h58 h70 h76 h80 h88 h90 h100 h102 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u95 := (R u80 (R u79 Z745 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u80 (R u79 (R u76 Z785 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z789 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z790 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z791 76) 79) 80)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1401,(R Z7126 u118 118),Z1401,Z1401⟩,Z2806,Z3886⟩,⟨⟨(R u1 Z426 1),(R (R Z5769 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1787 u36 36),(R (R Z7395 u116 116) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u122 Z3100 122),(R Z4811 u72 72)⟩,⟨⟨Z951,Z6535,Z951,Z951⟩,⟨Z2136,(R Z7751 u116 116),Z2136,Z2136⟩,Z3352,(R (R Z5103 u78 78) u90 90)⟩,⟨⟨Z1168,(R Z6901 u70 70),Z1168,Z1168⟩,(R u102 Z2382 102),Z3649,(R (R Z5380 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5601 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1478,Z7180,Z1478,Z1478⟩,(R u24 Z2872 24),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5787 u36 36) u100 100),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u102 Z1907 102),Z7635,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u127 Z3162 127),(R (R Z4834 u72 72) u112 112)⟩,⟨⟨(R u24 Z983 24),Z6655,(R u24 Z983 24),(R u24 Z983 24)⟩,(R u122 Z2172 122),Z3460,(R (R (R Z5144 u78 78) u96 96) u112 112)⟩,⟨⟨(R u24 Z1193 24),(R Z6972 u70 70),(R u24 Z1193 24),(R u24 Z1193 24)⟩,(R u113 Z2526 113),Z3701,(R (R Z5433 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5669 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1513,Z7241,Z1513,Z1513⟩,(R u113 Z2953 113),(R (R Z4540 u96 96) u112 112)⟩,⟨⟨(R Z695 u16 16),Z6015,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2004,(R Z7664 u116 116),Z2004,Z2004⟩,(R u63 Z3237 63),(R (R (R Z4861 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6761 u116 116),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2243,Z3524,(R (R Z5198 u36 36) u100 100)⟩,⟨⟨Z1273,(R Z6994 u70 70),Z1273,Z1273⟩,(R u49 Z2547 49),Z3774,(R Z5463 u96 96)⟩⟩,⟨⟨⟨Z261,(R Z5736 u96 96),Z261,Z261⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7290 u116 116) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3025 63),(R Z4768 u72 72)⟩,⟨⟨Z889,Z6139,Z889,Z889⟩,⟨Z2084,(R Z7694 u116 116),Z2084,Z2084⟩,(R u63 Z3269 63),(R (R Z4890 u72 72) u112 112)⟩,⟨⟨Z1083,Z6822,Z1083,Z1083⟩,(R (R Z2343 u77 77) u111 111),Z3596,(R Z5316 u96 96)⟩,⟨⟨Z1362,Z7108,Z1362,Z1362⟩,(R Z2670 u36 36),Z3858,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5541 u90 90) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1409,Z7133,Z1409,Z1409⟩,(R u127 Z2837 127),(R Z4028 u72 72)⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R (R Z5773 u36 36) u100 100),(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R Z1812 u100 100),Z7446,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u122 Z3113 122),(R (R (R Z4815 u72 72) u90 90) u96 96)⟩,⟨⟨Z969,(R Z6559 u116 116),Z969,Z969⟩,⟨Z2141,Z7759,Z2141,Z2141⟩,Z3376,(R (R Z5112 u78 78) u90 90)⟩,⟨⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R Z6908 u70 70),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,(R u63 (R u15 Z2420 15) 63),Z3665,(R Z5414 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5610 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1496 u77 77) u95 95),Z7193,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,(R (R Z2906 u116 116) u118 118),Z4368⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5834 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u102 Z1952 102),(R Z7640 u116 116),(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z3177,(R (R (R Z4839 u36 36) u72 72) u100 100)⟩,⟨⟨(R u24 Z987 24),(R Z6715 u70 70),(R u24 Z987 24),(R u24 Z987 24)⟩,(R u122 Z2181 122),Z3489,(R (R (R Z5152 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1197 24),(R Z6976 u70 70),(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R u113 Z2530 113),Z3729,Z5441⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1519,(R Z7246 u118 118),Z1519,Z1519⟩,(R u122 Z2994 122),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u15 Z737 15),(R Z6063 u70 70),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2025 u71 71) u111 111),(R Z7671 u118 118),(R (R Z2025 u71 71) u111 111),(R (R Z2025 u71 71) u111 111)⟩,(R u63 Z3247 63),(R (R (R Z4865 u36 36) u72 72) u100 100)⟩,⟨⟨Z1048,Z6769,Z1048,Z1048⟩,(R Z2263 u36 36),Z3547,Z5219⟩,⟨⟨(R Z1283 u90 90),(R Z7023 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u122 (R u113 Z2576 113) 122),Z3797,(R (R Z5468 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z5742 u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7338,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3051 127),(R Z4781 u72 72)⟩,⟨⟨(R Z912 u90 90),Z6155,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2109,Z7712,Z2109,Z2109⟩,(R u63 Z3274 63),(R (R Z4898 u72 72) u112 112)⟩,⟨⟨(R u24 Z1089 24),(R Z6837 u118 118),(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2348,Z3616,(R (R Z5329 u90 90) u96 96)⟩,⟨⟨Z1369,Z7113,Z1369,Z1369⟩,(R u49 Z2706 49),Z3864,(R Z5503 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z1440 76),Z7158,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u127 Z2847 127),(R Z4044 u72 72)⟩,⟨⟨(R Z481 u12 12),(R (R Z5778 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1817,Z7570,Z1817,Z1817⟩,(R u63 Z3126 63),(R (R Z4820 u72 72) u90 90)⟩,⟨⟨Z974,Z6615,Z974,Z974⟩,⟨Z2149,(R (R Z7846 u116 116) u118 118),Z2149,Z2149⟩,Z3415,(R (R Z5127 u78 78) u96 96)⟩,⟨⟨(R u24 Z1185 24),(R (R Z6915 u70 70) u118 118),(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R Z2478 u16 16),Z3680,(R (R (R Z5421 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1501,Z7228,Z1501,Z1501⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z4428 u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z5853 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z7646,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,(R Z3203 u58 58),(R Z4848 u72 72)⟩,⟨⟨Z998,Z6732,Z998,Z998⟩,Z2191,Z3496,(R (R (R Z5156 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1201 24),(R (R Z6980 u70 70) u118 118),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u113 Z2536 113),Z3758,Z5448⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z7263 u118 118),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u122 Z3005 122),(R (R Z4755 u72 72) u78 78)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6079 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2038,(R Z7676 u118 118),Z2038,Z2038⟩,(R u127 Z3253 127),(R Z4877 u72 72)⟩,⟨⟨Z1057,Z6774,Z1057,Z1057⟩,(R u76 Z2272 76),Z3570,(R (R (R Z5258 u36 36) u96 96) u100 100)⟩,⟨⟨Z1294,(R (R Z7032 u70 70) u118 118),Z1294,Z1294⟩,(R u49 Z2610 49),Z3813,(R (R Z5472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u24 Z356 24),(R (R Z5749 u96 96) u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7350 u116 116),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u127 Z3062 127),(R Z4796 u72 72)⟩,⟨⟨Z917,Z6195,Z917,Z917⟩,⟨Z2115,(R Z7716 u118 118),Z2115,Z2115⟩,Z3318,(R (R (R Z5063 u36 36) u78 78) u100 100)⟩,⟨⟨Z1095,(R Z6875 u116 116),Z1095,Z1095⟩,Z2358,Z3632,(R (R (R Z5363 u36 36) u96 96) u100 100)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),Z7118,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,(R u113 Z2739 113),Z3874,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5583 u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1468,(R Z7168 u118 118),Z1468,Z1468⟩,Z2855,(R Z4316 u90 90)⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1894 u38 38),(R Z7615 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3151 127),(R (R Z4825 u72 72) u90 90)⟩,⟨⟨Z979,Z6635,Z979,Z979⟩,(R u122 Z2165 122),Z3451,(R Z5137 u78 78)⟩,⟨⟨(R u24 Z1189 24),(R Z6941 u70 70),(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u49 Z2514 49),Z3690,(R (R Z5427 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5660 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1507,Z7233,Z1507,Z1507⟩,(R u122 (R u113 Z2940 113) 122),(R Z4524 u96 96)⟩,⟨⟨Z689,Z5959,Z689,Z689⟩,⟨Z1977,Z7655,Z1977,Z1977⟩,Z3219,(R (R Z4856 u72 72) u96 96)⟩,⟨⟨(R Z1017 u88 88),Z6748,(R Z1017 u88 88),(R Z1017 u88 88)⟩,(R (R Z2238 u75 75) u111 111),Z3505,(R (R Z5189 u78 78) u112 112)⟩,⟨⟨(R u24 Z1207 24),(R Z6987 u70 70),(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2541,Z3762,(R (R (R Z5454 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5726 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7284 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u122 (R Z3015 u90 90) 122),(R (R Z4762 u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6095 u70 70) u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7682 u116 116),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u63 Z3265 63),(R Z4883 u72 72)⟩,⟨⟨(R u24 Z1077 24),(R Z6790 u116 116),(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2300,Z3579,(R (R (R Z5273 u36 36) u100 100) u112 112)⟩,⟨⟨Z1305,Z7057,Z1305,Z1305⟩,(R u113 Z2635 113),Z3829,Z5489⟩⟩,⟨⟨⟨(R u24 Z372 24),(R (R Z5765 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u102 Z1755 102),(R Z7374 u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z3091,(R Z4806 u72 72)⟩,⟨⟨Z943,(R Z6227 u118 118),Z943,Z943⟩,⟨Z2128,(R Z7727 u116 116),Z2128,Z2128⟩,Z3326,(R Z5090 u78 78)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z6890 u70 70),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,Z2367,Z3639,(R (R Z5376 u36 36) u100 100)⟩,⟨⟨Z1394,Z7122,Z1394,Z1394⟩,(R Z2776 u38 38),Z3879,(R (R (R Z5522 u36 36) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5535 u90 90) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1403,Z7130,Z1403,Z1403⟩,(R u63 Z2814 63),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1788 u36 36),Z7426,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u122 Z3101 122),(R Z4812 u72 72)⟩,⟨⟨Z960,Z6539,Z960,Z960⟩,⟨Z2137,(R Z7752 u118 118),Z2137,Z2137⟩,Z3357,(R (R (R Z5104 u78 78) u90 90) u96 96)⟩,⟨⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R Z6902 u70 70),(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,(R u102 Z2391 102),Z3651,(R (R Z5381 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5602 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1480,Z7183,Z1480,Z1480⟩,(R u24 Z2875 24),Z4348⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5788 u36 36) u100 100),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1911,Z7636,Z1911,Z1911⟩,(R u127 Z3164 127),(R Z4835 u72 72)⟩,⟨⟨Z984,Z6659,Z984,Z984⟩,(R u122 Z2174 122),Z3463,(R (R Z5145 u78 78) u96 96)⟩,⟨⟨(R u24 Z1194 24),(R Z6973 u70 70),(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R u113 Z2527 113),Z3703,Z5436⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5670 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1515,Z7243,Z1515,Z1515⟩,(R u113 Z2956 113),(R Z4548 u96 96)⟩,⟨⟨(R u15 Z731 15),(R Z6031 u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2006,(R Z7665 u118 118),Z2006,Z2006⟩,(R u63 Z3238 63),(R (R (R Z4862 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z6764,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,Z2245,Z3525,Z5205⟩,⟨⟨Z1274,(R (R Z7007 u70 70) u118 118),Z1274,Z1274⟩,(R u49 Z2548 49),Z3793,(R (R Z5465 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5737 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7304 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3037 63),(R Z4769 u72 72)⟩,⟨⟨Z902,Z6143,Z902,Z902⟩,⟨Z2104,Z7698,Z2104,Z2104⟩,(R u63 Z3270 63),(R Z4891 u72 72)⟩,⟨⟨Z1086,Z6824,Z1086,Z1086⟩,(R (R Z2344 u77 77) u111 111),Z3613,(R (R Z5317 u36 36) u100 100)⟩,⟨⟨Z1363,Z7110,Z1363,Z1363⟩,(R Z2671 u36 36),Z3860,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1412,Z7154,Z1412,Z1412⟩,(R u127 Z2840 127),(R Z4032 u72 72)⟩,⟨⟨Z459,(R (R (R Z5775 u36 36) u100 100) u112 112),Z459,Z459⟩,⟨(R Z1813 u100 100),(R Z7459 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z3122 u116 116),(R (R (R (R Z4816 u36 36) u72 72) u90 90) u100 100)⟩,⟨⟨Z970,(R Z6563 u118 118),Z970,Z970⟩,⟨Z2143,(R (R Z7766 u116 116) u118 118),Z2143,Z2143⟩,Z3378,(R (R Z5114 u78 78) u90 90)⟩,⟨⟨(R (R Z1181 u71 71) u95 95),(R Z6910 u70 70),(R (R Z1181 u71 71) u95 95),(R (R Z1181 u71 71) u95 95)⟩,(R u63 (R u15 Z2421 15) 63),Z3666,(R Z5418 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1497 u77 77) u95 95),Z7197,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z4380 u90 90) u96 96)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z5839 u112 112),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u102 Z1955 102),(R Z7641 u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3197,(R Z4843 u72 72)⟩,⟨⟨(R u24 Z988 24),(R Z6719 u70 70),(R u24 Z988 24),(R u24 Z988 24)⟩,(R u122 Z2182 122),Z3491,(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112)⟩,⟨⟨(R u24 Z1198 24),(R Z6977 u70 70),(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u113 Z2531 113),Z3735,Z5442⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5710 u36 36) u96 96) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1535,Z7250,Z1535,Z1535⟩,(R u122 Z2997 122),(R Z4678 u112 112)⟩,⟨⟨(R (R u15 Z741 15) u16 16),(R Z6067 u70 70),(R (R u15 Z741 15) u16 16),(R (R u15 Z741 15) u16 16)⟩,⟨(R (R Z2027 u71 71) u111 111),Z7673,(R (R Z2027 u71 71) u111 111),(R (R Z2027 u71 71) u111 111)⟩,(R u127 Z3248 127),(R (R (R Z4866 u36 36) u72 72) u100 100)⟩,⟨⟨Z1051,Z6771,Z1051,Z1051⟩,(R (R Z2264 u12 12) u36 36),Z3551,(R (R (R Z5225 u36 36) u90 90) u100 100)⟩,⟨⟨(R Z1285 u90 90),(R Z7027 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2577 113),Z3799,(R (R (R Z5469 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5743 u96 96) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7339,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3056 127),(R Z4784 u72 72)⟩,⟨⟨Z913,(R Z6159 u116 116),Z913,Z913⟩,⟨Z2110,Z7713,Z2110,Z2110⟩,(R u127 Z3291 127),(R (R Z4899 u72 72) u112 112)⟩,⟨⟨(R u24 Z1090 24),Z6841,(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2351,Z3618,(R (R (R Z5330 u36 36) u90 90) u100 100)⟩,⟨⟨Z1371,Z7114,Z1371,Z1371⟩,(R u49 Z2707 49),Z3866,(R Z5504 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z7159,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u127 Z2849 127),(R Z4048 u72 72)⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5779 u36 36) u100 100) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1871,Z7571,Z1871,Z1871⟩,(R u63 Z3127 63),(R (R Z4821 u72 72) u90 90)⟩,⟨⟨(R u24 Z975 24),(R Z6619 u116 116),(R u24 Z975 24),(R u24 Z975 24)⟩,Z2151,Z3417,(R (R (R Z5128 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1186 24),(R Z6921 u70 70),(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R Z2479 u16 16),Z3684,(R Z5423 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5656 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1503,Z7229,Z1503,Z1503⟩,Z2912,(R (R (R Z4513 u36 36) u96 96) u100 100)⟩,⟨⟨(R u15 Z630 15),(R Z5858 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z7647,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,(R u122 Z3210 122),(R (R (R (R Z4849 u36 36) u72 72) u96 96) u100 100)⟩,⟨⟨Z999,Z6736,Z999,Z999⟩,Z2217,Z3498,(R (R Z5168 u78 78) u112 112)⟩,⟨⟨(R u24 Z1202 24),(R Z6982 u70 70),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u113 Z2537 113),Z3759,(R Z5450 u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7269 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u122 Z3008 122),(R (R Z4756 u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6083 u70 70),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2039,Z7678,Z2039,Z2039⟩,(R u127 Z3254 127),(R (R Z4879 u72 72) u112 112)⟩,⟨⟨Z1058,Z6775,Z1058,Z1058⟩,(R u76 Z2278 76),Z3572,(R Z5265 u96 96)⟩,⟨⟨Z1296,Z7041,Z1296,Z1296⟩,(R u113 Z2632 113),Z3816,(R Z5484 u112 112)⟩⟩,⟨⟨⟨(R u24 Z365 24),(R Z5751 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7351 u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3063 127),(R (R Z4799 u72 72) u90 90)⟩,⟨⟨Z939,Z6203,Z939,Z939⟩,⟨Z2116,Z7718,Z2116,Z2116⟩,Z3320,(R (R (R Z5078 u36 36) u78 78) u100 100)⟩,⟨⟨Z1107,(R Z6878 u116 116),Z1107,Z1107⟩,Z2360,Z3633,(R Z5370 u96 96)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),Z7119,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,(R u113 Z2743 113),Z3875,(R (R Z5510 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5587 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1469,(R (R Z7170 u116 116) u118 118),Z1469,Z1469⟩,Z2859,Z4320⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z5784 u36 36) u100 100) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1896 u38 38),(R Z7616 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3152 127),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z980,Z6639,Z980,Z980⟩,(R u122 Z2168 122),Z3452,(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100)⟩,⟨⟨(R u24 Z1190 24),(R (R Z6944 u70 70) u118 118),(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u49 Z2518 49),Z3691,(R Z5428 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5661 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1510,Z7234,Z1510,Z1510⟩,(R u122 (R u113 Z2943 113) 122),(R Z4532 u96 96)⟩,⟨⟨Z690,Z5987,Z690,Z690⟩,⟨Z2001,Z7661,Z2001,Z2001⟩,(R u122 Z3222 122),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z6752,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,(R (R Z2240 u75 75) u111 111),Z3506,(R Z5191 u78 78)⟩,⟨⟨(R u24 Z1208 24),(R Z6988 u70 70),(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u49 Z2542 49),Z3763,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5728 u96 96) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1617 24),(R Z7285 u118 118),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u122 (R Z3016 u90 90) 122),(R (R (R Z4764 u72 72) u78 78) u112 112)⟩,⟨⟨Z864,Z6103,Z864,Z864⟩,⟨(R u102 Z2059 102),(R Z7683 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3266 63),(R (R Z4885 u72 72) u112 112)⟩,⟨⟨(R u24 Z1079 24),(R Z6815 u116 116),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2318,Z3589,(R (R Z5274 u36 36) u100 100)⟩,⟨⟨(R Z1310 u58 58),(R Z7065 u116 116),(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R u113 Z2636 113),Z3830,(R Z5490 u112 112)⟩⟩,⟨⟨⟨Z406,(R (R Z5766 u36 36) u100 100),Z406,Z406⟩,⟨(R Z1762 u100 100),(R Z7385 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z3092 u58 58),(R Z4807 u72 72)⟩,⟨⟨Z948,Z6423,Z948,Z948⟩,⟨Z2130,(R Z7728 u118 118),Z2130,Z2130⟩,Z3327,(R (R Z5091 u78 78) u96 96)⟩,⟨⟨Z1129,(R Z6894 u70 70),Z1129,Z1129⟩,(R Z2369 u38 38),Z3641,(R (R Z5377 u36 36) u100 100)⟩,⟨⟨Z1395,Z7123,Z1395,Z1395⟩,(R Z2777 u38 38),Z3880,(R (R Z5528 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5538 u90 90) u96 96) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1405,Z7131,Z1405,Z1405⟩,(R u63 Z2826 63),(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R u65 Z441 65),(R (R Z5771 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1789 u36 36),Z7429,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u122 Z3109 122),(R (R Z4813 u72 72) u90 90)⟩,⟨⟨Z966,Z6543,Z966,Z966⟩,⟨Z2138,Z7754,Z2138,Z2138⟩,Z3359,(R (R (R (R Z5105 u36 36) u78 78) u90 90) u100 100)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z6905 u70 70),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u63 (R u15 Z2411 15) 63),Z3661,Z5409⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5604 u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1494 u77 77) u95 95),(R Z7185 u116 116),(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,(R u24 Z2878 24),(R Z4356 u112 112)⟩,⟨⟨(R u76 Z605 76),(R Z5819 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1923,Z7638,Z1923,Z1923⟩,(R u127 Z3165 127),(R Z4836 u72 72)⟩,⟨⟨Z985,(R Z6695 u118 118),Z985,Z985⟩,(R u122 Z2176 122),Z3465,(R (R Z5147 u78 78) u96 96)⟩,⟨⟨(R u24 Z1195 24),(R Z6974 u70 70),(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u113 Z2528 113),Z3710,Z5437⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5689 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1516,Z7244,Z1516,Z1516⟩,(R u113 Z2958 113),(R Z4552 u96 96)⟩,⟨⟨(R u15 Z734 15),(R Z6039 u70 70),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2009,Z7668,Z2009,Z2009⟩,(R u63 Z3239 63),(R (R (R Z4863 u36 36) u72 72) u100 100)⟩,⟨⟨Z1023,Z6767,Z1023,Z1023⟩,Z2248,Z3536,(R Z5211 u96 96)⟩,⟨⟨Z1277,(R Z7018 u70 70),Z1277,Z1277⟩,(R u49 Z2551 49),Z3794,(R (R Z5466 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z5739 u96 96) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7325,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3049 127),(R (R Z4773 u72 72) u96 96)⟩,⟨⟨Z903,Z6147,Z903,Z903⟩,⟨Z2105,Z7708,Z2105,Z2105⟩,(R u63 Z3271 63),(R Z4892 u72 72)⟩,⟨⟨(R u24 Z1087 24),(R Z6826 u116 116),(R u24 Z1087 24),(R u24 Z1087 24)⟩,(R (R Z2345 u77 77) u111 111),Z3614,Z5324⟩,⟨⟨Z1364,Z7111,Z1364,Z1364⟩,Z2700,Z3861,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z1428 76),(R Z7155 u116 116),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u127 Z2841 127),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z465,(R (R Z5776 u36 36) u100 100),Z465,Z465⟩,⟨(R Z1814 u100 100),(R Z7481 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3124,(R (R Z4818 u72 72) u90 90)⟩,⟨⟨(R u24 Z971 24),Z6575,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2145,(R Z7824 u116 116),Z2145,Z2145⟩,Z3380,(R (R Z5116 u78 78) u96 96)⟩,⟨⟨(R u24 Z1183 24),(R Z6912 u70 70),(R u24 Z1183 24),(R u24 Z1183 24)⟩,Z2475,Z3668,(R Z5419 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5614 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1499 u77 77) u95 95),(R Z7200 u118 118),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z4425 u96 96)⟩,⟨⟨(R u76 (R Z615 u75 75) 76),(R Z5847 u112 112),(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u102 Z1961 102),Z7643,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R Z3199 u58 58),(R (R Z4845 u72 72) u112 112)⟩,⟨⟨(R u24 Z989 24),(R Z6720 u70 70),(R u24 Z989 24),(R u24 Z989 24)⟩,Z2184,Z3493,(R (R (R Z5154 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1199 24),(R Z6978 u70 70),(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u113 Z2533 113),Z3746,(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5711 u36 36) u96 96) u100 100),Z141,Z141⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z7254 u116 116),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u122 Z3002 122),(R Z4680 u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6071 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2029 u71 71) u111 111),Z7674,(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,(R u127 Z3249 127),(R (R (R Z4867 u36 36) u72 72) u100 100)⟩,⟨⟨Z1052,Z6772,Z1052,Z1052⟩,(R (R Z2266 u12 12) u36 36),Z3563,(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R Z1286 u90 90),(R (R Z7029 u70 70) u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2597 49),Z3800,(R (R Z5470 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5747 u96 96) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7340 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3057 127),(R (R Z4788 u72 72) u96 96)⟩,⟨⟨(R Z914 u90 90),(R Z6163 u118 118),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2112,Z7714,Z2112,Z2112⟩,(R u127 Z3292 127),(R (R Z4900 u72 72) u112 112)⟩,⟨⟨(R u24 Z1091 24),(R Z6845 u116 116),(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2352,Z3619,(R Z5341 u96 96)⟩,⟨⟨Z1376,(R Z7115 u116 116),Z1376,Z1376⟩,(R u49 Z2719 49),Z3868,(R Z5505 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5562 u90 90) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1447,Z7163,Z1447,Z1447⟩,(R u127 Z2850 127),(R (R Z4274 u36 36) u100 100)⟩,⟨⟨Z484,(R (R Z5780 u36 36) u100 100),Z484,Z484⟩,⟨(R Z1892 u38 38),Z7574,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3128 63),(R (R (R Z4822 u72 72) u90 90) u112 112)⟩,⟨⟨(R u24 Z976 24),(R Z6623 u118 118),(R u24 Z976 24),(R u24 Z976 24)⟩,Z2154,Z3418,(R (R Z5134 u78 78) u112 112)⟩,⟨⟨(R u24 Z1187 24),(R (R Z6929 u70 70) u116 116),(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u49 Z2509 49),Z3686,(R Z5424 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5657 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1504,Z7230,Z1504,Z1504⟩,(R u49 Z2932 49),(R (R (R Z4515 u36 36) u96 96) u100 100)⟩,⟨⟨(R u15 Z634 15),(R Z5859 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z7650 u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,Z3213,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨Z1004,Z6737,Z1004,Z1004⟩,(R Z2236 u111 111),Z3500,(R (R Z5174 u78 78) u112 112)⟩,⟨⟨(R u24 Z1204 24),(R Z6985 u70 70),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u113 Z2538 113),Z3760,Z5452⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7275 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u122 (R Z3013 u90 90) 122),(R (R (R Z4757 u72 72) u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6087 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,(R Z7679 u116 116),Z2040,Z2040⟩,(R u127 Z3257 127),(R Z4881 u72 72)⟩,⟨⟨Z1075,(R Z6776 u116 116),Z1075,Z1075⟩,(R u76 Z2284 76),Z3575,(R (R Z5270 u36 36) u100 100)⟩,⟨⟨Z1300,Z7042,Z1300,Z1300⟩,(R u113 Z2633 113),Z3817,Z5486⟩⟩,⟨⟨⟨Z366,(R Z5752 u96 96),Z366,Z366⟩,⟨(R Z1736 u36 36),Z7355,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z3068,(R (R Z4802 u72 72) u96 96)⟩,⟨⟨Z940,Z6207,Z940,Z940⟩,⟨Z2121,Z7723,Z2121,Z2121⟩,Z3322,(R (R Z5088 u78 78) u90 90)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R (R Z6881 u116 116) u118 118),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,Z2361,Z3635,(R Z5371 u96 96)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),Z7120,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,(R u113 Z2745 113),Z3877,(R (R (R Z5511 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1470,Z7176,Z1470,Z1470⟩,Z2860,Z4324⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1899 102),(R Z7627 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3153 127),(R (R (R Z4828 u36 36) u72 72) u100 100)⟩,⟨⟨(R u24 Z981 24),(R Z6643 u116 116),(R u24 Z981 24),(R u24 Z981 24)⟩,Z2169,Z3456,(R (R Z5141 u78 78) u96 96)⟩,⟨⟨(R u24 Z1191 24),(R Z6964 u70 70),(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u49 Z2524 49),Z3694,(R Z5430 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5665 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1511,(R Z7235 u116 116),Z1511,Z1511⟩,(R u122 (R u113 Z2946 113) 122),(R Z4536 u96 96)⟩,⟨⟨Z691,Z5991,Z691,Z691⟩,⟨Z2002,Z7662,Z2002,Z2002⟩,(R Z3227 u118 118),(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R (R Z1019 u88 88) u116 116),Z6753,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,(R (R Z2241 u75 75) u111 111),Z3517,Z5193⟩,⟨⟨Z1235,(R (R Z6989 u70 70) u116 116),Z1235,Z1235⟩,(R u49 Z2544 49),Z3764,(R (R Z5460 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5730 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1629 u16 16),(R Z7287 u116 116),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u122 (R Z3017 u90 90) 122),(R (R Z4766 u72 72) u78 78)⟩,⟨⟨Z887,Z6127,Z887,Z887⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z7685 u116 116) u118 118),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,(R u63 Z3267 63),(R Z4888 u72 72)⟩,⟨⟨(R u24 Z1080 24),Z6818,(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2326,Z3591,(R (R Z5275 u36 36) u100 100)⟩,⟨⟨(R Z1311 u58 58),Z7071,(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R Z2645 u116 116),Z3837,Z5493⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5767 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,(R Z7389 u116 116),Z1765,Z1765⟩,(R Z3093 u58 58),(R (R Z4809 u72 72) u112 112)⟩,⟨⟨Z949,Z6455,Z949,Z949⟩,⟨Z2133,(R (R Z7730 u116 116) u118 118),Z2133,Z2133⟩,Z3328,(R (R (R Z5092 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1130 24),(R Z6896 u70 70),(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R Z2370 u38 38),Z3642,(R (R (R Z5378 u36 36) u100 100) u112 112)⟩,⟨⟨Z1398,Z7124,Z1398,Z1398⟩,(R Z2778 u38 38),Z3881,(R Z5529 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5539 u90 90) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1407,Z7132,Z1407,Z1407⟩,(R u127 Z2834 127),(R (R (R Z4012 u36 36) u72 72) u100 100)⟩,⟨⟨(R u65 Z452 65),(R (R Z5772 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1808,Z7430,Z1808,Z1808⟩,(R u122 Z3110 122),(R (R Z4814 u72 72) u90 90)⟩,⟨⟨Z967,Z6555,Z967,Z967⟩,⟨Z2140,Z7755,Z2140,Z2140⟩,Z3372,(R (R (R Z5111 u78 78) u90 90) u112 112)⟩,⟨⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R Z6906 u70 70),(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,(R u63 (R u15 Z2417 15) 63),Z3663,(R Z5412 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5607 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1495 u95 95),(R Z7186 u118 118),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2880,Z4364⟩,⟨⟨(R u76 Z606 76),(R Z5824 u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u102 Z1951 102),Z7639,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z3166 127),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z986,(R (R Z6703 u116 116) u118 118),Z986,Z986⟩,(R u122 Z2179 122),Z3488,(R (R (R Z5150 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1196 24),(R Z6975 u70 70),(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R u113 Z2529 113),Z3725,(R Z5439 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5704 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1518,(R Z7245 u116 116),Z1518,Z1518⟩,(R u122 Z2992 122),(R (R (R Z4574 u36 36) u100 100) u112 112)⟩,⟨⟨(R u15 Z735 15),(R Z6059 u70 70),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,(R Z7670 u116 116),Z2015,Z2015⟩,(R u63 Z3244 63),(R (R (R (R Z4864 u36 36) u72 72) u100 100) u112 112)⟩,⟨⟨Z1046,Z6768,Z1046,Z1046⟩,Z2254,Z3546,(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R Z1282 u90 90),(R (R Z7019 u70 70) u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u122 (R u113 Z2575 113) 122),Z3795,(R (R Z5467 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5740 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7332,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3050 127),(R (R (R Z4774 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z911 u90 90),Z6151,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2108,(R Z7709 u116 116),Z2108,Z2108⟩,(R u63 Z3273 63),(R Z4893 u72 72)⟩,⟨⟨(R u24 Z1088 24),(R Z6836 u116 116),(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R (R Z2347 u77 77) u111 111),Z3615,(R Z5327 u90 90)⟩,⟨⟨Z1367,Z7112,Z1367,Z1367⟩,(R u49 Z2701 49),Z3863,(R Z5499 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z1430 76),(R Z7156 u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u127 Z2846 127),(R (R Z4036 u72 72) u112 112)⟩,⟨⟨Z478,(R (R Z5777 u36 36) u100 100),Z478,Z478⟩,⟨(R Z1815 u100 100),Z7569,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3125 63),(R (R Z4819 u72 72) u90 90)⟩,⟨⟨Z972,Z6603,Z972,Z972⟩,⟨Z2147,(R Z7825 u118 118),Z2147,Z2147⟩,Z3412,(R (R (R Z5117 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1184 24),(R (R Z6914 u70 70) u116 116),(R u24 Z1184 24),(R u24 Z1184 24)⟩,(R Z2477 u16 16),Z3670,(R (R Z5420 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5615 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1500,Z7227,Z1500,Z1500⟩,(R (R Z2909 u88 88) u118 118),(R Z4427 u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z5849 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u102 Z1971 102) u118 118),Z7645,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R Z3200 u58 58),(R Z4847 u72 72)⟩,⟨⟨Z990,(R (R Z6728 u70 70) u116 116),Z990,Z990⟩,Z2189,Z3495,(R (R (R Z5155 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1200 24),(R (R Z6979 u70 70) u116 116),(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u113 Z2534 113),Z3756,Z5447⟩⟩,⟨⟨⟨Z147,(R (R (R Z5712 u36 36) u96 96) u100 100),Z147,Z147⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z7255 u118 118),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R u122 Z3003 122),(R (R (R Z4754 u72 72) u78 78) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6075 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2030,(R Z7675 u116 116),Z2030,Z2030⟩,(R u127 Z3250 127),(R Z4876 u72 72)⟩,⟨⟨Z1053,Z6773,Z1053,Z1053⟩,(R (R Z2267 u12 12) u36 36),Z3566,(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z1289,(R (R Z7031 u70 70) u116 116),Z1289,Z1289⟩,(R u49 Z2598 49),Z3810,(R (R Z5471 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5748 u96 96) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1712,Z7346,Z1712,Z1712⟩,(R u127 Z3061 127),(R (R (R Z4789 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z915 u90 90),Z6191,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2113,(R Z7715 u116 116),Z2113,Z2113⟩,(R u127 Z3295 127),(R Z4903 u72 72)⟩,⟨⟨(R u24 Z1092 24),(R Z6871 u116 116),(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2355,Z3620,Z5350⟩,⟨⟨Z1382,(R Z7116 u118 118),Z1382,Z1382⟩,(R u113 Z2738 113),Z3873,Z5507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5573 u90 90) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1466,(R Z7167 u116 116),Z1466,Z1466⟩,(R u127 Z2852 127),(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R u76 Z489 76),(R (R Z5782 u36 36) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1893 u38 38),Z7590,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3140 63),(R (R Z4823 u72 72) u90 90)⟩,⟨⟨(R u24 Z977 24),Z6631,(R u24 Z977 24),(R u24 Z977 24)⟩,(R Z2159 u58 58),Z3420,(R Z5135 u78 78)⟩,⟨⟨(R u24 Z1188 24),(R Z6937 u70 70),(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u49 Z2510 49),Z3689,(R Z5425 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5659 u96 96) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1506,Z7232,Z1506,Z1506⟩,(R Z2935 u58 58),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩,⟨⟨Z688,(R Z5955 u70 70),Z688,Z688⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z7652,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,(R u122 Z3216 122),(R (R (R Z4855 u72 72) u96 96) u112 112)⟩,⟨⟨Z1010,(R Z6745 u116 116),Z1010,Z1010⟩,(R (R Z2237 u75 75) u111 111),Z3501,(R (R Z5179 u78 78) u112 112)⟩,⟨⟨(R u24 Z1205 24),(R Z6986 u70 70),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u113 Z2540 113),Z3761,Z5453⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z5716 u36 36) u96 96) u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7283,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u122 (R Z3014 u90 90) 122),(R (R (R (R Z4758 u36 36) u72 72) u78 78) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6091 u70 70) u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2050,(R Z7680 u118 118),Z2050,Z2050⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z4882 u72 72)⟩,⟨⟨Z1076,(R Z6777 u118 118),Z1076,Z1076⟩,(R (R Z2289 u100 100) u112 112),Z3578,(R (R Z5271 u36 36) u100 100)⟩,⟨⟨Z1302,Z7056,Z1302,Z1302⟩,(R u113 Z2634 113),Z3823,Z5488⟩⟩,⟨⟨⟨(R u24 Z369 24),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1737 u38 38),(R Z7359 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3071,(R (R (R Z4803 u36 36) u72 72) u100 100)⟩,⟨⟨Z941,(R Z6223 u116 116),Z941,Z941⟩,⟨Z2125,(R Z7725 u118 118),Z2125,Z2125⟩,Z3324,(R Z5089 u78 78)⟩,⟨⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z6889 u70 70),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,Z2364,Z3637,(R (R Z5375 u36 36) u100 100)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),Z7121,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,(R Z2750 u118 118),Z3878,(R (R Z5521 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5600 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1471,Z7177,Z1471,Z1471⟩,Z2871,(R Z4328 u96 96)⟩,⟨⟨(R u15 Z531 15),(R (R Z5786 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1900 102),(R Z7628 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3154 127),(R Z4832 u72 72)⟩,⟨⟨(R u24 Z982 24),(R Z6647 u118 118),(R u24 Z982 24),(R u24 Z982 24)⟩,(R u122 Z2170 122),Z3458,(R (R Z5143 u78 78) u96 96)⟩,⟨⟨(R u24 Z1192 24),(R Z6971 u70 70),(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u113 Z2525 113),Z3697,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1512,(R Z7236 u118 118),Z1512,Z1512⟩,(R u122 (R u113 Z2947 113) 122),(R (R Z4539 u96 96) u112 112)⟩,⟨⟨(R Z694 u16 16),Z6003,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2003,Z7663,Z2003,Z2003⟩,(R u63 Z3235 63),(R (R (R Z4860 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1020 u116 116),Z6759,(R Z1020 u116 116),(R Z1020 u116 116)⟩,Z2242,Z3519,(R Z5197 u96 96)⟩,⟨⟨Z1236,(R (R Z6990 u70 70) u118 118),Z1236,Z1236⟩,(R u49 Z2545 49),Z3765,(R Z5461 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5734 u96 96) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7288 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3024 63),(R (R Z4767 u72 72) u78 78)⟩,⟨⟨Z888,Z6131,Z888,Z888⟩,⟨Z2083,Z7690,Z2083,Z2083⟩,(R u63 Z3268 63),(R Z4889 u72 72)⟩,⟨⟨Z1082,Z6819,Z1082,Z1082⟩,(R Z2342 u111 111),Z3593,(R (R Z5276 u36 36) u100 100)⟩,⟨⟨Z1341,Z7107,Z1341,Z1341⟩,Z2669,Z3854,(R Z5495 u112 112)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z5768 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1786 u36 36),(R Z7392 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3094 u58 58),(R Z4810 u72 72)⟩,⟨⟨Z950,Z6503,Z950,Z950⟩,⟨Z2134,Z7734,Z2134,Z2134⟩,Z3351,(R Z5101 u78 78)⟩,⟨⟨Z1155,(R (R Z6899 u70 70) u118 118),Z1155,Z1155⟩,(R u102 Z2379 102),Z3645,(R (R Z5379 u36 36) u100 100)⟩,⟨⟨Z1399,(R Z7125 u116 116),Z1399,Z1399⟩,(R Z2779 u38 38),Z3882,(R Z5531 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15887 ok15887)
