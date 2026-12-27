import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s28512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 9002812838871671652388) (lf 90117)) (node (lf 100617059360903) (lf 8265123215508996046876) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 864793388674187322) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 122609104093258) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 95668450787374) (lf 1098986073164251186) (lf 11476770955)) (node (lf 61026049810471) (lf 1080969471201902632) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 113257751412814) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 134155384815724) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 95663149137936) (lf 936859780415881290) (lf 12282159251)) (node (lf 64325524299813) (lf 7896071249239915102252) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769429) (lf 1004421473286946824) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056415) (lf 8117504215927661133832) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939732) (lf 131949449314320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311931) (lf 9298239972726016966702) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709622460577) (lf 945846088077295652) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162419) (lf 9002758786880050085908) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3260781) (lf 945863684893851684) (lf 872488965)) (node (lf 3825541129) (lf 1080958476085461032) (lf 3825541129) (lf 3825541129)) (node (lf 1477229061658451976) (lf 963875879145504832) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16175194287) (lf 134153573490804) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 123156241842260) (lf 990899682509815864) (lf 95118293049477)) (node (lf 4362461201) (lf 123151745450024) (lf 4362461201) (lf 4362461201)) (node (lf 102158438020456222141603906) (lf 117655797940308) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710125068344) (lf 9002677715489687502856) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14564139157) (lf 8053489680) (lf 14564139157) (lf 14564139157)) (node (lf 135802102669491) (lf 1080958476085788716) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 909804096918732812) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969249) (lf 7969732107153134878732) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 774704901304713244) (lf 1269903) (lf 1269903)) (node (lf 106115557187757) (lf 105558753935412) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876163) (lf 945860936248999974) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 828743702544842772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 1098968476817391652) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 100059182432296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832722117) (lf 8265123235300205346880) (lf 14832722117) (lf 14832722117)) (node (lf 7986896947) (lf 972888576562495562) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361882121) (lf 95660598951952) (lf 107764756873276) (lf 44531361882121)) (node (lf 11216124835160998084624) (lf 1135039055815114792) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 64327135158293) (lf 8855446079352376918102) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366109) (lf 8117315064743311228936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1080969471201902608) (lf 10537361547) (lf 10537361547)) (node (lf 66524279136297) (lf 963865983540690990) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 1004406080929234964) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 846753703007846412) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 819740897712701468) (lf 12953329821) (lf 12953329821)) (node (lf 1564735) (lf 963883575726948404) (lf 1564735) (lf 1564735)) (node (lf 1876133) (lf 122608701292594) (lf 1876133) (lf 1876133)) (node (lf 3244363) (lf 9002920916466635718676) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 10939072528) (lf 7453313361573549899818) (lf 1122313)) (node (lf 7315365933) (lf 1008906378532012072) (lf 7315365933) (lf 7315365933)) (node (lf 100949364644900102929432590) (lf 8053751880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 1004421478253002834) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 819749693805658128) (lf 972888583340490826) (lf 14161436819)) (node (lf 31339638579237) (lf 864785690750517292) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 115461539487826) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054572732) (lf 828737105475076104) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663781805736230924) (lf 117653516222480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001394393267) (lf 8855301942174068244526) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1098959680724262932) (lf 778331) (lf 778331)) (node (lf 3178789) (lf 6125057704176870785044) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044227608610) (lf 7600923335263932383260) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151776) (lf 1135030259721961524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 122607895412792) (lf 15503777959) (lf 15503777959)) (node (lf 3342675) (lf 747687705345048612) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3473761) (lf 7674674287159932289060) (lf 155659)) (node (lf 1035923583015338118) (lf 1134992876326813724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575865442498) (lf 9298023806540972556346) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429734148749317144620) (lf 115461875818578) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 95668451049518) (lf 9002947954557074407474) (lf 13624369291)) (node (lf 131403384971407) (lf 5637734440) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 963883578008715342) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 882782501905465352) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 95665565057040) (lf 972891875969794128) (lf 14429905047)) (node (lf 93091568025198314593337380) (lf 864785694508711980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 1099000913752653832) (lf 15101272279) (lf 15101272279)) (node (lf 2023615) (lf 6051198665889813790732) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 85765396955164) (lf 270363) (lf 270363)) (node (lf 35738221977645) (lf 1008906378532012084) (lf 35738221977645) (lf 35738221977645)) (node (lf 9445746397716005126304) (lf 990882084351082532) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375413) (lf 6789203541226405904404) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 891802893421166628) (lf 2483134469)) (node (lf 32438613270539) (lf 819750793317302312) (lf 32438613270539) (lf 32438613270539)) (node (lf 12175256455500754599946) (lf 1135012667535720512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 1004413780866187334) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 85764591550480) (lf 8117459206319666413624) (lf 774704907278172292)) (node (lf 3020234769) (lf 981902372551442472) (lf 3020234769) (lf 3020234769)) (node (lf 133605361377491) (lf 119854821228628) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332411) (lf 6789140484234552836104) (lf 8255332411) (lf 8255332411))) (node (node (lf 14564139145) (lf 1080963973643681808) (lf 14564139145) (lf 14564139145)) (node (lf 135801968418983) (lf 8265105209906579554348) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1004423672578670604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050849) (lf 7674593209172499939340) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 7600833263271384809500) (lf 1564823) (lf 1564823)) (node (lf 139100906021037) (lf 1080969471201902644) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 1098983323579875366) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 7674692292762348781588) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 9002857875967457067046) (lf 2617434119)) (node (lf 3020251173) (lf 113254932578344) (lf 3020251173) (lf 3020251173)) (node (lf 14027366541) (lf 1080969471739166784) (lf 14027366541) (lf 14027366541)) (node (lf 16846332147) (lf 122609103372362) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 105557411561488) (lf 8117504244514963456060) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 6862972516317008347180) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045589) (lf 1008926171352268890) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672121417788) (lf 6789203534629336137736) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 5637734416) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023593) (lf 1135002771930906670) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043740) (lf 1004411578487455764) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293453) (lf 107761535647756) (lf 3293453) (lf 3293453))) (node (node (lf 15101075617) (lf 963856087936040988) (lf 15101075617) (lf 15101075617)) (node (lf 516143) (lf 117653516222516) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1004417078058942514) (lf 1892455) (lf 1892455)) (node (lf 3440975) (lf 936830093601931284) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740205152082650513412) (lf 123156241842192) (lf 107763548913706) (lf 9740205152082650513412)) (node (lf 59927477723149) (lf 102259413696552) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967751) (lf 117655797940296) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 122609640243282) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 927836086473162768) (lf 114362363510864) (lf 46732801187861)) (node (lf 33538661834773) (lf 1008900880973856812) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 1004392885984198664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056863) (lf 7674692286165279014920) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186381) (lf 8053751824) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 1008901980485648430) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1004400584444756004) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 6936714443421567451156) (lf 3309861) (lf 3309861))) (node (node (lf 94569074278532) (lf 9298023790048298139676) (lf 94569074278532) (lf 94569074278532)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 1884388) (lf 122608701374524) (lf 1884388) (lf 1884388)) (node (lf 3490135) (lf 882798996459175972) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 882808892063973412) (lf 1204357)) (node (lf 31338833174565) (lf 837764092583575592) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466157489704943750) (lf 1135009369000837178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 118760409915480) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 100059182432291) (lf 882808893406150712) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 8053653544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396644407632502259728) (lf 9298140911126400680014) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577650871) (lf 8117197971152999383048) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 105557411659792) (lf 1098992666073202768) (lf 12416376969)) (node (lf 93091568025198314593222676) (lf 963864884029227052) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961242) (lf 1004392886252634124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 666609717912698892) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 85766739132444) (lf 188431) (lf 188431)) (node (lf 68723839311917) (lf 102259413696564) (lf 68723839311917) (lf 68723839311917)) (node (lf 942181) (lf 1099000915631702052) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 7674647256766074994708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3342709) (lf 8117504231320823922724) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 927837185984806952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698537163) (lf 963875879145603136) (lf 14698537163) (lf 14698537163)) (node (lf 7584194641) (lf 972886377539240006) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301985295) (lf 837755296490422288) (lf 7969930289725995352120) (lf 5301985295)) (node (lf 7583670289) (lf 1008926169741606952) (lf 7583670289) (lf 7583670289)) (node (lf 1089988771729391762) (lf 1135030259721961556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 7969732104954111623176) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878684649324680) (lf 1080966172666970128) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651826838) (lf 1008900882584829996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1099000914021089292) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248821441) (lf 7674647252368028483596) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 8264916049926136627228) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139101174472861) (lf 5637734452) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 107764958707754) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 891820488291565588) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 7969885243834116915238) (lf 11208302727)) (node (lf 24741897609229) (lf 131948911951912) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362766885004) (lf 1008919572671742024) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577880243) (lf 1004418179583852624) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 117653515862032) (lf 9002983988851651575868) (lf 10134659219)) (node (lf 133603213631667) (lf 783720898799976492) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254343) (lf 1080987063925211232) (lf 65426915254343) (lf 65426915254343)) (node (lf 139105067049149) (lf 6936804508817045258248) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618171440365453450) (lf 8053653520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 8264979110216524578862) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 1004417076045676564) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 7748569336651822268428) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 819740898920677404) (lf 417827) (lf 417827)) (node (lf 1564847) (lf 8053751860) (lf 1564847) (lf 1564847)) (node (lf 1958119) (lf 1098983324385181746) (lf 1958119) (lf 1958119)) (node (lf 3211601) (lf 1098959680724369428) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006739467) (lf 3489988643) (lf 7674674294856513683506) (lf 1006739467)) (node (lf 103915460010125) (lf 1008908577555300392) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 1080987063388209224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434676557187076642734132) (lf 122610042896472) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537312389) (lf 94566053412880) (lf 1098993770953605202) (lf 10537312389)) (node (lf 64324987412501) (lf 819749695819005996) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 107761267105800) (lf 1777753) (lf 1777753)) (node (lf 115457138689183988937637950) (lf 891820487486259208) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638221) (lf 1080981565829988368) (lf 103914654638221) (lf 103914654638221)) (node (lf 7010609527555859234970) (lf 1080959575597416494) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537232) (lf 107763146154020) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3506473) (lf 7748371182666264117268) (lf 3506473) (lf 3506473))) (node (node (lf 1368103) (lf 85769960620060) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 100063611781174) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1004418178241675324) (lf 7449976939) (lf 7449976939)) (node (lf 3440987) (lf 9002776810074652622884) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 846766897147379748) (lf 1204363)) (node (lf 31338833174537) (lf 94563637493800) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 9298167921729048674362) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449731119) (lf 122610312052828) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605188) (lf 117653516083252) (lf 891820490707484728) (lf 9887652997286160605188)) (node (lf 7583686701) (lf 1080977167783411752) (lf 7583686701) (lf 7583686701)) (node (lf 132506252353743) (lf 1135020364117508174) (lf 132506252353743) (lf 132506252353743)) (node (lf 13872528070710259515448) (lf 6936642379230459625480) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458901) (lf 117653515960336) (lf 12416458901) (lf 12416458901)) (node (lf 93696104730989123407855638) (lf 8043708252224643252268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 1004406080392364044) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 6789140486433576091660) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1080949679992406044) (lf 1319055) (lf 1319055)) (node (lf 68723570810909) (lf 102262634922036) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 6936804515414115024916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 9002956954059747770404) (lf 13221601413)) (node (lf 102815948431499) (lf 1008901980485435432) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634058124478159274122) (lf 105561170018368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 1008892084880637968) (lf 9003002001051137835064) (lf 13892706439)) (node (lf 7583834129) (lf 1080987063388209192) (lf 7583834129) (lf 7583834129)) (node (lf 64327403610195) (lf 8265123247394833252438) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846250203) (lf 6789149491433807593480) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 105558753935376) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813353) (lf 864786790262145070) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 1004393986301149204) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 882806691430072332) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 783712100559470620) (lf 4362346513) (lf 4362346513)) (node (lf 1135012671898730652) (lf 131948912115764) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693605) (lf 1004403883919212594) (lf 7315693605) (lf 7315693605)) (node (lf 3457353) (lf 990899680093896724) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 6789203553321033809962) (lf 11208417415)) (node (lf 4094009381) (lf 864791188308672552) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 117653516222536) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 114356457824336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 8053391376) (lf 972886384317235270) (lf 12013723795)) (node (lf 1089971177395601554) (lf 783720901215895596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215052822) (lf 105014769737770) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664395965) (lf 7674674271766769500168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 1008919572671741968) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 7600923345159537033262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 990873288258060308) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 9002947933666353479692) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 8264979100320919928860) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 1135024762163740724) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 107764488331320) (lf 16040911047) (lf 16040911047)) (node (lf 3162451) (lf 882796797435887652) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2885902347) (lf 8053391395) (lf 9002857882564526833714) (lf 2885902347)) (node (lf 103365704188044) (lf 105558753935400) (lf 103365704188044) (lf 103365704188044)) (node (lf 1712209) (lf 963883575726997582) (lf 1712209) (lf 1712209)) (node (lf 16443654372) (lf 122610311331932) (lf 16443654372) (lf 16443654372))) (node (node (lf 1237139) (lf 837765192095219728) (lf 120959433277532) (lf 1237139)) (node (lf 31339638464533) (lf 837764094328520748) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 909801897895477256) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105567) (lf 107761267212296) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730837) (lf 1135026961187029008) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 8855446057362144362542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471083827036192) (lf 909817291058266148) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3359023) (lf 9002749779680795328532) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 1008892084881096732) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 8265123229802647207990) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943819) (lf 108864805265478) (lf 16040943819) (lf 16040943819)) (node (lf 3244381) (lf 7305712384087305895972) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 6936804524210208047140) (lf 286725)) (node (lf 127005875364007) (lf 9298140883638609985564) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 8043645209526441345082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930605) (lf 114362364190800) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 819750800632234030) (lf 9002902918560800620594) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 105561169854504) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412305) (lf 1135020364117213262) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 963865983540641808) (lf 9002947967751213940810) (lf 14429642899)) (node (lf 64325524299797) (lf 8043645201829859950636) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426865737) (lf 1004423672310235144) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056383) (lf 936823496532164616) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939724) (lf 1135039055815114768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 837769590141796404) (lf 33539064504349) (lf 33539064504349)) (node (lf 9445746397716005191888) (lf 1004418176631062564) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195187) (lf 6567806583544469602324) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 972885282658123812) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 94566053412904) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663051) (lf 1008911876090298432) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 134153572876383) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246853) (lf 1008926174237950042) (lf 107764488437816) (lf 10537246853)) (node (lf 7583834159) (lf 131948912214056) (lf 7583834159) (lf 7583834159)) (node (lf 102157552558725185994768402) (lf 1135024762163740756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615723) (lf 6125057697579801018376) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416458889) (lf 138546787024912) (lf 12416458889) (lf 12416458889)) (node (lf 101717107859607) (lf 94566053740588) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 936825694683004940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 738667311950757900) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 6715389547731715719196) (lf 1564827) (lf 1564827)) (node (lf 106115557187741) (lf 963875879145439284) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 945847187588923430) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 9002839851673342902292) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3187075) (lf 9002812839971183280166) (lf 1105927)) (node (lf 8633913990596238000266) (lf 102258474123304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13624713357) (lf 9298140903429819285568) (lf 13624713357) (lf 13624713357)) (node (lf 8255332403) (lf 990902975072010314) (lf 8255332403) (lf 8255332403))) (node (node (lf 5435957261) (lf 3489988624) (lf 1098986073835339836) (lf 5435957261)) (node (lf 1466419) (lf 138546787581992) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 1008923972329013334) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329366077) (lf 9002758780282980319240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 105561169854480) (lf 12550643867) (lf 12550643867)) (node (lf 35737953542185) (lf 1008901980485484590) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492374438441861204) (lf 107764958527508) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3178765) (lf 936856484028481548) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 837755296490618908) (lf 15100813469) (lf 15100813469)) (node (lf 532543) (lf 1008919572671742004) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1004411580500721714) (lf 16443547845) (lf 16443547845)) (node (lf 3260747) (lf 7748569341049868779540) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926016521) (lf 94568939094032) (lf 846770195682263082) (lf 40134926016521)) (node (lf 7315234829) (lf 1080963973643681832) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644899552838074382) (lf 138546787287112) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867061) (lf 990907373118521426) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 837764092583575568) (lf 945870284111102032) (lf 1220629)) (node (lf 31339638579221) (lf 94562832252972) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 118760074371160) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609204125884) (lf 9002839845076273135624) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86322065875085) (lf 119852807913488) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399583387) (lf 864786794020339758) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 1099000914557960212) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 864776895999770652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 131949449314356) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16108011748) (lf 1099000916973879352) (lf 16108011748) (lf 16108011748)) (node (lf 3424597) (lf 9002758795676143108132) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 7969822192339821985828) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 783720896249823272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963883583311200390) (lf 102260219117626) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314407980) (lf 115461875032146) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 1080959579020197934) (lf 9002983983354093436978) (lf 13624500363)) (node (lf 855780147877691534) (lf 117653516124200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843385361) (lf 9298122896727891165262) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880247) (lf 7305541231908302716936) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659209) (lf 1135002771930857488) (lf 9002983999846767853648) (lf 10134659209)) (node (lf 93091568025198314593337364) (lf 9298023798844391161900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034163414) (lf 666609717040283660) (lf 15034163414) (lf 15034163414)) (node (lf 1958111) (lf 6789068428839538032652) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 819740897712603164) (lf 270359) (lf 270359)) (node (lf 35738221977629) (lf 100063611633716) (lf 35738221977629) (lf 35738221977629)) (node (lf 9445746397715736690848) (lf 1004423674189283364) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391797) (lf 6936777493816350752788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 9002902910864219226148) (lf 2483200005)) (node (lf 58827831877675) (lf 837765192095219752) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 927847081992372288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 936857580520210502) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 774704900767711248) (lf 891813888537444408) (lf 1171471)) (node (lf 7583670313) (lf 1008923970718318632) (lf 7583670313) (lf 7583670313)) (node (lf 133605092909203) (lf 1135026961187029076) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255266875) (lf 6936714436824497684488) (lf 8255266875) (lf 8255266875))) (node (node (lf 828750302433935496) (lf 100063611633680) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 963864886311043116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 105012756578316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 6567806579146423091212) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826967) (lf 774704903452196892) (lf 1826967) (lf 1826967)) (node (lf 139100906021021) (lf 105561169854516) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 1098969576328912934) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 8117414150532183326740) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 936856485773312038) (lf 4765048839)) (node (lf 4094009387) (lf 5637570600) (lf 4094009387) (lf 4094009387)) (node (lf 14832771213) (lf 1135012667536113728) (lf 14832771213) (lf 14832771213)) (node (lf 16443662547) (lf 1098989367538212938) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 4832165904) (lf 9002947960054632546364) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 7084333445201925619756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 9298167939321234718810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792886373586534460) (lf 882803392626704392) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 119852807815184) (lf 12550627467) (lf 12550627467)) (node (lf 12953526455) (lf 7084369475098456277038) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 909808494965243924) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 1098986070614114316) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 1008892084880834588) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 119852807913524) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 1004418177570586674) (lf 7449927719) (lf 7449927719)) (node (lf 3457359) (lf 9002947938064399990804) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205152083120300036) (lf 783715955829489692) (lf 9002947950159027896362) (lf 9740205152083120300036)) (node (lf 103915460059301) (lf 927843783054671912) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717255) (lf 1008926169741606984) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582258228) (lf 1098993765584724050) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645083369476) (lf 94563637493776) (lf 1098992671441977424) (lf 10182981059645083369476)) (node (lf 64325524299827) (lf 94566053478444) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571222) (lf 1004403881100640264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007735) (lf 7969840191345168711688) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 138546787287056) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109995) (lf 1135002771931070510) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1004403882979688484) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 882795696850501652) (lf 3326245) (lf 3326245))) (node (node (lf 125355869642914) (lf 85767544700956) (lf 125355869642914) (lf 125355869642914)) (node (lf 1614019) (lf 864791192066850870) (lf 1614019) (lf 1614019)) (node (lf 1966310) (lf 1004411581171810364) (lf 1966310) (lf 1966310)) (node (lf 3211609) (lf 7969759141945038684196) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 7305757420083579682852) (lf 1335429)) (node (lf 22542605918217) (lf 864785690750451752) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 1008908577555513402) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211023) (lf 122610043617368) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 4832264227) (lf 7674692312553558081592) (lf 9887652990688889487364)) (node (lf 3154485289) (lf 138546787188776) (lf 3154485289) (lf 3154485289)) (node (lf 12396716473473078771728) (lf 8855446074954330406990) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1112522164304265398) (lf 6051198663690790535176) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14563860617) (lf 4832264208) (lf 9003002018643323879512) (lf 14563860617)) (node (lf 1499191) (lf 981879282807144492) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 860278797688422412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 9002677717688710758412) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 85767544438812) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 102260219002932) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 860280998456541222) (lf 876647) (lf 876647)) (node (lf 3424567) (lf 7969795161945964691476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 936838889694953508) (lf 13221568645)) (node (lf 102816082665643) (lf 95663149137960) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772278987) (lf 981890277923520576) (lf 15772278987) (lf 15772278987)) (node (lf 16175194321) (lf 1004421477447696454) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745222795) (lf 864776894657298448) (lf 9002947957855609290808) (lf 11745222795)) (node (lf 4362412049) (lf 1080983764853276712) (lf 4362412049) (lf 4362412049)) (node (lf 1089990970752647314) (lf 131949449314388) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 8117306057544056471560) (lf 16980599003) (lf 16980599003))) (node (node (lf 972878685320429704) (lf 1135009369000722448) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653868811560468630) (lf 9298167914032467279916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 738671709124853780) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 7969795157547918180364) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 8855211860285916020764) (lf 2214830097) (lf 2214830097)) (node (lf 139100905906333) (lf 117653516124212) (lf 139100905906333) (lf 139100905906333)) (node (lf 8929278100447367282850) (lf 107763548807210) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 936856484565352468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 7969930279830390702118) (lf 13355786375)) (node (lf 59926403964965) (lf 8053489704) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960239353996) (lf 1080977167783411784) (lf 120960239353996) (lf 120960239353996)) (node (lf 16846315731) (lf 1004421478118785104) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 119852807553040) (lf 1098981670956924988) (lf 10403094675)) (node (lf 133602945163411) (lf 8043564137036567134252) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 9298240000213807661152) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224719069) (lf 882806691161636872) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 138546787188752) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 8855274920576303972398) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 1004418175557320724) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211543) (lf 7969930265536739541004) (lf 3211543) (lf 3211543))) (node (node (lf 1351843) (lf 7084387479601361141788) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 138546787287092) (lf 1581121) (lf 1581121)) (node (lf 2023655) (lf 1099000916571226162) (lf 2023655) (lf 2023655)) (node (lf 3244369) (lf 6272640672762163413028) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2885787659) (lf 4496719912) (lf 828760195219259442) (lf 2885787659)) (node (lf 103365704237220) (lf 1080966172666970152) (lf 103365704237220) (lf 103365704237220)) (node (lf 8781650092566125297806) (lf 123153356161096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554908754148) (lf 1098997064119607384) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 1135001672419213328) (lf 990910678431400024) (lf 85771907383428)) (node (lf 33538930286629) (lf 8264961094718503436332) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 122608700948488) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105595) (lf 936856483760046088) (lf 2105595) (lf 2105595))) (node (node (lf 121508719763613) (lf 117655797940240) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029098) (lf 8265105211006091182126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106389051217826615441096736) (lf 122608701177892) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3162411) (lf 7969732111551181389844) (lf 3162411) (lf 3162411))) (node (node (lf 30239724216359) (lf 1134992876326420508) (lf 30239724216359) (lf 30239724216359)) (node (lf 125357547602052) (lf 1008906378532257846) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 1004421476776607804) (lf 7315742795) (lf 7315742795)) (node (lf 3490139) (lf 6789203550022498926628) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 9002857874867945439268) (lf 1335443)) (node (lf 3825541157) (lf 963864884028997672) (lf 3825541157) (lf 3825541157)) (node (lf 1477229061658452038) (lf 1135009369001230394) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16175194347) (lf 13154902124) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049483) (lf 123156241842228) (lf 936856486981271608) (lf 95118293049483)) (node (lf 4362461225) (lf 113257751363624) (lf 4362461225) (lf 4362461225)) (node (lf 16175079633) (lf 981902372551442516) (lf 16175079633) (lf 16175079633)) (node (lf 113643749955258445950812216) (lf 882786899952041992) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14563942549) (lf 119852807651344) (lf 14563942549) (lf 14563942549)) (node (lf 93696104730989123407757334) (lf 8265069181109560524844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 107764958461964) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 6936714439023520940044) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 85769960357916) (lf 1564833) (lf 1564833)) (node (lf 68723570745373) (lf 1135009369000722484) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 107764958674982) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 882806691966943252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 972867686713983012) (lf 11074183301)) (node (lf 129205167038635) (lf 1080959575597105192) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027415749) (lf 1135012667535818816) (lf 14027415749) (lf 14027415749)) (node (lf 7986913395) (lf 936859779543466058) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 1080949679992307728) (lf 891820490975920188) (lf 13892968591)) (node (lf 11215908652483279650832) (lf 123153356161064) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 48933972369429) (lf 8855419057754612645974) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846119099) (lf 882796795556839432) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 963875879145439248) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136309) (lf 95662343880750) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 1004396185324437524) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 7674674273965792755724) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 7084333436405832597532) (lf 6509830161) (lf 6509830161)) (node (lf 9298023808194401632412) (lf 8053653556) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852564517) (lf 1004406082942500914) (lf 7852564517) (lf 7852564517)) (node (lf 3490121) (lf 1098986071150985236) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 801734199408476202) (lf 13355901063)) (node (lf 3020201997) (lf 100060390408232) (lf 3020201997) (lf 3020201997)) (node (lf 44535523139655) (lf 119852807913544) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 122609506025552) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 138546786926608) (lf 108864805371974) (lf 14161207443)) (node (lf 1089973376418857106) (lf 9297942734051098345516) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441748167) (lf 105015306608690) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975708) (lf 7748461248061741924360) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 1080977167783411728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550600218) (lf 864786791604420654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 1004423673115541524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359007) (lf 972854492574449676) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 837755300651417628) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 1008926169741606964) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 122608701341752) (lf 16040911015) (lf 16040911015)) (node (lf 3195219) (lf 7674593222366639472676) (lf 3195219) (lf 3195219)))) (node (node (node (lf 5033517067) (lf 10939727912) (lf 891820490304831538) (lf 5033517067)) (node (lf 1433647) (lf 963875879145439272) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 981897974504915022) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908754148) (lf 1098999263142862940) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237127) (lf 864786790262095888) (lf 1098999268511744092) (lf 1237127)) (node (lf 64325255864357) (lf 8264979109117012951084) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769431) (lf 936823495659749384) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105535) (lf 1098986070345678856) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 1080987063388209168) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 1008901982096457774) (lf 1548349) (lf 1548349)) (node (lf 123709890961617) (lf 1004413778584485924) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 6567788569145960087572) (lf 3211569) (lf 3211569))) (node (node (lf 88858040197222780681601030) (lf 1080949679992766492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1008906380142968886) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 122608835657798) (lf 16040943787) (lf 16040943787)) (node (lf 3277149) (lf 7674647265562168016932) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 882806693040685092) (lf 90119)) (node (lf 819750800901554310) (lf 1008892086491807772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023109831) (lf 8265006138411358617658) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 114362363404368) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 837765199141748782) (lf 9002920932959310135346) (lf 11476787339)) (node (lf 96218744414351) (lf 1135012667535654952) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 8043744299713359953998) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 1008901980485435408) (lf 8117513262709334491216) (lf 12282159239)) (node (lf 64324987297813) (lf 8265006130714777223212) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769417) (lf 74774039224328) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023663) (lf 9002947931467330224136) (lf 2023663) (lf 2023663))) (node (node (lf 8117414155484147122316) (lf 774704900767809564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 864791188308672564) (lf 68723570860085) (lf 68723570860085)) (node (lf 8302034753247350751392) (lf 972867685841567780) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309875) (lf 765693307761541140) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 107763146260516) (lf 2483101701)) (node (lf 1400875) (lf 1135001672419213352) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1080969471201968192) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 134155385471092) (lf 16040943791) (lf 16040943791))) (node (node (lf 11610988677) (lf 1080987066810892384) (lf 1098986073566904376) (lf 11610988677)) (node (lf 7583686673) (lf 8053751848) (lf 7583686673) (lf 7583686673)) (node (lf 102158438020455122562727954) (lf 1008926169741606996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 6272631650169745866760) (lf 8389615707) (lf 8389615707))) (node (node (lf 14563942537) (lf 864791188308672528) (lf 14563942537) (lf 14563942537)) (node (lf 135802102669479) (lf 1135001672419541036) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1004421473555382284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 9002749775282748817420) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 7084324429206577840156) (lf 1826971) (lf 1826971)) (node (lf 139101174472891) (lf 981890277923356724) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 1004423674323501094) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 882808890990231572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 6936804525309719674918) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 105557411659816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832722061) (lf 1008911877701107776) (lf 14832722061) (lf 14832722061)) (node (lf 7718199347) (lf 1004423676739420234) (lf 7718199347) (lf 7718199347))) (node (node (lf 5435957257) (lf 100059182333968) (lf 7969885255928744820796) (lf 5435957257)) (node (lf 32439284441139) (lf 783720896652492844) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 9298167937122211463254) (lf 51133264076821) (lf 51133264076821)) (node (lf 68726792364093) (lf 6789167505832317108232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1135012667535654928) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023605) (lf 1080959575597154350) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839366271999406669852) (lf 107762072412180) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3244301) (lf 945863683283238924) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 864776894657495068) (lf 1581217) (lf 1581217)) (node (lf 516155) (lf 113257751363636) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 1004413779524010034) (lf 16443547813) (lf 16443547813)) (node (lf 3342667) (lf 7969930269934786052116) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061023700435124228) (lf 95668450738192) (lf 936856486041747498) (lf 9740061023700435124228)) (node (lf 59927477723173) (lf 100063611633704) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300615) (lf 981902372551442504) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528306044981) (lf 1004423677276291154) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139004465171) (lf 864785690750451728) (lf 972891881875374160) (lf 29139004465171)) (node (lf 64325255864371) (lf 94563637559340) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 120959097626716) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056891) (lf 882808890184925192) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 123151745450000) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393259) (lf 9298023799943902789678) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 860278799299035172) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 6567779561946705330196) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 8265006121918684200988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 138546787582004) (lf 581699) (lf 581699)) (node (lf 16108011748) (lf 107764958855228) (lf 16108011748) (lf 16108011748)) (node (lf 3424599) (lf 6567806592340562624548) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 828752498637864996) (lf 1106053)) (node (lf 8486322024707295297670) (lf 94561490010152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 1008908577555415098) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788191944845590572) (lf 122609640964178) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 95668451344430) (lf 9003001997752602951730) (lf 1155085)) (node (lf 1071961176664260774) (lf 123151745351720) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192721) (lf 8265123242996786741326) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 7674476113383164837896) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376981) (lf 100059182432272) (lf 990906274479308880) (lf 12416376981)) (node (lf 93091568007182266614972436) (lf 927836086473392172) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 1004384090159480844) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 6936642381429482881036) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 837755296490520604) (lf 778273) (lf 778273)) (node (lf 68723839311925) (lf 1135007169977434164) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 122606553235492) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 882803393432010772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 7674755351953225105444) (lf 9463472261)) (node (lf 90068884532267570048622626) (lf 864786790262095912) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12175328519691862294538) (lf 8265069192104676802624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 1004417079401119814) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 783712100156669968) (lf 9002902921859335503928) (lf 3154255887)) (node (lf 4362444817) (lf 1080981565829988392) (lf 4362444817) (lf 4362444817)) (node (lf 1089990970954113218) (lf 1080987063388209236) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255135803) (lf 882795696045195272) (lf 8255135803) (lf 8255135803))) (node (node (lf 972865490509791368) (lf 864793387331960848) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925158) (lf 8265123224305089069100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 76973062479884) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 882798994848563212) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 7895981168451274506268) (lf 1564815) (lf 1564815)) (node (lf 106115557073053) (lf 1135012667535654964) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 846758101054357524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 945863685028069414) (lf 9597689991)) (node (lf 3020251149) (lf 117653515960360) (lf 3020251149) (lf 3020251149)) (node (lf 14832672909) (lf 113255335444552) (lf 14832672909) (lf 14832672909)) (node (lf 16443662515) (lf 1099000918181838922) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 113254932480016) (lf 8117540273311982485564) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 783720897994670124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1080983765390327898) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 7969795155348894924808) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 123151745351696) (lf 14698111115) (lf 14698111115)) (node (lf 12886417590) (lf 8264961095818015064110) (lf 12886417590) (lf 12886417590)) (node (lf 139103322218715) (lf 1004413777510744084) (lf 139103322218715) (lf 139103322218715)) (node (lf 3457297) (lf 7674737324360576057356) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 85769960456220) (lf 319523) (lf 319523)) (node (lf 1564859) (lf 123151745450036) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 1004421476105519154) (lf 7986798631) (lf 7986798631)) (node (lf 3490127) (lf 9002983966861419020308) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9195012228) (lf 94568939094056) (lf 972870985248866346) (lf 9195012228)) (node (lf 95119232770189) (lf 102260219002920) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 119854821228616) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434528969722038816768052) (lf 1099000918718709842) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 1008900880973791248) (lf 972892981387001938) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 1135001672419278892) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 1004406080123928584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007727) (lf 846751503984590856) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 981902372551442448) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260109979) (lf 9298086850338686091310) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 1004406082002976804) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 7305649324896429572116) (lf 3162407) (lf 3162407))) (node (node (lf 125355399856260) (lf 981870486714122268) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630403) (lf 100061195862070) (lf 1630403) (lf 1630403)) (node (lf 1966308) (lf 1004413780195098684) (lf 1966308) (lf 1966308)) (node (lf 3359067) (lf 8117333094534983532580) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 7674692301558441803812) (lf 1138823)) (node (lf 3825541159) (lf 94562832187432) (lf 3825541159) (lf 3825541159)) (node (lf 44535120453641) (lf 1080966172667183162) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584210991) (lf 120959433957468) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605194) (lf 4832387124) (lf 7969840217733447778360) (lf 9887652997286160605194)) (node (lf 4362461229) (lf 963883575726948392) (lf 4362461229) (lf 4362461229)) (node (lf 15101206735) (lf 1008919574282502222) (lf 15101206735) (lf 15101206735)) (node (lf 66528305946681) (lf 6567707497755597504520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139159) (lf 113254932578320) (lf 1098999263142969436) (lf 14564139159)) (node (lf 31339772796967) (lf 1008900880974020652) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 860285394758287372) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067569) (lf 6272631652368769122316) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 963856087935942684) (lf 1319067) (lf 1319067)) (node (lf 33538661785629) (lf 963872580610506804) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 860285396503117862) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 801722104780570644) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 9002947946860493013028) (lf 10000375941)) (node (lf 96218878664843) (lf 963865983540641832) (lf 96218878664843) (lf 96218878664843)) (node (lf 15772377291) (lf 1008911876090396736) (lf 15772377291) (lf 15772377291)) (node (lf 17248952529) (lf 1004423676470984774) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892706443) (lf 85766739034128) (lf 972878681830260792) (lf 13892706443)) (node (lf 7583834153) (lf 119854821228584) (lf 7583834153) (lf 7583834153)) (node (lf 8929206034056095482002) (lf 1135039055815114836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 738665112927502344) (lf 16980598971) (lf 16980598971))) (node (node (lf 972878685320413320) (lf 105557948629008) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1515577) (lf 819750793317351470) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1004392886789505044) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 801717706734059532) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 774704905868115996) (lf 4362346525) (lf 4362346525)) (node (lf 864795044787617948) (lf 119852807815220) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876069) (lf 1004413778987139114) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 945863683820109844) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 9002947947960004640806) (lf 11208351879)) (node (lf 59927477723179) (lf 138546787024936) (lf 59927477723179) (lf 59927477723179)) (node (lf 120959836651660) (lf 113257751363656) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846315699) (lf 990906273606893648) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 123151745089552) (lf 936857587298205766) (lf 12013707411)) (node (lf 837769598262853778) (lf 8264925065921484406828) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 1135030259722158176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224719037) (lf 7305739390291907379208) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537319477269) (lf 113255335444496) (lf 33537319477269) (lf 33537319477269)) (node (lf 94902964506261946789871642) (lf 9297996778346138517550) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980386013) (lf 972858889748545556) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 8117504218126684389388) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 837755297430192156) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 1008923970718318644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892551) (lf 1004406083345154104) (lf 1892551) (lf 1892551)) (node (lf 3293521) (lf 6567788577942053109796) (lf 3293521) (lf 3293521)))) (node (node (node (lf 5033271307) (lf 100059182333987) (lf 9002839868166017318962) (lf 5033271307)) (node (lf 95119165653132) (lf 102262634922024) (lf 95119165653132) (lf 95119165653132)) (node (lf 8781650092566125265038) (lf 1135030259721961544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554908754148) (lf 1099000919121363032) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5838921751) (lf 95661001654288) (lf 118760410021976) (lf 5838921751)) (node (lf 33538930286613) (lf 819749698234925100) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106603593) (lf 891787499385962504) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105591) (lf 945863683014803464) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 1008926169741606928) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 963865985822670894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 891802892548751396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195179) (lf 8117306064141126238228) (lf 3195179) (lf 3195179))) (node (node (lf 30239321546759) (lf 963856087936303132) (lf 30239321546759) (lf 30239321546759)) (node (lf 1630279) (lf 1080963973643927606) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1099000917242314812) (lf 7315742763) (lf 7315742763)) (node (lf 3539291) (lf 6936777502612443775012) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 891820489365307428) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 981879282806915112) (lf 2751766537) (lf 2751766537)) (node (lf 1477229061188665352) (lf 927847081589669952) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175194343) (lf 13154222175) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 123156241842248) (lf 945863686236028984) (lf 10537246859)) (node (lf 3154452497) (lf 117653516222504) (lf 3154452497) (lf 3154452497)) (node (lf 1728595) (lf 1008923970718318676) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466033208) (lf 7674512142180183867400) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416360585) (lf 123151745187856) (lf 12416360585) (lf 12416360585)) (node (lf 101717107957927) (lf 981879282807242796) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 107761535541260) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 882795696313630732) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 1134992876326158364) (lf 1826977) (lf 1826977)) (node (lf 95509714830349899919687724) (lf 105557948629044) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1925349) (lf 107763280371750) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 7453313349478921994260) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 9002983975657512042532) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 95665565057064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832771275) (lf 8265105220901695832128) (lf 14832771275) (lf 14832771275)) (node (lf 7852679251) (lf 945866978798223434) (lf 7852679251) (lf 7852679251))) (node (node (lf 927837190347636870) (lf 1134992876326060048) (lf 936856487249707068) (lf 927837190347636870)) (node (lf 11216124835161132335144) (lf 1135030259721961512) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 64327672045651) (lf 981902374564741206) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298289549712696230074) (lf 7674593206973476683784) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 981890277923356688) (lf 6107389979) (lf 6107389979)) (node (lf 35737953558569) (lf 927837185984856110) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 1004400583371014164) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211529) (lf 7969822179145682452492) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 8855220867485170778140) (lf 6510092321) (lf 6510092321)) (node (lf 1135011022429847708) (lf 138546787188788) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 2007269) (lf 107764958773298) (lf 2007269) (lf 2007269)) (node (lf 3162443) (lf 9002902902068126203924) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 9002812842170206535722) (lf 13356032135)) (node (lf 7315234853) (lf 927841584031383592) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806791) (lf 123151745450056) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528306159669) (lf 1098992666073096272) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013756563) (lf 783720896249823248) (lf 1098987173883838534) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 819749693805723692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 105015709261880) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975676) (lf 7969822176946659196936) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280076) (lf 113257751363600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648939) (lf 7896071250339426730030) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 81371108990996) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 9002983962463372509196) (lf 3490079) (lf 3490079))) (node (node (lf 29140078370853) (lf 9297996768450533867548) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 1135026961187029044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1004411580903374904) (lf 16577781959) (lf 16577781959)) (node (lf 3227987) (lf 7969741127546529169444) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9597722763) (lf 8053612584) (lf 936856486578618418) (lf 9597722763)) (node (lf 3154468903) (lf 981890277923356712) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 1008919572671791182) (lf 62127843434569) (lf 62127843434569)) (node (lf 16913440996) (lf 1099000919389798492) (lf 16913440996) (lf 16913440996))) (node (node (lf 1499287) (lf 95662343831568) (lf 134153572876396) (lf 1499287)) (node (lf 64325255864341) (lf 864785691287486508) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882121) (lf 1004417075240370184) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056439) (lf 7674755336560062316552) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 123153356161040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026805) (lf 9298167915131978907694) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474265) (lf 936838888822538276) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244337) (lf 6936723450620822208532) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120685952419553314) (lf 85769960718364) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98530627489893313900199942) (lf 864793387868880954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 111063829307466) (lf 16846250187) (lf 16846250187)) (node (lf 3293533) (lf 7969795170742057713700) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 7305739405685070168100) (lf 155655)) (node (lf 1035927981531652258) (lf 9298167905236374257692) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211393151111) (lf 864793391090106426) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630956) (lf 122609506746448) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 864786796906020910) (lf 7969930286427460468786) (lf 11476885643)) (node (lf 131403384971431) (lf 113254932742184) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 8265105228598277226574) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 6789032397843495747592) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 1080959575597105168) (lf 9002956978249003581520) (lf 14429642887)) (node (lf 93089501971846011145191444) (lf 8855301941074556616748) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210438565960) (lf 1098953083654496264) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023647) (lf 9002983960264349253640) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615890572) (lf 783712100156768284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 963870381587218484) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191840) (lf 1004421475165995044) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326259) (lf 9002776801278559600660) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1098986072224727076) (lf 1409392645)) (node (lf 32438747504683) (lf 95661001654312) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328519692063694914) (lf 105561169920064) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611119757) (lf 1135030262339436640) (lf 7969885253729721565240) (lf 11611119757)) (node (lf 4362444841) (lf 138546787287080) (lf 4362444841) (lf 4362444841)) (node (lf 102158438020456222074355730) (lf 1080983764853276756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 6567779555349635563528) (lf 8389615675) (lf 8389615675))) (node (node (lf 14564139169) (lf 100061195714576) (lf 14564139169) (lf 14564139169)) (node (lf 100617327796375) (lf 8043744281021662281772) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 990868890211549196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050865) (lf 882796795825274892) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 774704902646890524) (lf 1237135) (lf 1237135)) (node (lf 103916399599773) (lf 1008911876090232884) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 105014501408806) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 7453331363877431509012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 882806693174902822) (lf 4764803079)) (node (lf 1417261) (lf 4832264232) (lf 1417261) (lf 1417261)) (node (lf 14832771269) (lf 9298167925027583557696) (lf 14832771269) (lf 14832771269)) (node (lf 16577896691) (lf 111057922941002) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907356971112272592904) (lf 102258474024976) (lf 7969930291925018607676) (lf 82209907356971112272592904)) (node (lf 32439150206995) (lf 6715398563727063498796) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327403610133) (lf 8855446081551400173658) (lf 64327403610133) (lf 64327403610133)) (node (lf 114852675792889672658288700) (lf 765686710691774472) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 113254932742160) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 95665565106222) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492374438441861148) (lf 122608701046804) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3260685) (lf 972885281047511052) (lf 3260685) (lf 3260685))) (node (node (lf 1843361) (lf 85766739230748) (lf 1843361) (lf 1843361)) (node (lf 516151) (lf 1135020364117164084) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 936846585403932722) (lf 15369543845) (lf 15369543845)) (node (lf 3359055) (lf 8117504222524730900500) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605864921497911300) (lf 3489947664) (lf 972885283060777002) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 864793387331960872) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 1008923970718318664) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528305913909) (lf 115455969452114) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004465157) (lf 94562832187408) (lf 990906280384888912) (lf 29139004465157)) (node (lf 33538661834789) (lf 981879282806980652) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 1004384089891045384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056887) (lf 7453331357280361742344) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 131948912214032) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393243) (lf 95663149350958) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 1004393987374891044) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 6789140490831622602772) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044026257412) (lf 864776898415689756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 864791188845625398) (lf 614467) (lf 614467)) (node (lf 16108011748) (lf 107764756766780) (lf 16108011748) (lf 16108011748)) (node (lf 3473751) (lf 6936741473815424745508) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 9002839860469435924516) (lf 1138821)) (node (lf 2751782949) (lf 819749693805658152) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 102262635036730) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314358828) (lf 118760410701912) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559947) (lf 1135002774548742190) (lf 1098976173398786098) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 131948912115752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771784) (lf 981897976518230094) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577781943) (lf 7969624018563054534664) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860629) (lf 102258474123280) (lf 9003002014245277368400) (lf 14563860629)) (node (lf 93091568025196665124454420) (lf 94563637723180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133398278219) (lf 738667311078342668) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 7674512144379207122956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 864776894657396764) (lf 221207) (lf 221207)) (node (lf 35738221912093) (lf 864793387331960884) (lf 35738221912093) (lf 35738221912093)) (node (lf 876645) (lf 1098968476817285156) (lf 876645) (lf 876645)) (node (lf 3506485) (lf 7305712375291212873748) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3309941) (lf 7969930278730879074340) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 95662343831592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 9298086860234290741312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969261) (lf 1004418178912763974) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301739535) (lf 85765396856848) (lf 7969903268128231079992) (lf 5301739535)) (node (lf 7583834157) (lf 117655797940264) (lf 7583834157) (lf 7583834157)) (node (lf 981902380672499858) (lf 123153356161108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599027) (lf 7674584199774221926408) (lf 16980599027) (lf 16980599027))) (node (node (lf 972878685320429716) (lf 102260219002896) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925142) (lf 9298140892434703007788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 1098955282677751820) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248952513) (lf 765688909715030028) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 8043555121041219354652) (lf 1826959) (lf 1826959)) (node (lf 139101174472877) (lf 113254932742196) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990851) (lf 1004403883382341674) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 9002857866071852417044) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 1098986072358944806) (lf 10134560903)) (node (lf 7315234859) (lf 123151745187880) (lf 7315234859) (lf 7315234859)) (node (lf 120960239354052) (lf 981897974504865864) (lf 120960239354052) (lf 120960239354052)) (node (lf 16577880275) (lf 945870277333106768) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 5637472272) (lf 972880880853516348) (lf 5570453523)) (node (lf 102816619585683) (lf 7600842279266732589100) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 9298239996915272777818) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245757) (lf 9002812823478508863496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 131948912115728) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 9297978763947629002798) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 936830092729516052) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 7674755338759085572108) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 1134992876326256668) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 131948912214068) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004423675128807474) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 9003001981259928535060) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 95668450738216) (lf 6936804531906789441586) (lf 1138699)) (node (lf 103915460059277) (lf 963872580610506792) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297862) (lf 1135026961187029064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676543674628493180980) (lf 990910671653404760) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312403) (lf 1080958476085461008) (lf 990907379896516690) (lf 10537312403)) (node (lf 64324987412517) (lf 7084369473998944649260) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 107764958429192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974943) (lf 9002857859474782650376) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 1008923970718318608) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260044443) (lf 1008901980485746734) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843297) (lf 107764958658596) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7674584206371291693076) (lf 3211559) (lf 3211559))) (node (node (lf 1026915284114751620) (lf 1008892084880998428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 1008906378532159542) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1004417078730031164) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 765702103854563364) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 7969840206738331500580) (lf 1204359)) (node (lf 2751782921) (lf 927836086473162792) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964745) (lf 1135009369000935482) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927727) (lf 120959433171036) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 117653515960355) (lf 9002857885863061717048) (lf 9887652997285959254020)) (node (lf 3154485265) (lf 1008919572671741992) (lf 3154485265) (lf 3154485265)) (node (lf 16174948559) (lf 9298167932724164952142) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259515480) (lf 6789068426640514777096) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10805747849) (lf 5637570576) (lf 10805747849) (lf 10805747849)) (node (lf 30239992635415) (lf 94566053642284) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1004403881369075724) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 6567779557548658819084) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 1008892084880736284) (lf 1319063) (lf 1319063)) (node (lf 68723570810925) (lf 1008908577555300404) (lf 68723570810925) (lf 68723570810925)) (node (lf 942187) (lf 860288695038050342) (lf 942187) (lf 942187)) (node (lf 3391803) (lf 9002812830075578630164) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 8117513238520078680100) (lf 11074117765)) (node (lf 129204361732267) (lf 981880382318559272) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1080969471202066496) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541456) (lf 1098987168514957382) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222791) (lf 85767544340496) (lf 9002983986652628320312) (lf 11745222791)) (node (lf 7583637521) (lf 1135026961187029032) (lf 7583637521) (lf 7583637521)) (node (lf 51133264076883) (lf 138546787582036) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315739) (lf 9002749773083725561864) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 927847081589604368) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 837765192095268910) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 860278798225293332) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 9002812825677532119052) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 9297933718055750565916) (lf 6509830173) (lf 6509830173)) (node (lf 1135012671898730668) (lf 123151745351732) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852630117) (lf 1004423674591936554) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 972885281584381972) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 9002983976757023670310) (lf 13355835527)) (node (lf 59926403964941) (lf 837769590141796392) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960239304844) (lf 1135020364117164104) (lf 120960239304844) (lf 120960239304844)) (node (lf 16309182643) (lf 1004423677142073424) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 131948911853584) (lf 945864786552963142) (lf 14161191059)) (node (lf 1089973376620322978) (lf 8855220876281263800364) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215151126) (lf 105013293342740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224522429) (lf 7453313342881852227592) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537050976269) (lf 981897974504865808) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 864786790799114286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 1004421474092253204) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 936825695555420172) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 837755298235498524) (lf 1400995) (lf 1400995)) (node (lf 106115557171361) (lf 117655797940276) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892519) (lf 107764958822456) (lf 1892519) (lf 1892519)) (node (lf 3342673) (lf 6789149506826970382372) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2885804043) (lf 100060054863912) (lf 7674692309255023198258) (lf 2885804043)) (node (lf 103365704237196) (lf 105557948629032) (lf 103365704237196) (lf 103365704237196)) (node (lf 8781650092016033906830) (lf 138546787582024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913441010) (lf 120953527591004) (lf 16913441010) (lf 16913441010))) (node (node (lf 10256777044238822162438) (lf 819750793317302288) (lf 1098997069488488536) (lf 10256777044238822162438)) (node (lf 64325524332597) (lf 7084387488397454164012) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882133) (lf 1004411577682149384) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105583) (lf 972885280779075592) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 119854821228560) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150619963546) (lf 8265123225404600696878) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 1004411579561197604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309867) (lf 738671709997269012) (lf 3309867) (lf 3309867))) (node (node (lf 56628540153895) (lf 981870486714220572) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834058006599) (lf 1135007169977679926) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 108864806051910) (lf 7181262891) (lf 7181262891)) (node (lf 3178845) (lf 882803394505752612) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 936856485639094308) (lf 1089541)) (node (lf 31338833158153) (lf 1008900880973791272) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460473106039095304) (lf 105558754000960) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194319) (lf 14966882412) (lf 16175194319) (lf 16175194319))) (node (node (lf 11610988683) (lf 119857706909780) (lf 972885284000301112) (lf 11610988683)) (node (lf 7583686697) (lf 119852807913512) (lf 7583686697) (lf 7583686697)) (node (lf 50033618231379) (lf 1080981565829988436) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259286072) (lf 8117233999950018412552) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14563844233) (lf 131948911951888) (lf 14563844233) (lf 14563844233)) (node (lf 101717107957911) (lf 1008900880974118956) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 122608700981260) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034753) (lf 7674584201973245181964) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 6420241642551826022428) (lf 1269911) (lf 1269911)) (node (lf 95509714816837451367415836) (lf 927847081589604404) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990885) (lf 122608701194278) (lf 1990885) (lf 1990885)) (node (lf 3277117) (lf 7674674278363839266836) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 9003001990056021557284) (lf 13221798021)) (node (lf 8633913991695816810658) (lf 1135002771930857512) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027415693) (lf 963875881427320896) (lf 14027415693) (lf 14027415693)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140957193) (lf 94560953106448) (lf 972885284268736572) (lf 1140957193)) (node (lf 11216124825265393434640) (lf 131949449314344) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51132995624981) (lf 9298140915524447191126) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 7969741112153366380552) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1008911876090232848) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023607) (lf 95663149187118) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 1004403881905946644) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 828739304498331660) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 9297942725255005323292) (lf 1319069) (lf 1319069)) (node (lf 1135012671898615964) (lf 113255335444532) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1876165) (lf 107764085678130) (lf 1876165) (lf 1876165)) (node (lf 3195211) (lf 7674755343157132083220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7305658333200028598407) (lf 95668450910254) (lf 882806693443338282) (lf 7305658333200028598407)) (node (lf 4094009357) (lf 100061195714600) (lf 4094009357) (lf 4094009357)) (node (lf 100949364644900102929465358) (lf 131948912214088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329415253) (lf 1099000918584492112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161240211) (lf 94561490010128) (lf 936859786321461322) (lf 14161240211)) (node (lf 33538930286643) (lf 837764092583641132) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748119) (lf 13154902111) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606779068) (lf 8117396129536604045320) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663780156267462668) (lf 1135020364117164048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 8265006131814288850990) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 122605479493652) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 1098955282677858316) (lf 3522847) (lf 3522847))) (node (node (lf 88253503491431971867082756) (lf 864776895194464284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595545760) (lf 123153356161076) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 1004418177973239864) (lf 16577781927) (lf 16577781927)) (node (lf 3277139) (lf 8117315080136474017828) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10403029131) (lf 783720904101576748) (lf 972885283597647922) (lf 10403029131)) (node (lf 25841409253391) (lf 1008911876090232872) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523123217) (lf 1080977167783460942) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023543) (lf 134148204101727) (lf 2023543) (lf 2023543))) (node (node (lf 1761431) (lf 927837185984806928) (lf 7969930297422576746566) (lf 1761431)) (node (lf 33538661720085) (lf 864785692092792876) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332425) (lf 972852292678778888) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056431) (lf 7969930263337716285448) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1135030259721961488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026781) (lf 1080959576134516782) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474209) (lf 1004417077119418404) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326257) (lf 882796796362145812) (lf 3326257) (lf 3326257))) (node (node (lf 88859811084653856798556166) (lf 1134992876326518812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 7600923351756606799930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 111063828521034) (lf 16846250155) (lf 16846250155)) (node (lf 3342685) (lf 801730900873592868) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p28512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11d2196c3cf06590cc61e7833086670f3c19944ad87e212b21bcc3cd06f10dce1e6837286e30f341b8420b83aa082a103c1d5040d08360ea820c8487075c12142d583b20b5216cc1d905b112d61f884b4895f0fc4257420583aa0812207c3ed081d13be2b584ee89db15ac27644eb8ad613aa195c3cf06550cbe1e7832ea2570f3489542dd83b20b7216bc1d905ad0b6e0ec82da848b075c122441187da1042206c3ed081910261f6840888170fb420544b387e212ca273c56b09cd13a62b584e887bb0f2c1ee43df87960f7a1edc3cb07b5161e2b38586a25b187c896452b8ad214aa293c5690a4d14962b485248a5315a429445858ace16122c1c5670b0516262b38588a44b0fb491251f587e247d28efc1d723bd48d62e291b2a3a3074c8e851c1838247028aec56b22b9061e0ec8186a2c70f3c8b1460f83aa183a919c5bd0ce948c62de922f8bca48b62d38674a4570a745a347e9901a1fa23c9c83b0f25413e0a1817c9eff3dfc8275229838a0f82913c751105d489602e85e10821488e05b80b3003948862af87250ae9487e15482ab1281413682684b9098e3ed2826d0ed09823eda258c3f109613dfe82684c11efd487626090eea4371c74280853d240e06dc90cc80f02b61d663d68758a42f04f4356849f0a21485635a83728af3157c2bc52138a0213dc55543f380660fca908c56b0ace142a907c5d70bd1186e30e861b0b6548361e780fd0655482e34b9209900e20e641d8838a40f157c0db853d0ae9472e2e391caa40b3eec87b84bb21e1480e37a86fd0db512c632b84b0a4031c9c36e44b181c212c28ffc3ef0c0216ca1bac3cd06e947f60ca819f025547ee06b84b2a3f347cc8fbc051041547d62b4856b095947ce2ef85db0e1d47c611983728597074416551ef837e04aa8f6c3f101ae12c28c9c727232547ae1f884b08e7f200439f51e981fa0cc28f3c3ed0baa10328f2c1d50bae081a1bbc3cd06ed478e1e686b506ed47860a18182a3bf18040458242a3bb1c4c33186c685230f4414851db851a18a431285b287c71cc41f151d98186031474351d78e2a1b1a8eac0ff09d507be0e9827103dd474e0ca819f026547462e3803f03d9473e066802b060a13048af874f8e9e03aa3a8c8010ea107a601b81e883df00dc0f751cd8db219da8e5c03f226d47262d285a70d7944be2f0912ea38f03a40ad51c58a0215d28e1c73103920f828e0c3b10e560f828dfc71907a946f62af8721091a15da8c4c5b7004a46223efc5b70fbd46ee3b98760a373170481251b787da15b42b584108b171cc42c551b580f608ba3c0c8430f0146ce0e9803b03d946c614f82b511f5162e2b381c90b1546be8d785bb0b7243f28d7d0250b6e409a7ecc21d042e3f6209ad0e90b6e43aa098c131032e04d28d6c0e109690c661e38318a357170489b51a9863a44ba169c01d01f60b4c19751a7806e44da8d2c01d027e06c23bcc8550ef1468e40291a190961d528cfc0ff026508260ea8208a25f0754897519d87960f8a239c56d017611ca8cdc7a9101720344055199875e1b728cbc03501a200728cac6ad027a0d628c9c61b0e1d46462b483cd0d761c3a0c3c65701c20b620c2c185032a061a200c5cf009610028c7c1e300ce1cf63b188450e7946363108636a31716fc84f51898396461e180826503cd461601a817501e5460e35a870ea3031c9c36d517f83c645f6305917b903e1d928bcc6b30db545de360860ca2eb00840608092a2e71b04264866ea2e3072c014826703cd45be2f98608a2db06fc097516b8152058c0b781b0903f20cc40f516982e202a28b3c30122cb1b0c33747398e7220b433751638d22042419747bd8f7a210c3b04117822e042c0d8516189820334076515f8b760c140f3515d8d220424275474f8ece209c3a7515b8f7a210c3a1515982b202628abc49722ab187c31b51538332065c1488705066145463108290a29f1a7c3c88855106945362e081eaa297020405451498ace162a307c5d706460164105460b8c1e163c3055147821a06c2371c5f30c19034606980d1036111ce3158472851f0f4414744778ada18ac23b46e18dc21bcc371512383b2448a8a2c56d08e51ed640087b48f5f210c3de47358e6a1eba3b9c8430ee5000e00180010bea08ba3efc6c30c191ec607f81b08f071ce43ef47378e6e1ec23b7c76f108a1e0a8a1c60d22831ef4421881aa27f21143b7513d8b7a16fc813428b87a20a2a89dc76f108a1dd23b6c8430ed944e61f583f2a26f074c0f7513581ae03ca3a6c80910521d32899c103020e007207dc1050202007207cc0fb01f200721f0c3cb07c144c635981450a4d44be02e820aa25b15a424b843108e544ae1d181c107c119f606a82d88cef19f42cf867697d72fac1a28337068629925f5d12b17d60ce4541512b86760d1c52c4f2f84ba096c1248f2ea25340ec1318f20a24f41041318f24a24b25a44b284fb12c1448e06a864d05b144860df80fd0265078e0e581e2a23f07542d382d10419447688f911d2242406c1709078a23f447c17b82df05e64002890c2e505f63fd288ed11d223f447c17583011fe5447e80782e720e94476801906f05de425a88dd11b0a0213dc65c511b999213cc65e5119806a03ca741ce851d0600840128f089d073a1474980291d053a16011802700563a1288bc1bd07a9) (q (ReplayFast.packedGroup 6 0x499641687a4a4c31ee4404525381e203bc00e524d8e4e455a3f2c7e509b148ae284919e8c4b0a2c14886250485464e0d3812aa2cf126c8c64be5838e161a5efc72724c12eee07d8330975702c423046c98d7614aa342c3f70d0e03d426c46178d4e04e41e2853f0e2e06dc2af8803100a1e548d0882d06b60d640ad815d0d921b1c8b380730bea18fc065860910361dcc3c0875f045e0b2c342861710252e6607e832e968f08cc1474a5388721142428c75910a10f5e1eb8bab14a52bae167832a939b091413a43d787ae2e2a490c199034e04b21ebd193177648ac5ef8be50e2e27340db853f0aee2484929872f07ae076c5cc8b4715d52f1602882089777494c397922b17be455c5e2847b1775485e90b8576924311e4929872f07ae076c9158bdf17ca1c5c529892103760aa457583ad139a14fc926526189364982931c5d7041148ae915849b24a549862aa925f838e162292ec5550b11155e0e18556a457494c396925314a646349158920968f294c149918d168d144e09d85390d4a144a92dc4310a5149662dc925784ce45c492ad17b0c19494e5f191f1a3e2294a928c1292339493e0a786bb0a5149365cc8576a4970d6c112828e87af294c5d583d6a49300c40f65247a3460572922c131248703f41a65241a33615da91fc0fd22c6142c097523d8b7a17a25d5c92105660aa45d583af15d50f5e5c583d723270eb4575919314a548ee027806ca47304a48a443d787ae2e2a8e2c13b0d4a127c28843d787ae47128dac621051d2f46315828e87af0f5c5c5cbab14a60acc49043d7939a2f941eb854117a10f5e5c583d697af00c48ed43d7939a0f5c5ef8be51776294c8da923917ad47de2eb91f6a47306dc38b8b990aee121c23d8be322aa2f1291bc5bf23f317542f451b5836e2f9438b8a5308f215dc5cc8bd7a3262baa5ccc8052342200c3ca837b07422e6409c86a706b60574112808d04e90f5e1eb8b8ba46e248220ec27103d10f5e1a58b8b07ae2eec529923923f245242788129024214245eb80f50d0e19dc5e891b51d5a135c3f387b9083a16fc1fb85ed22ae2f1291ccbbb14a6018c490523794a60a7415b82a9168e2f8c575862104d60a342e0920ea4431a9428851f9893647e290fc1a70265485e3649205905a20121f1c3cb07c547e65f191f1856e24822abc5570b1147a601d91db8b8207b2027c04d009e06c28e7c00b0eb547160e2919c902f064c40b4599904e16628dfc7170a7e15d28dace9309823ada8d8c6210519464e1548920a2ef1e74407517381c2195c16d477190161dc28b5c00d002e03ca8b4c62104de0a328b3c6c70b6e1b228afc03522d50b4e1e782d2a2b30f3c8f4515387a2476a88bc1d523f14136826920490bb1c748e2485b804e456242cc5b722e5215e2dd916690ab16dc8bb4853854e487a425c561242d1ac6358919290930f448f84845856e46c21e1c3c3237d210e0e591ce907717dc8da48338e5e18da414c19b22a52036015915e900300b48b447f3805a01b2164c1d10591077e0e581de845b073c1164231839e08c2117c1cf045d10be1f3842e8aef157c2bb431b878e0c6a0fec1cd03f907fe0e681fe83f707340fd442b87ce10aa1abc3c506ad0a0e1e4828283cb072c0f241e1839607820f3c1cb03cd0b360e882cc8f5b0f0c88b43d587860f521fec3e507f90ffe1f283fe88070f9420144a187d21282253c3e9094d128e1f484a28a271584289445f8aca117a3a9c7ad0ea51eae3d687aa8f3b1eb43ce4193901a064a3abc80d0ead1f3640687cc8f7720343f947a1901a1eea3bfc7a10efd1dae3d0876a8e971e843a547418f421d023c3c7a10f0d002e400800a8ffb20043fe47d590021f523a4c8010e911f2e41487ca8f7320a43dc47e390761f8a3c6c83b0f191f9641d87e4905b212c42447ef90961fba3cbc84b0f2d1e2e425878a90272154409473b90aa1cea3f6c8550fd91f1e42a87c68f2b21543ca479190aa1e42413c82710591fee41387fa8f3f209c3cf47f990661fe23e9c8330fa51f0641987c08efb20cc3be474590661d1207bc84501ed1fae42287ea8fa321143e8477b908a1dea3afc8430ebd1cce42187328fb3210c3ec46f190ba1bc240cc8570de1205e42d86f0902b2164378481390a61bc22ccc8150b31204640985988ebf20442cc475d903216623adc8170b31064e3ae81928ea71d7c0c9473b8eb6064a07bc75301ed002e39d800a8e671ccc0054755836e157c2bb880510961d5409c815b10921a9c363880310aa1e541788358a30f072c2db918686ab0f141aa4359878a0d621adc3c506b514562b085148a23158428844d58ac6135226bc56309ad13662b184d888c7159423144618aca1182214c3e7085110b61f3842c884f0f9c21344a587d212922bac55f0ae915c62af85708ae7157c2b95215837a48821f9c3cd24290fae1f583f287c707241f151f783aa47da8eac56b23a947fe0eb91fea3f70fc48fd51b98b7e46e28d4c5e1235107a60e981e8a37b06ec8de51ad8cae46b28b8c5b922e146561e29194a29b074c8a6440187ca10028a8c3d122a144c62df91388aa7154c898513d8b8244f2146c3d1051907b60e981ec83d7074c0f5423d83ae08f2120c1d7048108fe0eb823e8a4715a4291443987de10e233ec1d90cf911c62b6847088df15b423744758ada) (ReplayFast.packedGroup 6 0x55601582e719be16e413293510ec21d9c3b287730f021e7c40f81551b624d7c9a641558196344c1e083510bea08b411882cd073a0e7c1648607050209fc03c86410c861c8c0aa8317102d4d9e00482cca6a34d4468953658bea18329b1c7ab10814d861a8827d166d4d7e2f7860ca637175498d535d83fa16541655311a6224c0c6b7535b870e3002996c76d03fd4c4616193110b764cb29acc5f50c114c261e683cf26114c469a98d1b2622350a9abc4c1019a1d3a9aac04500c94c4601593111c120b0c689820f26aa091c0f18765103e4d5c6d8826f269a379470d85ef05fe18343628e151a26083c22593450c62380a8b2c4c10c7a45929abcd13041e00ac16193111c124d5412381e30ece209c3b487510ec21f643b980cd039a09f441d8dfd26ae0c14260863d22c219bc2528539088a38529abc2c326594d566d38db10492210c9965353879a0f3c9025351841e07929a7c27d05794d361e683d126554d2e13381e2a69317d442a534780ea143c216534583c24d0e8bd8608a61b02fc98681e2a68308740f1533f99de008468d4d13879e344c1e891e4a67b06a40cd8132a6771b14371533980e601d46d893251bf91d6e3da875aa63f0f341e783d1047e4c7c11e533794160a84509533581aa0b72999c2b9054a2d6a998c5ad0ce94cbe32591eca65b0f341e78e21261236f2995c08104894ca60bd8272a64f01cc0495325879a0f44991c601011609126cbcd9710b14c8639e81e2841b178402e820ca63f169400a820c8dc716e40f3917b0dc54c763b087690eca1ebc3a4881f0856024c2428608a62b01d498a531b89b617de029840e80f701ec2fb842ca63301d404b5317801e091298ac7690e92025a989c64b0ce54c461e683cf261f038432b82dca61b1d140494da7879a0f446d3530b8352066c09553098c9a0b5a5cdc37f17354c1e0398096a60b02fc04947458e8a1d9297fc03d24cd4bd6049800500c94bbe01e913082ef05dc88c4da9938a270c1c089ce9b4f020411e4d37805634da6d0c64b1b3716f433c4d9589b647b26c9c4db1acb17542074d378e9e0792689c3cd079e366c6b28d931b2a0b5c0c3920525de19346d08d371a2636a412388428cdb079c3368d97904e1d9a6c9cd9b1aca0f3c1e592f525fd344e1e783d11b2e2cd41e68b831b36359456e82271b2608f40408da704ce344a97fc3cf1b2e0f2c5c28a4107a24bfa6cdd1d11b354c0e1e683cf05ae0b542cf801103d94c0601e9138a5ff0a6c59a52fd8b860faa97dc5bf07d54be632591faa5ef17040f680310255365e97b83cf07960f5c1a68d97067e0d0452252f7a5de365497c8d6525ee36a417891e91a6d4be69778d95079e0f2c97ac2e125e94bde9778d95079e0f2c91a8d3705c64bd61a68d96a5e700c4978c5c503d94bbe1e683cf05ae0b54902859f0c9a004469b81ed1b520c146b252ed879e0f44975c05104094b7e24c92dea5d30e341e14c53878a1a9c4094bfd97fa2e741c08b9097fb0e141c68bfc928f314c4a38c51090a25324a3c48d0902251a629c94f18a6120c63852e783ae075414652818caa4a02972cf9f21660c148045297803a488c94b52e38056077a970c68109fa1a5a96fc72d22914b760cf852aa5b703fc096445f837602bc22f857887b707141ed4527829e1aec29352ab8e2e4aaa96cc1c724bb1ca492e529f83924a7a96bc68f06654b5638b85310aed070e0e18586a5a71c9496752d1875a0f82967c1bb091215e2966c68701ea0c6a965c53f02b94b263c987988f2f1e5c40c52478a7e2a9a8cbc08103ae465a894c5390a6e32c2806c1b7027614cc92385749e33098c12e8f189e7f3cfc12d900c9eb744a412e825b1eb54b1e08484eea42f1a9490b52c58d021a6a06dc0df01b606c2961c53908594b061e6814303614afe3979156a57b1bcc31b52bb8c5602ec23a52a381ea4a8a62ad205223925764ae897d192a11fc639495d98aa257423d895098ab12242418c5492570cdc49545ed8c9a19e22f5c5eb0b3617b28f1c14323c54ae605b820105214ade01680a8a54b18ac95252b5834e0cca959c59f03dd46f62ff82428f9714ec8de445f88be1f2c40451e1814e0e9c8f052b186561a2c16d52af858a4652902c0d505a9475e08484eca37b475c90291bca55b03fc27652ab8aea4aa690286c6a42f1c5c90b52a7a4460a42952c0bb05214a8e3438318a54311cc8ef8bd0a53b0b948ca47e588624a723e4c7e50f914a7e3988588a53b1bcc37b8529253706848a25299806a02a23aac53f0ea94a5e11a828ea52b0b0c1975293834214a2948c43d0a554a3e0d38330a51b178402e840ea4e30e849384bd181762f423bbc00b0eed49a60e19268a51300bc027801ca4b748142ba4b8b8d66496a11cc23925110f5e1eb8b8aa3e31cb48c64be38e4e46321ebd1f107ae2f8c914c72f24514a2e37f8b46a5130b3c00e52878b8217a28f1c23323c549ae09c926a827f04fc0a0801ca4d70e1c93552858dea1bf436f52838e962092940c6510e1d49fe39783e0a4fb1ea44058578a4db050c936527b8bfe091293cc233168e06848f15277836649d430bc3870c2d49d629f87170aed49ce3959228a4e348a4937c2330de61bdc1bb81a1168d49b61198b470dfe0dda935c6a706b549a63968588a4cf170c89c47b18ad61ec22abc72d0aad))) (q (q (ReplayFast.packedGroup 6 0x4a408884eca4fb06f493e5405942a0adc47354038a124ab2a00c05d23cd4ff650b93fd142949869308578907b1ee441e462586c6021c31253ff86c6090a9fec3f714354fee19d834515dd4fe60de93eaa7ef06dc9f553f58d061a6a9f9c5550db54fc60de850524f9466e90a919b0f5949f6392927d0f594fbe5728b250cc62c8a9f6c01901514fae2829373a6e615e29f4c7490e45026615b88aa812b1a0c34f40018132000404a53e780a6479a9f2c2ad05522a029f1c2b311dd4f869f088e5056a22fa9f0c2b70572284a9efc663068a425a9eec0bf117d4f6e029840ca78318ac9e64f1b9e36098412f8f229e373c6c1319018a7532a141cd898ea35700ec8d540ed81da002404b539181964ea29aac31d27220e7a9a2c8350d354bb62cf859b063a0e7c00b82dca59700949e052bd8b724d1213fc02904fd4a5e97392968b5f1bfc95e42d38b5e0b4a10cc21926a901ae10e806a9c1f1c4c70745ef8b6e17ba3a7c0210e9d485e298921688bf120c22f5117836e4b2a3aac3850ea9218e976911690c3218c43053bd836e4ef29a5c02926954e76015939c9baf0f346eb4adf83962b7a894c533225149b61d3926ca38b14dc8e2485d8abe21729ebc25727ad4f66397919ca3c70ea48f15275836e49d25c5c54f171548ae0e3922a901b072c40647ad8e4a1eb29dbc031235521b624a93b68aa715a42a94863853a0a5c436486190c20a4c4315161898245829ebc0730bea08ba9eac03b02f203ca068c0d101e5475e34891d6a7a716f490752d18ba2174c3874e9583824b42707c5011c1d313e341831892af0e9c1198e949297020403e828e928f255c635894b0906313a243c487128d255e4ab848908fe32324abc97508f6255a9e8c2f905fa3ada649cef7082a43624adc19f032e05fa243c48712b611fc2458c9292b7121c4ac847d12f517e62fc8438890f1224243847b12b54f3e2a884b2a79b176420653cb8e1a1c142b5810709da4f2602b81b0985b30b423f8c229d1f4f2406280c31d1d4f2677f80bf1ea54f1e9e38f9305ce3dca9e3c2ff05d23ff29e2d3c505da0c1484453c59f960bbc7c84f8f9f1e0bbc1768fbc9f1f3e3c1829082a7874374177907aa783084c9908064a77f4a0416d53bd8a6615d23fcc7f90fb94eee7e39031060a443a9dcc6230b654ede2a58431276b1f942c48195033214a49d9c6ff22894ec60e487310b0d4ebe0408242a4971bdc37f86da826f04dc0d0924aa75b12ec2638e25263a38329d5c1b702b54586015830522c14ea631f82caa74f0c141788d68a74b05d4040826f25314e8e54e84fb15414e861bd817ca73f193433a5143a28627e29cec2f903c94d1e38e900ca37746ec6b482ff1b7546ee17682e91ad9129628784a5268d20ee0e5880d237620ea9cdc59f03d91ed63da8768a36f15ac2b491b69acf15ac2b68d66a73306ac0ce812ca72f03540795395801a44e29c9c17525314e4600b82d881d7033426080eaa71f207c302538d81c604ba6eec56b0ada37749128d98a71702041205389a7120b841798dbaa71337541738db88e831d043db538798f614ec64853858ad215b40418438a7070b641bc4e699c92143c73447598eb21bc29c0c15301e5171e2e3803b22714dfe24f8c7ca6fb111c716535d82f2159c2b4935ca6f704846b54d679ace48946bb536d8ad615a49b64dad8ad615b46d692251c714de66d292251c694dde326937581aa0b6a913c8391029458631e922722c146de25791f5002e169c8db5373a4121a7a2e2c2710b894dc63608caaa6df17cc2878426a6db12bc8fa80110b3e44e29b5c56b0ada460a9a4c257269112d62d684b4a6d3159c2b489ff195614cc65853618ad215b49afc08b0c0210e29aec6d90ab5469e00a80a88b8b17148d353518ad615a48d65227a44e19ba035c021017e096c990806aa58f15ac2b492c6a63b192c8fa52c781ae12ba8d6c3f12359473e18281e4a307014c20551658e2e1b2a8a1c9ff13ef14c44fb4e958d76053c1bb45578936155a707c55f0a76198442e92090d35375e39391829a57012c0ff4d158bae0e7a56fc267101920be41782ef05e23a4a417ce95060a3a9a252c5970949205e03a85f326391e7e22d89548edf18b42f3475d876609e23a7c0c101311c8e03a80928c87049c08a81b08c830d7416d442b80ea17cc21545ef860645940ab882f0ea245821cfc31d04150e7635a86dc85030c7416c427f8e9e45c2115c691258d08a603a85f3228610aa0fec029004a3a220cdc71f07aa4d8c34d41559ade4c4468981551b7a346c6a181f900560bb40658db10336383c114822b04fa07f2115cd130422084c6eb812919dd07f6115876103ca16442c682cb0ede07f2115c76d0f024d72114d3111b7a344c1e783cb062a0d346eb419b9a364c446de8d4305da0f440cd827f167d07d6115822903e909fe0fc81f79b6209f4689419b9a86131c2628e21033638520fac1cd03ea07dc8e741f984de369a0cdc3cd079605ec36c83b882ab37946b793110336068c0aa8d1502fa0b9c0fc8279079a0f2c56f8ae106fe26820fcc2651a5505566b78d43262236f41738d13079a0f440aa93611b610556065802b05ce4c949a68dfd1c3617bc2ce85ad07ce16e49a887610ed61e040fc86bf02a907e668981cd07a219ec710863f0d861d7416581f91691) (ReplayFast.packedGroup 6 0x18844cf912b137e2dac5b68b4f16aa14143418095058a4fac41a818b158f1e4462749bf8dee267c895869b077a0a4c15481c5233a0d2c19a85eb0c421844331871d0abe23f447b88f90a0a1a0c9a2499f877a1a6c149871d0ade1bdc0e2919d06960cd42f5861f0c42267c5b58b6d169e3cbc4df499f877a1a6c14982a90dee07148ce834b066a17ac30f86210e3a23f447b88ff280a22b234dc3bd0bd61884a2785eb0dee07148ce833506960ef44cf82970e3a157c30f86210dee1844465906b119a2314282847b0cc61a0c34d883f106a202c6299275158d267e38e855f0c3e188437b8611146228bc5138a29147e141423d86830cc61a6c41f88351016314c93a899e959b2b34154829312112b3651e829711b12b1e454912b118d267e4c3912b14550f1e3338663154d0ef62f58621289617ac310944d0dee17ac0e2919d06960f844cf83bd074a18841e3859f05ae166c10381c915aa2bcc57d8b1f03e60b1433385bd20850f1e0e48a1e877b17ac310944b0bd61884a2685eb0c42071437b919d0b360d2c103899f066a0f8430f859f0c2219dc1e38acd077a44ac2ab8afb05ae287c57982c503e6410a1decacd0cee166c1a58207077a2b1c23c8acf0b161424094812108122b4489e820f043a3b0a568ca19130a4ff40748fbc959f2c5450f8af3163e26c40f9850301d2415c0908f80958f166c1a58207158e126c2c59055024217041ae88ee959b199c9f74ac7a4b6287a1e3cad5159e2b445638adb159a126c94f854b0aca0f1c34187132472489c569541b81d215ca90dc68315931c749fb4ac595b215c24cfc5eb0c421bdc0e2919d066a0d2c4cf83e106f62b148e083a528965134564941b01d2486c09c88e3053a2842a0dd41b13092b162f586210dee07148ce83350696267c1f0837b0c3e2b12a02c47b0d06416a562d44b289a1c7456294591592140429d8ad910ba15c40dd88e991d211ec4734ad9900e201441c882d0d361bac8ee4ac991d60a7450c4ac5a80a28924cfc55f0dee18445688ad9158e2b1428086670e3a0f1c341869b107e20d44058813240e267c89591c115921a9c56d457388f613fc0db853d0ae55116276944509cd519e0428240a8bb31dc6318667177941b6295819f09dd3fae8368fea96db2db45b5847b16f92146058846181ea1182365d45d0d95056e363885102b5517612e945ca8cb19a41eb46cb8e261b2c35054638cc619845255461872249f2a2fd11104ba40d2a2ed127049e4e2c7f8446187ee1a1c230506d84920974836545b871a466aa2cc6630cc22b92797c1b70d064faa763c2491d8d3c567978f14a8af3e3c34d46cb9f1e1b2a510c22714414d166299344a4331c742bc4573a43215caa2ac019002e02f299bcacb052a237646e82a7052623ea46ec8e50536237214acacb117e230414a88c895974cdc15482b3053a2b2a99bd337055a0a5c516545391fa0a4c465545182120cca0e4c49b03924972a27d44f05520a4c47a544f91860a5c513506b947e0a5c46d5055a0d609f482a525b91da0a7456a5165a4b64592a26c8df141a0a74562544b944623c414e8ad8a83722ac14e899ea80b23cc14e8adaa78b1c7455f48efa78a40d47b782f11ff506260c4941a8557501415588eea44f1a9491354498e2e14ec2ba47c98a96160a230c7c908c10d5e3cb8356a88f14fc1c9919aa88b040c2595443801a1032a20c5290a4605248f552418e4a49043d64f8f905a20da7b6cf8f1ed950fe7c382491ef116662cc866e83230644230543d8a0a50ee23d927ca8730da40d8543781ba06c2a1ac38b233550ce2e78402a863053c0a384b2a5970114965542f82120cc2996d32d0ec148e628186610d41031e244871d018d439e22290e68007206c41287730ed6000c0f1474d838e48e2063c1bb0a0a15e43a680c69a57173c695514fa29e4b3218dc791063550b606e940e8ec71dec3b181e2a7c306d41c983c28cbf197c3af50db80521d14993482f805200043a2c74503c51ef677c90db082e43d20c4c1db105e3a841768ece82c31ef4216415f82be06240b051178dd61a623acc55f0eb2445a82dc66324ea482434c4ad781d2486a510c2c520b5282e41a869891df285415888ca813323bc155809891df22a4158898485330a645058a2111de0a7456b4b0790a64f8458347558e2e1d52a15c40d016e0a2a9e0d03b00ba4f02a14c92506762442815c2af056224e2791c52d08ad3a8e02c820a842b088410a8ea29e2b3c547914ff985e23d8a7b6d02b1eda0bc47fc542782523d6a89dc07f2275504e8b98332a7cb40941318f1c8533504c158829905562302429d3e510a60abc15888c8a84b40cc1318f1ea8471c749f554218a9e1b6aa0fd023203e1064756541d829e0de281dc05d04113f7675882171fb93fae81d824f1fd53c8e7f7824d1e453a961278ea49e2b098c1278f14a83720bc75b541987aa4d8c34f54178d06383a312c1a10c4a0a2aa0ac14f028a0ef2a09d41311ae0a4c4835413852e0aa451d541180b6138c207540f86be0b6aa06ca8f0552253a9f2d3e510a6235a9f9c6ff0dee4fca9fdc7130cc61a6a9f1c60f0361469e00691a6960f2c1c9f18a2095eb4fec57a83371611502e1ae93aea27705a40544a0b94160a7c15b88dc83ff44ec0ff4a0b917e0a945055409a0463ab420b901ca80f)) (q (ReplayFast.packedGroup 6 0x1a0427d9372a7bf038425953d58a9a1b6a9e5d01f05f643aa9dcd2d90ced24ae4959429128524ae4958345067e2432495c92b07ad30b62448c2ca68b015c277525b8d060cfc92d5321809650ca930c6630cce25aa91cc1bb2471496e38f93f8a4731c7424493eaa44f1c7423d93f6a437486c1c68393115d486e45e838b1245471e23d921aa3331bfc37b9198a34b071c8a44469a80611a48a4506d836a41b28c7cb7b0542311289ed32100d1257e23d895ea26730b449f506d87163f6a141c6ff0e0a41b2058c0b1050511860148460a0d71c343858705066606c4a07870d0e160364a1b5057a4c2107a82ac71f07a941464f28c05070e311a7ffd08905ce40d27fed01520ee0bbc8654fe18bb210427bbcf7705e23ffa7cac2ef1f293f6e38f94189fa700948c74fbd808e01148284f85a1ee0bbc83f4c939926439279fc5d908113cbe174907496d7425c7cc82f120dd0fe635483f893bb0df41c5838d13b90d5e1ab8b6b09fa13dc60f4f2b89f2309a610c50509f6308278ccc4509f230fa788c9df18521fbc6114b878d022e1a763c38d27bd3b0e29f89be80fb01fc03e81b085570aaca064b35966a0a5c4674ebf801a003c05e4b3d91aa11ec466405780ae103226ccb3d052e514a0c8c68107ee064426c4ebd9d8e3ad261cc2171fc2093c7e94c31957613e45574baba7b6501a5b6c0870361059e37b87050a12500c0b3858696d7309c27a8c3886af30fc61085031861059e2ec8166815f11fc057835696ab0b6c1994b4f8a0a1fba59ec8fd055228ba59ac901055228ca595cf63049e3dda57dc1bb282d2bce12e825b1e212b6e1278fe695b33c6479f4ad58dfe1bdc36e4ad384ba09247c24ad1a05e083c8294acf8f9a1ea2565cebd043a3f6a563c48911d123be4778189082a3db2562c0d502ed29ae24d914894cb071c30e861f0dee1c1428494030b0e059ea21816694bb06d41c583d491bb237430e80490bd121de43b813094af199c38e8811240d292610e8ebe944314eca2d49bf868a50d247fc32f065a0414104415b8a82056a3f7c7130fdd2376024878890ef03fc28547ef836e1fba43ac1390706471a40cc1d503b20cb2408d20907791fbe1cc853f0cc62b642ba47c78fde20623c4c5d10bc51cee31393b88dcf0e644d246cb81f24692355c4eb09ce041c20646a987e20fb427346a183b20fc432b85b28d3b0bc47fe45118d5a04f4288469b8d362cc427c8b2a8d37141427e8b2888c316e40f143f9a26613b21dec6a10dce1a720b3d3db0812103496d80172796059c079435789fa11821aac34325d10b1e0a2817e83d3198436340498bd6188402481e91596237214ac0d527a90a4e331871d1589089e0db88b283d301242f58621052903de2829460809317ac310859f0b3a1bdc0e2919d07c20d2c1de8357074a08fc16b8049044e07a407b829303922dea113c227052607245a142278392293a0f4c0490dee07148ce83e106ae17ac31083bd06f60cd40f4829303ba089c163835506b70b14341830906b61e240c78ac686ab18840e4835486b70c243c4878b0f2a20dc1ac86e50d310d563338b6e858f07141f083a503922d42113c34b03922d320f4c1c5233a167c1a583e1074a0b5c2ce823f044e0b1c0f481c914e10b1e1a581c914c1089e0e48a38809317ac31083bd00922b3207bc3d7147a29940f48a748093157c37b81c507c20d5c1d291c1077a0dec8ce834b0bd6187c308871d0d360f241498049149229044c48a43016206dc09c8227148e141423d857910061de43ca873b05060c5c1aa4049877a1a6c149871d0dee07148ce859f06960f841ab83a505ae17ac310859d047e47041bd861f0b6a18443658505009207a453585eb0dee07148ce834b077a0d5c1f083a50c42167411f859f05ae1a6c365847b0c2216d430f837b23821c74149850500921a0c19a93f7131901261e4855f1316295c52e887710ea06dc1138139016211ec2bc88030ef21e543e3873b05060d6c1aa8bab00921aac35482c707f20fdc07b88108d970a4c52d8a6903d3089c1628a2104ba098c7f281e91e551a6e38e86f7038a0d5c8e0919d06960cd42f5861f0c421b2c59e8b3513721a0c0db869b16751b2e1de85eb0c42187c37b81c5233a0cd41a5835723821b2c15486f7038a0f841ab83a50bd618848e0837b0c3e23fc45688f902722404a0d88fc8d971c745188a29130e1a0c0db8a2f0d3711ec9f54357877a17ac3108acd077a17ac310944f0bd618841de835705520a4c37b81c5233a0d2c30f81dd0dee0f841bd919d066a184448588f711fe1c4c33186830aca1a6441a883718a61e2c47c8311225622b4074890086af0ef42f58621289e17ac31083bd0d361bdc0e2919d06960f8430f8611137e1b2c895906b052e0dec38983c9119a231446385650d06089c35382c506ad1b2e2f583bd0c4241ac1de85eb0d3626fc14b86210dee07148ce83e106f60cd43319453052e22a42ce8677119e170428185410d9526fe310861f147228bc51888c1147e198c23f849b0cee1704a2f469b877a17ac310869b1599267e33480e909951a6e2af83bd0dee07148ce834b066a17ac30f86210c221c7434d8293133e2cec59e8b351692141423d8683012a4fac41a81b718a626e48958b36933f0ef434d82930e3a15bc37b81c5233a0d2c19a85eb0c3e) (ReplayFast.packedGroup 6 0x111470b40d3804a18f42b085630182099c06987610ed21f643a484a70012024a069d1711e5a0bec17782131bb236fc8d48d9c8107009431e8cdf0b4616842da855d006a020c3b080d3003a046c03e40d38c7a15842b180c901aa129c6df87e10fba0bbc3c387c103ce0b34213824704a60d3c6ff91df1b6501fe31e8e1d0b8235c466f85a30b4215842ae856327ce014c017827f1a3a01fc00e80c901a6129c3ee87c1084e37fc236811680ff4f9c66f855d016a01fa041c5a30b4215842b187af0fb2109c2538dff0192020c00e427f8c7a15842b1866d0ec21f6425084b9023e3842037ce1d0b8235c466f85a30b4216d42ae8dab1c22106467893e700a609fc6a2802f01ae007403780b500fe347413380290cda205c3b487651bfe1d2440f808b012636cc24593588cdb45c417d811d1bb101fe03f811684ff17046b88e1d04fe0974406427f9c3a36ac70884c70ac2157c3b4827f0ffa358470b427f8b8235c401583051c3a36ac70884c70b36106467885f727ce337c2cf85b50ec21d9c3b287af104e207c2138dff08da111468e82671c6e1b0c6f38e6b0cda1a5413f8dd9019636fca1681230f6139ae2e08d711c3a099c2da85970c62182271bc66f0b2e495a6d5c59f0b36136c207801723d5358636085428fa718c424744278aca15842f98426807f1f44683803f0aca157c6b087b30fa603142484d619c4616fc01f8563241e17a46d585d5080238da3e8d2fb1c451dbe03a8428807f388ca4b8d610aca4bec68384150832008c71b8e730b7e175489c800d007200fc2078d2f1b1e136c0608e6b0ede528425f8e7b088239fc72582671e2d1dbe2df85650abe1f6c3e8876f0925526e2b2855f2935528e0ac8544a94315842b180cd0945527e3d787f6a93b035c00e549b8c62030c2495499808e0ff2a4bd2ef1c450d662ac8358a92b1cac1ee442d8be610b2920c1bd24813fde018805100d91626396861f0b12066423a4049809218da7c6cff7060a0bbc7c654938d1a13b28dec36523793fde7b582f11fed522e310915129160a32a48c5a50b3a17a294fd29f0936162aa32d28105ad5176a2e86531762198c630466d8b7619b294fd29f0c421cbc2bd8636a53f126c94f53e3a7c64542329c66128c9193e329864f0e1d523e344870f0ca613baa46c6b104850af612d82bca91702cc121476384d6453202bd1e70baa015c02e9150857b1d8c15e54898bae082a954c6490c8e1c3a2b8c7170a7619a435392a90ae13fe60d384749e2f1c8c8ad842a9e133c241788f169fcb3fe47f24a3b807244c2151c2a31476235c1508a80a7df169c2cf85e2a6674ccc9f754878bba1c3aa3cc16504f10f1e1e3947898232ff4608548581e244c2151d48505720a8c4605485945a0a944645483a76204841f154818b4a16742f1547fa51a0a443158f3ea4a74ae41a6414181e203bc1e8922303620504929547d892a4aeaa3dd2e7003a488c0288290a8f30f5c5528669158551de54188d928eb0ae455f5403a8062a4a600c385071a3002608cc2906fa3042a39c0fd025551c624a8472a8df16f42f185a71b3540ae32584ac855f0abc81582b9055a2c82157c93912ce0abc475502b95fe40ac61b545f8b4e015aa01d403148d50d6036804d00a611d2a01ca8b1522232ca018a76a85f155c2f5479380a601b21acc3b30dc10c663d387a30f261e541ac8318a4e70ebc93954138212475c8ae8c31282550960538184a7834cac139534b81fa0cca0efc0bf04b6077c03251618baa179a617c21d1e592ffe1f6946e93c327845ff8387185d41464c78a85070e299a4ecc9d920a140ee2dd91608433008c10c45ef804e17ba796c5b9269531a6348942e9863178481d4be79e5a50d463984f318d10cf6a2f833d06820d245f345db8bb64f025f8cc3128490cf65f8833d184d51be2ec85b28aeb1c742ba54359e5a1404a1a4fe98ba216fc2f34f2d98ba318427d8c589e3b3c7413382571fd13c7679682531e3951b602993cca8d70144a2954698112147c0a8481d8fa2207430554618bb6081aa2fca7715220cfc52d5437a86e2a02830c5f30bea4182a2dca1314460cfc5075459837a06dc4c75037942649f450f4f75a06e3dd4260903e8e7b075c0e9827283bf1cf40ef54538bb6082284ed0a509824272a25ce9b1df6130477a5443a0423dac2609026a86f29cc1bf8998a86b13dc63354338a1650a607f84eea84b2a4454684fb151530c661884fd0a0a2aaaa0dca911512140454653df84ce495232bc65727bd4eaea12825d1eae096ca12487790ee04aa355c7050bb21aac79f526b827614cc9d55177886211c286dc25121b527668bb8381072627628bbcc1906fe281a60dd27522ee49aa4edcc1b07020e4c4ed4c1b94120dfc60d4469838e1bdc382850908d150664588944a81b04844774c4f989e0d660c78358a7f71984280853b25554d8ea068914983b120c60e51d9a6c64fea79dd1d91e7602fc76c5417928a0e64488540f88fe31d282dc53f073249d4402882d23ba1bac38b905aa81b11ec4895407a2e608aa458c8b111660e1c496540587060e144f4518fa31e25f2458c381072622c2a01c6630e2606e41a292e926c64b129fcc509025d4fde17f8fca96df0a945b75333a66630dc1508b70a7df24e44b382a31201300e3528c028af306f42bc53738e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x122c31b8cc68bc70a5c4b644ab8ac2157c2b180ff197110ce27484e7034e1c1423a42978ac2158c14b8cbd0ac615842558297197e00fc3308c9a852f12ac2be806f007e11e421982970d2a10142f181c725bd10ce320857d08f202d4275819722921cb427384ab00de00fc30284328c8311e42be85650ac21bd43829149033219048a28c7a8c8315f405a84790dea45240cb84e907da1a3434484ab00de00fc2b08433113e1f3a255c4790afa1ca42aa8582852f071c8a486f50dee1ca42768ff9086502d605a857d007e158423c84ab052e160a255c0b50afa11e425591a48aff1ae462d44ab816a1554255806f007e157423c86f70df615fc396843301b611d42578605880a178a255c57d007e158423c819922920a5e39687290fa60a5c2458ca7199a198466744338aca158434a8c7a852f258c4bb866112f102d62be806f007e15942b085630abe11e465c8c8d18d6229c203840509ca10cc0cc81ad016a11b405d897516ee122c66387f9052e114401a802d25b50a5e2af85611146158c65c83f10aba007425580d70b66329430286b10c8211442ad80a7052e2cb23fcd1390ac2157c2b18cb9007a00cc96d44338aca15842af8c8d08f225b48a285631972229c2028c6b11460fc42be806f007e10cc2d987f9199215842af8ca50aba19842818ccb19c61c9c327496d8ac2157c6358565191a187c4b648a78abe15842b28c8d0ac632e41f8857d08f2229c23a87052559229e2af8561114615946468563197215f40378479034e524c27687050d1211bc3e7c4330b6515f62b0855f0f9e15f4640803f17b6199c664489b88de11c438281a709dd15f664287cf0afa01bc2b1855f113633041f88cd1192a33144538c8e992b32142be84791932153c64a4c998afa32143e7889b1982334430f85630abe136c64c8c6699a3158c2af8479228a11bc0d084db17163312660c89b190a1f3c2be806f0abe11e4452828307da33048a28c650342229c359852a998332142be87cf113611e4291855f1982153c63a4cc18afa11e464287cf1136148c2af8cc10916153c4bf4cc18afa321430f87cf113611e4291855f0a9e334a452c4790a46158c2af854f1989226e64087cf007e158c2af866917aa15f44528479007e01bc3e78c81190a19a42af828307da330444d8c64998300fc64086610f9e157c63987cf1902321401f866119a2122c6604cd18c3e157c6684cc18abe25f2452c479007e01bc2be87cf19023214334855f07e2330426d84a908de187c39d8869913a21a424588a49983158c2af8bd4997711bc30f8c9992de122c6604c9588de11c437f92928a47148c29286ff2535205e40b91708d93053c3644c858f9e320401f855f0aca321464a4c918ac2157c6524c818f9e15842af8ca50f9e15942af8c7d08f201bc2be87cf1902157c648846f07da22846324c918c3e1f3c2af8c5d195a122c4b24c8f89521cea640c7cf0ac6157c64e4c6d90da322a3e7c509007e1f3c2a585610ac632f42aa8c9b0cc232fa3e7c5090f9e15f423c93b50a1200fc2b2856318f215942b18c890cc231b464546958aca158434a4c6588de451426d840503421adc2954283850611ba35cc9630916329a35bc6b70d7216ca2bec5650ac6320463284310afa32242af8c87007e31b4645866118f1320663284310afa00fc2b28c8f192231b46408653193132466478c65086215942af8c94991f31942af85650862142401f8c7d190b199c5e14c6d8e5245e2632c57d0f9e14242b0855f007e31ac4b6855f0ac233246328ccb0cc62f6a632c55f0ac215949268c8c92db1f5c66347cf8ac2158c2af847919721f3c65d872d24bd1f3e2b0856312da31922bec5610ac6157c23c87cf18da32e42be8c65190a32ec4b6c48b12d932162b085630aca45546424c6d8aca158c2af854b0862321a3e7c441088a1f3c28485610abe347406189748ff315842af87f8903b1c1423584ee8ff3331c63587d7891625d23e9cc5b18de198463644e389c611b40d847cf807e15942af854b0a9e10c463e8c970cd22f0a3c3c5d30d1216ca3b7c7270c6d1a566478661192119b601c91388c8335642638e6e8c0b130c2648d5480df16fc03744918be6109c8a08604891f109ca4f827e80df123c01f806f0aca157c70e84910c821f3c3e946418f5e109c2228dfe8923387401f8d1d00de15942af85c11ae219046a28adf0ed21f5406184908c8317046b8806f0b3e030c01482670aca157c24887d70e961dac9939171230e36cc1778de71b7e03543204543845219a48b8448f807e01bc70e85c11ae2385c36085650abe18c412e881d091d0b362b285610edd09fe2b0855f1ac1034e2b085630c7a1282037ce1d0b8235c40378df9082610547088cf101a61d843b487650f5e1f5440f84271bfe526c68e825d059a122c30586c104fd0b362b2855f0c62124a069ce1d0b8235c412e880d0107047c6a2407f8ac2158c31e84bd00fe1fe4250407f8ac2157c36084bd0a8501be70e85c11ae201bc705863d00fe3514260830529421f843ee87d90ed61f044158adf084e216468e827f1bfd01fe0378e0b1c3a17046b8859d0b6a166c03f8cf108320094708941101a63474041805d1b3a084c16687612312078c0f28de7048e094c1778db3281636fa166c63d0ac2158c3d787d9084e12846ff84bd04ff) (ReplayFast.packedGroup 6 0x350a0fccd130a5609b46b7820f03f2379404693111b7a0b9c1238e1b0b7207843b2881f07a20f349918dfd0be64af430686310d8a380c2258e148a570f441e59336845f36c468981f7041e08ba291c5d5250d0c6e30c88508317141438e834103e602549f5883503160c6a270d19d0e5e17aa049ce19012647446c5409389c2024c70c85670ada11242438e5689cb15ac2b6819689c3386404984490e161be431b44a980a21fca049c0931a064bec70c40939a52024c73e85bb0952391410e8e1926c236dc21d90db0182395a254c0931cfa16ec694821d00ea00a4272930c812734a401484e50396087405f84a91c6a0f942de852b1c8a01d470c80930a461d0c39984e12602356a295d3611b6e436c2dc8e7889530874291802909ca15ac2b692251b4a14ac72293611b6e09f4254452b80ea02fc01484e501261d243b48c2f1cf1148e2b5856d008a011c9bc44e584ba39e2270c0cd0196373c9a88e6489571c5c8b244a980e608be254858f0b1a07fe0ff822e8953078c23587610b261dcc117446ba65a078a21bc33b058a1a0c35387130cc6282c3c88795189d0fc661880bb28010fbe29f81b7255501be1e886290e1d00fe23c806f277200fa0cbc5d5081105360a685e280df01bc0cb91f887d700348f3406f80de065c01f86790abe15942b18c870c96191ca144297875a49fa0d4c0ff031b06fc096406f807e16f423c806f031a06a401f87e50da619ea0c6c3eb0abe158414b818d07de31041a28bda87df01bc0d4803f0e5648ca0c6c5610abe0fac6358297086e0fac0378561031a157c1f883ef198d0fc6393872f19960fc46204437807e196c37786e90d310fc642087ab25d22f6a1f7c5610abe1f5a1f5c06f0e5206a41f5803e852f01bc0d4803f052e1ca41f5c1970ce50a5e2b0855f19910a0e363926520a906a6037803f27de1c9c33b40b5837e138a037c03f08f201bc05a81a90506167c324864b07d6226c64882970d1a45121f5c0b500de15842af843119490a0e0d480b500de157c23c846b05060fac45081970e7610c463243eb832e11e40d4846b050602d4037855d0abe22841f5428387e20fbc1f6828287d71cec2c187d30d6e16cc21b9145035a0fac387446b816a01bc64841a9816a158c2af806f193902d605a806f0ac2158c4368c9a816b142443681a900de00fc2b0855d0afe187c2aa80b5246506a623c925e80df11e4037925f0352155403744338862113a037c03f0cee15842af856300de32e401f84790a9e15842af856319721acc21894410c96148a18ac14f0d760dd2037c3150ac2157c0378c6b062a01bc2b0855f12ea122c8ab8cc680df01bc0cc84790a1245221f5c6fd09ca0a5a18ac06f03422e2c0d4c677007d01be0d48479095601bc0d4831509b600fc23c846b0a46153c33b431588f245da0d4c47900de06a418a914508e21424311803f0ac2157c45185bd17fd0c561f781a908f201bc01f83150966136c00d843308e90c5603785090ac2157c18a83d11a264c9466c827d16ed0c5601f81a90abe1584451847901fe207423a840500de13841f7855d0e1e17f42de85b2835301bc0d4803f07d6192c32685610aba157c28480ff103a4aa41e78d1319b6335c5fc8315024233721f5c03f0c96157407f881d2552338425f8cdf088233920d4c479228a187c2cf878880df00fc03783eb0e0a06a432591d483531c14354803f035210ce2de873a87d701bc01f855d08f2451423a80b5080a06a42de83ef0f9d06a62b0855f08f24694451406f88f201bc25540b5a552192c32381a909d501be0cb803f08f202d432587050d52188c313806f0b65065e2de803e816b1c1421984eb08d614aa037c61f0abe21b4434403f88f215f405a83eb0f9202d41f5854b00de11e42be80b507d6190439686f3007e15942c281950a5212a46268c7f09162552037c4790afa02d41f5854d0dea190403791390a9600342c2819723ce13b22c1c5a70b5610143e9454d87d602d42b285630a9a21b4644454d87d602d42be803f0aca158c23c86050d2a198435c8583229215340cc84ab19151ae601f86950cc20fac05a85650ac61ca463646958aca158c63c864187d621b405a460587d602d42be84790dee1f222f1c149003912a670884c30972385c28b8e0a87d715f403785650abe12a462885e30d720fac3028413083233d2302ce31082a33fa2f1c5d50abe15942548c51081a00349ed857d00de44e430244a9816a15f4037803f0abe11e42f183f10c8212a434a889d18ba1cec3e984e5080a16cc21b8473228a2da40d6894d0ff20a9463847f98aba157c3588c750cc231ca3e9c73b08de11d421b81a7292616ca34ac5e3016a190425483f10afa01bc23c86950d7244e421880130e7611ba35cce11082637e234ac641080a01bc2f4468d8c3e1e22320c0b50afa158c2af8c6708621a3432085d50bee1812320c5630abe319c05a84310c821a362b1855f08f232ea320c06f0baa4e5420745e3816a10c42f146059c22106467845e38ac6157c2f180b5007e229464e866917a914ae0cf81a7276614aa2f1c0b50afa11e421985e30e0a1bfc23592dd09d5178e23c80b50bc6069c25545e388f215f421980b509d61bf414b84ab8862451214bc1a108da14aa05ac57d0ac2158c2af8479016a0a5c65c8c6b0bc612ac27586f512ea)) (q (ReplayFast.packedGroup 6 0x290c1c08a54907b4a949e682908a3b1c3c28e88d28c5320f420f45f784660d9e1dc827880f3014c036807906ce0a645c587c889c714145e6436780a601b4018802f005a00442ea93e70bee03fc56685e52922138499b827904ea0d9c31486f50c6a0d8c27184db025e066489684b289c703fc51b805300da00cc016936b09d60494271845089c307142704acda7ce014c0368acd257e4cda566c5d50bee00c40168c3104f209d42f4859d171618a41ae86ef069928de029806d0066000a1b3cb6906cd01e6029806d00f228f446c8acd0542288c5c58a8280f301e446e8299266e1cbc1b3c3670c6d234e32784b286cf125c9f341c3a82a0d9c8e4407980a601b4018802d175201e40e188d3146e09e41d48acf18123144517ca77054228ba628d4590e3a01841fa8c4989122dda604c8cb1152232446185051d852fe69918454946f2ea4029806d005a00c4151803304ea18a499185a508a2125c9ed48d398ce23520e1cba917f20a8a03cc2a300a601b4018802f005a06fc5ff827906f60ecc5678c5102fe0514469872d038601e4284918291a728dc46a88d30a62312251bcc67181214c453e82a1146d31461518c310a5a31246288c6518cf28e41508a7e98cb06fc2ea85f727b6142496f4c5196d2014c036801126d6235446188c70e5a0f0446283cf01fa2e149df83329893302446588c3119214141a2919a981306ec60486a718920a845178a270912313e282834524f9312653b8a450a0a198c9554c0994ce0a845154acf959e236a5ffc3a7209d2d865b08ab897f32da42e64ba980a601b45c5c02d292200c413c83a10c512646a238990970b177434885f6931b0d2c906418b8d06062a4c5c98d133a0f044c54a6994d20f04549458b8a12162a5bbc50520ad2db62ff836504892da630f946c845f3e341174b6191aa0a9451c4b5b855a29fa567ca3f05422a12505d4471151274e52288c30542289a3e9c7d307c110469528c691fc2104414885dd251d273657088df056628324bbca4b122e0acc5d0486992ee2ea4434891e93733f347b982ef1f2525de4bb8911056e29124bbc2b50572230a4bac2fb05e643424b6d19b11a9250615a8938914f0aa41568a82914b250c46c82a711e1228e19394388cb31bcc32c48a18a2e156a44fc5332335118e567846287b346f41ec870e81c31bbc070915c8c97192c259489d87424dda44dc48d0ea921a61598a50908b2114a3b4851837e05040974845908a0adc15a8942908b26041598c489083259c55182b3186d207615b82b914f1205e1cc8c088ff328f415288d88fcb14042798aae873b1cac1ce47d79f76130c7dc47cf8f9e0a7414d89388f9f2d6c15989008f9321143e787c88fa7066414847cf853a0a6c4a047c9920e0acc5b0478991921dee19f88c48eeb29fc19f8a6086a309e4040827284630d449b382308ea70d045c2473b83764862399d2df0932142494692ba8def03f475146f186f6096478d46ef8d225142117c22f204d1ba61c282c5255e4b2495146b98eea1dec15f46b78362048c19746a98416479402a828e8d2b0bbc18083051f151a3634682ed05fe41e2346cfaf05ce3e5a0aec139070e0572320d40722c518be2ce93308c53003c01680311399189e8e880028c4736a44ee940513a5183635f83b88c0b09f49eb45fd838a49422f7c44b04f117962d3859f0bd1178e1d7927e85bb4a0416e45cd8e5a172e24d8636852f070414b435f86be0b722c7c02f293916161d091c287bb1cbc1ee4583875e5252295d40123ad10de69a93a71b210f061c28436847b08f40428b6c845b16e41164353a13a3e6a18bd46314a90c2e32b822a84e31c14a35833084a305e413c422f83b63e3484082ed1f7508b60148267102d07ee2d585a30bc907e68eb8c3118d107de1e8872d0c421c3a0aac345071a198c1854079893249a203bcf1d20d240941288f488007344c1e683d10a5607e46d881f70b0a346c9888dbd0b0633bc10b82711a26160c6778217008a16149888dbd1a36386c0fc8db10bea07dc295824719be0f341e083d1079635bc0aa82730b72000c0128175045e078c23583b900f201dc3b085cd0b961afc3b9876d0c0e08b40fd862f06a60c5c16286f113722ce40da87528b07160c0fc81f7079a0f4451581f90b0a4c446de81f7079e0f4451482c5144d09c61388de506a228aa2c1cd13041e160a2c2c1f90a56344c04682750b0a085c5eb8cee8b0b07e46d88e1b03ee4f5c3ba913f1a2634ac6fb81f90a56023429182748a9b11949f341f983f2346c2a680bf19de160c0fc8d1b0a9a02fc677858f0b0a0f441e693231bfa386c6898f2d0ec21db43d78d2b085637dc22c93e68a9b15342c7cd13042e083c2c18cee8b0b344c1e783cb0b0a0a7414d81f3124916160fc8d1b0a9a0a9405f858519dd025e0138157012d161670d81f91a3614ac12383d1079a4c8c6fe85f30afe160e5eb8d6e8aff16e49a18f2c8a9b07e468d83d1079a4c8c6fe852b048e386c2a68d6f1e5a00a42bed3e90ed115361e883cd264637f470d81f91a3617cc295824704d637942be8dbd17ae4cfc2a687231c421d2c41287de8afb0f341e7930f26124d4c7048e210bde350a2a6c3d1079a4c8c6fe8e1b03f2346c99c83e70a56091c68981cd19de4cfc02287230e861ebc399842d019e032c2868e0925f2) (ReplayFast.packedGroup 6 0x22245cd867503b2074c346901a9737223c444886b11020e642d881d30b46075408e867510de412480d82131ddd2226440867b8cc6223200dc3a110fe0e94447888103b2075c2d0886b0b62006c0e985a30026222433d80f301d219a4a1f4b85859e0de25adc8d911a213ec46a4af3a4264e8a4f7cc7513de14e463542718c4209c2524cbb10912245a50bc03300d9284664989dd92823bc42098ef29283105c20c90d491cf12e487748cd898612dc87845378a6e150429e8cca91470e1c5d64841836e06d40d9893e85471f24151481d908220744a088ce907b09bc8de47898a7a21d226bc1c506961cac1d283de831f135c0c792208ef71ad41d492008eeb1a9c0de8c6c8ee306fc0be4757868248e2399c71d27791c467b18f8305de3e1a2d0c3a30b411bc61c683450f591ade1a49446833f067c09746958eae49aa2eec6a50e321b1a2d4c1a50e1d16860a18370894f158c2b084a688ef2e6c4ee4411804a16e49a181e2880b173c23543eda02e087477543bb9fba083c524436f8dfa1b721a7c6950d190b26192820a84c70ebc8e1425fa07e0bb48464223814e09e20add2750eaa185a09bc0ff09d104262d085a90bd103de3969166816b03a4334815a8157187c2374079817611da029c10900f203dc11185eb16d21adc05a8c0907a24dac029806d005a00c40558199038a048c0e381bf024a4544897836f22c61c3c393813704be0eec78d425f86ba3c6a09bc225142a288c45f8a13143e2614512850509120e4c60d901706ba284207bc5dd170a4f6c063d12f254902ae029806d001e088c03c85eb16d21adc05a83d126d602ac0638dd72919031e45f936b07a22da435b805300da003c1f6802f005a302451280c7069e287a063ca131446285435b850525a6031c0d083f10176285c16483350822516a063c80f0f56200c3ca80ff07a245443d8912f018e284445192c1065e261419a93e0818f0e0409b40aba6d601e41e885eb16d202d435b805300da003c1f68031005a04241118c0911ce02ac95280bb06de1ccc3d8870f0e221c9c07b8a7714fe23245428505259e200c3ca80c714ce1bc409bc6a7026d031e1e88c090f6244bc029806d006203fc5b486b726d6228c9608363065e4ea406340f78bd62da403c83d126d602d405592a506de1c3c3938c0901761ec4399912f080a088c35b805300da003c1f688e7006203fc08482ad1196235446d8505072217a42ce824311460d8c19780c78252405a055c22326d601e41e885eb16d202d435b805300da003c1f688e7005e00b46048061081a50042d2883d291602ac0d08dd7069e1dc406382ad119a232c46a88db08f603da063ca7714fe232454281bb018e1224131825f0122485c4c78a7d0aa205fa3b8c22311ce014c03c833508222fac52282ad0ef5042611180790bd62da435b80b518120f449b5805300c20424952883d081a02ac0d08199016601b42d285dd005a00bca458dd7069e0fb43b8833508220cf4a2d825b11ce1dd406387888ee31dc45098a15144a288c50b82c9143d1dc612c825b11ce1dc451bcb5b11a9239e45388d88ee31dc415680c714ed1dc646688cb287a23221f6c72f24fe0f648ce434f8e5a142453542c98a0a50f4a23837b02fa2612084c2c9069e042400f8792869f17842da85e8859317ac5b4807907a24dac8978b85016a0dbc387872f04460b24168ca1314460d1450642c980f2302489785eb16d20f449b58b85016a0dbc38787270e5e1adc642825904b6097416483b71e810b2619a916306ba3d02084c5eb16d201e41e8936b225e2e1405a836f0e1e1c9c39781f718120fc40848313190a088c316827b05a204748d483ed04ba096c0ed86f115e63d0479a82ed019607943b0878105920d3c1db43ed823a076c50a8a1f1426289451181e30a0a1d94a23877d130a0afc244812927e22bf451b42d18bd62da403c83d126d644bc5c280b506de1c3c393872f280232142f083f104461adc60483ed092e458c0ed92e7228a4a84300835d05a216cc56c8a13144a288c50685bd1d8d088e03c85eb16d202d460483d126d601841fa8c6507e250048978b8502120dbc38781f70e221c9c39782230ee218d4950821b114a2bf447382a703ba2442473c8e711e6239447688ab0a0a511a57ec1bf2581088e91b85eb16d23194a00807907a24dac8978b85016a0dbc387863525421c440fb8c090d6e042464281f107ea018464087711e46088a3b8c2a905662bf45848b0503763122111d3b700c2229464588e711ca23b42828349242a1dc41114c8b854e3c6c49a893f06ba1414a13832e86df44bc5c28b690d6e17fc1b74ba991ce0acc57e436f96d21adc60483d126d60dba35bd1b107e20a3a1b7c3f1225e04245d4824306d60dbc35b4c89856622aa642c02d0f252e6e1c9862293bb188c4ee8b9a990307143978b8b86964672163c1bf058d02d62f58c6516d2500405a84970c6d02d6029936b00f217ac5b48c6507e230248978b8500da00cc0168ff702122d1ca0083d10bca18d413c914500221c9c396912d08ae12cc2ad8b8b016a13aa638d41b18e22aec2818aa098e3141427f8aa498db0e049fd4c6580f24a949f34c51a79e05fa604d28d254a460a5d4c00f0f252e2e008800f02da0542566cacd06021a32566cacd1ef20bac7b24acd85d20c0c8004a37a78e))) (q (q (ReplayFast.packedGroup 6 0x15b458c831928762c4a18cc569068628720aac13d09e614bc29d818306f615a436f927d06862ada09ec1830ace15ac2b4813d194a2c7464d83ad07662f2c6198cab195206f427d868110a104f60c1837b0a5a159c0ce81a5027a055422e8b25014e47841d6817f182e2f4c61d831906862a9a18ccc3b0ad6328c5e987250d5a06f418c8bf703561c1c3d687a30f2a4654161832f06661a1c27d8cb688bb060c1d983b107c32bfc47582b31431055658f83b3196104f60c1837b0a5a159c2b5819d034a15742b686bf0a621a9458f8c7d193a029c8f083ad02fe304c5e68c3501c64b1c1e2813d0e320f843748bf302aa07c49128c8d09a61a1c18e879908ba47a46b382ef0cee36b222ec4cf08b6134422e87c70a29134e1e281ab0aba1c1c6ef832f1bba0b0c22e84d30f2e4652646c56b0ada48949638c8d1c5e38b42878e29087637ea646c56b0ace32742b68c7d07ee31723cccdcb099e370a0aac1ab0ace1c1c19982c3232a1e643c68155195d1a1e18e91e90242361c33b8c9487c3159c1a18aa0830714b40ce81a50ad2060c053868719920f846468b250a622c72646c53b0a5e2cba1f0c1a50a5a06740c18687191a33246688ccd0a7614bc37c819d0ad22f741c483e1188533360d2852d033a060c3438c8d1992334437c8ccd0a622f4c1c483e1187533362b48cab072e2f2a664cc8d034a14b40ce8183014e33246678ccd19a337bc2248de8999f159c2b5856916522cb424f8b1e999b1a1c6648cc70ace0e5c6668535179933362b3856917b53326646852d033a06940c092c7030639442248e0c991b1a1c296819d034a06049638183014e159c36f8c8d1be2333c6648b1f199a32c2667c5670ad22cb4665839717b533262b3856d0a6a325ca07897e991b1a1c36f85670ad615a42b68cc9191a4dfc6434cc98d0e1b7c2b38cc912ca11fc62e4ccd872e2f32664c6df198e159c2b4856d0a6a251a663c5670ad615a46628ccb093e32c236fc56d0dbe14bc2988c83090625aa36fc5690ada1b7c24193868dbf258c29d89788d0f14b438086f90dbd0c663438337058a0c641ea4cc19bda37140ba82ed1a9932f66bd850f1b05325664a8e749977361c9bd8d34886f15ac2b492c726a240ac21b4c99802a01b264ac2ef1b99324e73683051b05323e6478d631a6a0bbc69e4c8fa74e374c1768d90991718f431f8e0d26a23702636c6690a821b1a635c61b0c6d31967bb83051f2920ae15082b3147119be61891d68b5709bc0b8914a846318fc2db86c30bea19bc41587730f0208c2081c5ab020613a2555c5bd273d2aa630f84990c6d2a561828f8895171acca10488b89321cb48aa407ba6ca450403d460197662edc2798bb080b7016c9e445738ada15a42b38a9515522aac09d857315150906445817e8117022c3008240989306fc0c04c09837e47f40be4a6f94de50bc5554a6fa38229ec0de856f265e154c5548aaf153a2bcc526852f068a15d440787ab14dd2eee80d82f11fe929be3d6838906fa286c53791e3146a0a84468475b83764fea1adc6a706b51ae615688ca8d1311cca00457d84b602fc012857d185d16ae27391d70d120b62126c24d0d724f5a1ffc75b07fd168e2d585a30bd12e6e2dc92ca816318640584b858c82500463445e78bae179a56dc26b239517662ec948690a30d148ec92e8821304244284acd82124a9a2c7c1090b1d1e1e0848786829b04240a6498d821251ea09fc109027d0506084814091cf04245dd4239821208e2447c109252d2236084919691170424944461b8212186a444c10922a503ee08480fa81f3042407c401d821200722d9c1090b65220e44191268d9704241e8894b0d964ada443cf091e492156360860a8e8f216c36087470e96209c412866f0b2e2152442c25b04ba3d22441c25b04ba3d7a2d4c6690a761b1a1c1c38308a1068e0d185a88f1306dc3c448818986239a3abc6830ead11de1e9847690ff0ea493c45b186f62b320b3c1c702cd0b4e2d882d2828f051c5c245798e4a15e21afc0dd06bd21be397918c83ef159c0fb45898932162241ec081107921ae01f8d4e90cb00fc7024861807e33ea42fc03f1ca91d6601f8dc68e7b00fc6be468d807e348a33dc03f1cb1199601f8e3a8cbb00fc72745e3807e3972234c03f1c55006e084827b0036488a0c8c4fd0321059e23481668b430d1483642ab848e0aaa169c68b05a50fce1be94048707115c2a8843886e71c5c3ac435b827202d20fdc73d10c2006e00d81d503ae46c40fd41f58a0251220e9cadb2031006e00d888710ca0acc437401b83b2075400d898d1105006e1b9801b110a07640e981d7111a07d444082c507820cec83790591fe6223c1d7907304a621fa0fac88d038a0dcc0fa801b110a0cd4440886f0782223c1c1888b0bc621fc0ee835a870718b40fd41f583ea0dce00d888511020e0c1c28373111d07d644081f50cf6223a0fac1f506e7470443541f59112223c39581c5233a07d4444888f1102071400d88850696220c43782c506e6077443f85e303f50dce0ec81d303aa3d947ea811d042e3a9a0fac88d1112223c44086650cba006c442885f03b2074c0ea81d701c6039418280e705e20bf47fa8fe51faa3fcc1d7834b10fe220c0fa886e803707640eb85a110d616c42d1888100360fcc1b88373111e0654379839907be) (ReplayFast.packedGroup 6 0x69411dc33503561c1c16f85ed065d069619a86f9033a467448d823b034a0d0c1a3811f0f5a159c2b58c3f1e56311211dc91b047603540d2813d01261a1c17d821f1a11069609e8093034a246c11d80d50ae61a1e6c882f71ada05e4079803d1ae515ce0d2891b0476035417d82f31bea04f4049817901e60dde01e8e2484771a1c36f8dd2834b484419a81ab033a4e3442883350e0e06ac4a383310bae20642de832f0c9a16cc09e8093263a1c042b581a50ae6361c6c18d351ace4d7406a9377099e35b40bb83771b1a344411d8269143515ce2b5856d066a1c1c0d5894706624894197864d05e648cc09e8093263a15ac36c87971be637ac6f884cf14de2a742b98994928f0cd40d5819d05be04ba428c335027a024c428879712361b644a382f905c22aac69e4947866a21443cb813d0126246c36c8d3505c62aac6b4491b9236364417e8d3492370be417d8d6290a30cd438381ab03e20cc416f92ef1ae60bec71247c7805e03ca16fc335027a024c891935d271235a416f8d6c8f5b39d417d8d86894b1ebc3ec84a48f47094c9b247978f2e1e8c69f82f31a811e8e17c82ff1ba91e5e6b58d3505ea35b2392c19d25ed1ba62b5856d08151b7e17d8d688d0f0b941708d908c7309e413a823b0771104612e821d082115762ae8e128b8b361c17c8d568b33145468084151ca5157620b8cf28a2b105c2098cfc896b12d421c44d3899e1002268c97f157a0aa4599445d8ad215ac64791ad1926354a21bc0cb1a6d04f609e83b18b7a179433c41d18ace15ac5798aa4830737146e4845b1b85055601e80f2827b04f429687010df21b6a09ec13d030605549b441838ace15a429b81830a5e14d450341838ad2159c29b8a030a7628020aac13d0ace15a40aa89f713f105562b385690a7e14e4652413d8a5a1c0437c85670ad2060c268813d0e4a2f3209ec4370306055472681d1027a091c182914d1af505560c181d10a5a06940ce815502fe028c09e824702a64e14221859d0b5a44dc8fa8e251c1a387c6b986c12075060e21b81d10a5a06940ce815502fe4c740c184bf1c7e110c70641838a5a06940ce815502fe060c98e81d1027a15b422e84d30a2a15742cc825d1cd24e1421f862f1cb60ec449c84831855157629681a5033a05540bf81830b8a10dc6bd93850b3a16b433c44d3827a060c2b384d288bb14b40d2819d02aa05fc0c185c5086e04f4123837b0ace1afc31793851af6392422e8253179a36d4a058cc0886f14b40d2819d02aa05fc0c185690ada157434386df086e171431c8c7b12c6120c6bf84491ae510de36f855d0d0e14b40d2819d02aa05fc0c187010df215a437484370e4b2f2c29886db17a51ba62ae8687084604f40c186e91b2232f428a86c11b191ba629681a5033a05540bf841d03051b7e2ae8687084614b40d2819d02aa05fc0c187010df2159c2b48bcd194a143c31c84371cda39a436d86c1196110de2b58569095a4acc21b468783a214b40d2819d02aa05fc0c184bf09a24c742e28d828c731574211852d034a06740aa817f03064c742e28cbc8abb04f42b385690aba18e429d853517b607745584639827a060c2b386390d0e1b7c5f081dd15791b7e2b383b1174e077453f46878ace0ab448e81dd11a918e60e8855d098a060c1bd85670ad215b4297863912f2246c1d882f9127a251c93e4639827a0ab4297813d030615a431c81dd14fa060c2b483b1156d18e65ee83b11749157609e81830aba14542ae81d1027a060c2b384d30b3218e41d88bd303ba2a9a31ccba103ba29e22ccc599055a245a2ccc37b05f20bb43d687a30f2a4654156896b075624ba269c96519620ec4269455d827a159c22e8bcd03ba2a82269c2ad1869117609e85690a6216620e8c52d034a06740aa817f027a060c2b4845d03a2354c26985c51a6a15746a6850f0b332f2c0ee8a9e8abb4d8469d82531abd14562b4896319560ec41568c3289a705540e88d5308ba14b438086f90ad2358c2698d4d0a1e357c36d937089a705546b1845d0a5a06940ce817f0e021be42b3843f1abe1b6c6a886c10dbe32c20e8c45d0a5a06940ce815502fe028c09e82470ace15ac2b4856d26a240ac25691b71a7a358c31c85ad0b3e35240e89385226e0f946a68c8f1a6a2f245e68bcb177e16ec29883fb084a166222ec52d034a06740aa817f014615ac2b484d31aa640ac22e44d3897a358c9338d4689a3055422e84c9097e39b49b68e2488bb358c25e8d5326da351a18cc4fd1939055609e818302ea091c8d581550a5a3c549b0930108a9055629685bf08aa4d8478a413d88ba04f418c853502aa14b438086f90ace06740d2817f0146029c5998ccf0db64c749338e0c88bb055409e81830ace4b1c22e83b30762333c5748b0509a2377c1a18a1e89a3159c2b58b29166213dc269445da58e060c09e83190a6a05542b38b33198e2f841d6845d1bbe1344269c1211cc113462b58567198a13dc66a445d8ace311c1a18abc8633055409e81830a5a159c0ce81a50ad22cb405383ad076605fc5ed8c4106320d0c55843198ad2159c5ed8ccb0cd2159c2b58569223619dc6f181211ce9055609e81830ad214ec297831908ba05542688b2f075a310a268c3b307622c0a22ec56b0ad232fc1d98b2686332f741d98ae682ab04f4279852f03060dec0aa83b30ad2)) (q (ReplayFast.packedGroup 6 0x139603b923a81a301dc068411780ee045a269c07725a1133e03b8dd6890301dc940445d80ee4b0222dc0771119036e03b80da809f01dc027442580ee457a1ffc0770d610fee03b91f287d301dc43142df80ee451a14ac0770e1d06c603b81b083d31c4c0f441af837e256c097419d85360a7449d418380ee016c20641558c62104209ec05124c5024e1c9924080ef01dc97d813c80ef055438586f90ace15b40ce8bb7175e01dc70384810c6e2ee203bc13d17ae06740aa8093030638049b0807704ea2b8a0c1c0931a3e060c712813d17ae35cc2dd819d02aa15b45d7936b1bf615ac5d983fb112615a45da81af191610943af876122e2387a0cec13d05be384c9b58dfb052a01840aa86f9033a15b409483e907ee0ffc21087b9101215e48ce8b9e87ff04f416f8e1326d637ec09483e907ee0a540aa856d091224521f4c13d05be4dac6fd82950ada15ac0aa8bc108f604f403086f9033a10843dc88090af246745d14377976e13ec5d942df83060ffc09e81550ad615b49f38dfb06ee2f242b3856d09f20fdc63e41ab89f232820d2c5cf0ebd060e90881831c264c74706856d027a4f9c6fd84cf02aa159c2b58bd5179213fc3004183a5fa04f69088182812704f422580928307060c0d581a51c2506ae0d58d8702aa04f404982df0ed2384c2268d2522e239c216fce530356361c68082df0e7e08742728e33008e009409e809300ce0304692844d1c250b7e16f84e5034a1664719418383060fa416f84e5034a145467b43ff9c4a4eb425c8d47258e38320c1c18307d305542b3856b0c010dde0aa8bb0830704f404984170832060c272937c860f0d244ed42df8aba060a0d5d1e90356067433c429582aa159c2b5856d17860fdc5ea423b948e07465ce82b3122505560aa8bd7242205548f49398835f0f946fd4155a42205520d2c13d088e024a0c1c4e51bf505560d7813d012606ac0ce8377025a05e40aa818307d20354079800d0dd237ea0c1c1af027a024c0bc81d1007a03cc06a84e51b8505560d7813d012606ac0ce8377025a05e416f8295047607442b5856d07ea06940aa8441007a111c07980d51ba6372c3cc8183097231e20d2c1af027a024c0bc80e3052a08ec1bd81d1034a159c2b585691b22360c18384b9099e1e3c64d8c9d0d2a27d20aac15507d307446e04155835e04f404981ab033a04b40bc815501aa03cc0068d151b3e15746798e0d0d0e1d0426942df835e074409e80931b9a0b7c6ab817901aa03cc01e8e1286ef05541bb83e9023a355a1f4c377047605542b68573191e11746b18d3507d218f40e585bb27ce1b7c6a48d390096173c6a3856d27ce352409e8093088e11046af8d511a9a17cc209845b07fd15ce08e815486ef0a5411d856d19260b7c9f38377099e38e41828d7686ef08ec14a8c93097615ac62c856b0ace32742828ca085bf08ec73a83051b0d08ee2e281af85be06bc0e885bd047617b46b4423b85be16f40e8823b0bda0bfc6e092ff1a790b7e0d7815503a204f404982df1b22374c6fa82ff1ac6035412c81771a620474684857306ee03cc0a98e25088e3a0472f85b9018220ba2b9c2df035e08746c842df835e05542b98d6d060a350416f81211be50b7e2b981af1ada0c146a08155023a0b7a36fc0511a290b7e16f84b90ae604f4049856b19da37a4272844d088e37ac68c8def099e03044b04687804a011410980688ae70b7c0d783011ae60c041818d3502aa069409e8093089a047465d84b90dbd0b7e0d782951b0639b41808df0852b127498e92c708b906be0d781d123a237020d7c1af23a238940f7c64d1b3506be8e881af060637a20d7d1e923a2351a0aac1a50ae6378c0aa8dd506020c0c6b591e91a7d05560d285731bc607446dc813d012606bc6b583051a7e03540bc81551bb506be3b181a517ae33ac0e88db9052a34fc01185690ad646b46ef80cd0b8207bc68b83e90e1606bc6d78de1051e1a1c6cc85d705be07b2343c073039e011436c45738b7a06940e885ed1b7107460d281ab033a074417582e905ce1a1c2b98d6b17ae484409946878d0e358a2b9d211035606742b991e925e604b22b9cd351b0e047467485670ad613945f384171aed074616181ab033a074407182f10ae646ec6fa92f30cf34844096457383a20bc42b991d11c4a171609e91cd012515ce07182c3027a19e404941d1858604f404981d10b8a15cc33cd1cd191d15ce38581af17ae17048a6876319ce07bc2b9828f1a76343413e8217017e23022e2c1a50b8a19e48f48d6a8db31ddc3024679827a024c9ae85c50d0e47a433c86d923d24b1c6c184b9023a35cc36fcce91a2204f4049856d088e11042728d7f1af635dc060879e8db304f404991e9089a35ca343d1e91b211716177813d01264d740bc85670ad21a1c698855b027a024c9ae86bf1d02099c2dc813d01263894223844109ca397c72685c51c711a1e09e809326ba04f4049844d1c4919e60d28cba83a335040d28dd5024237cc8f48d6d023a33b410e81d08b8b116c11441d18ace15ac0e88af30fca2aea0d2c1a50b8246cc2e24295827a0a5404945c5866a06ac39281a48ae7170438581af1a7235042eb826b03da0a3c16fc00d041108ee09e8093239a19e43268dba834b069490882df0b8906960d285bd04750b7e27881a5066a06ac0ce85bd025e) (ReplayFast.packedGroup 6 0xaac0b785ab15b23c54a48948b06ba483403b82a912552ac602991d723ed229e12388a7114916ae31085a312964e4c5588c13236a45442eb845b0dee04ac0e385ab001a5224a4893af06ba30768b1850a982702dc3f9870095632ac40168130981b0f441ec800f002a0064a448acc97ef4ad48a848a19142115a529c54b14a52fce2a5935e97df0d7416b85ad275d2f76442833297b71c7490592ce973f091c0548039048e09745cf863504b529ae0df887687d71cb40e38a6a84b7455c1f5825a97971a442854bc1843a30e25dfc21d042e3f7a5ddc2171efd2ee690792d6976716f428a86748f631ec4349425da81209743de4ba38baa524a5cfd41f04ba43d477c841921d10b26164823c96bb17fc5ae4b778d7650725aec365047d2cf62ae91ea93d730345f789eb176d2ce639383be966708f478a4b2f803202f2596c00d22761a52595c69504092ca637e836106652b4e75e825d1d492ade3688ad295571bf41b0832e946f28dc15382a9127d26e61e8828d051e01544dc4a3580aa082a0fdc01503f526468078ff305e23d9a268cbf114ee2a4c4c88a8c812305bc1bd8247133a134446d8a93156e2b0c0488505268d0ab652282ad118526e61fd820a830f0c9414a4103830e040a243c487099243f412e9026890f28d4243911483f700340fd475f9556311234ec9b90ebe1a7481e4b2783761d6c3758e0e963714d46204293928a24fc4888943127a14c414949eb878231ca497c9eb17ce318462e934718b5249e4b5891712d2249c1e0892e881b10340c44b138a5e14ec6214b11a6be153c22b4af581b647aa569c6d70529228645084509413428426490a493fb32bc65b853f13f92816504853b1409263626384c521f52216347868b0b65214e5698b2a8d1322149f245c58896480a243c4c921f1103605f888686c7498448b42c986c606c20b7c16f0557091c8a64261a17a3b9420a90ba84b702a400a91570819096604280bc8493022c228410f821e046c0d841d38bbe0b220b7cb1302de112412c9011162605bc224825904c2409207dc20b027e03ec0d8416f9626074c040824907a2091c2e2825b005a05bc95292b7285e121c8a881a1033213920fdc017131905be589825b005a074c040824903f6091c142828702dd090ea48824284b7171412482ab0d1221bc12d824e8d13092495284872386214a2e2c259202a098481942ab83a609641248287055618dc437872704b62c442e28eab0d1240522e2c2611d6a40cc0628af484b72c4c12c82490b8a09847559015082a404412d90128b8b3ad48198415204a40a412dc44304b50aae589825904920aac58d82611d56405420a90110b8a404a58dd025237219b2586c70f054e0aa423dd13308f624da0e9c259161a074a02cc08100b24a6258cca871edd2c4e12c8f1a95eb254c1c8893484b711cc02b425984ba096412d8f41218216fc57a4689818a232a2e2c4430d11116e016816f80a24adc0df85c480b30204212816f00b2116a127c24f16230a9c154893495fb06fc3d84947a12e0c147cc46b981aa246a127c6b914ed092e4a390ca8493093c13082491e36091c1258afd1fdd093e1248f1b048e40641278afd1fcd2c3612582611fdd044609181110361092612d825d0492096412390631e822bf6a48938a95f7004448d4af58cda4302579c2fd20352b9e09f81b0958f035400e4ab18b4602a407c916c95570cec5f44a1d95ea2b74570833f07ad23a650e88e8954f03b43b44a9fa55a1a6a54ec2f904364b8a54bc6f50e0a18da076c0270ea21d240764a8785f20bf481a46f992461be45d64a6f853a0acc59c4a41920a0a6c49f4a1d948228745864a41958e11fc58d48e991d223b251ac25d049e3fb250ec483162928662dd802b239d1d1612d874493f345ec42a49f78b7216ec7e84745818600a43a289f580521c8a4f6c2670be615fa1bbc37707ad05862f98160932b1cbc2f485d10c6d07ce34181f292ff45447f4829092f30a8451a48fd91fa24d414d88ca92bf4d8c48e4947860a3ea248dc48105b1234e8ac85d30bd1148629081a2911b232c2418a8690c7307449a485190a2218c64b847f12fd218e244895e90a3254c62b848318e920be1b582768fcb0a741598b5c8f5b1acc0a8479f8bd2524426983cd04891e66a27944c8f2f126c2f5478f951605421bbc3770a0a13f45ea477787961cbc269475f93720c14176908a8e833f1481782ed210d1a6e34d8b17162213ec58a47258a7e14c44f6470f967a11fc2448a968e1700849824707949e292c57d8a4083e707cc1a0914e8e0306648c943cf879e03f40d846f985662952374c71d0376018c5bb434f869e2eec7b446cba3fe11422c3c2850361155639485550b0d1ac60e380ff27f11a5602c805503611a1e9068c69096119e617893908ce703440b181b08c9f3ee47da84bd1f75192604381b087df1a9c1c383ee8c8f07040a183a302f9190e339922f0c8e19243198635052907862dc81e080ef2fac52083d7067e291202dc07700b5176603b85d8848301dc120460180ee51922e2c0770d95147603b851c8b3301dc469457380ee2bf21ecc07707b1042603b81088adb01dc321423d80ee08f216ec07705b901be03b806e8ad701dca47456980ee4efa0a0c0770281159e03b93e280fb01dc03e455d80ee193a28ac0772551))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc047fd438f87360e3c5d6491f923e294446182a5144d247e48f829d056e2d1248fc91f053e23d25c0cb9f05b5031e06392ba94a747ac82646cb846e30aa2d2c5a50b3a1b2a347c68f178927fe0a1808693c7022c78a49d794a6115a4c0c9d713fe0e044f147f993021fe2514c2a51451260e4c1829f056e242a4c1c983053a2e025bfc99b15762b0c60d8a749303260414f82b7121126065bf829d13011fe63fc8abe98734ae44474c2b840616ca02cd31f00b1267e2a0899e96ab03f45aa423185d608c21adc38506b5304e1cc8c6c8b531c5c2d44141837e05020efc21d03bd1b9e048934e87130e2437346e989121ba23d1c5b90f452f0638d92e0959b4b9c56648898b46222215dc09105750b0604882c0857f024415f4a3780762f0232ac655146d2bae0db91be8203040457543fb83e20fea05ac39901690f661e583d88acf0f442b342bd80520af20efc02503bd15fe133857e8ae30e142b84b3f8d22504a11cc1d9047129e617f83011f45263647582b315fd1f5e53c898d0fad29e687990f709923eda467cb3f053a245a3e7c7cf119d1b2e2d686ca919f233c53c42a985524b92467c8cf054228ca5abc72d234923f647e829d05662d5a5c7c00f1931272e34185a091cf239c5c7838d0726272a5f7c47717dd303e31986350345303610e8efe97df2ff46144bb9977217a25f5c275173e09125e0d39b26e92efe25f90f097633b6410e9008973f09d41ae8278971f2e9c1cc89e491cf281c623838b17c10a0e3898282903320644734b7d882e42625bdc55d09d52d461d4824495f7400c10e8ed094e303740d847238e464a0c8b74319863232ba52ccafb03d9052e00c814b27051c2603b89f124fa2a0c52c8a67150a0f04522456b81fe4ab4384856a94c327444e349f194c22af45278abb078229c24e8c9d113e1093613e824c969b2df45a68b7b16860f045a849eb8e26198c34c48a393d631d240bc8a3171d0fce1f9881693ab16b42ff8395052927464ea89f30782274259ac9f118ee1d546074087810e0912596d0fb243a193a58cc56f17ce06ae27f850503552bb64e38b9d07262ef2429c47720a1036e06d8598881350042ea8c6908111d4e576885315c11b9e3a986e716152c5e5698ea9042e3f5a58ac70707752c36310946095a7083c10e821b1d712a7e1a388a716112a1e802820f208d28de1b082d69407024438349ef977e3b041078eb293d30d842b449a19dba087480549938a2a366a383c70713262c542818b30932713fc2808b16914f0d0c1a483d690a70e4c4d047b18d6a48023a9c38d071626da392c4f1153d0fee68983fa8e0f2c3c5918505163d19be33786ee8d2727bc39289f30a6631ba292c14d0a491a26923899287230e244e28391139d189629e853b133915ae2b594930b6516ae310946a8a5f0f340d8407797d601da295c03501a114a62978a0289c7166c91644d9a046104c80e44879d0e3aa41338ee0872f14ac377407780ee0f5c1a48752872b174c349438987120e541cb89e888b72a5c19742ab87ae138c5d842a996322a1c17d8fca854f01f49c9425d882e4f0a12dc1c527b1093e4428b988353512c20a90dd1f62130486b417b8e0e2952037c5d30bae01bc41e91b0812302442f5416f834e183c1484091855605bc123824f0796071439788dd233a06a4a4880911e2a30cc2b6808504ba0f62048c16f049e05ec12388dd0e5e18dc0d4949119020f2c0e2919d054e02dca4491b117de112412d8121055602441178a470552244a048c24f079605bc0e2872f233a06a408a807d048e23740bd8c810c6e524415380b7291246c41ec867f29160e941d18bef253e10fc225924f0892096c0908479066a0aac11783d701220aa448e8ac9115d02461eb88c30e0e0242153c56d186646d20bdc2ab049e091c46e872f0c6e06a4a48938b190247940e2919d02522b4c5e0812110a6513c1e5811500fa11240b7825b0bca0a9c2b6845b02f6121c59a445b81520ab68ab8ebe854f0d7c117425b8e5e0f2c91e8bb30d9e1dda0d4c25b049e3204123816f0b460aac0d48f15038a1cbc8ce88dd181a09762e985e90b7e1a2212dc1a90556091c12788dd0e5e05bc1e581c519023c545ae8777052a52442f2946718661ec20d4c247049e237439781c5233a0f2c0b781a912964e4ca488c13236a30cc2b341a9849e32048f281c5079605bc123949109b24e2c0d4802d227613920d4c2ab1fd6091c12788dd0e5e18dc224816f04ba2b4c2ea825b178205ec0ba81a927622fc2149c02f00d9093e15582931e2a16ac22d8247266e0f440b79491049e30cc2b680b3017646f434485bf0bd2174c03781f70c6a2c349d542938b56116c0938121048e4cdc1e882ab02de0a4c2eb920f165a48f42df8d15045e0ab415482a712210a4e123933701ee05bc1239337236220f4a48948b254a1894127845b09e216ac19a88a70c420f441bd8a37161a4fc45cf8635089610fc14a84d30a5219fc91e923923020a4a5cfc247266e46c40b7835d0b56188431b86f50ae72fdc1a6445b8556116c7ad88a7049e14141f58a3688b7091c0b793370c42252c9c985ab0556168ca48824f182646d48a893af0bae116c3078573173d304e0cc81a7016e1fcc09645ab848e05bc99b85ab1826483c2df8c2a9867021c9ff4c2b85561a22609c247266e) (ReplayFast.packedGroup 6 0x19fc5098a2315c226124b6c0911426288c4c28a0d1396283a3afc75f066e0d145fd470f8aae142a154c2a904b632ec03b42a985521c3c65d8f3b04b608dc27891e923fa25d40df817f181214b41bd8c6f0aae25b24bac23709e23cec12d8c6f1192236445488c51396230a387c03705510de644291588553085412d8cbb00ee0aa44c0823709e20de479d845704f2232446288d9118605e46334379842a096c65d8077130208dc27880a706f246c407b8be3046609bc50588530e12031476843799302029c10a825b197601dc1548237023613c44e985e50d9619f41bc92d90ede1c3c2e8923d12e90de612d89d3014e02942d79233223a09bc1dc83cd06f20684068498184b632ec03b821519462b644c04ca38552096c651803501de32f656693368553096c65d8077042a04c438084f122a24cdc4e982a91e76114413a82791192231446c9323074e319e34185a111510aa612d870122a232ec99b821513a604c427880770b46027c05280a701f204ac0e385e50d961c3c6cd82a88e1f1c3c8ab8727141612246334cbb952e456265bc01105b532be46d88c91d8e2362473c8e7091228ba654c0a1013625e607c91ee860f0c1c4bc4649810a1922651cc9d22310786305917b03c132869c78764993b00449f642c98ba6133a051d46705910276051809d01f1326e03e929898af03542b44c23a14a0c044e94ba391ba18da28ec4dd0a392df65be909e90e747ac1a945ff86d617fa438ca551486293c4388873162e26225bdc5f308212bb62fa84f294f73bdc05f8f469417232446a8a0b11b525b64b688c8945f486ca0b88b293bf277c57649e194123e6a4c0cf3b117d093679c8ed3208e417c05f824c90c7218c61144258e1e10924bcc48313c123f635a83b485d70bac1818f888d9723f451743eb92f229ea11bc3eb046d1a2e5d185b30f0e2dea279c5b92686079a169cee3060a3a5a127c55d095908de34585d70dee04cc0df825b267a31e4098862d03ae091c8f4916b24c6082c31091b5168e08dc2cf85bd0b7e4dd48b18b99251a1bd437e824f14ee1ef4a048c5713420b4c13783b91e8e1afc1abd17d1e590b4e36e8853217d093e34585d702621bdc09981bf22d6082c931862103ae31e45a3933d23d208dc2cf937522c6096c4c08c7109e60acc1ab4237a36a08dc3108b47046a096c2d186cb049e0b4c24080350e4e0d9a64cc5bf241d260634585d7231617a24bec98109e63b44062909289e74494279896f09ee25f264ac62118711b2e2d186cb2369276e4ed82fb05ca3a9a4edcecf05c23ada345c68b25de04c2345cc95026247a412d81d7213e276c03b9159241a1a2c06a911917012fc62b58bf0992f4ab45f84c95826247a410a8c70930326044ec8501070d306e5278a551312306c5214b7d96fa3b4a517ca2f1195324e24b8408991f4f0413c4c8d95060a8451e4c8b843608847574037806e476a335d1d70cd52b363108acc98df3b4c10b904694ef312c53b8a47068a2a4262bc37717e20d1c1a18f19189527e62dc89f903c5280e55d8a7f068a293a4edd12100ed13ce28084f312e50e1e4ed838693e7005c63741d793e6075c1f18b0693e7075c24d8b5703ad0ae64658a7705722a3a2ffc5ff0d7925d662b9070911b25d44f942b185622362212c88d1519092607f91d72926082a0ebc5eb03ae138463c91b5266d075e2f5813118f2075c27091ab14060924890842517e23d6c5118a13143626143408ae18b422832212ca0303f2475c02b8091143e288c50a88bf0a0a125c7474249826231e40eb84e12356280c21280ff174617a42df824908f22b8450f8a231426285492d8a0e84932a5c276912f22a20922212c4e1026246ac5018ae1191a287c5118a13141e286c45f84790372322a0ebc1d7006a02046d380f9084932365018ae1143e288c50d88bf09f63a3a645c33f26e531e60cc921e98ef29341eb84fb149d312e4538c27068e2e72570c07715b1280e09891ab1406268254fc8a7153e2b8258bc61715d526864d08c4b0442268206dc0db03612b4e23a80b924c5085658b8ad3042931d626985b28663221419846a98bae1aa2639d30108a131be00a81510d2923fe2e085e68ce323fc8f2466b9d4613b22c8c6710b2219aa62dc2c322c5315e85982ef201113a67548ee305de0c1476486b91d2d139e8ae912f09ce13a42ef8ea29897086c758410783f208146188207020e524a603cedf0d823b824bac975202e0bdc81e4947928e400a4f9d00b212a0c0485b49e781b20b6a294c5370a7614a21c3c9e7180e0e1c62549df93e630a41cc89de8e231c4462b82ed060a41724c0cc5b13024d6c61d49f3871a0e2c4f94c11980a0e146234bfd97fa30445de48a187062282636d07705da3ea262ec30127ed092e125901498b726041c9837f182d2efe7c29022965b43ac177907c8b6316c48134b1189723d122d8d023097240821a7c5b1069d279e4ed89e694e32c44228417382e605b40d841718d9e134a0b4c17102d206c206cc0d914e129a65839151266d296e52d8a691521193e596864f09922efa62cca4524fa293a62bcfe51fe1310e1768305208517de2fb82748a430ebc13c40db8a42036a615d42d05b60da413b452f81ba036429782d6968b09d413c83a92645022e04583a12645278e12389e28e8f13243a3439b85d6)) (q (ReplayFast.packedGroup 6 0x1d4e36d88fd0dc10d0e634850a86730d0c19c8aee8a3f1aec948852687131e1c27740df8712037a25acd6514210e3e500940881bf0e3c3a9408981be022428f84b48e8f16dc3a342e9877e2e7c1dc42e785ce3fec174901496d7024434d4a5994e628ac15288c693a7274c52c4b4d814a3252597d19106420c52592c93d127e14c44a243919fb23ab41078eba8207475c081438f871e0e4248dcf1f1eb20c1478743cd879a246a591d1b5146a0a3257ccaf116462c9457283c115f12cb616d8b2f20d529be53783d696573c1c76682ef1d612c6e7ae8f3305de3c8255ec55f0ac61594643462599162ec2126c625049a2af258cc29d16c52bce1eb8b4d09f62d02570cf05017e3d62563cba70566247253cc19d120529be48e84fb1231274e53789d294b3230c488829b11e9253e05f8f0e928f251c4a74259850a09624f4c73f000e01a2379c93326ea44722fdcc5512650e7637989e8846309541184289874a0e720ecc5fb051107560ec8ac681f7075407d4a57a60629624eac5fb13a919ce01a86728c8716f432144d989b2407a4f4c6ff13d114d62808a568a53450c29485348cfb24cc33e911c928f03140618e9085130a24a334819a572080438288189267251c4998a7915e63da253cc2f705ea3de24a3c94714f2403c1818f66844f06ec113493385f20bcc17d8fae88cf119c28e4087810e2daa45ec0d905a922c6a0c88b112660dfc45e425f84be3f3a440c881099212f47e14aa180a2285a473c8e713bd11be2398c3108dd2a7ea16817e94d7259c23e8954947f28fc013802b1e3d28fe7b780291e1d1306440910509823f1a440cfcb220e12fc88744df91020d32140c0110502169c1cf40db89be137406d4a299f4a0c148614a0f965a407a1e6c3cd05a90a2e11a828a940f00940324a0588ee08324c1c683170d236e4c18a3f15820a9446d447797a211da501d47f016e02ec205447788ee50042cd942a94033bec1778eca93fb085c1078eae93cf00348ed42e798da0bfc1738f909317262c4cd49bd9df602fc7a549979776512a312c6250d110a2e00d828a919b0adc466498193fa281429e854119a925b65148a62895b12b4826494f9eaa02fc78048cd937a0a744cc483b856e0a745bc46238cd22a4a15cd16b01a22cbc07942b59076438204dc2b90c46253c15a8934803b026c050801c910322143d64471977a2e745db9447138d11be238846f0172514a40bcba124fa2f32311c2b70566309223bcbd128022224a2f828a86db006c147431f882e41ea0d1c31f06420db40d181b085d30ba47b743f3902e188c23b83f2902f11dc40b86228f5b4d2c1a644f59632140c27a8cc287370e6c7fe475fa03e412c1098ef286db06c41b689e68e1327ec24588b68abb15748f644f389e61c221becc0118760df460b44f3919a13cc46690f68e1f30441c6837d18311a263448aa08e1343cc44090fa8b8b2c6c6234535940e14d450041ab83562f9a297c0df28d10e6e1cd8ffe863314bc16c41ab83560c62279c4bd21d9092e1258c5d206a0c0c7b742d1953e0b42102c20707f61ad40f88d13040e081459583fb002a005c3d644e99952302218bc5f309e50aa61e3831707ad09362a08996846f456403b405f80be155c02f870f049a029c11b91e904e908de11b82a900be142c63484f10e1e096c23c84e906f60e9c1d9826b042a1c22274c70f00be09341abc0a723d209e219fc0bf1e2d0936535805e82031d7c1eb8ba7067e2e22043c08705fa0b947c540879f5e0b8c83c405f8e1e091c154825b0c6618d431694910bca017c12691e9042a040435f83a926ea483403b8d9b010e0f4427490a3200a0d5c79c4087800608dc12d808709d30dec11b84f108f218b4137849b087e3164851900509d24184208408784ea09140438085021d040612691e900be1794387825b24660ee408082332361040610a8981241a040488c8b9e849b017c387825b0c5a17142e0803704d6234c03b8c6f049a428a2e2c2a90e024544985805f06f608dc27894910e1e096c319863508f208544b683a902e2171413a8245003215a49068077140517161548215141e17148ac4a0f846e13c42f2825b0c6611e403b82d7140717341178c5882e305c491e496d8552085438091512616017c1bd823709e2096c319863508f22ecc4c0821518d24564a3994030cfe071c4b68a0313a62b641a28a0f11912b6664688d8930301dc85283c713a5017e154823709e21c3c12d86330c6a11e402f91e904f200d489a849b0896125c4e58981250a50ca4c0d1e904f25244139934d042a17945d9898104664dd4429920d0e11260610a86cb130201dc50191590cfe2b624e5d16b23cd017e15494910e1e18cc380915100be272c2e984cf191e00dc8ed931704ed272ea4885e9247a17043bd8c8e80bf0aa4380915129221c3c4e5920d01fa234c2e0827904e6324c995805f0473029411c4ad993a632bc6468345141f2f6c3318a8493974c2c15486330c6a2ecc38091510bca5244387825b00ee272c2e0803723b617a413b800f0022174c122919109660d4c3e749cb80ee08544c0d091184640124b6ca0b12da51640dc8a7e92db282c6468fdb284629fa387c25b12da1c3c07780f119791c3e4b691fd26161c0457e870f026125d60e3947292db453412d8215046e13c44b691590122) (ReplayFast.packedGroup 6 0x5d416f41838e5e455c02481a30796096c640863302961ae40868121023a2ecc91481c522d652248f382a706ba0974a2e888303050a9e153826f006a2e1a1afca15143e2b2451142df821a07141e58e9522560b7c07880ef15f2006c59941a3838a48a402483cb0e5e18cc5d9814b04b60474090810d19021ae40d1859b08f2126c1af8e9505be05e40ba80f101de28d422a835d159a278c383435f8e5e455c1e586b917660cd48b5948923ce0d7c9d282a70ce6027c59180bc86bf0d7412e945d11061c1c1d089d1114614d459a435d87760f1c87b41a3a9220f2c39786331766168c345849b03562efa0a5c3cb0e5e012431992291902096c0e2835f0c0219541e681a309020d740a580171372455c05e435f87961cbc0248633176608ba0c1cb0f18c631845f683a10782302a024cc8104b601245eb811d25f61794514923305b208ba0b3c03d22690126640872f0c6e2c3430e91552452096c0e283cb0bca17a491985bf0b8227dc0b38a11009204841d082d711dd059e79f818302ce0d7c1c88425141d27de39786370c3a17a42e085bf19021cbc9148a5b13ee0e845d14a5b99021cbc31b8b0d072127de52d8a4693633dd44d88f79097e40e24d8c4bd09923dc24cec9b1150a29541c5899c87c302441f04793804a00ac74e478784f22d4413a45e7a54a178495d42139f762eec2f3843b1f82111c7e78fd108923c4c10989f702c1179e7e58bad1d4216fc54f91d11ef2179c7c08091018a27dc9654213975a3a842df8a9f0426179c7c0416180ea3cb40b085f304ce1e4c29c8786953f3eec5d68ea1176a3c4c05f802101223f448e88f79043a2a7a5dacfbb176a2eee8e88f78976b2eb4750821d012227dc01281e30eca207c7e8862d176a45bc7e04bb588863eea036c1fb00d92ec636580311fee28a4566809a975b4bec7dd48858b4e168c44292d7099e0b6a5cec3f304c1257e4af847f09122f0a5cdc1a7065e28d25b7d26300bd25b65b78cac918b25b44624b87a3620ae24e2c03523b51c3638683d107960a8a386c70d0df618dc224800287672eb41d989c496f3013408b4103820612c21c1c0a70705076604281d8813b168c04e4b3994064aea598d48900bd2b2e77182ef1d91068e24081a2940b47442e08bd7081d21269458848936f06640d3812e936b2d5c0d545db812208747e9440f8bd6483c02f43d98b76009417d821f03c902060409043136a3b3c0b49089018a26dc80080911736423a106c091018a2cc20b4d0810102410c4db9001041e0244224843b088e3cdc8479085211a3cb42dc85f300ea1e4c3b087870f5e4b0a040c0811e6e26d45658ece81032e1c04081692106011c84789b72002087404885b91fa603145ce4169810226dc800821d16f2024450a8c3107e2176c137828e81032de46e88bb121060174a0080810c1e074c618912f07e2176c1478169129620f413783d9030e2ce42f540819762420c02e85d7081e50045bc80911ba241d48b1820d140a02ec040826f176a4e4c7cb4bb5a2c6018407191fd01fe06c40e28a1c976310545ced081089242225c3c4a91d9d2de68479079012226dc80085b92102112497d844d21123b3c8468631004a0874362917e966310547e94aef8e9245d2565d08f017e26dc800821d0122009454fcc2f0ed21cfc3a492f493cf279c93149b7a3a242024dad2fb21012006016913b171e200427249b382ea04640868c9a936326c41cc8393148926c64c4838d131d26be3958727160d26b61a6822b22e61bba4c6c091131926ae37a872f0f5926a651483cc8d2b1a54a44475d8b7a1b3491942eb85d63cbc7d1464198d230c4320436f8dea0dba369c3b315950d661d9875d014e0d6491a8aca8d9b1b4c366851518e91d76053875c934f16bc90044ada88a12b24d2d44b2886084c7bf49a3808a084c5774985953e0612455c02d09c91f9e24a935e8d5f4be48fd86af0db51026204822a8f2700a498a8b1083b346f40ec82948e374c1c94193648c5718ac7a34697805e04ba18cd1eb09e5042e08581408347068c18c44d58b3e166c9aa441f80621e4a0c7d2a500ad02664da89ab134626c404c89b3134e1cb44558503031e26a438d849b16ae497c284854b135a26bc34083f7093e13543f387b9083d063e4d589a3136202644d981c725be14244d686810e5a126492f852d134e140c436925d135e26dc24f87130cc21a5c41f87e90f76063a455c8ab134e018c4c24555838e14242aa49a3813226cc4d18b3119022692598cc891309268e4d18985115626d43ab89a68e3711fc45546898d121c849e2468995721c6c55d41ff8b9e07fa126c24d0d111b7639386e10dba112c2d7458791ba0db499b40a39866043408c8587014520463308811289113d614a83210c0106ae0d584f517cd2c4601481e295df009489e4acb8ab20612242cc4d090a2522514c011002e01b2500c04d01790e1e1c38bef0dd22762315cb111e95061e952862b030d271e2ac86e08cb31bd432c489f976e271c5ce889f1769220651490108983220426049fd8c9e15ec82648fd88961b822ffc4810bfe0a520ffc27d009607fa287c50f00f50b7e0b282de8d1f27f4565432b86561a3c5cc47878b724f7c79645d98e0e49f225cc5d9081d0e3e25c8ef484bb502412e838e86170c2c8b145a196622ba458285a11361))) (q (q (ReplayFast.packedGroup 6 0x11f4242403f807e2d9c1528c5e807f11e496c942f091611fc3848b7118fe0f24056886d266611e4659858b196a329c29c86a5007e03d44278bcf0732477207acc9f0e62329c09d81b3038e064c07a8b8b17e9096623c92d912aa25ac43689630d4a09644b0858b2665096623c8967120218541e492d912d625a4389803f0d02205441c894912ce25a41b18bc0847f2dc463f823d940651f2113c23306e2068442441158b760c1408a40038006189c2df87030df60f441e59337227219b4007879f04e908162eb867083d702fc0628f5683b313ec2ba409784d217cc03a87df2506025a0e7c0bf0e45072622b8455092e4d7a0e1cc1f15120acc4a441ad96ca2a1414e894482af3d0c0ab90bc834b0f940d24189888e3eaa0c1c7931ede008c757417b861a0c2407193a082e30c441878335252905a6372911682c3175c444414b81222ea450a41378ec21d9c39a88270806165442c41158056286469b89e90ed1039e386867281cb16e40b040dd835a0762045c7290115015602a825881b71c0c1ce40c9837a089a057c9d7114102a628e8b3c81470374615409596261712047c70d1935022e35993d480fb2edc5d784831225012639792291902096c024807d011e0a5c045803704de039c04a80af22ae032431b8a970c3a47941eb833501462eac2f480a90b7e0e440bd40c98e5e455c047829704b63204024807d24520e840458095015e09bc073824707ae0cd423c80a3015218b40bd80c9022902be24d858a812b3204914872f04b6012403e808f07420a5c045826f01ce0234123837b066a02bc06d8563012a18442e640db949a246414e8b40815f0f5c31680db015e184431b847901ca2e5448c89c917aa226444b927681cb0f5c07289f1123a045614e8b4281cb4dcc0db81bb115d02be1eb898301ca158c05740e78c4201bc59140e5972a27245ea83c50d4e04e41b940af87ae1c4c0578a4317062e5c59b84fb03e502be1eb87131306314c41a869f18ee29bc14e8af2812b0254640804907ae260c0479229074201f412d83350e5e4a7c55480a3015e194c5e4871309fa1a7c41a8c5314862e0c0f98b36815f2e344918bd9015e2f1a04acc8100920f5c4c1808f052e48a41d0807d04b60cd439780e5253e2aa40518095178e2e344918bd9169211fc27e831a81cb260c06d87130d3220fc41a880b18a6270c5cb8b9509f62baa06dc9cf17c229545c6892317b206cc38e84fb26e607cc23c918d169102563898699106a314c59b8a43053a243a045c095011618cc2e64095811611e4047829724520e84123807d009232043168095177a225448988931722298493b88a2812b023c14b92290742091c03e804907ae18b404a8a4f0a0a21c204acc8104b60cd402483d7011e0a5c39791570152022c23c92290742091c03e862d01922f845c48713012a140c155409580c6025441f87a10841032637487570a0a1cec1f28b8d170627044488616815322bc4868915238e2472051ca4716760a74489408b8e5e18dc30e918d2452023c2f485bf0b8209d40458450811f024402483d719022b7446f8a0d15c61d5c574929f0f3101f602483d7190249cc0488a0d11be2b74571875703922ba2024c08f0c6648a402483a5190201f4902825b079649cc4d9810d024204748a681c52922028ca45823d01923c546d080a91e2a072438340a381461aa2064c5e5011e18cc23c922900920e94640807d240a096c1e5927313660434090811d229a470419a872f038a081411e8f150132032433f8395026e036c96f89ca81b72c541af40c9a4e60f2c14a8ab709d61b3ca41869b01532cac58d83bb27b9023e02492730e5e2e8a03ed22900921cbc1e5817104b648a40249273074a1cbc64081c507962e8c319807d048619240b780ff13aa08fa03ec049238249cc12d9229229a1cbc1d28c81079607145d186330c02024404c80db0d7e0f4c31686a90e2246c4047844b234e02a49019157039201f48f381150e4a1a72047c14b042605a407282ed011e221c7b680bf00a60622054c3cb07a6320439780490d7e49cc8e09229074a096c8a68ba301b618cc30080c90122112c8d380a92406455c0e48a8b1d7e479c39281510ada1a72064c091013218b40648019002e3274a4482430e22052c047816904263db417680530819023e1f281cf029605a410980e705da221c7f19041011e012c36c414b812231942db85f50c0e206c41287730efe060c0a582f105de3d820c1c6050dce083c443414b9faa310c7bd40dba452012493983a50e5e32041e586330c02024447188f111c20b14040866711d50126914872f190207141e580490c662ecc0a585c117ae07b40f591b314ae47443b1801107420a5c35491b10386060c4938997167a4b6c15680da83870f1c4c58169042603a452f82c514d9060e64080490c6648a40a587630d5247445eb841d03063c9c10b8e88830702fc914814b23a21cbc64080490c66170452b91b307962ecc20e8bd70305068e28c845483073b2c4de82f11d35052e024872f245207140a584490b7e17a43bb818303463a540e1844702fd068e1e5872f009218cc5d992291902052c2df85e90eee19540c185bf241e4bec22484470936068c1e3824d04bd068e0c4821d042e27bc4438fe3130202fc9304183a5de052e39792291902096c0a581a30306) (ReplayFast.packedGroup 6 0x10ac3e187fb04fe102c70b85650ac211942a5849518f511962b285610abe31f465284970a9e32b44b28cb10c061b0c58f8de704d62f444b6440b888e159421587c30ff609fc3c180d31cc6102c8e88d888817159421587c50ed61d2c014826715be4c646ac816782a6059a114c43d1bfd02a621587c50ed616dc133854280b714a404485b7015208a402d8565087a102c6ff44298aca158c990405b8152016c70b42298ca614a2054c05b011214a48e880a90cd2111c2b28d8922e21d843d7842b0b1102a604485290b6e016c8e88565088e10ec6c482291c85016e29480890b6e159436084bd099202a402d8e0b23a210ec6c082291c7902a626186c10b6e159470891d1087636141148e4080b7022429486c10a5a16dc04685650152016c8e884651a6610ec2144465a3a2159421d93010b3e36546ba82291c4d016e6fc805b08a902a636085b70aca15842af84651a8a035c2ba8d710b02151c3fb87350f5e02a42158dfe8153035c054855c8b0300ec9c040a9808e15942b184030b9e367447f86330c6a02a22bac6c10052099c08f8cf1185e1ed42b28563008e0874201859309e9119621d91d10aca4bbc69984299a9608a613382288817024411440898a52387404484471cee13249778d5c8113387421d8e470b7e01d470e85650ac210a43e187fb260235742ba84471ced016e26d846508162af4044858100b5162621d8e42867f10f40108dff0aca0cfa2bac5610abe528a2b6c861059b01d4166915b0e1515a62dd821b1621157608f8cf08a731dac3ff4537905629fc14e8b5e8a5314a473f433f81220cfa294c5291b1e474471145298a52388a295c091268114a62948d2f0892178a294c5290bc610ec2be8e4a8a531f44683451d8d4e300a1c0c04704190df61be8ba117260e045e9417d93fe05f207cd2450319006e2d1801b046a03e20b5c02d02d60d0228cd32904e903e607c81b08a2f03fc0df828b0d2e467a28ac7cf1466012448082b716e1144ea3783d18e4e0f4227ac5b924aa078a272c79725b1134e4c884d304260bb404044d385de2a5225cc0bf10b5044639493f30b95000e00181108933000c5bc448b80061b32242c00311551206001880088fb000c34a447b8006190a233c00309e9116600184b8830f000c0c34433800614aa210c0030bfd107600188bc881b000c2ae42b980060ae2054c00301510ffe0018c56849f000c12743d18006264a1e5c00313e5036600180d882e7000c0b943c580062bd21cec003156d043e001810e872b000c57e40fb800603ea02dc00300b50dce001860086e3000c2cc4363800615b216ec00305b90d7e001856886bb000c28a434180061392068c00301a1045e0018116852b000c240404f8006013a120c00307fd084600182948363000c0d8418b8e5a126c2a5925e80f3000c08988c909e2168c4a185eb0bca524403c865b0b7a48f41af861b0baa174c492875d06820ef441f880b0fd2062c33b81a380061c9c35984d28317044c0928a2909e224f40c584f1126a24dc34284b309de24ea0c5c00314522e3c2d18589092e24fca1a84750e6600b40d08241116501e60c580790bca17ac4a1811f14524bec46481291272068c634892506820d4c1ae84b28347187c514850b23d621cc24c8f7f286a08440189442831701e42f28943023e28a497d88c9025224e40c591eb10e63dfc1a08211124a510c2e088d28317250c49c80790bca17ac092811f14524bec4648129126a1ac4634893f061e24941a0868303160d4ca11909b11f612cc064863303f605143f98c5080f352442f285eb023e28a45c792fb025247dc2d584a900f24f9c1b186b10d2208ac18581a30e4e18d445041a3800602a40d1829486c724e428591eb0e5a27f431b40799fee17ac8fb85e5023e28a497d88c9025224e403c83530436510a03cc00302524c6c8f58687027a039403c863508cd0d7e09485bd27a60cc21aec11f145252442f292fb12720d7424b843286bb000c094861f0b461d741a988732636146426e8517052a18d4055431ba3b647440068b6e861f0c3c23d8862861f30b4431430d8a5244a429b8cab0a7e32920aec53f036e49d48d1815c86130bec10942df834e4d12162ca132482287a156c02f272d0a9e15988f284bf003c12f428b800606fc573425f80320a2a12cc0fd0211024e29f8092848700d41b3423f8006134a113c6db0d661aba06fc3f3044e037a11ec003024a13920f6c9d30092247a0c9c0490699062626a81ec82ab42fc85d84171dc9039630f92bb15a501967d68fa503263da403284491f5203940c48fa70be612a40aa8e9883133e94221806481cb3df47d2806508923ea47d681931ed216e4048820f0c62039474c802503c61d9440f844322de3e9a072d2fb1f4901967d28f0d00ca4bec74c406583263da47d68c2f0ed21d247d680e51f52064c7b4826722ea001401480c10e7e01940c9821d1ed103960c98f69043a3e940c48fa51f5a064c7b480e508763e9a0c9d1d11f4903d602f82a2815b1ec4121403f88f200fc8f887cf009200fe23c803f04f602b440e858b01ea122c23f823e81eb11e440e858b007e317c11e8484815b11e4056896325b225ac4b48713285e22dc01f894914d651c421185130fe220e440e858b12c20d8c97040ad92ce21b45358484807f00fc4b3825908b2)) (q (ReplayFast.packedGroup 6 0x78c27a865f0ec1119604884b888c348cc2de872718d510be06a888e85330a641d088c50ff2236c1e08a58885701242f543c5878a413220bc4171d1a104c74544178832105c7a644298b7228643608ca0884f408c87090f516f63bda0f2c6cb084e13e428281e512e60a845ba4427884e13f48c7442783ca25bc1508b72863f3b2c18f907e88231d9c2cb8738881743ac86e84151df501060508040880744b42ad43fd84da472a1fdc0c5129d0f46252874326310eae14a8b80867b0ca410840af815e50ca080c33d12561224080430985f20c2210fc21f143a0d4a1b9c1c7079d083619f90231dee43d486c84110b72011c2f9820d21c210fc872433fa0463bdc87a8a7b21b216e402385da86731ef419c85f321c10ce67a387bd0afe502203ec95f00f90cde24b8456859f126c54b42cd87a219da149cc8d05662c62114c019059e091210fc09915e22c3c4758b1d15ca2bfc58f83370a66122492041e5987a308461f416587f60822087c3290bbe082c00b82dc8217168c30d408b86b2022c46e851281cf04340a04007800e204a070c6d50d9e084206ec0a70da5022e04589c702f203741ac91c1135e0f84113812125de13ca06ec9c706b226bc8e08359011605e490186db01ba03bc078858681bb05942d180dd16ba46f400a810b021e075a045c09101160d648e089c706f650bc58389af174611e405482d10bb102a647682b3143d022e1ac89af11ba470458389c707560deca178b0511ca2bdc04582c322e60d7c1b9855316062e8c8ca84790f36202c0dd82d116124dcc39d8b0109e2139c070408ba3820d645098b07229a273499b89c70756022c0548a692916069c2ce8bb8815347041ac89cd229a3264117408b86720d342694089821a0464073408397360a3c102405b8b82103a01cc5bd06ba16ca003c007010600e42ea833e807337e42248468800f016c6d08039000e020c02d93d31cce368c21487b30f82109c21f8e3c8073219402d85c30cda020a003c083000e00e4933805a800f02240038d4481130224a5087db0e6e10a41fe8d9c811321940418007052612fc0454007800e3844432849d07ea020c225808901521f843ed876b0e6e020c2b28563023e04844e28cf11bb235c4023821f05c20094201858d03c90226041803500b615842b1855f1b7e448c9bb93970456149ca178cb8800f020c00384b709760a4c04480a904521124045c44b1c2d001e2b1855f000e1f6c39b87eb08520b346ce808b0a0d0b360418449000e1f743e08083089a217c2b28443059a19ea044c7dd0f821f6c39b80830aca0224224844d0cf6217c22182cda6de1992044c4291b3a0224045c083082e12a467840078106016c2b285610ac6528425184a10012001c2cb859508061ecc3e0842f05264bfc04588648527020c6a2844910d508a60418759158a217a0b3c5bd23f1034ea00822a8107016c11480d325fe020c21d844110d6217c0ac85eb0876024433d844110be18b402d85c30ac2157c14985450a8e12fc0b3429380b6170c3fb87fb0fb22084149860b02cf197435f931281a708a404181671c8e016c97f8d4b0cca111c72181590122034c67c80bf00021d243b48c2f23a235e20b3c40b00b6111c97f92fd23a2059c1668d048817016c04892fd0ad9059e02d85650ac2157c21581670f8634cc6c487fb02b2151c35f847a8453020c1fe82291b3a21942b2855f1c3a102c67880bf0bd6125c24d895888170244432854d1bf210a43db876b17ae35c4107846087fb175c19fd23d00b50b3604882cc852712fca50422988aa08a470e427f8b7a18d4133c23f0bd108a6041856504ce33c41498dff04fe10ac6b887bf0e6e08a2149c43d10c909fe0b38dfe84cf0cfc43242299fee3674214841f1bf1059e2b2842b0f5e206c3e2876b0e9616e41338f2d13ea0adc8b740d3a5fa016a044c5650ac602241fe8cf100860a4a054c645019e129a041c68d00b611ec35f8d2d1a3a474421d8d0f1a4216e4248807f8c5a17aa02dc05b00fe020c05480d3088e349a069c05b0152034c6858d2d010601fc29484c9091e10ec69040d3a5de020a054c083089201fa044c5650ac65262041c07f00b614a404480830152347470e8e17098613247088d45138a35c4069876107b204846ec40d38f5e10fc2138dfe8153022403f805b0a52347470e80a91c2d020e044807f00b614a468e8e1d1c2e020c054c48f011710fc6ff408399e2022470b8529098613240418e10811301fc02d844b1a3901fe03f805b0d1a1134432407f90ca016c346885f00fe19ec2948443091e199203fc52909922194977886a80b714a402d867b00fe217c432808904ce022c43584c902b22b7c1828aa681174bbc432407f80b614a433d886508821994044856508561f143b5874b00fe1974014826715be4c640b3886a80ff2194045866500fe110442f408b90ca159421587c30f06034c0548089a3a21cf202dc05b011214a4205808b0876111c13f80e323a208a213fc40b011610ec9778d4a845335e47218d4b04fe14e456f408b881637fc02d80890a5215941148e170d8209fc3fd8821269236cc23287e7011610c46414465992210c42b2855f18f908a6114840b80b614a404485b70aca17cc21587c50f5e1d2c3b5881b081611946b8826713ea3cb415b860888cb016c29480890aca) (ReplayFast.packedGroup 6 0x205a057c0a704e902a604c862100da016e016803104f1016605486350e5e016405487270e5e1bd431085a300b64ae45cc8259015e037c5eb89b7168e04c4016836680b702a4397807700b602a4393872f0e5a18d437a86210296042463c91d322a22d1c23e912f037e4ab41dc897c821302a431a80c700b61c9c397872d0dea18842d181fb17ae47dc9f382912362097c95681a7136e08cc2c783770212037c33b8659077219f20a5c05b015218d437a9159015e2ac44da41318c4201b206fc02f085d02be31092b90b46096405486f517321c9c3978c7902622d1c51b80d5048630e202dc62100b6462c907829118f202b697d909e80b702a439786f5046e016c04882d080b7188402d81fb01521bd42d191f71732096405682ad136d02b6310805b03f6168c8fb825901524bec393872f168e0fcc1dc90be80b702a4393872f0c6a18840eb8c79026245448da8b470bae1bdc09981bf015a02bc64c805a815f075c63c8b4706cd02b60eb89c504de26844298eeb202e433c86385b9070242fc91b90c48153281431080a9015a00bc03640ad815202bc63c91510bae1bdc09981bf038e46d48c68c990c42075c5a380490bca02b48ab940101be09e40a589a107722a2c8fd84e70355052e0eb8279009218b40a58c710419052e8d781d7048e18b4a0487bd03fa078c3b2881f0c1a182a06fc22503ae11e413786dd223a037c60d815518964242057c5bd25fe103a054c0ad015202bc098825b033e179451489b722a247dc9079163079e294c0e381ab0d3a462c5d088a7149502be31085bd241e26dc14840ad8c420a5405680af03ae31e40988b47266902be31089a8815b1884056806d01fa28a4017812f033220a48da832904220dac1af40ad8c42168ca4880ad0522017c0d385bf066102b60eb8621064e0ca410880ad04662aac13940ad87fe04c204dc3cb041501c6013815907a10086215809a800b00847d080711d2e3d9c0568f0b000a3e7c2be8f9b08763e72056cf9b000a11247cf40059f3616fc002866d1e1502a697d8130800b001474b8071a5f63e6a002c0051ece00868e88f9a800b00142dc8fa0800b087404880c1004214ac1c087450ed21d943a487d50efa207c7d08631000a45d43a786090c160b0420c80710be206d41c994470786118c24940998bd601240a580ad013247dc05440ad91ba4cdc0a58099015a2c1c53481a10332069c1a6805f0d2e0d02056c1bd01530d340eb409981522c1c99b88dd2922026464c85bf29160b242f4409991ba168c99b8b0700b202a44d79491015a126c04c40ad807209fc2eb86b52915026605489af01161d4c02c949109e202440a58a1d160e02a40458099135e11e499b88dd0a5a2a2c1f081d3291229a48d8948b016602b4267837b0cfe27342d080af0589074e2f2814b160e02a4045933711ba02440068015002e0db425980ad06f60d348b5821e82972c1c02c80a9054e326446e85a3135e4cdc95c9491040600e40a5849b241e170404884971516479c28580ff0d2213bc18581210cae08bc4e6414b91ba02a44d79337054e080c2d194910072179464c814b145201b4558802f14a60f820a5c2a711ba2c1c02c93372572483c2e0814b193211e404881d7066a074c68a849b092e479c1cb94090e4a129410e8ef6854f5244583933700b20244054808b013211e446e948b099e19fc34889cd05a2126c34d84a507c21684057c535015d06f60fd8a1681530164583809101520a9c04880a916122c2c1f088e503760b4402e40a9812206f451283e100b22c1c0548091144622fc0dc84a703e906f602c8b07012202a40578349037a0f84048850114422732153c49b160902a624d80a8837b02441538b0a815f024445282b316110176280881080b34cdc583805d17461cb44d7809111d24a8405d8473167210c402c855b02860e5202ccb0717461cb402e8091266e23a405d8bd1254a4aec05785e90b7e16f419b805907c2039e327848f0fad02be04885e711d1017602e84f1015e0cd45838091174626bc39680e7037a2c2458588e5160a06ec17341bd89e2024415982a7015223c40de82e790222632073c091117e284c0dc8a2300ba13c40578335160e287c81b857906f6201c1f0883910220ef4512865b134d017646e9337015e05bc19a8b070b4602445d189af0e5a128c02e8a13144a287c0498099031a494c073405d894602bc8a6868f160e2a5c46e933702de12dc276805d2352139c5d189af0b4602444e682e701ce36841df839a85cf06341df82e6896f453425184b7160e2e8c3968b6a896f303481744a3960e2e8c3968a9711ba4cdc057816f229a0cd40488053023a13b425289cd096e1b7c25144b7952e2e8c39680910e4a2b42252ca13117e288c50f8a1b03724dca057c4b700a62c1c54b9337174626bc39688dd03f64aec05792ad25f61294048814b0e4a136485890ff04364ff2057d2fb00a652445c787f3015d12de2528b0717461cb44d7809103ae18942788a131446289450f8579094f203c3d586f1139912969db85c12396103a251c7250e81128638092ef00bd1256102801705b50b4e24a830905a5125675493d11d251246146826b0fa503ee2f0805d01f5001606085b916223f4c3b4800515dd123e26d850a833f06540cf447b8a6e290446a44698e522f921f3c5f307ce)))) (q (q (q (ReplayFast.packedGroup 6 0x29fc6228677068e42e20f4c551188105eea178c35030a0dec00d81bf174e022c623866902f605fc16381431882025428e8c050cee084c62281e9109e211c3dd87950a22465424e82ed0c9e47444d8422b874e07760488b0482f715441a6942f0116311c62086a514fe06140b6852d186a2e9c334833506f606fc62281e9109a211c3c6879504560b0c8ca817b180a07741d38b04845706141bd942f0116311c61a8c410d4a14b462281e9109e1eec0df816d079e02641d38c051096144461e849d0dde0fc41154185a85e2e9c045801b0ee205140c2852d037e413ca17870f1882301400d8c35188e19a43568c450cee47744238795232a0b0c86191d1069d07660458c4682ef0ed417583be82eb13ec962920903b1058e22e841c81e3092c0f640ef837e0eb493f85ea803702648f4801b04e605d413a401ba3d2026407780f1037e05dc00d816328f105de0bb825102ea52141858bf884a30d5c04c4177a3d20264077817704a10c2e8f48099074e088a17fc0a701310bde958915885d7480c267410f8dea043a172c00d103107360488568834b07340d240c181820baa171c09115390b5e012852a859b2cb416b42b18b36221212bc2570e35053e0a7851e84c713c44da425d8b7a122a120c0fd065507fe04881fe82b7188459141418fca29e2099c3cd065206f205bc2e505fa3d9205ac43108dd0206109808105c6134a059c4af06a5024e0498abb016650bc4cd40b381262aec0a980b501662afa05ac0b50562288a05ac0b71586024c55d80b5285e012446c899b157e06cc38a83d7154a0d6c2c28a74816f024c55d8263016b51dc0498abb016a155c4cd40b582a60974049c0930122288a049c0b704822b0c4cd809314ea02d455f88d911360f5a05ac0b5016e266c0498a7504822b0c123887d10f218b4397814102b502d61208ac3012629d435380b7133604e41238717036e21f443c8a8328ee18b446c8293154a02d458b82cd09e204ca049c09315b2024c51e88d9054a012455f409384822b0c938823328ee024c8da424185ee288c12082b1157d0bde17b927315050bde46c824128e90b3605b899b154a14f42b7837f18e2466a120c56f18e202dc4cd8aa50a7a02640248a8311b206dc90a880523420f5c43a8a750526188443f414191b211e42419155153502de04c80b7108a1fe41eb80b7157e022c561927114ea1a9c1c288d915862a941e387ca816f0a5c46c8293016e022c561856f154a31c40a0926d048109760598aba82670cd402c40b791b2122454840b3954a266c24d818b25b22d5c55a8ac309e2142455791c5093e1fc43f1899f07ad024e0248a830282266c54888d901762a6c23f80b701321afc07b8abb01260cd405987010fe604cc112823316fd05062ab8c711576022c5618a9111b202ec54d847f016e069c0cc8aa5013221ec0a080a717fe090653a857107ad04ce04c91b11fee09d2059c0b3016e069c0cc833500921884009806d03aa01dc099916301ee142a0d8c21b1d55061e1db808b076905962dd85b92221044677b838f1df500ee1208786805f0c8c14281b08027004c017800d24c500be04c81650bd6004c17b8325006a00ec13a827905fe00f431080f10bee03841ce8108802703c408885eb005e00ec04c803504ea09e417f816505ee00f4009800f001a18e417485f70dde1b2c5b689d31356137c09084590b7a502412e831f05de43da088c03b013200d42f5802f05fe061c0b2803d001e048408894910f0d044613c83a904ea18b4310818f059a26b4084843d022206ac1dd8339067d0bfe0b2834b05ed061e017803502ca0bdc04c803b007a003c006827908ae04840bc834b04ea09e40c38b9f04660b9c33784b4830f169422b83b9048a29c436886d7030d059627082f7013200ec01a800d01e203f417f9163241a0cbc37a86fd0e0a05942f585f70a26016436d81310a150bfe04c803b006a2e7c2f2937485ef10ac2f5802f007a00341a68b3085eb1bf455583ff065d0b9e04c82330d950b261a98816858b407c0148f428583188430f9454855b169c2cf820917b90a9e38994570d8d0366a2a80d8852b09e45b54207840e21bc1a6429180be4582132d23d0baa174c27184e52865097e064884113c9096633b86530425030617b82f5042502b606080ad1db90306030909f0182096479e40c1a16a3b740608265215d030621d90b104be3b7406088cb23a2268212fcedd213e097c8588415246e429a12fd09f216a10ec8578edd04be3cf4132c57d23a2402a12fd09f04b3462c336424395963aa211bc5d70ded087e2448c5e841b108435d835e8417256c8f74203a3a216fc91b85e90c6618d413386fd09364bbc2238449013209e413a8365227250cc008804906e2068c16383b883fb09e404c41fb9b2e28620e9c95112a6253449a86b7116906f6108836106bd068688684c121924414818910f0c7a099442b88310ed646244068e9e82ab00ac13282ff2675052e1298aec82631cb42bd918c8213460406fc6b30391012e02585cf041e11aa054c05901322f5c514862103f6223c01685e51702012408e816f069a2ee42de80a925f62ac4529822f12ed02a631081fb013228a4447805902de02a45eb802d0bca2e04024834d177216f41bd92fb023a0cd437789ab231a03dc06f81ab0d39037e23c8a5306ee) (ReplayFast.packedGroup 6 0x6bc04981191502054c0ba943702e22ab43408aa309ee235c0d9819b0cce29420bac171155a024c3408aa309ee235c0d98a510cce05d408c8a8107160d140cd417581262a8c528866701d205c455684f711ae06cc55c86890a7a21744df8175100e2014540833b0fc620b453184cb09ae127424f8ac11566304c36486ed084610c422f8a9882e305c408c8a81012606a40d7c34514a106a646b81b302e2046454081a915822a8c2a0866107260a0c375819b0a062a3a0d4c55502e3235c0d98aa3157214f40b88ac114a206a4049868910ba199c4df8807100a2a0441c91a10e56071443a8a73074a135c1ef8a63066a4fd20b8c17114a106a655c81a1154505c655c80ff02e2024a0d0c4ff151d05c6551866901d20e6429e88d703662c9c42e93fb0a020cec40388050d4612ac531878d23421a440b8857f02bd065600d81ae82df0e2c62741198132470c46b81b3075e0e845608a5114e6024c389835b1545040e045899881e3184c390845e817349cc43440a38326040c05186ff0b99028e8e181c7032602e44458099014609cc07e8bb90b7a03c402a83cf064a303c0fb8b5702420462078c0fd059e0cca051c0b92922168c2e080a3241e470c26f40b98bca064c04c80b923b6028c01b928700221cb411f882f05b502e604c8279063a1794a4880990b460d4413980b923861cb4445849b16ae1d34115863708c2497c8c684f10242142479f844d045203c48f5803f134a06a4a0140b98642077400e80b9048a18d43198b2f0841040e08180a3013209e40ee85e5246609cc00e9491265605bc37e832106ea0d3c0ca927f13a505be051809904f202e43198273003a52449958635165e040c0ee85e5246610840248118829b233c5254119869e274a081c0b9003a006c009849702320ae205cc01d01460264139827929224cac54b80b90036040c08e804902420b9c9778a108207004c6188148817307742f292330146026413c801d017248dc07881030092029c4738880820703c403e861f1066274a05cc0a3013209e405381dd003a028c04c827904e616bc0a68a3b0bca48cca48932b0172156c22283150d9202ac081812901e20e4421240b983ba0074051809904f209cc2d7814d29224cac0b7861f22aa11d405c8833135608e41a6416f83ba0074051809904f209cc2d7814d147617949199491265605bc125834f084a113c9af8527020604a41c8416f80fa03c20a6c5e524665244995920f09aa12a4072834f06ea0c5403e89ff28620c342ad81a082934e5c0a440a3a3b6004401b801d13ce17048e891e917ae077404c85a32922179494386750ba617540a6816f069a137c5aa827701461dc40f488e704c20b9a0f4c9d305ce102c1308303145e0fec74e416f803a05342e08994829b4a1c2e9949123b6003c01b89e70b82026431a827704ce09141b5814980921eb200ec1dd0132168c310801d0c6a52440a491db0b824a1c01b8011241e099c2e982770fa6083426f4149809203ee07d801d013209e4139823303ba052402b80a504a2026413982330bca524431085a3050a0d8c1a692b9064a053435e8c0e8293125c00e40fb8152026400e8279089218d4310816f087e455c02b862d01ce13b4348834c81cf06ac213401d90de07a40ee8099066a4634937801d254a039405d8bd10bce483c9769237046a4a1c13c84a9029213c4090834f024e039c02080fa81cf100c07383f3179a292440b4149803a4a9404c85e7250e09e425480e5246e0fd48c6926f241e4bb459c80c708de2f4454b886f03d218840b781dd09d61114053852f029200bc08c834f01ce0aaa0a4c27902920fb41c388b08293029c429824d2199007604c918d24de2a5c2f281e90c4205bc13d824700ae007405484ed029209040d583bb084a442c8178eff20a643fc88485b7004a3ef4202414980ae2a5c310816f003a13b40548099231a49bc43781dd0bae483c94385bf04e628441428149002e004419a85a317fa0a2c268826307d9052604c85d7250e09e45a68206803b015c14081dd0c4205bc0f4886f0132463493785d7250e09cc142814904f2326490792ed025213c419a85a3040e048495c834f003a2e7423841498bae4a1c64c920f25da04a427883350b46004400b8363051604840a4834f07e6098444f428180ae02648c6926f10de09464d6850a8483476c65b89aa83d319dc0eec1e903b908ae2d18461134d07a604c85e50e4e476c2e09287006e003c008810b04ce483c2e982770d6a49ec1af84910ae5077604c85e529221c9c13c82730dba16f491e810b04ce483c2e986b526561f4c1a685ed17ed063600d818c83131b3c13340d584824baa060c0d5003603ca05bc189001a0a02040c4d301020bec05b40878182021a099d2eb026609020ecc01b189106161a583e282ff474c63c837282f7006c274410da47a138c2e985d101c1023e08c810d011d0256a178095014e077204ac0950fea1e74a178ba702f606141bd801b037e07640bf82c7035e050c6208c05232a4abc1618c1d17d10766a178c45012a1fb44238ba7030a0dec2968559188e477435281e8812b50bc0ec80950aa250bc6228185012a14b45d3817b186a0dec6208251180a50bc115818484a31a948ee88470f2a0f04425919517d2316c61e4095a85e30d45d386690d7e05ec00d82c7012a)) (q (ReplayFast.packedGroup 6 0xebc02685eb001e1b2a026c01706b202241d7804d0172170413a85eb0952023423b832509aa183c1bd85bf0b82175c393800f0c4246348da8211073a0664359849b066a036409082270cd613cc49740d9825a13c4117889e8173005c0268325011216fc1378287073a04242f5404d8112005c1d7834c802f03642f5800f002e02241d7804d0b7e17042cf835904ea02e43198109073a1b2c02c81310a16070c34884dd06a645aca4440d98bd6003c3938017046e02241d7804d0b7e167c13780b90c661aa4225918105ea27840e140b997c62a5c24a9262802f02241d7801714ed022656a804d0b82167413c827326560a1406c876f0b3e036c26a8089069e02e206dd4950de621a206cc6e10b8217ba026c3a9002e2b54144819a80331c0414740178bd6003e00c876f001e175c00c923d01322f8c5e28c31241e16fc50885c10bca47949318105002e1dec8cc82db13a6503422d400f80321dbc026800f00321c9c30e808b247a492c4d3844d01b2017c5c78a29005a120409283410ef61e3a06cc049009a179430e923d0032269c310861f0e0a02643bd81930f5a03f45aa8127002e0b32026c0190bca0364382861f0c3a042c91e85bf134e036c06f8a1101321aac3bd83af0099037e310861f0e0a2e3c5b4811d255a048c5008049078a1f3a06dc0d90032179408585bf0c421c1402f8b69255a2d5c024915900ee079484f40d980321dba04fc7270b7a0622026d1730f5900ee1ff84de807345ec0f3400f80321c9c8aa918d0c6e187491e8a8b007211442fc800f23b62d1404c4039a262003c8e88a970e4e463401d8ba28033168c39384790c661794a48801909e2080c01c804d0762126c24b8a8b0136017c514811f022617f49f383430a160dc4a19838906de17041bd807705b208bc164409b8e4e0ec4545849b040618cc04c81dd032603f404d827503922f2c1ce409ba922476c94380110561013601c801900870ec424b844b0406022c31987270dba2a2c17586db240620f4146804300be02641d787ad01b6049c06c4043971e28a40168151047900e604c920f0b8200e413c82750a4200642eb923d0ef6080c04586330e4e126c54581c90da20e74285810f0d22064c1f4809b291201dc08d80431e723b4c802822f03bd00e600c85d7247a1dec90785c1040613c431984790e4e1afc046849b092e1b74545837b04de0ebc3548039066a0484976822f07ae3164563927d0e3a0ecc8068ba480732e1428540198032112401c920f095216f42e080990b4618b4225849b092e10fc052809f240650041fc80e68073026401c804d04fe1b3c051404d803223f4319801904de0a343bd803903262cfc1d784490bca022c393844b092e02945459203032e052425687ce807300642249491011618cc2d1872700b2281401c805f171e28a43f992b7009a166c0d185d3047e0de426782dd2656054413984990d9e02040f6404d81162e3c22592b70fe601346428a290892281402c86330bca1c9c91e86e10ef62a2c9018151037a4ab408b83190102053201cc0190892281402c86330e4e18b435f85d7095230c493191e5247a075ca048b7d0f7a0414123821b0896460436e81e105ea06a200cd4910072016450280190bae2f1493181d7002a1e1a00cc0190072281402c949100be2e3c3c38098807352442d18727014600e48a691db0b820ebc008920f04ce036c26f403980720064393809904ea038406f86da81c3038405181930c660e74348849b035503860c986330146006401c809904ea04241ce83250d221dec39386d108ce14841bd833508f2126c24b854f032e093c070811d21ee0eeca04831f05de3162070c22f209a205a01cc27f0d9e028c13f86cf0e4e18cca4885a3007217542e985bd241e097400c840f292a11a42b5915900ee492414a80ac803318cc39385bf04ce1bf400c80e123a207f200cc7270b7e099c35a86fd19324beca488633003247440bb897f291614843d683ff124105de00c91d1088e1b8439385bf04ce1ad437e8c9929221794045819302ee148413a87ad04522d520bbc4470c6601240bb40198e4e16fc13386fd09ca326491b92fb292218cc2d181d70b0601645028787042a00641d5832d00ee2fc40564171813232cc40e8bcf02e227ec0dd8cb503b249c40f48c150eaa0f04656818517e907660818967053a14520ddd273103905c64b38171186e06e40458cb50e3250bc65681e9037614b42bb880f0f56040c1aa8bce837706ec0b88c36837750bc65683d3003606fc04581d90376329c16380a7055d0766a1781d8837732d41e9896703764b542988803100a203c3ca882d0f56024459091e1179e0df460a92e9253a17720f4c03f03b332b410f8966838b006c8f741af8d7e09620d4c309204e0bf47b541a1838e142496d419b90fe1b2a0bac01b0f8d05168888f59206a27b48814119948e188c5444103954604644cc942f1572051455988d702ea2a040818ac10d4a024c3ad838d14a1040e08c810282eb04644cc817181de02620a2c119133205140b8855103b105c65518119133250bc55c808b158205c454080990546255c5398775012505c61bd8aa302322664a178ab90a76235c0dd83a314e62944353866903424aaa08ccaa311ae06cc049817514e6046455c853d10ba20148d0878914a1046604981191502) (ReplayFast.packedGroup 6 0x1da43a8830501d63d4400491eb0b4e01a2004c04b1e1e3d6400a83050b76133400484371e61002600a804b1e1e28643b08f4300461da43a883050b761d9c41380eb1ea23d5c97d8e8d226200346c98f4d008e16fc3fe873f0f5e13c432b850d00123d3c22084351eaa1a8436081fb026e35842a485d70b22165c31d92271e5210a40788218801314347ab842d001234da011c02325f63a3202dc5eb092e0392021c01b0415010600d82c6805f4f641dc40218042012401080990d96016c017803b8bca028c94385c104d60582017c0210d96016c01d804300d6049c09080c70c4202642d1834d2572013464c8041027e00bc057404d813250bc00e83a7031e0942021c09917c60134021809a80d7016c01d812100421b2c04c83b1069a08ec05185f704de46c464c831d045d00ee01d80210146016a01dc0c700b600ec921818c80771b2c01080c700b6188404c85a300da1c9c43f809f292202248a891b1031e26b4490826f0076103497781c30b6a16c4315806b022101b601086cb00b60d3404c85f7077209bc23b91b123ae0c74082806d0cee03dc349855b0356444a063c05b00421b2c09480a880b7008402d80c71762474402f40c78d96008402c809900b646c4119915104760ec40d384a11452047c17b82d50101016e01086cb01ee016a036c1c3023201b433481d080db30a4159895280b7031c27886cb0132013406780ff038629dc33b805b13be032c465809315262c9c546405b80421b2c3108099003607140028bb109522a840368a0900b609d41428172819f142c06340cb88e2074c1598f11184d013690783b10099031e3658059004102e60e48274816f06ac28580ac80ff08848ed81b080e743cc2258f4680d316fc2f4404ba5de002a012c5f7077d007e97d800a802b002c8e892fb19321a3a005c5eb0016014c77985d5002a007c2f485c1203e08748728057111631c200fc0150132002c23b82351406059c26d90e3003e031c2038313004a148c80f4025a1d6002c0298ef30122076c012821d0b76078c3b087810096019c4218fb280cf004c0ea404ba1d618f483e8a0f019e0b2a00fc00b002a015c2f54015802a002c00f8335008b014c61880f4802b007c19a8015203e002c04c804505f60be417982e121d63ecc85e889d20f901160298c3100be247a00fd09b002a407c06f81350016014c77982d70ed21cfc618904b008a1d7c1fa80911346281c00f90e508361ee404988090e7617ac0298049024211ec44581a1032d007e0058c312096005480f80531de6037c09a8091134613c42f5804916ae11ec27f87ce802b002c04c841f1de6005484d807f03d90056005841f0b820cd461882908017002c00a82a3013249cc3fc923111b6247c33190ea802b002c54b801f009200540948ef301be43ac005809902423ecc4e9807f060a407a00ac00b2136005402583b1023e43ac7d982fd03d9012e0058a97003f012487292ad16ae079200ac05f0016498c00a8a97040a3bcc84d862d21d2026404883b121d6103c2ce85c1203e2fac01282fb07b21d9440f80688017012c0058bd71de5002e86a80470096019c1f280990122476c01b91e901b6003400f8f431f6643ac05f807f1186219c10b904b016e522483e810b01961e14005874900e641941358157000101fe06d90eb23d23ecc01b8f4321d20bc4181907d217a02dc135810920c9019e025909b006e3d0c0338ef3044202fc84d88c323d23ecc17e83b121d5019e5eb804ba03e019c03f804b04f64354073909b04363ecc17187610eda34ac254904a80ff012c84d806721d2024480f8ef3004a086c2dc81e30eca207c1d890eb279601fc048806990aa439c05c404ba03e435487485b900963bcc012821d008e0b5c3b4873f01f63ecc0908a1100d1042e189831d0cf241f207dc04b1de643a486a901f0b720b5c06f90eb060a08743b4873f008e009419a806913ba17ac024918d0e5a03ec1bd8c588097407c87485b904f64354048811d1f6600ac085804b2095042e2548067a03e4aec04c8f43058a042c22b845104ea09e45f9935f06f6146c033821d041e3bcc82580550005019e87492bb04f6435479687610ed21d943b6873f0efa34ac8258055066a43540018ef3008e02fc033894111aa49f415d410b9e86407c95d827b0132426c10d85eb292218b45f183b121d607342dd8765057a1df41e982bf017e3bcc5c783830bed042682585f500e6089405f821703fe09f486a8477118104161198b7681cf28a40ba40df81be51ba070c71d0d3248242bb40df83de01241a680fd0b7a2ee206dc5eb01b60d3407e92f1001a168c33b87271b3616b4326835d0c420ab206dc04928dd02e686f8317203d020e4c7829d116501d654b808280e33b4c97f800500e23b6404c82470b7a036474380b91e763b7c0ac80010e96209477086310c161afc03a931304c901d60388ed900ea3b4c0568413246e3b5206cca3b1da501d67698a3b1da64bfc002807101323a1c05c8f3b1dbe056445a810d284901c6769844708763b7c76b8071040617aa038c0ad25fe11240028e871dc21314013815900ea075c123931900e21d0c76d87af085a44c428680110c95033621d8ed281733b4c76c8ee10c62024479d8e870b7e11046398ed7000a009c39185b923a23aa2038c0cd00e102262eb85e90112))) (q (q (ReplayFast.packedGroup 6 0x2bc02480ab068e001c14e82b3015e06b4331871301021fbc23d888b01a22d64010814100c611fc1fb862901c9020605580af000e0acc0d6834701ba031c0a04053853a0acc0408b4b00a6050406e83470fde11ec44581c70012032c4ba4053853a0acc0408b4b0cc60d1c0fc805309e220fc1de4081868e1a0c0408053107e27aa029c80b017e13c408380e7042a014c00492ad08f62a5c23c9274817f0d1c3f780ad0a1211ea040c663068e050405f8835106e1e443c592cd2546083c161831101ce038c1d88080817f05043898663068e0392003c0af0156026405f80071212036c06783a112120d1c485866311f606d43898a5d0f4e20e43d4880b1212242c38980e50282034448281f50f9d033e48580cf0771036e00f80ae800f02ac04c829b000e036c1d083a91289039e5eb831a81b702bc024801f0771001e055829b015e001c0248942800f02fc06d87130cc602ac1a3829b079202bc024819d0d02039441f88350fd21f3406e87ef08f6222c3968937004218640c8800708f21a9492f854b1279039696280dd89fa008206dc0ab017e02bc0248347018f031c068ca650b9902fe05780ab115a0a6c0248082815f02ac04c82a3075a0ebc1d088db015e02fc456829f117502fe3fc86630546033c14f8931078224a41a5893107c619044bd80bf12e1033e33188f9078223dc1a583e30c82241448180bf89f60fba057c7f90e260adc14e88cd03662d4c1ad81708157026405780bf0546040c1d680aa817f02bc04980990092030c04583a7285e2b3c05f847b019e23243ba87ce819f012405780c301162b3c04c83a7017e1a9c049942f08f60dec3ad87ce8187261c4c782a1115102be0578049015e054c3e780e90186222c5ef87cf159e06bc0e380cb80260ae2061c7cf01d2024c33380af06f611ec38e8ad70a0214f4903813b027226fc4038805017e232453e87e32342132c0af849d0186053c00040c788f603165a78020817f299c51582a1118d02ce1f588d0815f026415183af07420a6446d834b0126198c52c810305460f8c3208b6111362d6c1f740ab930e0a94454409f948629544c4815d149d026e8e88214810f11e423f918d22aa28c203aced3018a282c10e900480db11040554055a5de047c090805f0036046c00985d722d603cc06880c1041202ec160805500e901ae4ec88b1060e214a032c1b91171012e1d680f8808f43dc8339023056a3eda01fc5a302f500e62d189788067168c292403184a600e43d14023a00a0c14852400d80460034772844903f9008e8e88ee4801b3b9400691d11d550036772800d03b607f2006ceed01223ba431885b908863b9c8b788250ed6003477780df1da2086c977939d00c90036406800c803f003c010401589360002008c4411dad003697780648017002c0df801b012228a400a800d00220b52006c143090a0032008c01b037e03f40978a290022002417b84a91542142c19b8b84802b0044048800b001200540248077014e458c28581948023002c0df801b00120044024923f00ed005612d82d08023006c0df800b012205ac0068a290bca0b6a006c64717fe0b42005c00d002200542ac8551003e044c51481bf0036002433b80b70016195c20482d902c6169c32882de8017020404380310015007e0df816b002200340898a290036002430f8497286a00cc0188451076224cc00f8173074e0e8c05d9336803f187c499808102e60d7c8b9846d0dea50ca00ac011003e005430f9435005a00cc22b4015800228a45c78091001223a497d8014803f00445148b8f25f6125c04c8015837e006c0538bff01ba010422a84390b3a16b492482db0c5e0202008c01b0762005497d89e10021005600885510762006c51492fb06a617942594011922e292c15980491741003600d81bf0012168c0cf89b7015a013c28b81aa801705b41a0400980164bec24d800114522d5c08f83b10011002e24d8b570e5a044c1f1807704e218da004c18b007e1ac405940018132091c316800d0022002c004801f0762000481990311d5e40d442a88230e921194011400180160ec400f80090132091c0b2801516221da43a48047004605640008ae1060a13240764047802a0ec40258011001a4eec005801f0022251c461400b9476002a011c00d0132002c97d804b0306005400882470c5a3f1c7b78fc913f2084a008c023008e004404c82470c5a00241d8802902ca002c00a804b03c63f243b2881f22de11047df4047802200340258f6e8023007c0088023889a002a008c099048e002400683b100223c0c8199111101a002c3b484410e9244040f589f4802300341d880090c5a002c00a8441028a00442bf83050be63bf405f88c2802316dc0068e8500120264123862d1d5e073c816400da3a2002a004c00d1e3e00247a9804b1e1e0ec47ac84c7002a3d0c97d92371d1a105c08a400da3a23d0a004c3b11e8600248e88f1e80133d6400a8f4303b600247a892ef1e1e28fc48d9357143100267a18f590b76076c0e5801525de44c47878a3f1236003450c8d930ec21d9c7a68735104e004425884cd1eae32640348f290b92100400484c91eaa11047a793ab07cd0046898800d1b263d343c092ef1e1e16ec798863f0cf23d5c42c83131eaa11047a785f3034a5224794400980963c3c7ac8f432262004400a8a190046) (ReplayFast.packedGroup 6 0x4a94004401d803a002200cc3bf04de0ee40528147192a0022005c01f0cee0024310894b0132002c050803880170264004862100260064005401381ee0022005c0990092002402c8a3b00be13c400986211296024400f862d0052156c052844b000202d402a8701236a2d1c137800b00d601fc43840299476004c014821b04423ab2014ca3b003e093415490fa8027002431080990026006613689c50031004e17f800900b228ec02f85d70026015401a811b086644d43cb8497146a034c05b40138132002402c8a3b00be08dc27880490c42007c0468701025646d45a381c704de0fcc03a893315f6027a005c0132239000e001800a8023001c008809d0085004600381c4801b003400885eb0016012404c8009004209e413a8233001e0ee2008c0110019009e5668008802312a40168a2900122b342f54005801a004401380990bd6002c002827904ea0024054823300420494007802e800b17ac002802380b20022002d0050bd6002c00f8099009218b4851811f076212a4002802b0046052c82f826f150e2674848402797ae0032008d2fb001b3b840088ed91da600ec02980311dae00f4002802700523aa40088ed91da616dc04b800d088e3b7c603815904ae2b6c762403d9da600a42e38ea8805301340ed805b05a63b8c06c8e87005200f40088ed91da6111c21d8c070dc63b5a01ec0111db23b4c22484868077112474340318022033476c4011806200f4769801115b63aa2008c04d00823a1c02d81db00223b8c6038edf1dc2001416984c9007501060ed8ed3002201347718c071dc200c401e93a5088600141698ed70056024437140319da6019c02680631d5200ac0718ee10b723b140088ee305a6301c018403d80223b7c770800d0d8a010476b804d1dc616dc0388065007a001476284c90462095403d850f1d92143432b8eda80e33b4c77080411dae004476f800d1d520554033d2ef000900f6769804d00ca00141fe803c80cb01040088479138a114a020c041000a016e9778ed280833b4c0268443007b003477183031dc2004476f84791d0e09a479d874680230134769844d00b63b4c01e806300220304020401180c63aa47438ed31dc208b40084063a3a23b4a02dc05b000a3b4c7708ee30b6e11e4743802708823b5c79d80910c621c8a02dc44d1da5014e0268ee2809f06fca178876802f16f400b404d81be01c2025c01b011d01064ed82428073006c01c403b8b7245c42089258802b17ac003c0030082028c0b6801b009206fc04c8015009600ec2b3804d050a1462001c041014605b40df812917ae000c02780990a32021400380a90179001e02080a302da000c05d80068083010400d9425013101060298049030e029c0c9801b037e256c02085e5130a2ee42df85c10171014e00d81bf028606041d38098808b257403e866310a100fe42080c900ca097a009c9330bf6004c17281d4801317ac00480070145005600480070146001c04c82a32902070400a803723d205f413b40158132001c1114009802a002414e82a50206039c00a8009053a0a94081801f000e02641ee82a104e60d4401f8a450bca48cc33e8933223a0dac03383690932011402a92ef0c6a18cc19e805e808b001c00a8009053a0a9408183dd012622340fc80dd016500fe003809904e60d44a4882448013001c1ed80090126001c15188c9003e2b3c1d88ec713a5002600a829b00a61f24004801f1289002602987c9000e0264004800b007d002600a829b00a6250c389800908f6020402980150536250c389800908f6020c57588030ef201140568347122101160298015053601e40228c990135011602987c9002a0a6c003809900be011420781f10b8209cc11280b100b624da004c0530f92005414d8943001248ac0e3819d01ba07cc492947302fe126c02a4053800e0f6a00ac007002a021c029890901160f7447d834911ea0f7447d80e7003e242c1c68afb200604f4107904480a7021c00392290526005403182b3010e001c4e980a301ce085400f800b035a26ec1cc805280c7021c00a8007027a48a4149808b00c600344e980e7068e3aa403883011dc5018e03180208117001c0518087802a001c15191c3010e20ec48240878ff20a8c003809907b603bc93983350696236c48f8663010e241c45688f7036e0e6429f868301c248c431890d2810f0a8c0038099123e49cc46d83db066a03bc3fc8015018a233200ac0070132024c46080151472021c0248103091a247c1ed80ef24e60cd44c3905b11b5021e0438acf145a230400a8a390126008428292d3101e1eac3788a26810f28b400a8a391182024c04580c3004212240b78a26802b230400391c305461cb401080870029001e00381ec81031414010400786f6026405580af000e0a5c04583a701020a6c14e81ad125a250c33183c10d4e0d1c49280bf167e13c404a87cf077a3e3c2d440bf815602040578099000e0a5c0ce80ab01020a6c0578099000e0a5c14e89430d02022c0d683a7125a0d1c353866306f650bc06e80a7054e14b40208b2481030264003808b015e0a5c055837b0aae11ec04082b3052606b41a38b270a2902060578099000e0a5c1d3855708f6022c47d890b11f224243ba8514800f02bc00f80ab000e0a7415980af010201244dd40818156001c14e82b3015e02040248b628103)) (q (ReplayFast.packedGroup 4 0x4cc00f80248003003c006805f0002080c0114001801e0264006805f23a20014034861d0b7e004c000883311a60402002c05f00d2174c91b82470026002c3168005042a005401080ad0762080c97780011d06109420a80192156401c85689f9215100562788c96801b02640248a2917ae003c005800d00ee03f48ac920d04e21bd41d5400d97ae0184006800f8042007400d800f009200541df401d809200840c9801501fa006c00783b91652007401480010036004c00a803f066a0dec005830f10a2257403e80450e3e0f543d387a5107220b40b4869923ba19fc29687ad08ae4744174401d801e002c31a823f250e17dc004401b8036002c0fe401b81462812008c0030021006691b806c8017002c01684a91452009a005c0190936006c01880190c6a112400580df006e00bc21f84970122002404c827b00ae01bc137815b23ae06ac023401b8016006422480310036012c24d8497089610fc01a8633003e0234004801d0056015c13791850d52080412480d7006606ac18680728063002c09080190016026427886350c66112423c80df006e0cd400f849b014e012401f8009003a00ac1bd806f04de1aa4100839f045e316437c83d7102e01745634019805e002c00f85af0092005400c8193001500be051800a805700248b480988053) (ReplayFast.packedGroup 2 0x5eb000600042eb928701be001c0248193064a006c0048621001a133c044818680070124004801b000600140008a05241e003400b8098800b00440bc804e8007000400d800b17ae000c51480510092001439383bf0772003406a911f170100360058024800b006c0008a290092002c5eb80030b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28512 : (runProg 6 (evenMask 217) (s28512,get4 s28512 0) p28512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7226,(R u1 Z4 1)⟩,⟨Z960,Z5183,Z960,Z960⟩,⟨Z1789,(R Z5656 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R Z6540 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4314 u90 90),(R Z7596 u34 34),(R u65 Z226 65)⟩,⟨Z1142,(R Z5265 u84 84),Z1142,Z1142⟩,⟨Z2038,(R (R Z5821 u106 106) u124 124),Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R Z6712 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4806 u72 72) u106 106),(R Z7801 u118 118),(R u79 Z550 79)⟩,⟨Z1306,Z5367,Z1306,Z1306⟩,⟨Z2254,Z6012,Z2254,Z2254⟩,⟨(R u127 Z3255 127),Z6865,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z720,(R (R Z4901 u72 72) u124 124),Z720,Z720⟩,⟨Z1504,Z5507,Z1504,Z1504⟩,⟨Z2498,Z6211,Z2498,Z2498⟩,⟨Z3553,Z7067,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R Z7251 u34 34),(R u1 Z36 1)⟩,⟨(R u24 Z987 24),(R Z5205 u84 84),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5711 u100 100),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u127 Z2841 127),(R Z6566 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z290,(R Z4658 u106 106),(R Z7648 u34 34),Z290⟩,⟨(R u24 Z1190 24),(R (R Z5294 u84 84) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2104,(R (R Z5841 u106 106) u124 124),Z2104,Z2104⟩,⟨(R Z3097 u52 52),Z6747,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4824 u72 72) u90 90) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1371,(R Z5400 u106 106),Z1371,Z1371⟩,⟨Z2340,Z6071,Z2340,Z2340⟩,⟨(R u63 Z3272 63),Z6912,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5074 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1528,(R (R Z5535 u90 90) u106 106),Z1528,Z1528⟩,⟨(R u113 Z2528 113),Z6270,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3613,(R Z7116 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3864,(R Z7292 u118 118),Z87⟩,⟨Z1072,(R (R Z5222 u84 84) u90 90),Z1072,Z1072⟩,⟨(R u102 Z1955 102),Z5743,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2927 49),Z6611,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z366,(R (R Z4769 u72 72) u84 84),(R (R Z7695 u34 34) u118 118),Z366⟩,⟨(R u24 Z1208 24),(R Z5311 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2146,Z5857,Z2146,Z2146⟩,⟨Z3194,Z6775,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R Z4856 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1403,(R Z5425 u90 90),Z1403,Z1403⟩,⟨Z2367,Z6128,Z2367,Z2367⟩,⟨Z3359,(R Z6990 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),(R Z5102 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1553,(R Z5560 u90 90),Z1553,Z1553⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6412 u34 34),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3665,Z7151,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3982 u72 72) u84 84),Z7426,Z141⟩,⟨(R u24 Z1091 24),(R Z5243 u84 84),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2002,(R (R (R Z5772 u100 100) u106 106) u124 124),Z2002,Z2002⟩,⟨Z2977,Z6656,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R Z4786 u72 72),(R Z7743 u34 34),(R u65 Z452 65)⟩,⟨Z1290,(R Z5329 u90 90),Z1290,Z1290⟩,⟨Z2223,Z5931,Z2223,Z2223⟩,⟨(R Z3228 u118 118),(R Z6827 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z697,(R (R Z4883 u72 72) u106 106),Z697,Z697⟩,⟨Z1480,Z5461,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3488,Z7037,Z3488,Z3488⟩⟩,⟨⟨Z886,Z5140,Z886,Z886⟩,⟨(R Z1656 u88 88),(R Z5583 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6488 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3706,(R Z7186 u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3761,Z7231,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5192 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1812 u100 100),Z5662,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2776 u38 38),(R Z6546 u34 34),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4342 u106 106),Z7617,(R u65 Z238 65)⟩,⟨Z1171,(R (R (R Z5270 u84 84) u100 100) u106 106),Z1171,Z1171⟩,⟨Z2048,(R Z5826 u124 124),Z2048,Z2048⟩,⟨(R u127 Z3056 127),(R Z6721 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4811 u72 72) u124 124),(R Z7825 u118 118),(R u79 Z557 79)⟩,⟨Z1310,(R Z5371 u124 124),Z1310,Z1310⟩,⟨(R u76 Z2275 76),Z6028,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3259 127),Z6884,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5059 u84 84) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1511,(R Z5517 u90 90),Z1511,Z1511⟩,⟨Z2504,Z6219,Z2504,Z2504⟩,⟨Z3563,Z7095,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7263 u118 118),(R u1 Z41 1)⟩,⟨Z1031,(R Z5209 u84 84),Z1031,Z1031⟩,⟨(R Z1893 u38 38),(R Z5716 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z6572,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4751 u72 72) u84 84),Z7656,(R Z294 u72 72)⟩,⟨(R u24 Z1194 24),(R Z5298 u84 84),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2121,(R (R Z5845 u106 106) u124 124),Z2121,Z2121⟩,⟨(R u63 Z3137 63),Z6752,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4835 u72 72),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1382,Z5404,Z1382,Z1382⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨(R u127 Z3293 127),Z6925,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5080,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1535,(R Z5539 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z6290,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3618,Z7121,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,Z7352,(R u1 Z102 1)⟩,⟨(R u24 Z1077 24),(R (R Z5227 u84 84) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z1963 102),(R Z5750 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2943 113),(R Z6624 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,(R (R Z4773 u72 72) u84 84),Z7714,Z406⟩,⟨Z1256,Z5315,Z1256,Z1256⟩,⟨Z2155,(R Z5864 u124 124),Z2155,Z2155⟩,⟨Z3201,Z6806,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1412,(R Z5430 u90 90),Z1412,Z1412⟩,⟨(R Z2373 u38 38),Z6136,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3378,(R (R Z6999 u34 34) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z794 79),(R Z5109 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5566 u90 90) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6424,Z2594,Z2594⟩,⟨Z3683,(R Z7156 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4034 u72 72),(R (R Z7451 u34 34) u118 118),(R Z165 u12 12)⟩,⟨Z1096,(R (R Z5248 u84 84) u100 100),Z1096,Z1096⟩,⟨Z2009,(R (R Z5777 u100 100) u124 124),Z2009,Z2009⟩,⟨Z2984,(R Z6668 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z478,(R Z4791 u72 72),(R (R Z7752 u34 34) u118 118),Z478⟩,⟨Z1294,(R Z5336 u90 90),Z1294,Z1294⟩,⟨Z2237,Z5964,Z2237,Z2237⟩,⟨(R u63 Z3235 63),Z6832,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z705,(R (R (R Z4887 u72 72) u106 106) u124 124),Z705,Z705⟩,⟨Z1490,(R Z5469 u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6184,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3495,Z7042,Z3495,Z3495⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5147,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u116 (R (R Z2697 u84 84) u100 100) 116) u124 124),(R Z6496 u34 34),(R (R u116 (R (R Z2697 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2697 u84 84) u100 100) 116) u124 124)⟩,⟨Z3722,(R Z7192 u34 34),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7238 u34 34),(R u65 Z21 65)⟩,⟨Z972,(R Z5196 u84 84),Z972,Z972⟩,⟨Z1817,(R Z5671 u100 100),Z1817,Z1817⟩,⟨Z2806,(R Z6551 u34 34),Z2806,Z2806⟩⟩,⟨⟨Z261,(R Z4369 u90 90),(R Z7633 u34 34),Z261⟩,⟨(R Z1180 u88 88),(R (R (R Z5275 u84 84) u100 100) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2052 u38 38),Z5831,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3063 127),Z6727,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4815 u72 72) u90 90),(R Z7832 u118 118),(R u76 Z599 76)⟩,⟨Z1314,(R Z5376 u100 100),Z1314,Z1314⟩,⟨Z2318,Z6036,Z2318,Z2318⟩,⟨Z3264,(R Z6899 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5063 u84 84) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1515,(R (R Z5522 u90 90) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2511 49),Z6232,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3572,Z7100,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3849,Z7274,(R u65 Z64 65)⟩,⟨Z1048,(R Z5214 u84 84),Z1048,Z1048⟩,⟨(R u102 Z1899 102),(R Z5732 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u24 Z2875 24),Z6583,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4756 u72 72),Z7668,(R u15 Z320 15)⟩,⟨(R u24 Z1198 24),(R Z5303 u84 84),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2133 u106 106),(R Z5849 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),Z6759,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4846 u72 72),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1392,(R Z5413 u124 124),Z1392,Z1392⟩,⟨Z2351,Z6100,Z2351,Z2351⟩,⟨(R u127 Z3300 127),Z6964,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5084,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1542,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z6310 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3644,(R Z7128 u34 34),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,Z7365,(R u65 Z117 65)⟩,⟨Z1082,(R (R Z5232 u84 84) u90 90),Z1082,Z1082⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5764 u100 100),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u113 Z2953 113),Z6632,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4778 u72 72) u84 84),Z7726,(R u65 Z434 65)⟩,⟨Z1274,(R Z5320 u106 106),Z1274,Z1274⟩,⟨Z2197,(R Z5869 u124 124),Z2197,Z2197⟩,⟨Z3213,Z6818,Z3213,Z3213⟩⟩,⟨⟨Z669,(R (R (R Z4866 u72 72) u100 100) u124 124),Z669,Z669⟩,⟨Z1452,Z5450,Z1452,Z1452⟩,⟨(R u102 Z2383 102),Z6144,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3418,Z7016,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5117 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5570 u90 90) u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6446,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3690,(R Z7172 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4197 u84 84) u90 90),Z7571,(R u1 Z195 1)⟩,⟨Z1119,(R Z5254 u84 84),Z1119,Z1119⟩,⟨Z2025,(R Z5783 u100 100),Z2025,Z2025⟩,⟨Z2991,(R Z6684 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4797 u72 72) u124 124),(R Z7758 u34 34),(R u76 Z496 76)⟩,⟨Z1298,(R Z5345 u106 106),Z1298,Z1298⟩,⟨Z2242,(R Z5991 u34 34),Z2242,Z2242⟩,⟨(R u63 Z3247 63),(R Z6839 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z711,(R Z4891 u72 72),Z711,Z711⟩,⟨Z1494,(R Z5491 u106 106),Z1494,Z1494⟩,⟨Z2475,(R Z6195 u34 34),Z2475,Z2475⟩,⟨Z3514,Z7047,Z3514,Z3514⟩⟩,⟨⟨Z917,(R (R Z5155 u100 100) u124 124),Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5615 u100 100) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z6512,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3737,Z7201,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7246 u118 118),(R u65 Z28 65)⟩,⟨Z978,(R (R Z5201 u84 84) u106 106),Z978,Z978⟩,⟨Z1836,Z5704,Z1836,Z1836⟩,⟨(R u63 Z2826 63),(R Z6556 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4399 u90 90),(R Z7643 u34 34),(R Z273 u38 38)⟩,⟨(R u24 Z1186 24),(R Z5289 u84 84),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2064,(R Z5837 u124 124),Z2064,Z2064⟩,⟨(R Z3093 u52 52),Z6737,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4820 u72 72) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1364,Z5392,Z1364,Z1364⟩,⟨Z2327,Z6060,Z2327,Z2327⟩,⟨(R u63 Z3268 63),Z6905,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5070 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1519,(R (R Z5530 u90 90) u124 124),Z1519,Z1519⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,Z7107,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7282,(R u65 Z68 65)⟩,⟨Z1057,(R Z5218 u84 84),Z1057,Z1057⟩,⟨Z1923,(R (R Z5736 u106 106) u124 124),Z1923,Z1923⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R Z4764 u72 72),Z7684,(R u79 Z344 79)⟩,⟨(R u24 Z1202 24),(R Z5307 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2139,Z5853,Z2139,Z2139⟩,⟨(R u127 Z3164 127),Z6767,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4852 u72 72) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1396,(R Z5420 u90 90),Z1396,Z1396⟩,⟨Z2358,Z6108,Z2358,Z2358⟩,⟨Z3324,(R Z6972 u34 34),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R Z5088 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1549 u90 90),(R (R Z5548 u90 90) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2548 49),Z6404,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3656,(R Z7133 u34 34),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7411,(R u65 Z128 65)⟩,⟨(R u24 Z1087 24),(R Z5236 u84 84),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1977,(R (R Z5768 u100 100) u106 106),Z1977,Z1977⟩,⟨Z2961,(R Z6647 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4782 u72 72) u84 84) u124 124),(R Z7736 u34 34),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R Z5325 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2214,Z5895,Z2214,Z2214⟩,⟨Z3222,Z6822,Z3222,Z3222⟩⟩,⟨⟨Z689,(R Z4879 u72 72),Z689,Z689⟩,⟨Z1470,Z5456,Z1470,Z1470⟩,⟨(R u102 Z2394 102),Z6155,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5134,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1645,(R Z5576 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2632 113),(R Z6455 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3697,(R Z7178 u34 34),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4245 u84 84) u124 124),Z7587,(R u1 Z211 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5261 u84 84) u106 106),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2030,(R Z5817 u106 106),Z2030,Z2030⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6696 u118 118),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4801 u72 72),(R (R Z7764 u34 34) u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1302,(R Z5356 u106 106),Z1302,Z1302⟩,⟨Z2247,Z5999,Z2247,Z2247⟩,⟨(R u127 Z3251 127),(R (R Z6846 u34 34) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z716,(R Z4897 u72 72),Z716,Z716⟩,⟨Z1499,Z5503,Z1499,Z1499⟩,⟨Z2479,Z6203,Z2479,Z2479⟩,⟨Z3536,Z7052,Z3536,Z3536⟩⟩,⟨⟨Z935,(R Z5174 u106 106),Z935,Z935⟩,⟨Z1771,Z5643,Z1771,Z1771⟩,⟨(R u113 Z2738 113),(R Z6535 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3745,Z7218,Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7227,(R u1 Z6 1)⟩,⟨Z961,Z5186,Z961,Z961⟩,⟨Z1791,Z5658,Z1791,Z1791⟩,⟨Z2768,(R Z6542 u34 34),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z4318,Z7604,(R u65 Z227 65)⟩,⟨Z1155,(R (R Z5266 u84 84) u124 124),Z1155,Z1155⟩,⟨Z2039,(R Z5822 u106 106),Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4807 u72 72),Z7802,(R u79 Z551 79)⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,⟨Z2256,Z6016,Z2256,Z2256⟩,⟨(R u127 Z3256 127),(R Z6867 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z721,(R Z4902 u72 72),Z721,Z721⟩,⟨Z1506,(R Z5509 u90 90),Z1506,Z1506⟩,⟨Z2501,Z6212,Z2501,Z2501⟩,⟨Z3555,Z7069,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R Z7252 u34 34),(R u1 Z37 1)⟩,⟨(R Z994 u52 52),(R (R Z5206 u84 84) u124 124),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1871,(R Z5713 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6567 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4694,(R (R Z7650 u34 34) u118 118),(R u102 Z291 102)⟩,⟨(R u24 Z1191 24),(R (R Z5295 u84 84) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2105,(R Z5842 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3126 63),Z6748,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4825 u72 72) u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1375,(R (R Z5401 u106 106) u124 124),Z1375,Z1375⟩,⟨Z2342,Z6075,Z2342,Z2342⟩,⟨(R u63 Z3273 63),(R Z6915 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5075,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1529,(R Z5536 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2529 113),Z6271,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3614,Z7117,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7331,Z88⟩,⟨Z1074,(R (R Z5223 u84 84) u90 90),Z1074,Z1074⟩,⟨(R u102 Z1957 102),Z5746,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2930 49),Z6615,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4770 u72 72) u84 84) u90 90),(R Z7696 u34 34),(R u24 Z369 24)⟩,⟨Z1235,(R (R Z5312 u84 84) u124 124),Z1235,Z1235⟩,⟨Z2148,(R Z5858 u124 124),Z2148,Z2148⟩,⟨Z3195,Z6778,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4857 u72 72) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1405,(R Z5427 u90 90),Z1405,Z1405⟩,⟨(R Z2369 u38 38),(R Z6130 u34 34),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3372,(R Z6994 u34 34),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R Z5103 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6416,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3666,Z7152,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z160,(R Z3986 u72 72),(R Z7442 u118 118),Z160⟩,⟨(R u24 Z1092 24),(R Z5244 u84 84),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2003,(R (R Z5773 u100 100) u106 106),Z2003,Z2003⟩,⟨Z2978,Z6659,Z2978,Z2978⟩⟩,⟨⟨Z459,(R Z4787 u72 72),(R Z7748 u34 34),Z459⟩,⟨Z1291,(R (R Z5330 u90 90) u100 100),Z1291,Z1291⟩,⟨Z2224,Z5935,Z2224,Z2224⟩,⟨(R Z3229 u118 118),Z6828,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z702,(R (R Z4884 u72 72) u106 106),Z702,Z702⟩,⟨Z1481,(R Z5462 u124 124),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3489,Z7038,Z3489,Z3489⟩⟩,⟨⟨Z887,(R Z5141 u106 106),Z887,Z887⟩,⟨(R Z1657 u88 88),(R (R Z5584 u90 90) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6492,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3710,Z7187,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7233,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5193 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1813 u100 100),(R (R Z5665 u100 100) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2777 u38 38),(R Z6547 u34 34),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z4358,Z7626,(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R (R Z5271 u84 84) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2049,Z5827,Z2049,Z2049⟩,⟨(R u127 Z3057 127),Z6722,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4812 u72 72),Z7826,(R u76 Z593 76)⟩,⟨Z1311,Z5372,Z1311,Z1311⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6031,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3260 127),Z6889,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5060 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1512,(R (R Z5519 u90 90) u124 124),Z1512,Z1512⟩,⟨Z2505,Z6220,Z2505,Z2505⟩,⟨Z3564,Z7096,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,Z7264,(R u1 Z43 1)⟩,⟨Z1032,(R Z5210 u84 84),Z1032,Z1032⟩,⟨(R Z1894 u38 38),(R Z5725 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6575,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,(R Z4752 u72 72),(R Z7658 u118 118),Z300⟩,⟨(R u24 Z1195 24),(R Z5299 u84 84),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2125,(R Z5846 u106 106),Z2125,Z2125⟩,⟨(R u63 Z3139 63),Z6753,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4836 u72 72) u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1388,(R Z5406 u124 124),Z1388,Z1388⟩,⟨Z2347,(R Z6094 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3294 127),Z6933,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5081 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1536,(R (R Z5540 u90 90) u124 124),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6291,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3619,Z7124,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7355 u34 34),(R u1 Z104 1)⟩,⟨(R u24 Z1078 24),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1965 102),(R Z5752 u124 124),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2946 113),Z6627,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4774 u72 72) u84 84) u100 100),Z7717,(R u1 Z414 1)⟩,⟨Z1259,Z5316,Z1259,Z1259⟩,⟨Z2159,Z5865,Z2159,Z2159⟩,⟨Z3203,(R Z6808 u34 34),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4863 u72 72) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u76 Z1426 76),Z5432,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2376 102),Z6139,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3380,(R Z7000 u34 34),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5567 u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2607 49),Z6428,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3684,Z7157,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4130,Z7473,(R Z167 u12 12)⟩,⟨Z1107,(R Z5250 u84 84),Z1107,Z1107⟩,⟨Z2015,(R Z5779 u100 100),Z2015,Z2015⟩,⟨Z2988,Z6671,Z2988,Z2988⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4792 u72 72) u106 106),(R Z7753 u34 34),(R Z483 u12 12)⟩,⟨Z1295,(R (R Z5338 u90 90) u124 124),Z1295,Z1295⟩,⟨Z2238,Z5984,Z2238,Z2238⟩,⟨(R u63 Z3237 63),Z6834,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R (R Z4888 u72 72) u106 106),Z706,Z706⟩,⟨Z1491,(R Z5472 u100 100),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6188,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3496,(R Z7043 u34 34),Z3496,Z3496⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5150 u100 100) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5606 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u124 124),Z6500,(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u124 124)⟩,⟨Z3726,Z7197,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,Z7239,(R u65 Z22 65)⟩,⟨Z973,(R Z5197 u84 84),Z973,Z973⟩,⟨Z1823,(R Z5689 u106 106),Z1823,Z1823⟩,⟨(R u63 Z2814 63),(R Z6552 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4381 u90 90) u100 100),Z7636,(R Z270 u38 38)⟩,⟨(R u24 Z1183 24),(R (R Z5276 u84 84) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2054 u38 38),Z5832,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3068 u124 124),Z6731,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u76 Z600 76),(R (R (R Z4816 u72 72) u90 90) u100 100),Z7845,(R u76 Z600 76)⟩,⟨Z1341,(R Z5377 u100 100),Z1341,Z1341⟩,⟨Z2319,Z6038,Z2319,Z2319⟩,⟨(R u63 Z3265 63),Z6900,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5066 u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1516,(R (R Z5525 u90 90) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6234,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3575,Z7102,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7276 u118 118),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z5215 u84 84) u106 106),Z1051,Z1051⟩,⟨(R u102 Z1900 102),(R Z5733 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2891 116),Z6584,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4757 u72 72),Z7672,(R u79 Z340 79)⟩,⟨(R u24 Z1199 24),(R Z5304 u84 84),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2134 u106 106),(R (R Z5850 u106 106) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),Z6760,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4848 u72 72),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1393,Z5414,Z1393,Z1393⟩,⟨Z2352,Z6103,Z2352,Z2352⟩,⟨Z3317,Z6966,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),Z5085,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1546,(R (R Z5545 u90 90) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2540 113),(R Z6311 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3645,(R Z7130 u34 34),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,Z7378,(R u65 Z118 65)⟩,⟨Z1083,(R (R (R Z5233 u84 84) u90 90) u124 124),Z1083,Z1083⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5765 u100 100),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u113 Z2955 113),Z6636,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4779 u72 72) u84 84),(R Z7732 u118 118),(R u65 Z437 65)⟩,⟨Z1277,Z5322,Z1277,Z1277⟩,⟨Z2203,Z5870,Z2203,Z2203⟩,⟨Z3215,(R Z6819 u34 34),Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R Z4867 u72 72) u100 100),Z671,Z671⟩,⟨Z1465,Z5451,Z1465,Z1465⟩,⟨Z2384,Z6148,Z2384,Z2384⟩,⟨Z3424,Z7017,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5127,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1606,(R (R Z5571 u90 90) u106 106),Z1606,Z1606⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6448,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3691,Z7173,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4199 u84 84) u90 90),(R Z7576 u118 118),(R u1 Z200 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5255 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2027,(R (R Z5784 u100 100) u124 124),Z2027,Z2027⟩,⟨(R (R Z3012 u106 106) u124 124),Z6687,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4798 u72 72),(R Z7759 u34 34),(R (R Z510 u90 90) u106 106)⟩,⟨Z1299,Z5348,Z1299,Z1299⟩,⟨Z2243,(R Z5992 u34 34),Z2243,Z2243⟩,⟨(R u127 Z3248 127),(R Z6841 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z713,(R (R Z4892 u72 72) u124 124),Z713,Z713⟩,⟨Z1495,Z5495,Z1495,Z1495⟩,⟨Z2476,(R Z6196 u34 34),Z2476,Z2476⟩,⟨Z3517,Z7048,Z3517,Z3517⟩⟩,⟨⟨Z922,(R Z5156 u100 100),Z922,Z922⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5634 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2706 49),Z6516,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3739,Z7215,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,Z7247,(R u65 Z31 65)⟩,⟨(R u24 Z981 24),(R Z5202 u84 84),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5707 u124 124),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u127 Z2834 127),(R (R Z6562 u34 34) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z281,(R Z4406 u90 90),(R Z7645 u34 34),Z281⟩,⟨(R u24 Z1187 24),(R (R Z5290 u84 84) u124 124),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u102 Z2070 102),(R Z5838 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3094,(R Z6738 u34 34),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4821 u72 72) u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1366,Z5393,Z1366,Z1366⟩,⟨Z2330,(R Z6062 u34 34),Z2330,Z2330⟩,⟨(R u63 Z3269 63),Z6906,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5071 u84 84) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,(R Z5531 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2525 113),(R Z6254 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3595,(R Z7108 u34 34),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7285 u118 118),(R u65 Z69 65)⟩,⟨Z1058,(R Z5219 u84 84),Z1058,Z1058⟩,⟨(R u102 Z1951 102),(R Z5737 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2914 49),Z6603,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4765 u72 72),(R Z7688 u34 34),(R u79 Z346 79)⟩,⟨(R u24 Z1203 24),(R (R Z5308 u84 84) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2140,Z5854,Z2140,Z2140⟩,⟨(R u127 Z3166 127),(R Z6769 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4853 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1398,(R (R Z5421 u90 90) u100 100),Z1398,Z1398⟩,⟨Z2360,Z6112,Z2360,Z2360⟩,⟨Z3325,Z6975,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),Z5091,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1550,(R (R (R Z5549 u90 90) u100 100) u124 124),Z1550,Z1550⟩,⟨(R u49 Z2550 49),Z6408,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3658,(R Z7136 u34 34),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7421 u118 118),(R u65 Z129 65)⟩,⟨(R u24 Z1088 24),(R (R Z5237 u84 84) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1978,(R (R Z5769 u100 100) u106 106),Z1978,Z1978⟩,⟨Z2965,(R Z6648 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4783 u72 72) u84 84),(R (R Z7739 u34 34) u118 118),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),Z5326,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2217,Z5903,Z2217,Z2217⟩,⟨(R Z3224 u118 118),Z6823,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z694,(R Z4880 u72 72),Z694,Z694⟩,⟨Z1471,(R Z5457 u106 106),Z1471,Z1471⟩,⟨(R Z2397 u106 106),Z6156,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3460,(R Z7029 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z864,(R Z5136 u124 124),Z864,Z864⟩,⟨(R Z1653 u88 88),(R Z5577 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),(R Z6456 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3699,Z7181,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4246 u84 84) u124 124),(R Z7588 u34 34),(R u1 Z213 1)⟩,⟨Z1129,(R Z5262 u84 84),Z1129,Z1129⟩,⟨Z2035,(R Z5818 u106 106),Z2035,Z2035⟩,⟨(R (R Z3016 u90 90) u106 106),Z6699,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4802 u72 72),(R Z7765 u34 34),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1303,Z5359,Z1303,Z1303⟩,⟨Z2248,Z6003,Z2248,Z2248⟩,⟨(R u127 Z3252 127),(R Z6847 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,(R Z4898 u72 72),Z717,Z717⟩,⟨Z1500,(R Z5504 u124 124),Z1500,Z1500⟩,⟨Z2491,Z6204,Z2491,Z2491⟩,⟨Z3546,Z7055,Z3546,Z3546⟩⟩,⟨⟨Z938,(R Z5175 u106 106),Z938,Z938⟩,⟨Z1782,(R Z5648 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2739 113),(R Z6536 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3746,Z7220,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R Z7228 u34 34),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),(R Z5188 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1808,Z5659,Z1808,Z1808⟩,⟨(R Z2774 u38 38),(R Z6543 u34 34),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4322,Z7611,(R u65 Z232 65)⟩,⟨Z1167,(R Z5267 u84 84),Z1167,Z1167⟩,⟨Z2040,Z5823,Z2040,Z2040⟩,⟨(R u63 Z3036 63),Z6714,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4809 u72 72),Z7819,(R u79 Z555 79)⟩,⟨Z1308,Z5369,Z1308,Z1308⟩,⟨Z2259,(R Z6023 u118 118),Z2259,Z2259⟩,⟨(R u127 Z3257 127),Z6868,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z722,(R Z5057 u84 84),Z722,Z722⟩,⟨Z1507,(R Z5510 u90 90),Z1507,Z1507⟩,⟨Z2502,Z6215,Z2502,Z2502⟩,⟨Z3560,(R Z7080 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R (R Z7255 u34 34) u118 118),(R u1 Z38 1)⟩,⟨Z1023,(R Z5207 u84 84),Z1023,Z1023⟩,⟨Z1885,(R Z5714 u100 100),Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R Z6568 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4710,(R Z7651 u34 34),(R u102 Z292 102)⟩,⟨(R u24 Z1192 24),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2108,(R Z5843 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3127 63),Z6749,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4827 u72 72),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1376,(R Z5402 u106 106),Z1376,Z1376⟩,⟨Z2343,Z6084,Z2343,Z2343⟩,⟨(R u63 Z3274 63),Z6916,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5077,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1530,(R Z5537 u90 90),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6280,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3615,(R Z7118 u34 34),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7332,(R u1 Z91 1)⟩,⟨Z1075,(R (R Z5224 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u102 Z1959 102),(R Z5748 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2932 49),Z6616,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4771 u72 72) u84 84),Z7700,(R u24 Z372 24)⟩,⟨Z1236,(R Z5313 u90 90),Z1236,Z1236⟩,⟨Z2149,Z5859,Z2149,Z2149⟩,⟨Z3197,Z6781,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R Z4858 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1407,(R Z5428 u90 90),Z1407,Z1407⟩,⟨(R Z2370 u38 38),(R Z6131 u34 34),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3375,(R Z6995 u34 34),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5104 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5564 u90 90) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),Z6420,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3670,Z7153,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3990 u72 72),(R Z7446 u34 34),(R Z162 u12 12)⟩,⟨Z1094,(R (R Z5245 u84 84) u124 124),Z1094,Z1094⟩,⟨Z2004,(R Z5774 u100 100),Z2004,Z2004⟩,⟨Z2980,Z6660,Z2980,Z2980⟩⟩,⟨⟨Z465,(R Z4788 u72 72),(R Z7749 u34 34),Z465⟩,⟨Z1292,(R (R Z5333 u90 90) u106 106),Z1292,Z1292⟩,⟨Z2229,Z5939,Z2229,Z2229⟩,⟨(R u63 Z3232 63),(R Z6829 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,(R (R Z4885 u72 72) u106 106),Z703,Z703⟩,⟨Z1482,Z5463,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6170,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3491,Z7040,Z3491,Z3491⟩⟩,⟨⟨Z888,Z5144,Z888,Z888⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5586 u90 90) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6494 u34 34),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3719,Z7189,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7236 u118 118),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5194 u84 84) u90 90),Z969,Z969⟩,⟨(R Z1814 u100 100),(R Z5668 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2778 u38 38),(R Z6548 u34 34),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,(R Z4362 u124 124),Z7629,Z247⟩,⟨(R Z1177 u88 88),(R (R Z5273 u84 84) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2050,Z5828,Z2050,Z2050⟩,⟨(R u127 Z3061 127),Z6724,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4813 u72 72) u90 90),(R Z7828 u118 118),(R u76 Z594 76)⟩,⟨Z1312,(R Z5374 u100 100),Z1312,Z1312⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u127 Z3261 127),Z6890,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5061 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1513,(R Z5520 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2509 49),(R Z6228 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3566,(R Z7097 u34 34),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,Z7265,(R u65 Z62 65)⟩,⟨Z1045,(R Z5211 u84 84),Z1045,Z1045⟩,⟨(R Z1896 u38 38),Z5728,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,Z6576,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R Z4753 u72 72),Z7659,(R u15 Z308 15)⟩,⟨(R u24 Z1196 24),(R Z5300 u84 84),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2130 u106 106),(R Z5847 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3140 63),(R Z6754 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4838 u72 72),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1389,Z5408,Z1389,Z1389⟩,⟨Z2348,(R Z6095 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3298 127),(R Z6936 u34 34),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5082,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1540,(R Z5541 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3620,(R Z7126 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R Z7356 u34 34),(R u65 Z115 65)⟩,⟨(R u24 Z1079 24),(R (R Z5229 u84 84) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1968 102),(R (R Z5761 u100 100) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2947 113),Z6628,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4776 u72 72) u84 84),Z7723,(R u1 Z415 1)⟩,⟨Z1260,(R Z5317 u100 100),Z1260,Z1260⟩,⟨Z2189,(R Z5866 u124 124),Z2189,Z2189⟩,⟨Z3209,Z6813,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4864 u72 72) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5439,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2377,Z6140,Z2377,Z2377⟩,⟨Z3395,Z7002,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5113 u90 90) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5568 u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6432,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3686,Z7166,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4190 u84 84),(R Z7481 u118 118),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1108,(R (R Z5251 u84 84) u106 106),Z1108,Z1108⟩,⟨Z2016,(R (R Z5781 u100 100) u124 124),Z2016,Z2016⟩,⟨Z2989,Z6672,Z2989,Z2989⟩⟩,⟨⟨Z484,(R Z4795 u72 72),(R Z7754 u34 34),Z484⟩,⟨Z1296,(R Z5339 u90 90),Z1296,Z1296⟩,⟨Z2240,Z5988,Z2240,Z2240⟩,⟨(R u63 Z3238 63),(R Z6837 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,(R Z4889 u72 72),Z707,Z707⟩,⟨Z1492,Z5487,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6192,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3498,Z7044,Z3498,Z3498⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5152 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5610 u100 100) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u124 124),Z6504,(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u124 124)⟩,⟨Z3733,Z7198,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,Z7241,(R u65 Z24 65)⟩,⟨(R u24 Z975 24),(R (R Z5198 u84 84) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1825,(R Z5690 u106 106),Z1825,Z1825⟩,⟨(R u63 Z2815 63),(R Z6554 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4383 u90 90) u100 100),Z7638,(R Z271 u38 38)⟩,⟨(R u24 Z1184 24),(R Z5286 u84 84),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u102 Z2058 102),(R Z5833 u124 124),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3087,Z6735,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4818 u72 72) u90 90),(R Z7851 u118 118),(R u76 Z601 76)⟩,⟨Z1343,(R Z5378 u100 100),Z1343,Z1343⟩,⟨Z2321,Z6050,Z2321,Z2321⟩,⟨(R u63 Z3266 63),Z6902,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5067 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1517,(R Z5526 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2515 49),Z6242,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3589,(R Z7105 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7277,(R u65 Z66 65)⟩,⟨Z1052,(R Z5216 u84 84),Z1052,Z1052⟩,⟨(R u102 Z1905 102),(R Z5734 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2902 116),Z6588,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4758 u72 72) u100 100),(R Z7680 u118 118),(R u79 Z341 79)⟩,⟨(R u24 Z1200 24),(R (R Z5305 u84 84) u124 124),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2135,(R Z5851 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R Z6762 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4849 u72 72) u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1394,(R Z5418 u90 90),Z1394,Z1394⟩,⟨Z2354,Z6104,Z2354,Z2354⟩,⟨Z3318,(R Z6969 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),(R Z5086 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1547 u90 90),(R (R Z5546 u90 90) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2541,Z6320,Z2541,Z2541⟩,⟨Z3649,(R Z7131 u34 34),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7382,(R u65 Z126 65)⟩,⟨Z1085,(R (R Z5234 u84 84) u90 90),Z1085,Z1085⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5766 u100 100) u124 124),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2956 113),Z6639,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4780 u72 72) u84 84),(R Z7734 u34 34),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),Z5323,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,(R Z5871 u124 124),Z2210,Z2210⟩,⟨Z3216,Z6820,Z3216,Z3216⟩⟩,⟨⟨Z683,(R (R Z4876 u72 72) u106 106),Z683,Z683⟩,⟨Z1468,Z5453,Z1468,Z1468⟩,⟨(R u102 Z2388 102),Z6151,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3452,Z7018,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5128 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,(R Z5573 u90 90),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6452,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3694,Z7175,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4201 u84 84),Z7577,(R u1 Z201 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5256 u84 84) u124 124),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2028,(R Z5785 u100 100),Z2028,Z2028⟩,⟨(R (R Z3013 u90 90) u124 124),Z6688,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4799 u72 72) u90 90),(R (R Z7761 u34 34) u118 118),(R u15 Z531 15)⟩,⟨Z1300,(R Z5350 u124 124),Z1300,Z1300⟩,⟨Z2244,Z5995,Z2244,Z2244⟩,⟨(R u127 Z3249 127),(R Z6842 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,(R Z4894 u72 72),Z714,Z714⟩,⟨Z1496,(R Z5497 u124 124),Z1496,Z1496⟩,⟨Z2477,Z6199,Z2477,Z2477⟩,⟨Z3519,Z7049,Z3519,Z3519⟩⟩,⟨⟨Z925,(R Z5172 u106 106),Z925,Z925⟩,⟨Z1765,(R Z5635 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6532,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3741,Z7216,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3811,(R Z7248 u34 34),(R u65 Z34 65)⟩,⟨(R u24 Z982 24),(R Z5203 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5709 u100 100),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u127 Z2837 127),(R (R Z6563 u34 34) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4574 u100 100),(R Z7646 u34 34),(R u102 Z282 102)⟩,⟨(R u24 Z1188 24),(R (R Z5292 u84 84) u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2083,(R Z5839 u106 106),Z2083,Z2083⟩,⟨(R Z3095 u52 52),Z6741,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4822 u72 72) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1369,(R Z5398 u106 106),Z1369,Z1369⟩,⟨Z2338,(R Z6063 u34 34),Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z6907 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5072 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1522,(R (R Z5532 u90 90) u100 100),Z1522,Z1522⟩,⟨(R u113 Z2526 113),(R Z6255 u34 34),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3596,Z7110,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,Z7286,(R u65 Z70 65)⟩,⟨Z1070,(R (R Z5220 u84 84) u124 124),Z1070,Z1070⟩,⟨(R u102 Z1952 102),Z5739,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2920 49),Z6607,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4767 u72 72),(R Z7690 u34 34),(R Z349 u72 72)⟩,⟨(R u24 Z1204 24),(R Z5309 u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2142,(R Z5855 u124 124),Z2142,Z2142⟩,⟨Z3175,Z6772,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4854 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1399,(R Z5423 u90 90),Z1399,Z1399⟩,⟨Z2361,Z6120,Z2361,Z2361⟩,⟨Z3352,Z6977,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),Z5099,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1551 u90 90),(R (R Z5550 u90 90) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6410 u34 34),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3661,Z7144,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,Z7422,(R u65 Z130 65)⟩,⟨(R u24 Z1089 24),(R Z5239 u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z1983,(R (R Z5770 u100 100) u106 106),Z1983,Z1983⟩,⟨Z2969,Z6651,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z449 65),(R Z4784 u72 72),(R Z7740 u34 34),(R u65 Z449 65)⟩,⟨Z1287,(R Z5327 u90 90),Z1287,Z1287⟩,⟨Z2218,Z5907,Z2218,Z2218⟩,⟨(R Z3225 u118 118),Z6824,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z695,(R (R Z4881 u72 72) u124 124),Z695,Z695⟩,⟨Z1478,Z5458,Z1478,Z1478⟩,⟨Z2401,(R Z6163 u118 118),Z2401,Z2401⟩,⟨Z3465,Z7030,Z3465,Z3465⟩⟩,⟨⟨Z875,Z5137,Z875,Z875⟩,⟨(R Z1654 u88 88),(R Z5580 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),Z6460,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3701,Z7183,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4247 u84 84) u124 124),(R Z7590 u34 34),(R u65 Z221 65)⟩,⟨(R u24 Z1130 24),(R Z5263 u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2036,(R Z5819 u106 106),Z2036,Z2036⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6700,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4803 u72 72) u100 100),(R (R Z7768 u34 34) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1304,(R Z5363 u100 100),Z1304,Z1304⟩,⟨Z2250,Z6004,Z2250,Z2250⟩,⟨(R u127 Z3253 127),Z6856,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,(R (R Z4899 u72 72) u124 124),Z718,Z718⟩,⟨Z1501,Z5505,Z1501,Z1501⟩,⟨Z2492,Z6207,Z2492,Z2492⟩,⟨Z3547,Z7057,Z3547,Z3547⟩⟩,⟨⟨Z939,(R (R Z5176 u106 106) u124 124),Z939,Z939⟩,⟨Z1787,(R Z5653 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R Z6538 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3747,Z7222,Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,Z7229,(R u1 Z9 1)⟩,⟨(R Z965 u84 84),Z5189,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1809,(R Z5661 u124 124),Z1809,Z1809⟩,⟨Z2775,(R Z6544 u34 34),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z4326,Z7613,(R u65 Z237 65)⟩,⟨Z1168,(R (R Z5269 u84 84) u100 100),Z1168,Z1168⟩,⟨Z2047,Z5824,Z2047,Z2047⟩,⟨(R u63 Z3037 63),Z6719,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4810 u72 72),Z7822,(R u79 Z556 79)⟩,⟨Z1309,Z5370,Z1309,Z1309⟩,⟨(R Z2264 u12 12),Z6027,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3258 127),Z6877,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z723,(R Z5058 u84 84),Z723,Z723⟩,⟨Z1510,(R Z5515 u90 90),Z1510,Z1510⟩,⟨Z2503,Z6216,Z2503,Z2503⟩,⟨Z3561,Z7081,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7256 u34 34),(R u1 Z40 1)⟩,⟨Z1025,(R (R Z5208 u84 84) u90 90),Z1025,Z1025⟩,⟨(R Z1892 u38 38),(R (R Z5715 u100 100) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4718,Z7655,(R u102 Z293 102)⟩,⟨(R u24 Z1193 24),(R (R Z5297 u84 84) u106 106),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2109,(R Z5844 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3128 63),Z6751,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4831 u72 72) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1381,Z5403,Z1381,Z1381⟩,⟨Z2344,Z6087,Z2344,Z2344⟩,⟨(R u127 Z3292 127),(R Z6922 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5078 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1534,(R Z5538 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2531 113),(R Z6286 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3616,Z7120,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7333 u34 34),(R u1 Z92 1)⟩,⟨Z1076,(R (R (R Z5225 u84 84) u90 90) u100 100),Z1076,Z1076⟩,⟨(R u102 Z1961 102),Z5749,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2940 113),(R Z6623 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z375,(R (R Z4772 u72 72) u84 84),Z7713,Z375⟩,⟨Z1241,Z5314,Z1241,Z1241⟩,⟨Z2152,Z5863,Z2152,Z2152⟩,⟨Z3200,(R Z6791 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4860 u72 72) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1409,(R (R Z5429 u90 90) u124 124),Z1409,Z1409⟩,⟨(R Z2372 u38 38),(R Z6132 u34 34),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3376,(R Z6996 u34 34),Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5105 u90 90) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),Z6423,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3680,Z7154,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3993 u72 72) u90 90),(R Z7448 u34 34),Z164⟩,⟨Z1095,(R Z5247 u84 84),Z1095,Z1095⟩,⟨Z2006,(R Z5775 u100 100),Z2006,Z2006⟩,⟨Z2981,(R Z6667 u118 118),Z2981,Z2981⟩⟩,⟨⟨Z476,(R (R Z4789 u72 72) u100 100),(R Z7750 u34 34),Z476⟩,⟨Z1293,(R Z5335 u90 90),Z1293,Z1293⟩,⟨Z2236,Z5960,Z2236,Z2236⟩,⟨(R u63 Z3233 63),Z6831,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,(R (R Z4886 u72 72) u106 106),Z704,Z704⟩,⟨Z1483,(R (R Z5466 u100 100) u106 106),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6172,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3493,Z7041,Z3493,Z3493⟩⟩,⟨⟨Z889,(R Z5146 u124 124),Z889,Z889⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5598 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),(R Z6495 u34 34),(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,⟨Z3721,Z7191,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7237,(R u65 Z20 65)⟩,⟨(R u24 Z971 24),(R Z5195 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1815 u100 100),(R (R Z5670 u100 100) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2779 u38 38),(R Z6550 u34 34),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z249,Z4366,(R Z7632 u118 118),Z249⟩,⟨(R Z1179 u88 88),(R (R Z5274 u84 84) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2051 u38 38),(R Z5830 u124 124),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3062 127),Z6726,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4814 u72 72) u90 90),Z7829,(R u76 Z595 76)⟩,⟨Z1313,(R (R Z5375 u100 100) u106 106),Z1313,Z1313⟩,⟨Z2300,Z6035,Z2300,Z2300⟩,⟨(R u127 Z3263 127),Z6894,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5062 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1514,(R Z5521 u90 90),Z1514,Z1514⟩,⟨(R u49 Z2510 49),Z6231,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3569,Z7098,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,Z7273,(R u65 Z63 65)⟩,⟨Z1046,(R (R Z5212 u84 84) u100 100),Z1046,Z1046⟩,⟨Z1897,Z5731,Z1897,Z1897⟩,⟨(R u24 Z2874 24),Z6580,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4754 u72 72) u90 90),Z7662,(R u15 Z309 15)⟩,⟨(R u24 Z1197 24),(R (R Z5301 u84 84) u124 124),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2131 u106 106),(R (R Z5848 u106 106) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3151 127),Z6757,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4842 u72 72) u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1390,Z5411,Z1390,Z1390⟩,⟨Z2349,Z6099,Z2349,Z2349⟩,⟨(R u127 Z3299 127),(R Z6944 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5083,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1541,(R (R Z5543 u90 90) u100 100),Z1541,Z1541⟩,⟨(R u113 Z2537 113),Z6304,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3642,Z7127,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z7361 u34 34),(R u65 Z116 65)⟩,⟨(R u24 Z1080 24),(R (R Z5231 u84 84) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5763 u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2952 113),Z6631,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4777 u72 72) u84 84) u106 106),(R Z7725 u118 118),(R u1 Z426 1)⟩,⟨Z1273,Z5319,Z1273,Z1273⟩,⟨Z2191,Z5867,Z2191,Z2191⟩,⟨Z3210,Z6817,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4865 u72 72) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,Z5442,Z1447,Z1447⟩,⟨(R u102 Z2382 102),Z6143,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3417,Z7009,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5114 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5569 u90 90) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6436,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3689,Z7169,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z194,(R Z4194 u84 84),Z7567,Z194⟩,⟨Z1110,(R Z5252 u84 84),Z1110,Z1110⟩,⟨Z2024,(R Z5782 u100 100),Z2024,Z2024⟩,⟨Z2990,Z6675,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z486 76),(R Z4796 u72 72),(R Z7755 u34 34),(R u76 Z486 76)⟩,⟨Z1297,Z5341,Z1297,Z1297⟩,⟨Z2241,(R Z5990 u34 34),Z2241,Z2241⟩,⟨(R u63 Z3242 63),Z6838,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,(R Z4890 u72 72),Z708,Z708⟩,⟨Z1493,(R Z5490 u106 106),Z1493,Z1493⟩,⟨Z2454,(R Z6194 u34 34),Z2454,Z2454⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩,⟨⟨(R Z915 u90 90),(R Z5153 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5613 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6508,Z2700,Z2700⟩,⟨Z3735,(R Z7200 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7243,(R u65 Z25 65)⟩,⟨(R u24 Z976 24),(R Z5200 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1827,(R Z5692 u106 106),Z1827,Z1827⟩,⟨(R u63 Z2824 63),(R Z6555 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4397 u90 90),Z7642,(R Z272 u38 38)⟩,⟨(R u24 Z1185 24),(R Z5288 u84 84),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u102 Z2059 102),Z5834,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3092 u52 52),Z6736,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1355,(R (R Z5380 u100 100) u124 124),Z1355,Z1355⟩,⟨Z2326,Z6056,Z2326,Z2326⟩,⟨(R u63 Z3267 63),Z6904,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5069 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1518,(R Z5528 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2518 49),Z6246,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3591,Z7106,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7279,(R u65 Z67 65)⟩,⟨Z1053,(R Z5217 u84 84),Z1053,Z1053⟩,⟨Z1911,(R Z5735 u106 106),Z1911,Z1911⟩,⟨(R (R Z2909 u88 88) u118 118),Z6599,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4761 u72 72) u106 106),Z7681,(R u79 Z343 79)⟩,⟨(R u24 Z1201 24),(R Z5306 u84 84),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2137,(R (R Z5852 u106 106) u124 124),Z2137,Z2137⟩,⟨(R u127 Z3162 127),Z6763,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4851 u72 72),Z618,Z618⟩,⟨Z1395,(R Z5419 u90 90),Z1395,Z1395⟩,⟨Z2355,Z6106,Z2355,Z2355⟩,⟨Z3320,Z6970,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z5087,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1548 u90 90),(R (R Z5547 u90 90) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2546 49),Z6336,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3651,(R Z7132 u34 34),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7391,(R u65 Z127 65)⟩,⟨Z1086,(R Z5235 u84 84),Z1086,Z1086⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5767 u100 100),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u113 Z2958 113),Z6640,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4781 u72 72) u84 84),(R Z7735 u34 34),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),Z5324,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2212,Z5883,Z2212,Z2212⟩,⟨Z3219,Z6821,Z3219,Z3219⟩⟩,⟨⟨Z688,(R Z4878 u72 72),Z688,Z688⟩,⟨Z1469,(R Z5454 u100 100),Z1469,Z1469⟩,⟨(R u102 Z2389 102),Z6152,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3456,(R Z7020 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5131 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1644,(R (R Z5575 u90 90) u124 124),Z1644,Z1644⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6454 u34 34),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3696,Z7176,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4203 u84 84),Z7581,(R u1 Z206 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5258 u84 84) u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2029,(R (R Z5788 u100 100) u124 124),Z2029,Z2029⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6695 u118 118),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4800 u72 72),(R Z7762 u34 34),(R Z536 u12 12)⟩,⟨Z1301,Z5352,Z1301,Z1301⟩,⟨Z2245,Z5996,Z2245,Z2245⟩,⟨(R u127 Z3250 127),(R Z6843 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R (R Z4896 u72 72) u124 124),Z715,Z715⟩,⟨Z1497,Z5499,Z1497,Z1497⟩,⟨Z2478,Z6200,Z2478,Z2478⟩,⟨Z3524,(R Z7051 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z926,(R Z5173 u106 106),Z926,Z926⟩,⟨Z1770,(R Z5637 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R Z6534 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3742,(R Z7217 u34 34),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,(R Z7250 u34 34),Z35⟩,⟨Z984,(R Z5204 u84 84),Z984,Z984⟩,⟨(R Z1843 u52 52),(R (R Z5710 u100 100) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u127 Z2840 127),(R (R Z6564 u34 34) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4654 u106 106),(R Z7647 u34 34),(R u102 Z283 102)⟩,⟨(R u24 Z1189 24),(R (R Z5293 u84 84) u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2084,(R Z5840 u106 106),Z2084,Z2084⟩,⟨(R Z3096 u52 52),Z6744,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4823 u72 72) u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1370,(R Z5399 u106 106),Z1370,Z1370⟩,⟨Z2339,(R Z6064 u34 34),Z2339,Z2339⟩,⟨(R u63 Z3271 63),Z6910,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5073,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1525,(R Z5534 u90 90),Z1525,Z1525⟩,⟨(R u113 Z2527 113),(R Z6256 u34 34),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3602,Z7111,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,Z7289,(R u65 Z71 65)⟩,⟨Z1071,(R Z5221 u84 84),Z1071,Z1071⟩,⟨(R u102 Z1954 102),(R Z5741 u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4768 u72 72) u84 84),(R Z7692 u34 34),(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),(R (R Z5310 u84 84) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2143,Z5856,Z2143,Z2143⟩,⟨Z3177,Z6774,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R Z4855 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1401,(R (R Z5424 u90 90) u106 106),Z1401,Z1401⟩,⟨Z2364,Z6124,Z2364,Z2364⟩,⟨Z3357,(R Z6980 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5101,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1552 u90 90),(R (R Z5559 u90 90) u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6411 u34 34),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3663,Z7145,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z139,Z3915,(R Z7424 u34 34),Z139⟩,⟨(R u24 Z1090 24),(R (R Z5240 u84 84) u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2001,(R (R Z5771 u100 100) u106 106),Z2001,Z2001⟩,⟨Z2971,Z6652,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4785 u72 72) u90 90),(R Z7741 u34 34),(R u65 Z450 65)⟩,⟨Z1289,(R Z5328 u90 90),Z1289,Z1289⟩,⟨Z2219,(R Z5915 u34 34),Z2219,Z2219⟩,⟨(R Z3227 u118 118),Z6825,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z696,(R Z4882 u72 72),Z696,Z696⟩,⟨Z1479,Z5460,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3467,(R Z7036 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z885,(R Z5138 u100 100),Z885,Z885⟩,⟨Z1655,(R (R Z5582 u90 90) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z6472,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3703,Z7184,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4254,(R Z7592 u34 34),(R u65 Z225 65)⟩,⟨Z1141,(R Z5264 u84 84),Z1141,Z1141⟩,⟨Z2037,(R Z5820 u106 106),Z2037,Z2037⟩,⟨Z3018,(R Z6711 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4805 u72 72),Z7777,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1305,(R Z5366 u106 106),Z1305,Z1305⟩,⟨Z2253,Z6011,Z2253,Z2253⟩,⟨(R u127 Z3254 127),Z6864,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,(R Z4900 u72 72),Z719,Z719⟩,⟨Z1503,(R Z5506 u124 124),Z1503,Z1503⟩,⟨Z2496,Z6208,Z2496,Z2496⟩,⟨Z3551,(R Z7058 u34 34),Z3551,Z3551⟩⟩,⟨⟨Z940,(R Z5177 u106 106),Z940,Z940⟩,⟨Z1788,Z5655,Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R Z6539 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3749,(R Z7225 u118 118),Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28512 ok28512)
