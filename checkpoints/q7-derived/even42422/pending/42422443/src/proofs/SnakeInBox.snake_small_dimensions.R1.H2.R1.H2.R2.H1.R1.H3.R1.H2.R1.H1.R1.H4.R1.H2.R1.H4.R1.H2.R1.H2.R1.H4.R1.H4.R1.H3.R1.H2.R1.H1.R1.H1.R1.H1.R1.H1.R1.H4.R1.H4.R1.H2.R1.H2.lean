import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s36255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 134156257230956) (lf 57349)) (node (lf 2214830105) (lf 8265042144118633463824) (lf 2214830105) (lf 2214830105)) (node (lf 1044949476249747592) (lf 1008906379606097974) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3424597) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992683) (lf 954863182198259736) (lf 12684992683) (lf 12684992683)) (node (lf 5436465225) (lf 1117009263874408532) (lf 5436465225) (lf 5436465225)) (node (lf 7584161873) (lf 9002893894868871446548) (lf 7584161873) (lf 7584161873))) (node (node (lf 936836693155233932) (lf 1008913528579162128) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107986675685179542) (lf 7896134290838605381660) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12544308438262509764628) (lf 1004410481391730744) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854497302812360888) (lf 103366441533496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 1117015865977405536) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 8389369885) (lf 81372987424776) (lf 8389369885) (lf 8389369885)) (node (lf 14093889000144529899614) (lf 7674737355146901635140) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 872488965) (lf 3277107) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 9298113855443775946768) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 1135009369001164858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915977) (lf 108861046964236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 15973269646) (lf 1117005965339246616) (lf 15973269646) (lf 15973269646)) (node (lf 62128917192777) (lf 1117012562409291866) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 134150351650836) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 9150593952646429409308) (lf 33539064487979) (lf 33539064487979)) (node (lf 1098999269653250196) (lf 14966882372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846315739) (lf 8560181064089500958776) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 981863889643962384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 954863182198259764) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135030266232471708) (lf 8117414143935113560072) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056893) (lf 120959433146436) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 85765396856856) (lf 1908903) (lf 1908903)) (node (lf 7315529741) (lf 981894677446475848) (lf 7315529741) (lf 7315529741)) (node (lf 16846250155) (lf 8707908114877520871436) (lf 16846250155) (lf 16846250155))) (node (node (lf 774704907278172292) (lf 3441009) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133053390700723) (lf 774704901304713244) (lf 133053390700723) (lf 133053390700723)) (node (lf 50033618231379) (lf 882782499154460684) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908754132) (lf 6936804527508742930474) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 116558702747794) (lf 1135014320024813612) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126003273486385306) (lf 7600878308063751618604) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 121510733439179) (lf 945870277333106768) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 9003002001051137835064) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386137229) (lf 6862963493724590800912) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489772093634) (lf 1135017065582231604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 141302345474257) (lf 115457848393736) (lf 141302345474257) (lf 141302345474257)) (node (lf 3285391) (lf 127556637229126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 981879282806915096) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 8265123242996786741326) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913375404) (lf 9002839851673342902292) (lf 16913375404) (lf 16913375404))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 11363716799950966136852) (lf 1008892084880834588) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8929206034056162730178) (lf 14966489108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 101167015591986) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 1008919579315667022) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 8265042159511796252716) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555816989) (lf 16375513183) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 111063291478076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778267) (lf 981863889644191760) (lf 778267) (lf 778267)) (node (lf 12101424440460528091144) (lf 123152819290164) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1990851) (lf 8707610877302113878028) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 120960238452816) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 7822347307946563190800) (lf 2214797329) (lf 2214797329)) (node (lf 7181295691) (lf 7822320309438543102010) (lf 7181295691) (lf 7181295691)) (node (lf 9076870068535266164902) (lf 7674692288364302270476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3490135) (lf 5033385995) (lf 5033385995)) (node (lf 130303739125901) (lf 1116992771199516696) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 981902374027870294) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679251) (lf 7748569341049868779540) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 107212852920344) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 7896161312436369653788) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 1099000916973879352) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410180968632) (lf 9002857885863061717048) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627467) (lf 138546787516483) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 8265123224305089069100) (lf 1663171) (lf 1663171)) (node (lf 139103053766869) (lf 6936741458422261956616) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105567) (lf 7674755369545411149892) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 1324087979878400006) (lf 9150548910053085855760) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5436432397) (lf 927851481917931592) (lf 5436432397) (lf 5436432397)) (node (lf 136355080093896) (lf 8707773006888699510796) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3020136461) (lf 3162467) (lf 3020136461) (lf 3020136461)) (node (lf 7583670289) (lf 981902372551442456) (lf 7583670289) (lf 7583670289)) (node (lf 101553901350691461298454544) (lf 1135043453861691504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 68727597867061) (lf 8707908119275567382548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 878301994438541356) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104750433446281242) (lf 819749693805723692) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 135804116164807) (lf 1062972120760156228) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 114361557975096) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 1134986279256260624) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1135007169977434164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 778327) (lf 7674728314962298044424) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 8560280149878373056580) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 1515657) (lf 963856087935844376) (lf 1515657) (lf 1515657)) (node (lf 7315628045) (lf 9298167929425630068808) (lf 7315628045) (lf 7315628045)) (node (lf 7584194667) (lf 8707610881700160389140) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301723147) (lf 3277173) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579221) (lf 7600833263271384809500) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020455122562727954) (lf 14966423564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 7674692304856976687146) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 7516618787) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 8264961094718503436332) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 14093639762) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180253) (lf 7674728343549600366652) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 7895981161854204739600) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 981901273039798324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714698912) (lf 134149546344456) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 8117504252211544850506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204810) (lf 1135001672419213336) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858267791) (lf 1008919573745631310) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 8117414150532183326740) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 3506557) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695334) (lf 6863008536317934354460) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8929206034056095482002) (lf 1062972117538930708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 103366038880306) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428896601853558792) (lf 116555749425187) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021021) (lf 7822347323339725979692) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369947) (lf 1062977062656868447) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 8117504244514963456060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 1134986279256490000) (lf 1319067) (lf 1319067)) (node (lf 110514274869385) (lf 138546787516468) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 7674611223571009454092) (lf 7047258181) (lf 7047258181)) (node (lf 3244315) (lf 8707854109065387671632) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 927820695592353808) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 8265096210403906191418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755017) (lf 8707709956493916209164) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 981894675969933336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 9150593984532266614870) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 8707800032884510294036) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 119859854393368) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 9298113862040845713436) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510330671253) (lf 1062952873400983612) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 7748515317645549535288) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 774698303697911824) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 1008900882047959084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890928797) (lf 7231952413996934955016) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023663) (lf 9002920942854914785348) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122437) (lf 3522871) (lf 1122437) (lf 1122437)) (node (lf 1499303) (lf 9298140877041540218896) (lf 1499303) (lf 1499303)) (node (lf 7315628107) (lf 8043735289215570313288) (lf 7315628107) (lf 7315628107)) (node (lf 7181262891) (lf 8560226075896518934540) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439284441139) (lf 119854284357656) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085524113) (lf 9127583752) (lf 123709085524113) (lf 123709085524113)) (node (lf 112434676543674628493180980) (lf 103365233573926) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 963877534184423468) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 954857684640104492) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917328870719638) (lf 1062972120894373958) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732084797) (lf 9002947957855609290808) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230797) (lf 7600761199080276983824) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 1008908577555300404) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827031) (lf 108860778528776) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 9003056050843736145988) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 127555698213000) (lf 1134992876326060056) (lf 127555698213000) (lf 127555698213000)) (node (lf 12249124504285802430476) (lf 8043735292514105196622) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194605) (lf 97866467393556) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187983) (lf 3375481) (lf 1187983) (lf 1187983)) (node (lf 64324987412501) (lf 774704905331245084) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211795902611) (lf 1062926485121916940) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 8117450191423830261802) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 107214598438966) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 7379535393577343860780) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191345281055680184474) (lf 1062964968028889170) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 8707746011679214305340) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414155484147122316) (lf 9150359758868735950864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 1135023662652096564) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 7231790286609372577804) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 127556905664586) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143287027277828) (lf 3440975) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315234859) (lf 113254932578328) (lf 7315234859) (lf 7315234859)) (node (lf 131405532717199) (lf 1135020364117442638) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958119) (lf 7305793440084505690132) (lf 1958119) (lf 1958119))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669491) (lf 8264979100320919928860) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995624981) (lf 14966636582) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554793) (lf 108863597101106) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946378259) (lf 981902379597906006) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198940) (lf 9150512896649229615148) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725987057749) (lf 6936606350433440595976) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 8707809062073997606972) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 819734304535265296) (lf 1269911) (lf 1269911)) (node (lf 128107132035269) (lf 8265042165009354391606) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 6936804511016068513804) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 129756465823826) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597579) (lf 3326257) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 8043735258429244735504) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 8265105217603160948794) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642313) (lf 8117450174931155845132) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 963883575726948376) (lf 16040386703) (lf 16040386703)) (node (lf 5436416017) (lf 9298276023513268551766) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 9002956945263654748180) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 878296495806578716) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 8265123215508996046876) (lf 8120639513) (lf 8120639513)) (node (lf 990909030104334484) (lf 1004413780731969604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599027) (lf 8707746009480191049784) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 900799095143333904) (lf 51131384569877) (lf 51131384569877)) (node (lf 109964384813188) (lf 1135001672419770412) (lf 109964384813188) (lf 109964384813188)) (node (lf 1008927827197329564) (lf 8560117987306438590472) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 8707800059272789360708) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 1116971880479064080) (lf 15503646887) (lf 15503646887)) (node (lf 7315529797) (lf 8043744296414825070664) (lf 7315529797) (lf 7315529797)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133603213631667) (lf 1135030259721961496) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159329751184) (lf 1099000913752653832) (lf 123159329751184) (lf 123159329751184)) (node (lf 139104933028053) (lf 108862791794726) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 94565516541987) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109979) (lf 1116987273641361452) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 990902975072010314) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 127555697705016) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 9150287701274697891856) (lf 121506840682645) (lf 121506840682645)) (node (lf 118210990497927) (lf 954873077803057204) (lf 118210990497927) (lf 118210990497927)) (node (lf 12986944728738600452128) (lf 8707773004689676255240) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3187075) (lf 8117504250012521594950) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 11208417415) (lf 11208417415)) (node (lf 12550774955) (lf 900814488306286616) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465414) (lf 8265105228598277226574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16913375466) (lf 7453313349478921994260) (lf 16913375466) (lf 16913375466))) (node (node (lf 1171591) (lf 3506553) (lf 1171591) (lf 1171591)) (node (lf 64325524299797) (lf 837755296490618908) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361377491) (lf 909808494965243924) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 127554758180906) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 927851487487967304) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 7600959372857044434988) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 15570108511) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 8117459208518689669180) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270351) (lf 900799095143563280) (lf 270351) (lf 270351)) (node (lf 57729796874309) (lf 1008926169741606964) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 8559955859918876213260) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 8707908148962381332554) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9731907717) (lf 3162451) (lf 9731907717) (lf 9731907717)) (node (lf 4094009357) (lf 7516618776) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125297806) (lf 8265123246295321624660) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186217) (lf 107762072190996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114909770817673) (lf 878296495001272336) (lf 114909770817673) (lf 114909770817673)) (node (lf 135801968418983) (lf 7822320292945868685340) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045637) (lf 1062972119015325738) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283577) (lf 134152364916786) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 1008926176385433690) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253529727008) (lf 954857686519414828) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 68725987057693) (lf 8707493781512778776584) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 134153036005436) (lf 1007727) (lf 1007727))) (node (node (lf 1826967) (lf 9297996761853464100880) (lf 1826967) (lf 1826967)) (node (lf 1044949476249747652) (lf 954863184077553718) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577798375) (lf 7674674273965792755724) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 129757136912476) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 9003056064037875679324) (lf 155653)) (node (lf 2214830097) (lf 900799097828081680) (lf 2214830097) (lf 2214830097)) (node (lf 1044949476249731208) (lf 1116992771199991862) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781959) (lf 7231970430594467725324) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 981884780365135896) (lf 11611234445) (lf 11611234445)) (node (lf 6510223439) (lf 1135023662652325972) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 108861583835156) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936836693155233928) (lf 107212048302096) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107986125593821334) (lf 8043708243428550230044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510330785989) (lf 12348809272) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315284664) (lf 8117414170323392626744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698127515) (lf 1135030264486920288) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 963864885774172204) (lf 680003) (lf 680003)) (node (lf 123709890978005) (lf 8707529810309797806088) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 108864805060676) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 1409359877) (lf 1409359877)) (node (lf 1417349) (lf 8043744265628499492880) (lf 1417349) (lf 1417349)) (node (lf 5436432453) (lf 7822347338732888768584) (lf 5436432453) (lf 5436432453)) (node (lf 16712016103) (lf 7674755338759085572108) (lf 16712016103) (lf 16712016103))) (node (node (lf 1946263563) (lf 3490145) (lf 1946263563) (lf 1946263563)) (node (lf 130853293572238) (lf 963886874261880856) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750363153) (lf 1135026961187209306) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 8560280123490093989908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 107213926858796) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 9298167905236374257692) (lf 67624059232307) (lf 67624059232307)) (node (lf 1761367) (lf 990899676537126980) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 111063023042616) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 1008885487810838544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 1008906378532012084) (lf 56630687948871) (lf 56630687948871)) (node (lf 1826911) (lf 8560136001704948105224) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 127556503011396) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 12416508041) (lf 819740897712504856) (lf 12416508041) (lf 12416508041)) (node (lf 7315628101) (lf 9150566955237920948296) (lf 7315628101) (lf 7315628101)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907479523460) (lf 3457393) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133053122240658) (lf 6715389547731715719196) (lf 133053122240658) (lf 133053122240658)) (node (lf 47834460741651) (lf 909804096918732812) (lf 47834460741651) (lf 47834460741651)) (node (lf 138555110105300) (lf 7674674290458467172394) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 116558232961156) (lf 107214597963828) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126002723126591642) (lf 7822239236948668891180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138003542139091) (lf 13959422032) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 8707908139066776682552) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 7379472327789397770256) (lf 121506572181645) (lf 121506572181645)) (node (lf 7896134315035445444742) (lf 1008919572671742004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890896033) (lf 120955406614536) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293443) (lf 129755660517446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3375433) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204227498123) (lf 1008900880973791256) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967755) (lf 981897975981359182) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 7231970434992514236436) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 3391869) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 85769423585308) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 1004423673115541524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 9002839868166017318962) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 113262784806990) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570745373) (lf 900814490990870572) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241869909) (lf 16376389748) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 8117477222917199183932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 1008885487811067920) (lf 188431) (lf 188431)) (node (lf 12101532530700077023240) (lf 1117015860944044084) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 133056612319426) (lf 6789167508031340363788) (lf 133056612319426) (lf 133056612319426)) (node (lf 3424537) (lf 127557308317776) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 270361) (lf 7896134284241535614992) (lf 270361) (lf 270361)) (node (lf 6107521035) (lf 900822187572265018) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 103363488743436) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3539287) (lf 5033517067) (lf 5033517067)) (node (lf 12684992653) (lf 1135009369000722456) (lf 12684992653) (lf 12684992653)) (node (lf 62127843434569) (lf 9150566962934502342742) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 114359142055956) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 107213926793240) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 8265096193911231774748) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 12617244732) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 7305793459875714990136) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 138551552344176) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 981879284283686956) (lf 1728707) (lf 1728707)) (node (lf 121510733455517) (lf 93467615510536) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 111063828348996) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 1324114369164140578) (lf 9298122862643030704144) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6241738821) (lf 9150512912042392404040) (lf 6241738821) (lf 6241738821)) (node (lf 1925227) (lf 9002920912068589207564) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 925713) (lf 1008923970718318616) (lf 925713) (lf 925713)) (node (lf 123709085573321) (lf 666607518017028104) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528305913909) (lf 9003056024455457079316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 900827139401121836) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104750433446215706) (lf 837764092583641132) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 118211661586583) (lf 1099000917779185732) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 8117504242315940200504) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 6346382602065745772560) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 900822184887795764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778319) (lf 107761266884616) (lf 778319) (lf 778319)) (node (lf 1056881) (lf 8707854102468317904964) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 1908921) (lf 1008892084880637976) (lf 1908921) (lf 1908921)) (node (lf 12249124504285802479684) (lf 1117002666804641864) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315742765) (lf 6789203541226405904404) (lf 7315742765) (lf 7315742765))) (node (node (lf 5301723143) (lf 3309941) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864371) (lf 7822194192156302082076) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438020456222074355730) (lf 990868890211549196) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 103365502009386) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 136347495333923) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 819749697698054188) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 14966997074) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 107764756545596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 8043555114444149587984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 1008922871206674484) (lf 1646665) (lf 1646665)) (node (lf 1153045214564941984) (lf 8707908112678497615880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 8707800062571324244042) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205138888510980100) (lf 3391821) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 100059182432280) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 9150593980134220103758) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 8560136008302017871892) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 11437512781245968695318) (lf 819740901605031964) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1744981) (lf 1099000914557960212) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 9002857882564526833714) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345598984) (lf 116555749425219) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100905906333) (lf 7896134299634698403884) (lf 139100905906333) (lf 139100905906333)) (node (lf 6241869853) (lf 5460866824533992112136) (lf 6241869853) (lf 6241869853)) (node (lf 9335178535360133824700) (lf 8560226102284798001212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319063) (lf 7379517363785671557136) (lf 1319063) (lf 1319063)) (node (lf 128107132035271) (lf 1135043453861691444) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 8560054939110678544396) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8707908152260916215888) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 794657) (lf 9150512881256066826256) (lf 794657) (lf 794657)) (node (lf 129207314800843) (lf 954865383100809274) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 7453367388276404027404) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3473755) (lf 13624254603) (lf 13624254603)) (node (lf 11476983951) (lf 1008916274136809496) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434513) (lf 9298167937122211463254) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 9002947938064399990804) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 13087146008) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 8043744272225569259548) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 1062972120223285308) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255332411) (lf 107764488110136) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537051025429) (lf 79168327057424) (lf 33537051025429) (lf 33537051025429)) (node (lf 117111478853765) (lf 9150593961442522431532) (lf 117111478853765) (lf 117111478853765)) (node (lf 139103322218653) (lf 7305739390291907379208) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 114362363281476) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 1368199) (lf 1008885488885170192) (lf 1368199) (lf 1368199)) (node (lf 6241738765) (lf 8265096218100487585864) (lf 6241738765) (lf 6241738765)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 1117012562409111576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159329751240) (lf 14966390792) (lf 123159329751240) (lf 123159329751240)) (node (lf 139104933028083) (lf 8117414160427787976742) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791267) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 963864884029063212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568553951382) (lf 945866978798223434) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727731888189) (lf 115461069619256) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121508719730843) (lf 7822122127965194256400) (lf 121508719730843) (lf 121508719730843)) (node (lf 127007486189767) (lf 102262098051124) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827023) (lf 8560181037701221892104) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 9003074065242245660740) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 94561490010136) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8265096221399022469198) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 8560090972305744085012) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892722831) (lf 3408249) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286613) (lf 9150359765465805717532) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361361107) (lf 1062972117002059788) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130743) (lf 108863060230186) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 900827140340645946) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 7822257251347178405932) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 1062972121699680338) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 9002893916859104002108) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615890572) (lf 9297933711458680799248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874311) (lf 981902372551442484) (lf 57729796874311) (lf 57729796874311)) (node (lf 843811) (lf 7453151215494289850380) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 129755928952906) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907719) (lf 3457359) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898317) (lf 116553870114840) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532684431) (lf 8265105231896812109908) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958095) (lf 7453367392674450538516) (lf 1958095) (lf 1958095))) (node (node (lf 88520417976457) (lf 3506559) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669479) (lf 837755300114546716) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 1062972118746890278) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 114361155321906) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378251) (lf 1008923977362178134) (lf 1946378251) (lf 1946378251)) (node (lf 1135011022429847708) (lf 9298086849239174463532) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332555767837) (lf 7231754255613330292744) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 120958896275516) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 9150404794865009737744) (lf 1269903) (lf 1269903)) (node (lf 114912455598217) (lf 900819988549009462) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 134154512400466) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 123156108116112) (lf 8265096187314162008080) (lf 123156108116112) (lf 123156108116112)) (node (lf 981897982089117834) (lf 9298140900131284402234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196226605860044900) (lf 8560172032700990390284) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624369291) (lf 3375457) (lf 13624369291) (lf 13624369291)) (node (lf 11409866894) (lf 981897974504865816) (lf 11409866894) (lf 11409866894)) (node (lf 7584096337) (lf 1008926170815397978) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 120956211920916) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 900827138327379996) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 981870488190664732) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364884) (lf 1004417079266902084) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599019) (lf 9002893914660080746552) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 927820693310210064) (lf 51131384569869) (lf 51131384569869)) (node (lf 954873085387358340) (lf 9298276000423524368428) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9298167940976811344028) (lf 7231970428395444469768) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067577) (lf 115461874925636) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 12282290311) (lf 1134986279256981520) (lf 12282290311) (lf 12282290311)) (node (lf 5436383245) (lf 8265105225299742343240) (lf 5436383245) (lf 5436383245)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3342697) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945163411) (lf 136347495825432) (lf 133602945163411) (lf 133602945163411)) (node (lf 1008921229322158224) (lf 666609717040283660) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1135043461982863572) (lf 114360350015526) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117108525670533) (lf 94565516730412) (lf 117108525670533) (lf 117108525670533)) (node (lf 846779546229620890) (lf 1135001672419278892) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 51133398278219) (lf 1044946171204460618) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 129754720993336) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 9297861653864642740240) (lf 103914654638221) (lf 103914654638221)) (node (lf 127007083520135) (lf 1008916274136809524) (lf 127007083520135) (lf 127007083520135)) (node (lf 12987084341976450695200) (lf 114358336749576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 8560226107782356140102) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 927836086473162776) (lf 11611234443) (lf 11611234443)) (node (lf 100948774286038799349235726) (lf 963883577471844430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554371817644) (lf 7674674278363839266836) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13892706439) (lf 3539321) (lf 13892706439) (lf 13892706439)) (node (lf 11363464596172608782356) (lf 900805692213329948) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 120410953375891) (lf 1004413777510744084) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 6936804531906789441586) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 981894683016511560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 7822320301741961707564) (lf 4094009373) (lf 4094009373)) (node (lf 53332555817045) (lf 15571083368) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 8560181066288524214332) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778273) (lf 927820693310439440) (lf 778273) (lf 778273)) (node (lf 44535120437257) (lf 119854284357684) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 8707529812508821061644) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 9003074068540780544074) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499205) (lf 3195219) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315365933) (lf 136347495333912) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125265038) (lf 981901274516242516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 8117450179329202356244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 878301992559493136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 828762948696850582) (lf 8265042150715703230492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51132995510293) (lf 11946156082) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641238713) (lf 7231970454783723536440) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85232590957988797898440714) (lf 119859854573658) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 8389369941) (lf 6567707497755597504520) (lf 8389369941) (lf 8389369941)) (node (lf 1007711) (lf 8560280145480326545468) (lf 1007711) (lf 1007711))) (node (node (lf 1826959) (lf 7600959357463881646096) (lf 1826959) (lf 1826959)) (node (lf 936859236700815496) (lf 9150539923744552026166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257863) (lf 101164465455116) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 134155183489116) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 9003074078436385194076) (lf 90119)) (node (lf 270365) (lf 9150485859658302554128) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 1135007169977909302) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 7305757406889440149516) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 15906218155) (lf 1008906378532012056) (lf 15906218155) (lf 15906218155)) (node (lf 7583965263) (lf 9298276022413756923988) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 111060607123476) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 1116999919636250640) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8265069172313467502620) (lf 1515577) (lf 1515577)) (node (lf 134705007206611) (lf 14966784056) (lf 134705007206611) (lf 134705007206611)) (node (lf 1121531563521933496) (lf 8560136028093227171896) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 136352529055856) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 9150548925446248644652) (lf 1614019) (lf 1614019)) (node (lf 139103322218715) (lf 6936723444023752441864) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 8560181070686570725444) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 1409156) (lf 8265105194513416765456) (lf 1409156) (lf 1409156)) (node (lf 6241787979) (lf 8043708267617806041160) (lf 6241787979) (lf 6241787979)) (node (lf 15638257865) (lf 111060070252556) (lf 15638257865) (lf 15638257865))) (node (node (lf 1946296333) (lf 3514795) (lf 1946296333) (lf 1946296333)) (node (lf 368657) (lf 116555749425176) (lf 368657) (lf 368657)) (node (lf 62127843385361) (lf 1117015860944175200) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 8707854076080038838292) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 819749693805658147) (lf 46730922074131) (lf 46730922074131)) (node (lf 11584825526706189451290) (lf 1116978477548830748) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12618104422856248672278) (lf 1044942872669577284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 8117477220718175928376) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 79172353589264) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834057990151) (lf 100063074762804) (lf 47834057990151) (lf 47834057990151)) (node (lf 794719) (lf 8707709954294892953608) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 129755526299716) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 15637880999) (lf 900805692213133336) (lf 15637880999) (lf 15637880999)) (node (lf 6241689613) (lf 9298140907827865796680) (lf 6241689613) (lf 6241689613)) (node (lf 9224444023324234301610) (lf 6936723450620822208532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 133053390676114) (lf 6862963500321660567580) (lf 133053390676114) (lf 133053390676114)) (node (lf 102158438020456222141603906) (lf 1004417075508805644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 101166478721066) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 109964249595956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 7896026213243641315372) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 14966980688) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 7305793462074738245692) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 7600833256674315042832) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486430125394151096454) (lf 113257214492724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345474209) (lf 127552476479496) (lf 141302345474209) (lf 141302345474209)) (node (lf 3318163) (lf 134153707094086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209159) (lf 3424585) (lf 40133852209159) (lf 40133852209159)) (node (lf 12550758539) (lf 94565516541976) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 9150566958536455831630) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211051) (lf 7674692292762348781588) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 1116978477548339228) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1044916484390510612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515496) (lf 7231970451485188653106) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330320810210796666888) (lf 1117005970372755534) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399599773) (lf 9150485875051465343020) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718605909) (lf 1062970465587028060) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131196) (lf 8707773033276978577468) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778263) (lf 79172353818640) (lf 778263) (lf 778263)) (node (lf 114912455614661) (lf 1135030259721961524) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 6936741460621285212172) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 129756331606096) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 8043708236831480463376) (lf 6509830169) (lf 6509830169)) (node (lf 7181262859) (lf 8265069188806141919290) (lf 7181262859) (lf 7181262859)) (node (lf 66528037642343) (lf 8117414146134136815628) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 15906349229) (lf 927851479636181016) (lf 15906349229) (lf 15906349229)) (node (lf 44535523123217) (lf 9298140915524447191126) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255332403) (lf 8117504222524730900500) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 13086654488) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 954848890426392604) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319253) (lf 990895278490615868) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615723) (lf 7453367412465659838520) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 1135043458626453624) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 9150566939844758159404) (lf 1613893) (lf 1613893)) (node (lf 139103053766813) (lf 97865662087176) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 8117477227315245695044) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368157466630) (lf 8265123208911926280208) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7315480645) (lf 9298086864632337252424) (lf 7315480645) (lf 7315480645)) (node (lf 7315742763) (lf 114358605185036) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743115) (lf 3309923) (lf 95117487743115) (lf 95117487743115)) (node (lf 167133283975184) (lf 117655261069336) (lf 167133283975184) (lf 167133283975184)) (node (lf 114912858284177) (lf 1004410478170505224) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329169461) (lf 101166210285606) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29138736029701) (lf 927848737165393964) (lf 29138736029701) (lf 29138736029701)) (node (lf 11585104749883086422042) (lf 900814488306352172) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135804116066455) (lf 13288333382) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 8560226100085774745656) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 702640710196887568) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 954865381221548084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843423) (lf 8560172030501967134728) (lf 1843423) (lf 1843423)) (node (lf 1056865) (lf 9003002007648207601732) (lf 1056865) (lf 1056865)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 1908873) (lf 85769423388696) (lf 1908873) (lf 1908873)) (node (lf 12249052440094292082700) (lf 1135017065582559304) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7584194661) (lf 6936777493816350752788) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956875) (lf 3342709) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 7895981168451274506268) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953392339) (lf 1004423672578670604) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 8707709972986590625834) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 136347495456820) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 9150404810258172526636) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 990907373118521426) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 8117450201319434911804) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939732) (lf 8264916043329066860560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 116555749425204) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005126304) (lf 6124985642184786214924) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211529) (lf 115462277578826) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143286557491204) (lf 3490125) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094009387) (lf 102258474123288) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717255) (lf 9298167932724164952142) (lf 131405532717255) (lf 131405532717255)) (node (lf 1958123) (lf 8707709960891962720276) (lf 1958123) (lf 1958123))) (node (node (lf 82209907356971112272592904) (lf 3359103) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11437512781245968597014) (lf 7379535384781250838556) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51132995625029) (lf 945847187588923430) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 107764085456946) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345582600) (lf 116561319690324) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916332482716) (lf 8265069181109560524844) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725718605853) (lf 6272523563778688778248) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 8707800054874742849596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319055) (lf 7896026197850478526480) (lf 1319055) (lf 1319055)) (node (lf 114912455614601) (lf 837769593765707830) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 8707628891700623392780) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 120960372670546) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 9298086833846011674640) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 9150539925943575281722) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454227529) (lf 7674728317161321299980) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 109958679560216) (lf 16040419495) (lf 16040419495)) (node (lf 6510223433) (lf 1117010363386036310) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 115458653700116) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 136352529055768) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 8265105201110486532124) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 1099000917242314812) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255266875) (lf 8117450199120411656248) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537050976269) (lf 819734300642705424) (lf 33537050976269) (lf 33537050976269)) (node (lf 116561655931074) (lf 9298167914032467279916) (lf 116561655931074) (lf 116561655931074)) (node (lf 139103053717661) (lf 7674674271766769500168) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958111) (lf 8117504248913009967172) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 1892519) (lf 9150593946049359642640) (lf 1892519) (lf 1892519)) (node (lf 7315480589) (lf 954873079682203720) (lf 7315480589) (lf 7315480589)) (node (lf 16846266603) (lf 115458116829196) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293082253) (lf 3228009) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031319405306755432466) (lf 123152819290136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322158224) (lf 990866691188293640) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641320661) (lf 8707709970787567370278) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840614172431630340) (lf 1008900880973979692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393259) (lf 1008900880973856812) (lf 138001394393259) (lf 138001394393259)) (node (lf 1108007568553853078) (lf 13556768842) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366077) (lf 8117513249515194957880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 7895909104260166680592) (lf 88521223348365) (lf 88521223348365)) (node (lf 113812943986823) (lf 1116994970222805044) (lf 113812943986823) (lf 113812943986823)) (node (lf 1843297) (lf 7674755336560062316552) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 111063962566726) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 10994736873683535806474) (lf 819749693805658136) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523139655) (lf 954876378217087054) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630956) (lf 6936804515414115024916) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1171595) (lf 3424633) (lf 1171595) (lf 1171595)) (node (lf 64325524332597) (lf 9297933718055750565916) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410819158163) (lf 828743701672427540) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 114360618450986) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 107214866874426) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 9150422824656682041388) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029609626) (lf 14764728412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 7674737350748855124028) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270363) (lf 819734300642934800) (lf 270363) (lf 270363)) (node (lf 44535120453641) (lf 1008923970718318644) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 7674512144379207122956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 134153975529546) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110510650499207) (lf 3490127) (lf 110510650499207) (lf 110510650499207)) (node (lf 59927477723179) (lf 119852807651352) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 963886876006727764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 7674728321559367811092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 107212047581200) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669463) (lf 9297996768450533867548) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 945849386612178986) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 9002947954557074407474) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959660571) (lf 117660831318102) (lf 3959660571) (lf 3959660571)) (node (lf 138551150084252) (lf 7896161321232462676012) (lf 138551150084252) (lf 138551150084252)) (node (lf 8389402717) (lf 7674476113383164837896) (lf 8389402717) (lf 8389402717)) (node (lf 1056863) (lf 127555966140476) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 7379535378184181071888) (lf 1826971) (lf 1826971)) (node (lf 128106595131529) (lf 8043708257722201391158) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 7305739392490930634764) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 9003002015344788996178) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 873778601320824964) (lf 3195187) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 319523) (lf 954842293356625936) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 1008908578629353530) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282160193960349040712) (lf 8707745985290935238668) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3408225) (lf 13624500363) (lf 13624500363)) (node (lf 15973302438) (lf 1008919572671741976) (lf 15973302438) (lf 15973302438)) (node (lf 6510223377) (lf 9150593986731289870426) (lf 6510223377) (lf 6510223377)) (node (lf 16846315731) (lf 127553281785876) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 9298140883638609985564) (lf 16644513974) (lf 16644513974)) (node (lf 1098995421161226388) (lf 945863680263340100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599003) (lf 7674737348549831868472) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 954842291477086224) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 116561454579844) (lf 837769590141796404) (lf 116561454579844) (lf 116561454579844)) (node (lf 1135030266232520860) (lf 7674692286165279014920) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 8117513256112264724548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 1515687) (lf 9298275985030361579536) (lf 1515687) (lf 1515687)) (node (lf 7315628113) (lf 963880278936961096) (lf 7315628113) (lf 7315628113)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 3244397) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213598867) (lf 138546787516440) (lf 133603213598867) (lf 133603213598867)) (node (lf 123159329702032) (lf 1004384090159480844) (lf 123159329702032) (lf 123159329702032)) (node (lf 138555110105330) (lf 120957419880486) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 107213927350316) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126003273486450858) (lf 6863008545114027376684) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825608357357961242) (lf 1062960569982378058) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 134152767569976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 774698304234946576) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 109958679560244) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194929471084095471648) (lf 8560226073697495678984) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 9002947965552190685254) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 954857684640038936) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 9150548944137946316878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906717868) (lf 101165002326036) (lf 15906717868) (lf 15906717868))) (node (node (lf 1695887) (lf 3187075) (lf 1695887) (lf 1695887)) (node (lf 11363716799950966136882) (lf 954848888547082268) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 133605092909203) (lf 945837291984273428) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 7305739413381651562546) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 109964249923656) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 7896107278036934131756) (lf 8389107757) (lf 8389107757)) (node (lf 6510321755) (lf 15838576735) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527037) (lf 8707755018878469062716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221207) (lf 954842291477315600) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 1117012562409111604) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 6936723446222775697420) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 115462680232016) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13490004101) (lf 3277139) (lf 13490004101) (lf 13490004101)) (node (lf 7315234829) (lf 138546787024920) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092016033906830) (lf 1008922872280514644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 8560172037099036901396) (lf 7584194665) (lf 7584194665))) (node (node (lf 7674566190327676371080) (lf 954870333050617872) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107986675685277862) (lf 900805694897848348) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 64327672045589) (lf 14966734898) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956185273) (lf 7453331383668640809016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 1117012567442522202) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 6936642379230459625480) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 8707854098070271393852) (lf 974959) (lf 974959))) (node (node (lf 999887088542466190) (lf 7896107262643771342864) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8560226109437932765320) (lf 8265105215404137693238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 8117396131735627300876) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 9298059812248247402512) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 9298276005921082507318) (lf 6107553867) (lf 6107553867)) (node (lf 15503777959) (lf 7453331359479384997900) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3473751) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059277) (lf 100063074762776) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 8265123247394833252438) (lf 5436465169) (lf 5436465169)) (node (lf 8255348851) (lf 8707773011286746021908) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812111379) (lf 1135014318145765392) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 927827292662120476) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785941) (lf 1062950674377728056) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315186360) (lf 8707709980683172020280) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 138546787516451) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 9298122878036193493036) (lf 1630403) (lf 1630403)) (node (lf 123709890977949) (lf 91268592222216) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 8707755023276515573828) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 963849492611383312) (lf 1368103) (lf 1368103)) (node (lf 7315529803) (lf 8265069196502723313736) (lf 7315529803) (lf 7315529803)) (node (lf 16712016073) (lf 8117477196528920117260) (lf 16712016073) (lf 16712016073))) (node (node (lf 3020038157) (lf 3539297) (lf 3020038157) (lf 3020038157)) (node (lf 925741) (lf 1117009263874179096) (lf 925741) (lf 925741)) (node (lf 62128917192721) (lf 1135030259722092640) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 9003001981259928535060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496389) (lf 819749694678155308) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104750433446281258) (lf 1134992876326748188) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12618104422856248573974) (lf 1062957271447494724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 8707773031077955321912) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 1116971880478343184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768226848834) (lf 1116992771199516724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 778331) (lf 7305793433487435923464) (lf 778331) (lf 778331)) (node (lf 1056889) (lf 134153572876356) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 4764803079) (lf 4764803079)) (node (lf 15637733513) (lf 954848888546885656) (lf 15637733513) (lf 15637733513)) (node (lf 7315431437) (lf 1008916275210747976) (lf 7315431437) (lf 7315431437)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3178869) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286643) (lf 7379472334386467536924) (lf 33538930286643) (lf 33538930286643)) (node (lf 102157552558725185994768402) (lf 9396019212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 7231970447087142141994) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747780) (lf 117660831105076) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094124085) (lf 8043600165833586163756) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 1062963868517261392) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 7453367414664683094076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730829) (lf 7822194185559232315408) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466154191170060422) (lf 1117005965339246644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942032) (lf 129751499767816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 114362765934666) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852209157) (lf 3244363) (lf 40133852209157) (lf 40133852209157)) (node (lf 15772115115) (lf 1116987273641295896) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967751) (lf 9298140911126400680014) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 103364025614356) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361882121) (lf 3441021) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437233557518980268054) (lf 1134992876326256668) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8929206032956583854226) (lf 1062930883168428052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 113643749955258445950943288) (lf 7674692309255023198258) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598996) (lf 963886881576763476) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021037) (lf 9298059827641410191404) (lf 139100906021037) (lf 139100906021037)) (node (lf 51133398294557) (lf 1062972122370768988) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 114361826410556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960966120767406094) (lf 1116971880478572560) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 128106595147973) (lf 136347495825460) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 7305676342096147333132) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 134154378182736) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 270353) (lf 8265069165716397735952) (lf 270353) (lf 270353)) (node (lf 58829979639883) (lf 7896161328929044070458) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243913) (lf 8560136003903971360780) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (node (lf 15906218125) (lf 954873077803057176) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192783) (lf 1008923971792142422) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 8560226080294565445652) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 117660831105048) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 9150539909450900865052) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 1004423675799896124) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 7674728341350577111096) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 702640708586242064) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 9298140892434703007788) (lf 5704851525) (lf 5704851525)) (node (lf 139103322218709) (lf 6936804508817045258248) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 8707773037675025088580) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 981863891120898064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033730061) (lf 7896161336625625464904) (lf 5033730061) (lf 5033730061)) (node (lf 8255266891) (lf 8117504218126684389388) (lf 8255266891) (lf 8255266891))) (node (node (lf 95118293049483) (lf 3342691) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 1008926169741606936) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 945830694914506760) (lf 123709085573265) (lf 123709085573265)) (node (lf 112434528969722038816768052) (lf 7231970444888118886438) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 954870334929666092) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648939) (lf 927836086473228332) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568553951430) (lf 14966898758) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 8707800052675719594040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 7379400270195359711248) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 963872580610506804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827035) (lf 7674737322161552801800) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 8707908145663846449220) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 15637880969) (lf 1116978477548142616) (lf 15637880969) (lf 15637880969)) (node (lf 12249124504285802479628) (lf 7896161339924160348238) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8389533805) (lf 7231925398996240449556) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299827) (lf 8264916049926136627228) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605092925651) (lf 1044912086343999500) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 107763548586026) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 136352529055796) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504349) (lf 9297978762848117375020) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675210) (lf 1044950569250971730) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 8560172059089269456956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939724) (lf 774698308261478416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 1117009263874179124) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564843680) (lf 6936642381429482881036) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260681) (lf 120959835799626) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205143287027277830) (lf 3359055) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3020251149) (lf 109955995041816) (lf 3020251149) (lf 3020251149)) (node (lf 113813078204559) (lf 1117005965339525198) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 9002857866071852417044) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 7822257242551085383708) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045651) (lf 11140849702) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710125199416) (lf 8117450195821876772914) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1269787) (lf 1117009268907638868) (lf 1269787) (lf 1269787)) (node (lf 138551150198956) (lf 927836088755142700) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321749) (lf 6789032397843495747592) (lf 6510321749) (lf 6510321749)) (node (lf 1056891) (lf 9002947960054632546364) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 8264961079325340647440) (lf 1826977) (lf 1826977)) (node (lf 128106595147913) (lf 8043681236124437119030) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 97865930522636) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 127557442535506) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 7896161305839299887120) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768011) (lf 9298113878533520130106) (lf 129207314768011) (lf 129207314768011)) (node (lf 66527500738633) (lf 107761535320076) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 3539291) (lf 13624270987) (lf 13624270987)) (node (lf 16040419471) (lf 1117002666804314136) (lf 16040419471) (lf 16040419471)) (node (lf 7583965257) (lf 1135024762163953750) (lf 7583965257) (lf 7583965257)) (node (lf 16443662515) (lf 8117513229723985657876) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 138551552344088) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 963856089681149980) (lf 66524279119897) (lf 66524279119897)) (node (lf 1098999269653364932) (lf 909834883244310596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255135803) (lf 8560172056890246201400) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 837748699420622864) (lf 51129237020685) (lf 51129237020685)) (node (lf 954873085387358340) (lf 1116987273641852972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1135030266232520916) (lf 101164197019656) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153058960071049438) (lf 8560226106682844512324) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1155205) (lf 3440955) (lf 1155205) (lf 1155205)) (node (lf 12282290311) (lf 9298167898639304491024) (lf 12282290311) (lf 12282290311)) (node (lf 6241787973) (lf 9298113886230101524552) (lf 6241787973) (lf 6241787973)) (node (lf 15906726091) (lf 120955675049996) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 3260777) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816619585683) (lf 1117015860944044056) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912791167120) (lf 1044909887320743944) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104664576213) (lf 107763280150566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371454885892) (lf 1008913530458210348) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 94565516607532) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798001593970114710) (lf 14966931530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 120958627840056) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 702640714223419408) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023060679) (lf 1135009369000722484) (lf 127008023060679) (lf 127008023060679)) (node (lf 12987084341976450695248) (lf 111059801817096) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 114362497499206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 837764092583575576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 8043744299713359953998) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 7231952420594004721684) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706443) (lf 3449251) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 819740897712701468) (lf 64325255864341) (lf 64325255864341)) (node (lf 133604958691475) (lf 882786897200971796) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880247) (lf 8707800044979138199594) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 4094074909) (lf 9297996777246626889772) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956382669815962) (lf 14967079004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 108864268189756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270359) (lf 837748699420852240) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 117655261069364) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 81373255860236) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 8707854105766852788298) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13490004103) (lf 3211601) (lf 13490004103) (lf 13490004103)) (node (lf 59926403964941) (lf 123151745187864) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 9298122900026426048596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211049) (lf 7748515297854340235284) (lf 7584211049) (lf 7584211049))) (node (node (lf 114909770817677) (lf 774698305241579536) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617327796375) (lf 7600959364060951412764) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158293) (lf 11409285162) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 127555295051826) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 6107144219) (lf 6107144219)) (node (lf 499769) (lf 8265096202707324796972) (lf 499769) (lf 499769)) (node (lf 6510321693) (lf 76974940848136) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 129754989428796) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 837748703044780048) (lf 1237135) (lf 1237135)) (node (lf 128107132035209) (lf 8265069186607118663734) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 7453313345080875483148) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 127558113624156) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 9150539902853831098384) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 9298167921729048674362) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196222757368004680) (lf 9002893890470824935436) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15973302414) (lf 113257214492696) (lf 15973302414) (lf 15973302414)) (node (lf 7583965201) (lf 9298167939321234718810) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 129752305074196) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 107212853608476) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 1008892085954936860) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 13154115652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980598971) (lf 108863999754296) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 963849490866044944) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 900819985864507444) (lf 1630279) (lf 1630279)) (node (lf 1135028616763703452) (lf 103363220307976) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 9002956971651933814852) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 1368201) (lf 774704900767711256) (lf 1368201) (lf 1368201)) (node (lf 6241787917) (lf 8265123239698251857992) (lf 6241787917) (lf 6241787917)) (node (lf 16846250187) (lf 8707854071681992327180) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907479523466) (lf 3285391) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102266796662930) (lf 1135043453861691416) (lf 102266796662930) (lf 102266796662930)) (node (lf 1728595) (lf 1004406080392364044) (lf 1728595) (lf 1728595)) (node (lf 136355885498580) (lf 129753513033766) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 954848892909928580) (lf 1116999921515298860) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450842) (lf 7379517379178834346028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357895706) (lf 1062972121162809418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 8707854095871248138296) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719763613) (lf 6715389541134645952528) (lf 121508719763613) (lf 121508719763613)) (node (lf 127007486173319) (lf 1117002666804314164) (lf 127007486173319) (lf 127007486173319)) (node (lf 12987084341976450596896) (lf 8707800026287440527368) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227907) (lf 120959567364166) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 963864884028997656) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 9298122896727891165262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817644) (lf 8117396136133673811988) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 963856087936040988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133605361344659) (lf 9932890132) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 7674674294856513683506) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759301641) (lf 1135017070347386952) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 8043681230626878980140) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057755) (lf 15839518828) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 7674755365147364638780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221199) (lf 963849490866274320) (lf 221199) (lf 221199)) (node (lf 57729796874249) (lf 1135026961187029044) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 9002956978249003581520) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490069641) (lf 3391829) (lf 13490069641) (lf 13490069641)) (node (lf 59927477723149) (lf 900819985864507416) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 9298167936022699835476) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 8707745989688981749780) (lf 7584194641) (lf 7584194641))) (node (node (lf 936828446616682632) (lf 963877532305375248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986675685277846) (lf 9298059818845317169180) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 64327135043605) (lf 1062972119552196658) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284712) (lf 7674692312553558081592) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361547) (lf 123158389456992) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 8043744281021662281772) (lf 581699) (lf 581699)) (node (lf 68725718556701) (lf 7674512142180183867400) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 8707908141265799938108) (lf 974943) (lf 974943))) (node (node (lf 1318945) (lf 8043681215233716191248) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 963870383332311094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911047) (lf 8560117989505461846028) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 134155988795496) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p36255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf021e1c387078510761c4841c883f0e2420f44e78716139a297c5b10a5d14c62d885308b9716b42e545578b5e155a2a9c5af0aa515462d785508aab16bc2aa5029871240a22e4c5ad0b91171e2d685c68b9b16b42e65127870e449a302c38b0c0941a62d89068a09f00e48274869807a21a289dc1672273227c3f1c8d70fc544de08a8144a26b00ac1c850d1826e43441c851338bb21af2444c8a5111120b646b882ca26306040e4512f8d5e0e4442988caa25b0424888512b8fb6232a894c18b028d0146028805d07fd449e02e86070791449606c80d500390e461be8390a24716943d685baa243163c2e550218312408288fd11f09ee13cc73c511f9d2a13fc7cd44e58716139288ec205069605d40d0511b89ee3e723f9c84b0fe544660bc8717098214f288bc71f067916fe2d285be873700cc1cd5115913e235646b88d49feb169410385730b7538ae21684471c553eb67538fad09ea3fd2889c7850f161d8a888c37d005604d4868839089cb1a84272510f87160e1428e510d82fe02bc0e4510b8b621b641db853489cb047c27251098afa15bc590510787fe100c23083c8a20b0e2432185e2902320f44085103807e0e72302c5af0b621382300c6050c021e5a880c25906790ace11082b2a1ff13d46d54c15961e0d2c60a50fd8e3e0cfa87dc38b09c943e62f880470c3e01b445cc8b90fa322643e850f78e3e0d0287ac643013a09a2879c593097943c63cd86a90e7937b610a80b5020137966f68de504e238426f6c27b04da37b281ac279206943be2f4861ea1db0a74875c6710cda178a874d0e91f460f5c7c150e987ba0f447e050e59bf605846eb4e279c4e439470c842d1c7d439671390e508563872873c3dd0bd20e42872c4311c4f38a471384431c25438e07480eb1add29ae5448a6b061a0c645d34a6b951229ec1878a6aa1c300ec09e50df8f161e0c38350dd8d261a5c1a150db886610bc7d550d9843e022c12b50d78516434a86ac6c30d2a1462429c89910a51f6e44c87daa1a700dc11250d190aa1f7641e87dca19f04c40d044798b5a12bc0698478a19b034408050cb8f420de23b6c0b5015e1db402a801ca19342a43d78796a18f086406150c58dea1bf43cb481b91ba206a861c6510c9e2e52860c0d301f942fe2f186b30cb142f608f84e8a1771f3442750b9870e015c06e83c8a16f3e4c2218fe0a16b007482282bb05fd42ce7c984471c5942c6049841aa15f16c4823801d02fa07f2856c5a50b7a067c855c89d0fdb23943f650a98e361c642f140c381a2040a05fc0bf001a030a711c093083938567118f991c2a3e22711ce23085e10b47194e239f96111c7114db59b5236fc2168db4a14f1c742c68768a14b05dc29f4e15886a10b470a48b38b66037445950a38126107a850c72109a6154a84fc58d06d61daa6bacda91b7e111c6ba509da13a3e642228e32a13b110c2248e14a13738bc7f484471f29426631b865c81ff034407f5097908e228e45288a2a12b00d443e801ca1271c5c0bc8328a12316b42c885caa11f00f41cc508d8d721d9a845c6a1023e0b0a0e9c6910bc61b3c35f41d183a207a40e9508985a213fc0848136a10f17d402583ac8f9b237c3e65085806a04f2841c4b10b9d1c2610e85f3008a08b2382c7090f0a1c12840c88311de1f7a83fc7b9109941f63b08660a0f7022c12a5079885e3c8a45ec8cf117941de39a86b0a0eb19f430e47c18f82232435850738dba056417f507187b23ce2837c0e51b2d41b6009800d01ea0202835c4f7021604da834c6dd02b214ca833c20703ce16ec3fa88ef11351f6645f87d8a0cb1bc437b8796a0c700e41cc5061829a1b1c82fc16b0dda41763f288a511b1416e0f681eb05421e44180505982961b2417686ed105223bc46841478e3a154a0a0c147001e050282bc0910171173e2d685cea0a70e24829505590fa04f2829c643013a1072808c727067921f6088810f03f91ff643e87fc916719cc23c485f8b6619cc23e476d835206d405781fd021e217a3b5c76b0f061db242fc0bb003a06a40da9010900f16cc23c47c98f92201a42bc89910bd1ee63dc885690fb23744584869870a21a2404c8dd101121663e0887c8f7b1ef445948218f82208240ec7bd10b11ffe3ff88df1039414646f87fea09f0e141f8839890d314541ce47c58f8a21a2826c7ff11be202a825c8dd0ff9207e40f880d919e2032824c8a10fab23143ea504782a6055c00e504582aa054400e50438b5e034c067801d09aa154c2a8863f0839410638e81830aa540fe41988ef11c140f608982c2a07701cc03c801ca0731e1c81bc25b053d2a2618a830706262a2281ac27d04de3b32819cf1309da3cca818c6810cfe3d0a817c1130d2e0b0a816c1eb03e2073a815d02b1e2a10bc792502b88661114786502982fe060c20f4f6f9ede3c9c2238f0c9edf10d42178f189deb111c7a34ee79dce3bd476f82cf1e613bd616a82c71de93b9e7738eff05963dba813c1ed03e6073a812c3cf07ba36c2811c2ef063940863c1825f0681407e3c1901d83020cfa80dc67f0d023dfa80cd013202a405e623849d1405405624a84990902283a48ac313062a2452809c49709361214613501180b207f2807c7890f0606342a9500d80720e72805c035028940268048e3b088a3fe2804c447088638da803c21306f1) (ReplayFast.packedGroup 6 0x461c8e1c78d068147060ba91bf8e220caa8ded08b067d46ee10987ad0b7d46be39f9145915e21024f3d145235e085c2d68be7068a253c8dd89e70f560a9c59c836b06ca02d40688beb176a03ec327871114f64694030820b2196210c42087e3115e1cfc2ac856917ba060c0fe81cb0292048c0b1478190ea1e028ddc2ab17cd46be5f3914517c6126c8dd836b235d46ee5f58be317ce15d415589e704261ea41a2894f0b7a0a9c4538b391092469486551b98b7e44e40b551b7860229aa8dac039072d46ce2e591b182ea15642c281a317ba1fac4469182a28b2f9c8a291af854e2ce28d6c29b054219b413451ab80c2040a8cfc5850b95460e38b84070a7d45f612e8644a28b0d148c28ae5233e2f8c8c187b10432253c8be85cd0ab2431c8d28061228a29ea8d4c079016603fa8bed185233e2f8c8c187b1043242748be51a581a246928bed19f17c646142578bc715ca460c3d8821906ce2ed453d917d0b95469611191a4a34f0de4890816aa34b0c14535823105360a8412d879123474114180517d82ea163c2c28bcf17ba04ac2038717223a45f429f519f97ce126c8cf51a180fe03fa8cfd18517ce460c1b38bb515ca15dc3d58175040a0d142de889b114e20cc424900701a20c14535823105360a841298791064a0abc17e5185a30a2f9a8cec47f0b8d460e8c18374a3371ca42ab5183a3062f9a8ccc0b3015a00728cbc3a1232b1b2c0a78526a3072b945f5918317c615e43cf8207068a126c32785bd113a229c45788490e7e1c445da90cb0556279c12c80d10536464e1188a6aa323003c161518f806a02ea8c5c723231546360678102a317061415e8342a3072f9c8c1878706ea0dc48c2918981a2461e12c829ea3072f9c1ba9183225e46128c1cbeb15ca0dc48c191858556279a8c1c5ad068a086425884af178e457c5ee818d0e52034412c829f03fa0a6c1a187910ce20164118908b022e0f14297815aa2bf193c3ce858102ee1c3c203873f22be14fa8c0c7ef22ff1f8c0b3517d911a1faa8bdc73f0fe71fcc475517988fe127c242849713ce2f1c5df807f0432034c081517782f21c5c195517591e2068a8b9c1790a7d45c60688deca2df0ecc2f150ada15a16f28b6c14d02d545ae10b85930b9945a610b85cea2cf060c2aa51658c0e0f1a8b1c1f301f94586387853ea2bf20f4474515d831a1ca42aa515b825606828acc7910a69455e1958253053d455610385bca2a7211c45185bea2a3034414f514f8b2644628a6d0ab0345452e84b85bca29319a41d0845ea28f08642e551458402163c2c28bcf17ba04ac0bb816d03421fb43f05143896244be10c85cea2431f944235119842e172a883c3a107c543e6260853ca1cf19cc14f50db90b22142856c73f214b22bc44e509d8ab2172a3fbc8530fed204640887f8a137060c5ee508d809a013c0fe50898f861fda83dc5ef225d419e1d88534a0b3415c05c80d50535410e08f86a1058923ce457874091e3028407f476d806a1db2477c0cd208523b61c4910691cb169483348e387ae43e246fc207215916ee3d285ba91bb0c4482c48d7a13a426a467c5ad224123262d39118918b10d486d48c3804a439a452c63120f522662d390a4912b00ac844484b8f5e423212bc21f04ad095610f825488230e0420845bd8b4a16f21d3c37f074d0eb61bf83ac845f0874117422b843a08aa116c21d045908a610e8228856b088415a43a986fe0ea21d5c37f07550ebe1bf83ae898b0e0c26244cb8706132a263c383098d14fe2d3853e88bb16ac22e47f590961fd2424c84b109120ee425883a9063212c41847e790961f9a0f3c8a503cd1fc645287f090db22944364875914a21d241ec8a511291f5e45287d68fcb22943f24009907a002240cc83d10311f4e41e87d2904720f441147c391321f0a45fc8c5118521ce46288729103235c440482791ae209a442c8d71109219646b8864915f2394471488f91ca223a43fc8e510fd21ae472886a906b239441a482591ca2092454c8ef11511f1e47787c6911b23bc446488391de220a437c8ef10dd20ce4778832905323bc41448ad917e23220bdc8cf02f5219e4678866902f233c40b487791be21da40ac8df10291fee46e87fa8f6f23743db487991ba21e23c0c8f30f0122ae4788780915323b43c045d5915617523fdc8a90ba91fe645785d48fef22b42ea41e78ff2079a3fac7fb03cd1fa63fb81e68f8f1fd40f3417b8fd205ea004c7c700111f0e3e180088f7f1efc00447bb8f7600223dbc7b70011450601e8511073914f62d3853c8a4b16a429245278b52149a22dc5ab08b511662d5845888bf16ac22f44c98706132289fc5a50b7516de2d285b68b7316942dc51298b5e44a2891c21322450e6e1c2839a828f16bc0a3500d870a4032881c3852205436631890d8a1630e2485850bd8d4242f2851c3892145424610b90909c470e24711508786fe421a847c385211d418e1c29062a14316bc85050418b1a410223ec5b308f944f61c4900c87330e141cc454f8b5e153a1cbc385072d0e761c2839c872b0e141ca44218712108220dc389083510661c4841888ef16cc23b44758b6611d223dc5b308f513861c584e089d30e2c27444e38716138a1e3c387078d14de2d885368a6b16c429a45338b6214ca81cc0d520710f261c383c8878b0e1c1e243c1870e)) (q (ReplayFast.packedGroup 6 0x6343948552a41b1e7c90652838f661c0a940c0cd019e007293fc59102e71ecc88c40a3814605cc0d1527d82ea49ee3888328a4f30d9c87b52778db60c0a3eac7b3096e173a0c8c203113622843e387d5032203b293ac211094616fa939c6cb029e0bb2938c579034549be0a686c70a4949b64168836a14b123c52d4741a14a1d028bdc35322f549ae44f88a111aa22fc376877d0d0549a62df92631062229a933d0470a6942560489094a4cb024406052618d920c4437350c3a4c2430c5c8514d840e05dc2b0914d227d495e1889256a4c70c440a586c905d949868618653194d497e0cc819b1bad49760ac8536a4b71b1c3745259829605345a25257829649027ebce27118a3e342238fd6a4ab3ddc929c67d1ee9047608e811903f9494626a859ca49f3f4c71d842f1f494936328864f17352c762ba85770aba2c72925ca690c9e2992924c6530ca22af2923c4cd0a5d40268048fa0a48b0fcc1cd52438aea15dc2b78b10a4831e948dcc20d237148f6105923ca47f085c2c885c8a47b0d643d0831306f148ee0c081fca47306041a0523780d21852916d22d194928d651a8ca5147212446374a35946a129c2498c6a946b28d42478a12a46b19cc06e847aa407053c9015233836e21f241ac835108147ae1b491eaa4631c5c8b9522f893648b62418c6ea457060487e52298d2e1afa8fac18123e9403e06c823b05411fbe3c1900e8fd3133429940e382ea080c071819d01c203943f487e302c5038e3f787eb0fc61f1c0718162a43348640c382bea44f01141175225896e48163399204a44701a40b55219a116486416052218c8209a290fc129040206828e5c2070936472a90ec70f0e7d486e41a87e0a30346040d351d7a3ae0682590c5750b022c8290cc69f0aa5485e0178080a42b054417d52138562424a908c113057d483e0ac8534a41b44fc852873ca15b1e7c856520ba24a0a82904c78b0aa5481e1c583890aa1481606e82a0a4071b2c1755201916643d487351ff802a04f28fec7f1034147ee3c1878723f315548f9c1f3100d47c63c28787234947be3f981a2a3af1fc441c517b82ea1c448bd81a2a38f1fcc39e51bd806a02e28d9c1f30aa94616118829d05361e448c251a584620a848c2c1f70601403e0c691bd201d45e62669068a2d70964873c0dd21cd42ae3e1880e97cf01845f1c2270c1609420f1cbe703c642ac8bc8be2a107074481381cf210603f2855c49b03c5420e017807523d939d6393826106812f3e017908d00392efe7bc8e6709fe3d2a53dc1f30205253e10c87b12105078e8c2894f03c602d453d41e383c6253c8c2821521992ce61c78f9295cb044c0a1494f929e29ee59c82a717cd253e5f3918522d602cc4a78ae503c642ac5f182190f621734863858f00fe2f3c1cb8141177e29ec1c7812b1ce942ae8c287ab22d62b9410285770b7a42ac8f9516ba30a2b9410281e301fe2f9c3d590cd04322f8c2bb85bd22d60d2c06891d723ed2fae10c87b10b9d279e2ee86be929f2b940f189e717d6253c59c83630ca619847b6494f95ca2fac1af8ae517d6253c5f3460f84be183a4a7c7a1040a46140f189e7129e193c7b680d122d6472c5f18219218e433414491a50536090c77f516b840a229c424916b06f146c60188224a2d7253c8d24bdd910a227a447c88f11392f1e0d18bb58fe2211a5d3c7b122d525360f685ce92971e348c3484591061c5644d85be8e2708ec307c2b70039078e5d38be7230a279c4a782a71672183c572820503c5183e06882190b5a02d407d91f704b640ec0be887d0391078e8c28be701a20a9c59c8ba7095e2f1c2588bbf043216b44f3894f15ca078c8f880a115ca2f9c06882a716721eac10c834b0c1e1c4c5f587b123651c4e1a587110b021cfc3f991f28c1f2f9c4f386470cfa193c5f587b12362471c3b48f7b0f1a0a8411a862883c703441538b390f5619a44a7894d129603ec8d28a7b00c247bc8fb825304b2096c5da903b02ea0d2c5ee810506f2078c06480cb108620fc42287e3106622fc0b1832b0d06049c38987150c1d47de11f829a97bb16ac4a7817506960de4423887503ce11740a4840703fa2f740c58187207547be1538b3913ce191c33e829104b209241268bb506963c128a7c7b1229d471e4f385590ad6471a84dc17d02fe40ea5d3cbe7230a253c5f187a904260a9c59c80d123de2b9410a80b501f6426c8d2806100fe16f453d84b3113e19cc3f1816b0542052c1188ba6a3df2f9c1538b3917c6084c3d4918513ce253c2bb85bd113a229c3f6884923e646948f7900703d20d2c1af8bb517d647d612c90f6a3e703444f3894f0142473c8f8cbb5231209643c6829b068208cc0c29198a3df03445f38be30f52253c07d91a500fe401c259834b0ce646245da50af816242ba8dfc175237d47b60be817f0039426e4f385590aba426a8dfc353237d18560a5816a8c1f183c30a9088a3d7060487b51e982fa04e40e651398b7e44e40b651e78f0a1e2c3b451e58f621c7c3b451e38f62172a8f0c6d50f2d477e391833f23bb1a6c3cb51db807608928ecc14b05d947160c091c4a3af09645da51d58e4e0d0284dd09b039d474e38e85850ed1474634886bea39f05d41a581a2a39b1f5445085b8a39715e43cf85bca39309643c18787068207cc8c351c78ed21c745ee51c584b2) (q (ReplayFast.packedGroup 6 0x59a9cbc3870c0e42a2487c90f0bc54e56102820f0416263a9c9d39308863d8e2168f62a7273d342188f46a72316942d48c90961f293c0978b0ea71f15cc74d538d868e0d2c570538b868e0d2c56f53898c8602742c6841ea70f19ac2f153858f1a201a9c1c0c7092619a422f53818136152420f537f812209a29bec7870f1a1d8a9bdc7af0dfd455e0b781f322ad4de610381a0a6ef081c0d151cf840a473a9bac2a7055627329b2c7a524b50ace34582b2908b1e94106884524dd4d0e1e79134896b12d49a18cc9112e355c2198d37266e11246af5343896a4b346ab93432586357a9b1c4251a894d6614480bca6874cfc2188d36896b182c25a878ea60742c469b4d138d2a13a225acd1309694b7e31c829ea17b12cc6a244b5a6ce0e7c30583ff1a42346465f85e900560e4442787bd10aa1f4c42687b9005634642f49367196612d49818d449acf1a5c35e4d3fa4b6220c4684d2984b249e268cccff1a32348427f8d629a33346427593649a3333fc27a8d209a2708fc6784d0f80464b7a67fc4eb220533e616b92e699e7412c3e54cdb8bba197a669c79503f60a82666c7d310c1204617782c08f1f338429dc811258614ec40881c30b5a16bc2cc853b1022144c3c481c30f1e16b42d790d70eca167265fc3cf1a4132f698290e090233464664453b9a321e3c3c493630a761da486b8cc88a7732f49b18d190f2a07ec29d8cbf1022476a65fc79503f633346698737197e476c651c281053d14ee65e93631a32356c3c781f523b6328c29d8ccd1ace0a2c141867d1a1e0d04610834717d1328e3ca81fb0b5e328c33e8cd310230a0c14f453b84d616c42d78cdb0cfa334c679828b05064cfc6898cf91a7e14ec10f8381071642f49ac934319fe34a434283210bd2204266dc5ad19b5354e1898ce982ce338e890837899b71574653453b9a7e14ec6a94cbd99c64d8c6748d19197a16bc2d990b10862336a302c5050c094dce2f985f126cd4dc63558c82a6df005c0a24cf38b6216cc2f985f119e54d5600b813c9a3334649aa879503f60a7a9b6c1130279346668c93631abd4dae11a82a0a6c733848ed879503f60a1414f4d1999c24d8c21a803b073a34629b1d36319c2144421a8d19888e3462698c18f0e5a166a679cd31224e33ca97bc3dd25ed4cf631c8268a383141c99e48978b5a16bc287889723814da66b186e31a0912d602383cf0bd216b42d984b501be42ea9b3c5b10b6633c48938d2ea68716c42d79342a6cb18146a553639aae10cc69b53618d2e4d7e08982c4a67f16bc2d990b0a3834b342d681ef03ea16bc434933e912f1d7c2cb4891809617d41d5483b8d1244ac83547f5a22a1bb2004c68b0fba17bc1be82d1112a042435886af040205dc34682b5056615b429e83530296224444b882d10761fd4931800923814d762d885b300a60fa41e1535b87e64b229acc50b26794d5e1468224a6ab16bc2d9809d0c8610829a9c6970589032e24d8a9e8193032406587b6a6a3451439d534fa6724b0c0e5534d8b6216bc99d534b86060c72895d12b0d614d2618082c0a68f156c6465345a28a1cf29a1c11509d122de45688b6a67b16c42d7933ca683044c87046058d2a181299fc1c90b314cf608a84e2a6770e2c85e5339851a476a99bc5af0b664cd631b8418a667014c1e153318a4e0f5c376532f8e5206341a0468d8d1a1c4415a516580ba45928b1c1e922c54cb6025822ca65717ec1e25329a5b21312993c71d0a9d4c9631c865ca64718dc20e53218c86107a98fc1830aad232e2f883d7008e0eaa3edc2d920ee065446587db20d54c762f99226a63717c41eb861ea63312bc1e25317a0a21eea98ac64f1869497636e925ca627004c20e531184be062419d4817845a0ab440b8800a61f005c060530d8f4e0de4985c0870dd1208e00b80bc810f212446d4049856a208c3fc4009843a021c0248008a6130fac3145307a09608b296ac02d25a94c160078017017541de27b868920ed4c0e1ef85f1008e1874035849307554c062f8867b07a6187297fc06b1172187297ec5f10c394bee34a90faa5f31a542f150bb804a0e4485d806a902318c440890d8a5ef009442a884f0fa61ef4036831121dd4bd62eb8658a5e71aec978c5dd0cb14bbe82e8166a5db18dc71152eb8eb61aea974c54109c144b627f912ca5cf1b8c0f152e58bba1af2971c695022a143487d52e1801600540a152df808e058403652dd80160e7296dc5d708394b6642c885ca5af0c3c4ca52d581024b4e00980ba874f17c41d352d18a82428a967c053078d4b36287900ca59718dc32c52c980660e62963c30d16994b1634b82c0a5870a3c8694bb786962eda960c1c302814afe00b8142a57b0fc41cb52bb8386402a95cc695256f1d6c36052b595b20d3457343ad87ae17c402383aca56717ec1e352b18a1a4abe08a8142973f2e7c1868a6ea55b00cc1fa8398a55700cc1ce52a986b2432a953c71111514a961a6814f0d960ac418382eb21964a8e414883ea54317641e2929f89ba14da8eec69f23b94a7636482b106160ba294dc7110e7d40de00e9125206d4a66052820303454a5e35b90eaa52b0a7c150825d046a178a949c5cb0f0a14d2948c7870b9d4a3e31c8658a51b07c42ab528b900e11ec209916ea513111c73c5287818e221c44188731136117c3b99274a50b) (ReplayFast.packedGroup 6 0x23063d188c0a97b16142aa4b3d96520d1c59e54bb96520d5c56154b986ae507aa4acb491682123ca0f4107a1d2041aa09c61929294bf6023941325f952de257912ea96b1ea49f685bea96715d45be52638b7e227c44d882d10de117c9318b70a963371433e8dc6a95f1eb48dc4ce3841604a41ab8ce302d152b608d81fca957193c92748f391e62102a54c3a11f85529e3ca80f5212a3a3aa52c313061a2ca2a51c48f24ad3dbe7b78e011be610b46fb54a18c9e2e1a397c72f1151527e7db83d11f25122ea4f848b094219cc5b6549f96c25276247867316b1526e1a28764875f17d41d75499831a0614273505d82d637ae82e86e89bcf05641804d6d9ada379c1eb8deaa4c7498c5a0549789422732a4ac7a311b9524e46a86e4a9230054040548f85562712a46d48d16b2124c4e15049a09203b2996c5f526595236252848b1389522e7878d9507a23c72a44c2ab137d3f667ec8e41085e3eba198c11b0661521e6798708a90b08141af90caa9073ff471c84471f45513e07d944f01fd52061c78fa4a8ff0474273547d9b8e3e941e88fc2a52304a40b141d584324a420d2c1a503aa069a0b6c47f0b9d05a60b681d702d151ee0ee81a0a8f3047c28c5477a24e42e414d4491978a27942488be0a8eb0a9ca3a9462a5af1e9c8d349f393e64b5c188831713a927ce4f981e30612269aa3ac2a5060e27c2a39d47303c62e941888a78a8e751cc18b830b150d51ce6018309157551c68188f2f0cfa3cb2a37caad07422a7a8d3c20b234d51b60258fbaa8c30a9ca30546b812602f2a34c2a51471519e0c68342a8cb194c626542b81aa50aa3fec5f30e121ff430e52a38f4e082c9515411854a4dc65088483146540961bc80870dd92ffea0f8be08f7f1e343c3941086671aac0978ea082f705340a58bfe825b1aa49b841079b8a40946d5408983e60ccc14d40638d521e6c06385ab04121ba446c88d10fca21d40f392a71152059c0b5845d020e02243878129025a018c0bd87be86630cc41625463854a2792a30c2a51405517e10686c902961e942df889f28b71f8c41688d528b5517601193d8a8b74edc0b382d10dd1514e3e5806a9d1f514c74754598ce612caa2bcfe30cfa3f92a2ac4af218d3aae73e8da91d55514e340867f1d513a3e748867d1d1d514610a84b30205513e10c84b2a89b1e1c3c88706a8971e6c35486e8a893082c2449152a88f1e94a22c20d0b7d510e2568102a88308c418e543fa7860502843c14b2371215e4028857210d50f63278b66a877023c0d780c0a8730aac4e148638742441c293888310c550de18c8b64a547498c9518378a86b0c3c52a543391a2236c414884905da075c1bc4333866602648d654318416454aa17c84906f150b60e28140a857024414d5429842a086456754278252509689d85bea8470e84293542185562642a0fc21322a5507659b831714c9506e15589bca8330aac4e3541783ee03eaa0ac0d127de040c9bf832f03d64d2a84bd123212e401a8a9c7ad22a6401aa09c8b900d550462c78762a81f19cc25c540d8dc64002a05c2ab13a150262c884b8a30308048c05407838e02fa4e9c2ab13a550163c387910dfd500e3fa85bea80308c418053ff825e2b2a9fec46320a54fee06880faa7f31b2437653f787de014c99553f589222dba9f9d1150b7d4fc63d186c911831a0c37688d511814fbe068829aa7db228445f8682a7d74fac18a831315754fae0f193e9863229e29f3c35917314f7635483151e112d5e9ee8359068e2d5a9f2c1e30626299a703ce07085a380a9f1c0d127c3085408153df885e38427edc09101793ece0f481f301f5390e7d98fdb085e390a9eecb3b069a2caa9edc02507ba4f6602293d78e124f56679806aa7a708540e453d188c6388a9e7c14d23714f3602983c4a797206c15a53c7a78e2e629e4c21501f50ace08482b2a78f0d6459b5307808a4c1c42648ef83e623ba41dc4f710754a568759294a273083489c50b58bc242d29dec6d5277941de16c90768fb717ac3ed50758bca41d2943c48d250d49c61039270a46f082491b53a18bee4e829a1c5e926854c062f29300a38b0d948e2518382f2460a8a4c48b229116ee2d285baa78b1e9446e53c184ee4f0295cc505257136be0aa8daea53f1b5494f527d86a649f28fac36723e94f0e3d888ce91870df446148a5843e2292803c7ad200d14ee091853aa08316bc82053c1810a18b412a53bf8a82107a9dec5e1208e00741dc8534a77721f40a25083842a420a907c6dd241d4ee62fb85f90f2d472e2c591caa76f1b2417553b586ca4ece12c932ea7630244046829ea39713349d647418f52193c3a091caa75f005c00780f7037a02ea9d6c1830aa54eae10b85c8a753176c31453a7a74e0f6c1ea8f82a74f36c41e68daaa74b07c40f581caa54300540a992a0a74718ec21053a18c66178a9cfc5ff07893e163c885b102ae14d47c0c05703f936ce24a8499092e28ca6d7c237060136b66d680eb01d235da6d6cdbb01ca38b26d4c4f909fe3a8a6d3cda71b523e141eb8db29b53369c6d78da907a636b26d3cda71f0a3e046d94da79b5e369a7c0cf8507be3e026d9cdb31f2d3e161ed8f849f7717cc1164f8587ba0f447dd4db387be0f547c24daf9b6636f41e78dae9b670f641e68db2a73b4774162539b8b66034c0fe53998416)))) (q (q (ReplayFast.packedGroup 6 0x1f41124043841a1ea4339913b258e1a1c92c804308fe1a042479551291e2dc45a0806101a24fe408188d911b6085445187e510922b2489181670332401a021c68722764964963820d0f52169433686710ce6198ca609425113e226c416860d28162e145a695650556507c36592030d0a010c5aa88a902120c8c9e587ca8c1b1a1c10694c1113e235489d92590f524b1c8dc866d0ce219cc331860d01be010c3e5941f20961a34a61870927f11a36106892916822d14abc85e28c1b0834a60889f11aa20b4442889b0f524b1ca1285a529121834a6186c928be4fe49db884524b6556c29388a90c2651b40848689100622b4410868d0d611a1e89d868717c61ea43388b3f293a18a45b294c324ae089c030825097c7198c339913b0a4618340688687258e1ea433686710f2201fc5f1847f0d02123c0818b71168224b410a956b02962b241138ff504a249045b452c786324b1a5f1c20d0cc619cc89d85230c1a1ea45f18b4d283e052ca12938383c62d56091834506b20d1ca98812f17362d5410a8181039a16545bd4be3841a530444f88d50cc619cc89d85230c1a01fc34387a9286223dca618be32ab923de1a280d10f1a1e5449494bb167a085491d923904ca03ec05890468c1b502ca4483110c191a1e89d831c8c5f51749fc460d841a1ea42d2940b291e522436494a3091e052ca6094c3284a227c44d821d10ae011401188d510de22a49c1845900d64fe437486870c5e23dc3e586130c1a1fea89dc20d0f5219b433886730cc61e44118913b12562d64a1b949d05562d94a1885e32a1e1a1444f88d5282a55dc5ae541582b20c0c15c8b2d068e2d4289dc2310f2244ec8c28de720b60a5ca0a807f2afd5056a05951f2af544ee118866d0ce219cc3c68791060a55d4abd80d100fe4fbc89d847f091e040c07f892d03d24dfca0a94fea277037c182820d0f5219cc33194c1113e2354ac1913b159252e4597558380fe0344ac0c2152aff434c07d513b841a55f40a6942527fe13ac89d812915a6507c16c925aa27708340f1884524b6507c344913aaafb2b34a5c8b32aaf708343d4866d0ce219cc331940b291e123ca60889f11aa0aaca0f88f9139255e63429577aab644eaabac2310cda19c43c8957382b20c0c834926387161a842f14043841a49648dc9425004601ac0218047008a498aab8c23120b555be3c387912adb189c383556b8f46123c52d88dd168155a6a61925717ce4fe2ab3c90b0bc5559649f85e2925b24b42f15563926e178a497c92f0bc5558634b8700aabf1a54299555d861e4fe2aa6c6cb029e1e343c88885105a5532a7fc2b9067d4906aa384cf07d60fbcaae8532a277543c44f88d5113616940a686c72482496ca1286ed11521f3c2f3873105b21f027fac20d025644ec7fa51aba35653faaaec1eb0205556e0a6884524b613dca1255598a5e24c2aabc6c71106234437650e9872a43a2aaacb6722be2d7aaa9c3c907fd554610687a90d02123c5b8906116d54906106950f113e22143f186c7029a149c9208167074a008c035554fa7fe294c52e8131147d55362929203097e552e15786a2a5131a5435f46ef9d3e4a246eb46eb8dde1dc437548f991f2178aaa4c6c70dd9551e267852eaa8b19b432e5543899e41a2aa0c3751ead54fe1c783a11f0554ee3cf953aaa7b0d3438886a70e79075e3d286c90dd2236446888a310ea20a42df81d903ae117c99682ecaa7715d42db55398626078aa9bc3690ec954d62248e16a9c314d4a70852eaa673f8c7c983cf1f6d54c60948ad328be2b0aa97c55703e214daa96c7f3034154ae2038f5eaa531ab40f155278e220c9aa92c35d0632432aa81c35d28630c64a1854c98d52540a3f0c57b071e04bc35687e102cd50ee5ad8b2d025e532491e4f85a79a0f041e2800b00ae3e14a1d80faaa471e6c91e83590d5223caa90c6e31fc5547e18c831514a55476821851c9103210c4408500a85f0d14a17551b8af60e3c22855198fc60d1442183788fc3140443f87e0aa2f1eb48a5c20b0aea452c91e41a582560692a8ac58d22cd544e03494eeaa234bbc374550f8f4a16fa8e6d1cd01d9543689d85b8aa1705641815509aa165424571550b825204ac5e65509825e2c329ffd50927fe2b02a84c12902562cc2a83cb4b2a0a495c5cb545da8ba5092a5ac4a7296954169fa89cea96b123c4e253cf97262e143d493ce999b011c1d68ccd00d52306a5a88c10d8e2e02a81c73b0eee1ba29f8c61927e1215e42b932caa0304a458754ff96de2e445c187ad029a120c8dc54fd83d2154a2b1c563080e3e32a7dc2a5134953e60a591a6a9ef08642e5858f0cc153d618c830d180553ce18c9431295e0d540a68bd697db0c64a1894af24ae0d240a494c517da085491d54f18742531ca77888703b221cc22f54ef829a531c840816aa9db15e41af9096a9d716543b354e98f0e450aa73c58f0a4152d610694b4a9cb453c33054e3871e101c7c554e182a6139aa6fce791d060f3c74e549d89425272a6ec6191fc5531e0a694c6a9b707c418154d982964eda3ddc06b0f9a1eeaa6bc5550a9e061c87d54d58c32084ca5a54d3854a27c2a68cba51802533e1aa941ea99b1eb48a59006a9971e94a6154c9a2424e62a63c3a10d8e149aa62ca8718022bac1ad9430a987083493454c18f5216faa5fc7a90b6d) (ReplayFast.packedGroup 6 0x2e04346883180f20892346c14d041619cc5b6893516920c343659423111620c442487e724060de4346939882ff1eac49b86710ce61e442928b8525422d240a5830d1252018403c903b234e0d1459a814319c62b3ca14817e92532ddc10580d10ce65144567812b02ce1f8c421837906ae2cd2485ca631726186433883cb0f5619cc33695630f22082c18c890b0ffe2f8c5c0806120c1242e18c820b0f562d240a588c111b2234446d87e5105221249cc93b706f21a361668b348917559c5c28a5c87470e8c02183cb091619b433886730f221a3449482132982227c4428931166601e44858a5b2ace465c52f8b85254240ec5298143060e2704a0f8a3f068a08540bfc0ab02fe0722599c673126203441e59451147e294c4e0c307297124c610994c1113e219433686710ce61e1c3c89567126227040308a5b14aa297c118831b220e0bf430595609383295449ac0d104620c6c82d957e9263149452a49298d1a0e8c06887a900860f2c245866d0ce219cc3c8820d2982227c3f188851252052c498830d23724e640309451126a4ffcabe86b52a9924d633980d128a219c43c88b8527fd24ce0a5820d0612509a498c92d0bc6465c1c583872ab124a610694c1114e212444f886501a21ea41e58673115643ac1f1893112525142498d4a52976507a494c061294a507c59e913887c7034433686730f0e1e44118831b0a4a4fbc180905b05fa052434b82b90e024dfc30580fb00c20f8c8dc831316660e8459748ab80220892346c3a30f52010c1e5848b0cda19c433987910426530444f886511aa1a3445588c114cd22aeab38a5507962f8c3ff8a5b14ce018452f8619220d1a3602183cb0916084ca60889f11aa0e8c3d4867311564b1c346941f029650949c188c18c325572455c6730ce219b402187a907460f2c24582132982227c44288d511561e445f187ff00c22304a9c93ce9183084ca60889f11aa1ea43c687870cc61864a6a8319286241843758647068a1a9439a8765170d1a3610994c1113e23543c687870cc64b1c5a694950c3253541a286eb0c8e1a9439a868c915724b4ab285e3298e1864aae838b070e24c492e89288fff08c45f18159279a0c0c931925c8747508433982ab00860f2c245821329821e4433884bb0cda1a1c44d883310de0e8c3ff9489114e2124a4787a9061a052ca24942528360d14155878d0f0e4aa4097835713a650645aa89aa8fff523c1e582310636149417e91850782272415786970572094c1d091491f7a2704a0d8f1d03be0b54192452584620c6c6f343a38ce6010c33883cb0976122c31494dd2815010e0218b610f564dd403f83a30c4e183453194a50a4a2d22398c12906ae33a2292c14b04162cd4068867316da16ac338866d2ac619743ff8b810d9614940b3812f16ee1ad439845258d96052c3c687910fbe1f8c414888310860bac292923d055e12fc5ca86b30d451ffe59a87870f221bfc35a86950d662ddc2998b95218604bc0f581530af63a7c07d92bb1ff10e8e02183a314c50e965e383788747010c3398b6d090a010c5b087ab26ea1ffc5c98b810632082c03f86710cda558c34282ab0ce62db449989350cc61e4432e83a30cfa2f8c18e8f3a87471b1c0a688c120c21bb4324864d11b222243f2852702ce0e8c1d280230baa1f34035473384620c0c9f782b926fd1cc63c687870cc6553442188ab06f20d143b28b9521861cc41af870f0e662b3c5c4858b20092f8e068823121a6089407d800d03d646b415c83028fff010c3398b6d090a010c5b0937500fe0344338866d2ac61e443ff810301fe07ac10a94290a66133c26e8b770256402c74547ff80861e44338866d16c2248c5a4852317260c643d5865d063a3cec33e88dd1e72215c1f58f1e86471b240a583190416227c44d88a70fc620b446a88a91092059c0b582ed05d655741bc812f024a01141918fbb0ffe0ad2491c2312ae51836118831b04a1010e30680430f5219b433887870f22248cab3821314b22f8c31388470dfe228c35a86b30b7a29742b88a6897c71e1c3c88a590c4e55bc37f830514a61acc9548a688c1b010c30689238ce64292306ca590c1a5082346c765169d1836533951f283e560c5298357147d010e021860d0d1a2f8c491847f091601fc80ed0d301fd248e92c820d0f52530444f882d11f22cfc5ae830d24065094a0f82cd165923e641687e30c4e248c87594a524b208343c69425283e0d1447c9404967b0d140918b2929762cf4097923d042a06040e68b430b2a2d3a491d259126224a4186941f2732480c166892297c7183492c948917c60c24a0d4be3841a19cca47848f2982227c41687a9284a0aaca0f89c924060b34a0d4b85899e2086299852f02ae0f12346c0430c1a2e14346849b10411a36339948f091e1a325c2c3052ade2d5e1868b3e90430834a6088a710921ea433686711042052ca128b511256507c2f18345165a1e343c3923d025204bc5b38ac716b62d5635994ea96a31e343c387910c4e1bfca0f834511ee178c47cc6970d661ad45ab901d27fd23de1c583870a5d208659f941f00fe23da346c60d041a1ea433686710f0e1e44a1c94890c4e55bc0a583050dfe5094a0d812f28321ad4343c2ab11f1183633686710f2208c418d82fd0c1a24aca4e8b2d0626178c15c8b51068e507a306c62704a2)) (q (ReplayFast.packedGroup 6 0x1a4431406385be2e444e7867316de031c49e90eb0cda1c545c1814d0d8e197459e848700c62e623b8c2092a251c563398b6f0b561e1c331879102fe133c2998b4b0a5e07ac364839f0b96173c9e1858308fe2e645c5845f0f361c3c3c042df939e082449e90eb0ce62dbc33887870cc61e44a8282df0d6a1f7c5c1814d0e2a1a345b14715818e0e84943845f0a4e21bc3b887148fbf1ad43c38791170a1a3631386fe85bf19cca8289cf04122e5c16f8b830d0f0534a87889f11aa1f8c59b951f2862059c16c936485bf19cc5b79505139e031c3318209172e543c44d886f08be0e7c49e90eb0f22551a127c043139e2de41278a6500860b7c1078791127a43ac59b867316de1e1c09783130d0e2e0c0a681670fbe1f8c441884325522e648a786b315a21bfc39886270ee2508c5b1468780860b7c3c8893d21d62cdc189812f041e19cc5b780c70ce214945a5814b02ce1e4459b8b6f0b561e1c3ef87e30f8e210c9548b99229e1acc56886ff02ee189c5c584d910410b7e0218a6500862e5c104831905be2e0c0a686c706e50b7e0218319041219cc5b780c7127a43ac33886630f22148c0bf8b4b05be121c34342df82fe2d2c0a5820916de031c2d583cb05be48dc4108b990fbe13648a787c7171605dc568468782961b2434687e11732453c568812b02ce1f7c414886f0d0d1f863cd86a70dd11a3646c88d110ea20a4343c45f10ae0bb21b9cb370f4e0e8a031c67316de24ec49c8663166e547c03142df8f361a9c16f8b4b06221b246f5923685bf08c40ac8de706060c1459b923d06b20abc0978843104e0b7a127c04317222de412789cf042219cca82893d21d60dcc5b184bb119d0dce3c387910c4e55bc37f83050d664f1c8a9424f97222de449e90eb14ca19cc5b79505139e031c3318b9704221e942df889b10de117c44f88d50f22093c5c1941d2ab5093e5cb87a52a0a273c291817f1696541ca61806910ad010e0218373049e1a1c339927f0f0e08642e5858f0b061e44336841929ee1f8434690ea8fc300441c2801912820304a55468786e6010c127866d0ce21e1c3c886870d1b1ad4941824b0dfd122e7b293df1ea1093e1b980430cda19c433987870d1a086449b824f0b9619741ca848b07821f8448c858508322d6452d953f14b924664978a5b16ba29a23f0c0430d1a093c49b8a58891724dc1ca866d0ce219cc3c8848b125a29648a7838f14a6050451f81311cf1093e021868d126e086406883730cda19c433987870f22172c1ca87e1229e161420c892b07822cbc5ac89190d664a0c37f814127fe093c5afce791d060f446c04b5996ea2daca718b7e965f19b4339841916b22d6c5638b5f0256101c0a08e849257453c49b878704320e54336865d0ce219cc3c687910a4623dc41090eb0d2a1d9494186ff02824ffc7c2824f048a39e47418d811c8e0f4442b47e1926e0e54336865d0ce219cc49683c1125624bc0a68b6516ce0e845b987e1165d2d9e1c78f8296cb2da45be8b5d8742193c7e1492f96ea5284a40492b92562d72496c7870432172c49b80d10cda19c4339878d0f2223dc87588210d42136434a859f25061bfc127824501f64fbc0e381b1067e4dfa48cc66d0ce219cc496892f0bc60e84008891916aa04ac1c78e708fc30c4c10587e096ab1e549dd4b3986261cc2495c14d16ce2cb4189943a8d1b5084a0c86730d1a50e4a4684b7119f0e5459c48c19d3e19f474e468d86e65064338866d0d0e1e1c3c886270dfe506c359812f0cb6274c32791db1d3d0dce33880430d1a24dc31482190cda19cc3c388c10cba0dcc467861916c9233e336865d0ce61e1c49588cf16aa43aa1b9c66d0cba19c4339878716e224fcab28b3d249a42441b94b8d89a64eb21b9cb9b15a60d7c8af858106e62e325b2c5cb1ffa163c2c1864f08322e3c5b984071fa12d568488b670c9e2b1c1af858116aa0dce2c190a11efa06341b948c180861a3449b88c116ca2dec338866d0c5219741ca838f19d22cce33e8fa4918319c4021868d126e18a4460839514b218646748a5c918319c4021868d126e18a433686730f1a1e1c33187910cba0e545998bc70c3233a424b86190f4624dc4978b6904160c6449a8b750ffe2d0c9f888c10c9e236c5be88490b260de41a28768978f24dc5ad8bc7229e2d9a5e3c57b0c9e548c5964b3380861a3449b83950cda19c431486730f222ccc30c8bc719d30e3c7d14bc78c321e8c4978b6915960c6449a8b750ffe2d0c0a5873116612cce021868d126e0e54336865d0ce218a410c80d10f2250dc4958b5b158e43ac0958b3304622f8c9f7814100e6529c3774b3396662d6a5c3d5190ec92d565ac9555158d2cf694b87be96671e8c0a093ff167a2ccc5964b3d8c320e3c73e4b33967e2b1c0a586c904020e8a49bc4b100fe431a485c90b14d1053e0a79422926b555ca63468d8d1a5082498cf3b12533c4c2238dfa9217457c530468d80861e1c15587ab28160c6434689c9029a242ca0c90911356506c398c20b0e61242e363814d0632082c3d583a328351a36338866d0d0e010c3c8817f28165224364814b0632082c3d582ab0f0e1e4418e941b0746506484884cf135614cc1ab81eb1e024f0c1ba43a3825e1aaca88417f8462056483486a10605010e02183a326ea298c48587ab0ce219b4ab183cb02fe) (q (ReplayFast.packedGroup 6 0x16ac3298c750d0a53244918bf90d92052caae82eb11524a9c9cc86110c2e0122455c6532901218e3e083e316e6010c3c3946910c60a9451d820b2a4a210445788470fe2210c46a835d1156287484880bf136e160405481a30ca605dc71f8583145d22ae3d386a712721f844db8777042e427439e4863862e518a401d4630fff0534363831707451f065b9806500863294653879b06ba0c6410583791086210445790c311aa1e6ca648be08f0308043c687870622052c49791810d4a526a399d5451679122697786ec8647194c7e140658086019419182a715750c8e0328863024a19cc0218b73152a2a7c24482a5134a2e3c5cd83051719019643181250ce6010c032922f16e651a439994f506451cce5cd83050647533c0f1406590c6010c5b38b730646019424a86730c5f120c61440658632034433987950cc62f1c032868521d5019606f862f0b6a0192317cbf3062218ba191cb8716e62d9c43181250cda19cc021879117360c8c3c0848912c643ac12487328f032e6c182866d0ce219cc3c8895d177a43ac1aa87330ffe018461e814d25ad0c8e4318b67170e2dcc33686710ce6010c3c888ab0e661ffc03094f280cb0194a62878117d90196106950f113e23543d285a50d92517c92b94c327f21ba40328fbb0c2e200ca8183230f8118be3178bf2978f16d4a188bed06b60184a28891e973708c44188250970f218c2da945896cf218c09285b50ce6010c80c84bb28c25374a318317299d2ac601b905690c719b4021879111562d9c0688b7310c62aec3d2807f170e1ccc08180ff150e07a410a80a1061e29341ad914d212e2ac42ac857321422a925c3c47f170d2e3e543830f171b533c53c4b8794f20c54a67486396e62d9c06888ab0cda010c3c8886300fe2e1c60194f50296078c3d68355200e211c4518b8d020608543988b24971b083423f85be970f01fc106873303c611fc189835522a518be106950f113e23543d2814b24d218bc92b4b7fa06a3792431cb6700fe2dcc5b388ab0086218c23f901c90c716d45bf9473063a218ca684b7f8f222f8a386c58b17190126084870d00911cce068810301fe07ac3994b6780862dcca348b73008653ec0219463062e2d9a5b9c2a700852dc6188886296d7052c364945a96cf010ca3185b50ce65044a6742df8ae60b7a455c8ab21d52d9615389848feb543c36387f496bb0a9c152890296b30a9c4c54b5186361c0a597c20506ae0de2595c20b0f4e4aa42bd8359110e21043bb88af21e12b160a686c704161e9c1af90cb234e210c44288d52661093e100824f06f124ee10587a70f1a1e1c0a5892f27321a945c349398256082c1af857f2196093e42188470fc61fc412747f383421fcc878492f82961b24a88492d83d614ca495d08124dd246648c8ac106962caa48cc357068e2b12204c79f0252102247cc1f70205233e0fb8100910f0c6491e86a92615218e106950f222a218a441c3571379218e3d29568902b133c2994813828239723f3c12b071e39e23efc21916aa00d403c944e8f030184a28471582ea0d3c867468d8282399a343c78d0f0e165435b8762891b12fc937445982565442204c57905bd0f8e319865a80cf1e343c3806686e7410c83442df840244fc44f889d0fc61fb4127d47b02cd075e93e835302ea475a092c5f70c51019eaa2876480c719bc9c340438f0e19cc3388043127a2dbc875806301be0ab440988152096019c09286b50fbe2e0c532814f16c60f041d081d71722086493f85cb15a22cdc2c783572a81075e105867316de1eb424485bf113e219444283e3232e2d2a0a7c7870f221a32092c93d21d61a143398b6f0cda19c43318791172e04945c8893716c6197459e8b990f362e145c18a650742120449d89390632531c49a88870c2e184443985d508121162092ca65172e04945c1814d041a1e94068867316de1a1ca8f8b3708fe12243988b6315a201fc9f04125841a2e5c3d280d1127a43ac3398b6f2a862d2c0a583110d9204945b1848923721234a6141258622052c267820d0f4a198c3c8807f2a8e14cc0f5810308fe0f94a1281d702461a9428e40678086018c06f82ad102624f4875867316de198c3c8824f05be2e0c1b98a6516f224dc5b183a10432034449d8939029a082c38a8b4b061a1b2c0a78887111621cc3f3816b2732018403381250206032423f845e8e2b08c418d82fd0d2e4a0a1b9ca6517221eb45bc82df1706084c068893d21d619cc3c38791029a0dcc5a5830d1fea2b4410a91ab08fe46e42df8061113e23e4a28437384620c6c17e86970e050b7e5bc80d10cda19c433987910a4a29945a5814b061a0b7c495892c85bf29941058b6f17221eb47fa8ad1042a0b7c23f8489020601fc5b142dfa37250940308b5128a1093e0218063049e29945cb8b79170619cc5b786710f0e198c16f8b910632086449b8b630c520f042e7847f21d253c216fc14d0d8e0834a8f8372849f010c5328043172e2de4031893d21d619b433886730f220b7c5c889370ffe2d2c38a820b049d1c563d38b96849f1b240a580430632093c5bc42df85be2e5a246c70928050b7e3d2820d12462d2c0a583110d92093e1d18b3680c7010c1278a65139e24f4875867316de19c43c3879105be2e440318b970d6a1f7c94186ff17060c6c3058627029a2d2c5b186cb091a) (ReplayFast.packedGroup 6 0x1e1c2e785cb0b0a4b4e31d846308314a8e9db929b83ba0ca2906c5890ec53f5e15783249c4f1a9c2b8920c918b389c7eb88c5089211147c752878b0e4462043c6a9010e48f293ec3571ccd23ce2c088f2810f021c375526d810e512a8bdc0a522f549a66fc80e51b2908be025822ea4cf01a40b4515b8afe456a931c4bf20d14966327929a87470e8c8df524d83d6172a920c58f0ecd475e2c391669dfb3bec783842d1df901961b08064834f04a40d351ab890e31a28d3c6a90f36083c18a92a9010e496a8c0c58f0ed1454e79495211fcd45363198658a2931e343c3828f05161d9289dc8af0e71412682485bc8feb1e943fa5139823e139a891c5850ec5441e1a389f4a1e343c41898315134d43c60f18319132543a65da8e7c875f012c1d750cf805a02024ddc9bb06b20d7c4d649bb93760d5c4f4473182521cc40ee819ca16b13a428e50a59f263f942168fc6a13b045428b5081a0864d8428c50619b3e0394705505b9c420f5c71c4b5d9b762d7479450578d024f1281fc00b25a540d698282c4a04b1e343c8952ea03b3cc472d82d91dfd401615881d69f7b3c7c79c83cf1e253ede3ad91469f0f1e5408b94ac9f0b1eac1bc4f1da6a65472771c2ff04860c0a76dd069063939f63d383789ce310bc7a542e782960b9a72ac6bf0ec537ae32790049bcb17fc1e44dcb9eda19f47b54dbf885e39fa6dec64f215933a667486810cfa36fa674cdbd0cfe372a587c0d308ed261e4c38b0e994b12145824c058f4e4092601c0cf00bd2fb679d867d1e712f8e2f89074978f00840118dd69737011c0228eb8971f2e3c5cd83df07a636c25cdcdc507aa3f025c7cdbb1f6e0f5c7f14b8da8ae1a0433f8ffc970f15dc2ae8b1a970b3e846e183d11f7d2dce7ba8f4b07ba367a5b3d3a7293e36ea5b2cdbb1f260f747f14b5d82c23a2a5acc215016a03ea59ed14709652bd62ff83c0958b07aca0b4a7b8026002c11b904500bd28ce1668ee293133c2472a82d11db5261ea808131154d25ae6d790b4922b23dc933490d922a078c18c890c92d30d1c1ab835915e923e60f588f89277082c1028213149524e60a68730926b0c6418a8a6e8d0b1a5c3424923851e03fa48dc7a70f56312a467cfc71f2610ac7f041a786ae2cbc5da81a6919b3b9c0f148ab86b24f720cec20506ae2cbc5da819c91171e343c885e10d46135c00e486390c62b8c1a58bb290c70d5c1a38af290070d0c1b847ff8c7610723fcc0d309651fce48d83571289023e047808d03f91f9e01e850b07391f7e02b83c48f830ac4901478189ea230a399c1e914f51c2693784bf25091a1e1c583850a2d1a16931851c8ca70f746bb464b83d6233a30bc3191589158e18c8938874740fc94d43238ae654320bfd26d0649019e069807f28850196387856d02ee1fca024c04300ca01245b9891315762ad487582a5134a24dc0339545167a2a943428a870d920c3c0bf914f149905fe3d3835b040a0de442188d50dd21aac53c4067926e2a5448990eb0ce619c43c883e3157a019c5c2946f07820c8a033c937152a1fe455240498ce61e343c3879116e601240339545074605fc59e858f130a192c3b4820b0f4e0c64a17888a82ff0e8c0bf804900ce55145b9866d0ce6010c1ca861716ca320462590eb071e194c2c9937d0d2a41046378ca10832158a329c673189632040688b250fbe1f9a30bcb73074605fc02480672a8a19b4338867300861e443d383190d0e185c342914f0ca51a16092879117c609245cd46538632194c57595091275194e18c87a70ca5185e3968c350c2e0d545e6461798aa1a1418c87a704160de4421888511aa531c63a892317f21b240a592a316d64fe437492d70c2e1ac438487c911991a1e875896d0ca6247c2c986bf26f9194e1ad812b0afa093a1d1c17f29d2019e0248b7300ca010c65283190f4e082c4bf90eb07464a5c033834506f2211c3f895450d0e4df458f85590b1202a40d1817719350e8e3d3820b0cda19c43c88c7d074630044918c8f0ffe2f821d1c3190f4e082c364814b07462f820bfcb73008651a402480650ca6010c5ae873300862d7487582a504161e9c50e954502fe200c513417f8f22453c0bf89b729a604ac2be80a90f01194e1528a3280932dcc338867300861e441f187c110c601245b28c6f195243ac49b8c4b11562e1464a83c10ca652a2455c937189632043fcc395115501260218b7307c61f04431820b01a219c433987870f221e9c18c914300921fe45ac8c71189a43ac5c283c1192e531c1d094ef126a222c03083dd1092513c1bc906304f63e1a3fcc319041619c4339879106ba432c42188850c9643ac5c2831906ba082c8658841115e210c46a88850f4e1fe44b486c7029a149c37683d7234d25a618c835d0416432c42088af108623543d3865329922f5a3fcc8d50ca653245de464b92ba258ca63861191ee25d2024c78700862dcc3e0886307c6450c09287a7041619b43388791072a01245ac8c83189a43ac1c78ce90c2e1a14308864b180a248c5f487ff192d192e4c3898906321e9c0a58fa504f6192c95191a70ff21f24384404986321e9c105835d2196210c42088d5115e012435387e10eee15ec39e404986320d7410590cb108222bc42188d5105a22143f1883f0f4e19b433886730cc61e4461a896d12d631544b494c721d6))))) (q (q (q (ReplayFast.packedGroup 6 0x55cc2d285a70b56318423f954d2469562e40391f381a612645164cdda3e6347427f8cdca3e713cc8f94ccb89d6332aac4c47508ee1e44ac3c1f70a6d47ce27b8cd6a36711d423b878d2365153e2a785510f1a47ca8cdc18d233556162d285ab160a13ac54e8cc30256345c66b8429027e00d46604d399a2e10dc69c5583884610946914d3b9a76108c692557f942e127c63a4d4f8b56169c6a74cd9884e349a661c43709e610ec21184ff1a72330c66c93dd1a6530ae61586a71859409681284748e4b1c8439285e2aafb0c64244557b89fe13f469144898efe076c0f28775091154a6069847aa5b3011ca9492d90751436e2f790daaaf316a42d28c3b092e323aabbca2b0d4e28a2abac5a3293d55ce61f956f892e326aab5c09b083d417e3bf81db03ca1dd482f55558f2211b429b4c31986231143538c42aa87034c6f6536f801a4dbaaa0c5f90daa178a6a7cc650d4e319a665cd4f072a13cc6924877887a11041ce8039199512a6aa184391a3e12a421e8d548953555425483cb07be5502254d5430cf635842d585a5084e352469a914119be13dca94887b10f221dc46384a920ee110406f8d0b198e071cab4c039012602eaaaad5430872347c21e84411aaa331c281900c817300dc05c55439aba550caaa556781b60072ab2c5ab0b52169462e8c592ab31ecc2e35555a586331aaa1d5432ab2559488184eb1ac2140c6a4952910f621dcaaa5565887e3552ab1c4fd19bd558631b85e2aab710fc66855599a3e3574aac843b051e331aaacc4232aaf197431b8d34aaab16ac2d2868101d212a2aa8c5ab0b4e022c3188410aa9b16ac2d385a90b4a321c1d88c60aa8f175c32e554387960f641ef8d1f2a834b24658553f8f62171aa98c7b3299154be2208cc6aa5b161c9d550db89e60e4486d95298b4e16a434484c4aa4b347c1ec8d5881e703cc9cd552381260072a90c4391ab902360468093100d0e9e2d585a9074d54762d385a90216131aa8cc04707515456010806aa5ef17cc022884d25ee412c9135513807e08925eed4c117ba149aa88c7a90b7917ae39a85eb0ca9543e25384931785533610994ccaa1b1acc03155078da61e5aa82c6c50f220bb411382a0a6430274990550180ba5402411c00f1045540e70b8e21079e38e2a80c607078953fe36c8534a4430cd491054f7a3ba0b02a7ac6a72a511a6634e86990f2d53ce36a87970d3a14daa78c0d5053d53be34986910f2d53ae38f8342a9d3428c39386430681538e09c813b22490c9e41a83269a0b34140fe54e18d9e1b342f154d98cae178aa6ac4bd2401534e1429184a9a33ccc79e84f31e25533e2c785c6a9931b4437f54c78da253161d89067298707dc23d52238412488aa5ec621215152b638e87190f164dec35c94e1076e42a2a55c7af0ec552a625594a7876248d2a51c6b326f501c6368853480df137c2ab400180e200040374ce38626338aa50c7b30956171aa4fc6030f2d52769dc86289cab177472a549ba2ca0a843398af4a92b1ecc2e54e558e363952689c5211a26146202bc0570785506ea0d8b36a8d351a423a548f8d2a1382a46c5d90c5152262fd8628938f271ca40c2ab054a2de2a3dd46113860aac5b1546f94720a945cb4b53a8de2cc41a38b52a8df0d541a48bac938f287415389c6a8db18643765463854e518a3efc5d90fbd51a61e38057100d0e5e01e8396a68b0d643d093452479517e31f8418a537210c41f882d10664a6c175545d8d72516e2ca876aa8af0dcc83954498f061e2c37f54438f161d149bd543b896a356aa1cc7b30b9d50de5e682ab13b94bfe023867d0bca17c41eb92fea86b077c22e4e15870e3852a17cc9b194e15b458f50778bd641da3edc0270fb54f760e193dc8b9b1ec42e648158daa2052a14c71d297914963698524a84f0c44a6c541d8daa551a950c6d5254150663d991428e1b1c8438653d18e3a54526f3c6dd1bcd4a7e31d93d0a457054c94f4e2986d248aa70ac5ff0bc5384e70a8e29087211042138e12a82f505c21c84411be5505e6fc84471e1d50567d08e37085e3f3aa08c445086e37e2260c97512f613044b64f8f8c761062714ce29085210ec7c74e299c3a108c7144b55805e2d527adc3cd07b23d6aa01c497092a120463453ff83e2154a9e3d3c715ee121457e50c1843212bc86053f9896203fa9f9c14b029a2ff29f6c7a927da16f2191c20702560c8a9f8c441084e38929f0c48518d54f7e7948d9707be3ce29eacd6f07ba37ca894d1292645444602293d4a113012c8444db9821613d48884db59b6a108c21c8db8a16b162485a53dd806a141c89b530f801e4c3a358c6890d614f3e33590a3161d3cb67878d9507ba3cb22e6c58f0b994f2e9e58da31b360f646ce53cba7960f7c1ee8f48a7973d3c1ed8f6aa0f700ac27f907aa2731a8489c53c7892e120458353c598960c3c5f94ed7a58e50d4533492f862224ba139ce331eda09cc76b53b7823a138a809c7910bfe208457a4e97a026311a73dce9709e639ea9d3c1770ac24de29c7c45512b10ba636482e8865b20cc196538782564e3a9c1cf790dc63dd207ec1eb03ee03f29bac387070a0fea9b2c11f0a394cc612c818106ca0d0229ec70f02ee15b429e5109aa5a1cfa642c1150d452c865909109190923ce1ac88f3165d429e1b590a6a6171e949f99364a5df) (ReplayFast.packedGroup 6 0x33dc31c8d5ca1d3155c0f890e90a6135a666e85ab0b4a25842d48c590a5a14ac2548d6918a60e4c63190e987ce3562860c187003935a62548d5919ba13ac2d585a512c216a462c852d0a563584860862525ba35a2860c52d19ba0f9c275913d07de16ac2d285a918b211fc29880fd141e32c40738cc69ad3136c26c85410bc6105c00e803d2ac6355266ec3ef0b4a16ac296852b1ac211fc20183fb0bf633746298d69200b347c27984f91a9215046aa4d698b5616946b0852b07de14b423f840307f617ec66e8c5321d2358480285ab0b4a14ac1f7852d08fe100c1fd85fb0b52316466e8c532ac635546b484db2a4140162d585a50a5a0fbc23f83fb080617ec2d48c590a5635a426d8d6119ba401400690c118da4f440a250c18b5616948608c52a1d331b4860c6ad178540162d485a50b5631642958d6909b6258429683ef08fe0fec1dc803b003935a62d585a51ac214ac1f7852d08fe100c1fd85fb0b52316466e8c5312c21c942ab81f10a661b449c24cdd8b4a16ac4b087250b5231640ed9179099a145c28e91cb17ee15642c48123160a31b466e919b181a075c69dc2b1178533762d585a50b1231b44b087250b5231648e58b05024615648bc8bf7099a076c829854919ba10742ee8d3b001e2f0c1618343200a303269dc5ab0b4a25842d48c59208e14cc3688bc30d5231aa66ec5a50b56258439285a918b2472c667c00d26a90fbe2d585a512c216a462c852d0a5612a48748cdd099a14740178c6307de349469d8439087635a49768cce99bb3584254852b0a5a43a42d585a512c216a462c85a318a635649fb90c1298614c42978cdd03e207ac0a995410aae105c5e754c38a5a01f46b0852b0a5a16ac2d28c53095243a423f83f9218216a462c920f17ee13644b094c303e2411c54e95852af6155420b85e30c42563463550c18b5616944b0871d0e4a31b431090c0ab0b16a42d285ab18b2314c6b0852b0a5a43a423f83f909b61504a908c6d0d4e55363138c6aaa4314ac6b0858d2b09530e6b085a90b4a16ac62c8071270b31ac3558bc2a1d316ac2d289610b5231641f4803318c60e72860c6a718d5318e266941d248e14c43c586d903e2411c2f184170aad14b62d585a50a5a309c63183d5a35e4b2469683d51961318e63184a92181318e2d285ab0a5a309c1e293cd18c514b629585a508fe14b41c5957909b243a4031928d077a178c209880701a6311e500849f188d4a36031847508f6104c0fb94ff0bc543a6296852b2af213348748395235f347c1e68d2ca1d314b4295957909b20e2c1de8c3108fe22ca296c52d2af143062fd8d5898c7002c1cc8c259a3e0f6c6584bf183e207dc9c285568a5b14ac23f8bf50a5a1e443c6846d0dfb4a34299452d88fe2fd41de83870a561c942548d5908fe2fd4631852d0b461e5c29581f7100e104c1de838720d216948608a9317e218a462390c90dfa3124965830d1849430623f90c120c64b2407e8db2a183168c31490c91a9f1964665d5211a3d318e23f8bf5077a0e1c29585330f161b5451788071863104c2f14a2f83e611bc2ab452b8b4a28bc2d3847f0a5616a464385ab18c22fd4aa6957297eb14c429781f70f2211ea5d3c1251ab128be5178a9b8b52169c54d8c8908fe125c24f8c3914460864aca85c8953711fcac74a2f974e14ac2548d6108fe28bc27594c3125a353c1d883bd0c52332a496d4390da224b2517cba708fe14ac6b0877b0b56169c0ed877517ea14cc29781eb0b9250e42ac8c310b2228bc5818a9b18ca319c631831906be193c628d1af06f128be5fa847f0a5614cc0f585cf0f0e50e40fb852f174e12a42d383b1077a201c5178629259635a4628906325924302628c4a908723492618c5a72b2631ec1d8849718612fd6295847f0f0a173c0f585310b8e15648b4912f0da22e9c2d38c510b56169c0f081db0eea2c0c5068a9b18ca319c18c835f25322ed41bc4ba788fe14ac2548d610b4e533c5d387b1225e173c0f590e920d2530c29986d117ea31461d88a2e97eb16ac2d38c5116062a6c5fa8c652b2f04acac6c30d091143a62d385a91446127c644452b8b5243a42d3958d08fe14acac78c892b2a172410c82ab144556562d485a7191216ac62b85c5093e019c511558f8b52169c8978a2305563222a67c7b1299d43a6295847f1ac212a4ac690e90b560ec42d38c63055624dc50650e98b56169ca6190e90b92173c28187850f0e0fec29a81f700fe11ecabeca0d0556318a874d23f0b56169c0f081db03d607b410c853500e21e143c885c7299e11ec2ac8c6718ca2a6c5818a0d06be0c648749298a98716ac2d394c303d607b410b853500e21e4423d8c5118ca2a6c581812b2af9530ea1c85cf0f0a1e1c3d885352986564a612c64f1a0d14ae295958d2b1e0e2c25485ab0b4e16a423f90290f0e1ecc3d88a2f2b2a30e46128c41188a133c23c847b0c9e0ef431485e30c6e35a2acac5ab0b4e11fcac886290bf611ec24b8c62ab2312a46ac5029ab1a11fc2d3912f145d14ae2d3847f1ac25634ac7852b145f28bcac88c40945f126424b8a2e8a57168c89782190f0e1ecc3d885c9023a564c2cf84e309ce11e423d85dd0a5640a40fe55938b56169c6a78c50ab1f16ac2d3958f092e30940699591893e27faac7c5ab0b4e318c62080d3093228baac6c5a50b4e)) (q (ReplayFast.packedGroup 6 0x1c740eb847f0ebe1d745558a15227a21de43b955b1ac92aaea6b86950a9d2a8e0c68a498e520cfa1f7c3ef08e616a42d28aab08e60fbc9c885a70b4a16a464381d714922c545ea812f1626324c82092e315452c4e2d483ef0b4a11cc5ea83590e5a16a41f785a508e6075c9c88bd5025e292458a85a7190e13ac36086930d2a2c4c9d6914d191e193c67381c51a212c4e2d194ee95bf0d845154aa38b5216944b985a7190e168c38e950d2a0e1e5c5fe86f306123352524c12b031e16a42d289730b4e321c275877b0b4607840ed87751546324c38e950d17aa05041898cd50de61e5a1f7c4730b4e076c3ba85a908fe171c8b4912f0ab20fbc5548b1314462f4c05281a78626069a1f7c55908e6075c352877b03c21dd42d4858507de2b7c524899f06be471c94c4adf88e6075c352877b03c2076c3ba85a915464d1456f4aa38d4a23f61af8a2a88e711fc47e81ed03ee034c2398aa30b9e169c2d28a2d193a30c424c8c3e98631b448334aa388e623f40fb84eb03ae169c2d286e102da2a8c61f91d120cd30ae1fc92ab08012a8e23988fd02da169c2d291f282db23f40f6816c8a5710ec668447391fa11cc2a58aa308fe289c23a84130db214ac0eb4bcf871211fc9464b099aaa10dc21f8d1f227a331a551c47308fe23f42a58bf5144f1e2c2948a2e8a9707dc2d1847f0f2e152c1c383bd0e49152e29b854b08e911ce47e81f70f2211cc29a4a15942a348c21c8d64874b11fc4038a27229a0e92515c57f238e456a50ac437087a349a504c66f077a11ea47ec67311fa11fc23d83b1205126d61c4956091fb075c2d1847f0ce6201c23d838908260ef4296d4ef0bc514ae1c492f888f310e433d8d2488ef289c1d2cd3d0846349a0ebc47f1ac214ac0eb83a508f2173c0f581ed0a5a23f44da880708ee1e44337866b070e14cc26c85e291fb14b40eb847f08f2173c0f681eb0a56171c2c1912f074a168c50488fd0a9a28543c88063145313642994a158e4a1e5c40386d51861282629681d708fe11e429585c70b060e9424f8499295230d2296c1d70a5611fc23c85c70b0644bc2d58a0903ae11fc23c85cf03d614ac2e385830b0a44bc1d28d610b56168c50a86d100e21bfc49685430f2e453429683e7072914b66b0852b03ae11fc23c85c7145614b250aca15093e28a2515c541200a450466e4a0998aa12a624f8a0888f312a423f852b03ae0e943c28a0b08f216ac5158c55093e24dc5044a2b8b5635840eb87b30f6211e4514849f142a24dc2544a2998e21a9c6374a27884e10e468b4a15942a1a9c50944a988fe14ac0eb83a50f0a282c23c87b10f6612a46b085ab144e28a46158d59235e4fdc6124a299846125c62a4a2788fe14ac0eb83a50f0a0e54505c5830fd207ac2e4447988fe0e9423c86878f0e1e14a62447988fe14ac1d2878511ee15340eb87b308f115362ec83bd2519134e98a8c3688f318a4ac843a583ae16ac2d483a508f21e1c3d987b118ba326464a849f0c9e2a8c514447988fe075c2d585a9225e1a1c0eb852b08fe171c2c1912f0b5255fc0eb847f0b9e07b429585c70b0612a46b0847909a514b66618cd91a2d11e61ca8d691ab20f9c23b43ef8b520fbc51543a583ae14ac6b085ab0b5211fc2a683a50d4e11e42e385cf0b0a07b462f89b5100d11e66b083a50d4e15340eb852b0b5616a43d88c5f0a5a11e44dacd6920090e9623f81d70a5616ac2d483a5189e160c2e482190d0f316c24f8a0a874b15340eb852b08fe0e942c194cf0d0e171c9d585c923f607a40f6821908264b2c850847b0b5226d424c849f22de30f24dac5a91456289c4da864f0b0235921d2c52b03ae153423f85a9074a1ec463a8c77093e193c50b8aa388f24b2c6ae43a58b5207840ed87750b8e44bc8b485590b0a285c5848c77014a2a8c1af8319074915360eb852b1ac216a423f87870b8e44bc2c285832afe14b637086a72aee0fbe24f8c9683af14ac6b0847f07de43a40eb84d3a00a22ca0ebd0e907de14b42958d610b52169423f84d30a9a0e1c1d883b5076631cc39285170a3a28bc2ac85890b16048c6498b15179e104c20a846d0bc6075c35194e1270a32420ebc5a50b522aac091877b0b4607840ed8775055e044c0eb801d183200bc01a82b911da2f545fe86a906c20c249c89109218a505a5e7c5a90b4a076c8cd880718321e44031954b03ad153623f923507dd134e87483ef0a5a14ac2d185a90b4a11fc1c592d907f64b7463984d509a6018c23a847b082a15342a081ed179e148296cc38b07de14b429585a90b4a11fc1d883b318e6134c2f18413116543a61f7852d0a5616a42d2847f070a43a496c935507620ed463984d509a60e4c00e8063082a035c4035355870a16a42d292dd18e6135426983930a06018c8d9847b082a559a96cd0e90a5a0f2c2548d610b5616a49aa8d5907ce32c46a492d91a594e163548bd4a6ab0fd46ac50e9a1d2358429583ef1ad20e1429684a908fe35641f38475161e11dc3c8935503ee419c2d485a5093e323a9aac5a90b4a28941d892dd89b24a32874cd610a560fbc6b4847f19ba45042a74d6989d60e7401e95631aaa150466eccdf09ee35221f7c52d2b22189466e852d2b220f9c2d585a5095214ac2d48c5912c20fbc6b483cb0e4a43a426c85e31a5a32c469a80470752216c4339551084e) (q (ReplayFast.packedGroup 6 0x258423f854f0e4a19ac99192b9263d19aea978d5c8a9f16ac2d285a918b20edc3128c2a8a9b15342d585a500ce25842d48c590b4e31842a7906300720e748e58c63076e1c922a7c1d70a9a21a42d585a500ce169c630818312c216a462c877b03c2076c3ba81cb274a085480c854f22161c948e588768a9f30c40c1896108da175c36c854e8a9b075c03385ab0b4e16946308c31030625842d48c590a9a285423685d70cd6073c816821522164062335c75d0cb1153e0e8854f0eba30341b2865e8a9f191c35281d1274a0d143ae8a9d18da1cec47088eb106621241948379055e0c1418682ff17ed15360eb80670b56169c2d28c611862060c2d585a500ce25842d38c61142a560c23685d71c4634e2236c725136a15520b6d1ef0e79019e03387850cd623dc23f86870a9e11b40b687870b4a15342f18413100e034c6d98c468cd716a42a785a512e611b40b680670f0e11fc647849f092e289461d80d32515192e33f93511cf9153e23680670f621e0c0eb847f0a9e160c8fd85c9082607a432c85530a1228522a7c0670f621ecc60c454b86be11ca236c0670b4e16a42d2847f08da321c2a58687187d152e23685a70b4a55ba236c1d702da019c3d8846d0dc21af2236c0670a96153c236454b80ce152c3c385a70b4a11fc64e94c72ae5153e2d387b32a722aca236c06708da152e2d385a90b4a321c3d98c8a88db11b403381d70b4e169464e86f91a0511b603385a708fe1ecc650868708d911c610c85c888db125c62143a586320c3c541416d80ce11b43d887b3074a05b423844738e7a451473e44718b52169c6448c8b191a075c352877f0eea2aa423984710c161b9c46d8849247a2f4a238c6811ab105b6033846d0f621ecc1d281d70d2a17643c3878508fe05b41d8853320d218a40f581f70b92201c2ac84710a960e54a92454b83ae1a943bf877b0b4e1dd46218c41188a2fbc54883110dd23564469867b227511c62ee81d708fe143c18e8a6b0cb2428ca0b8d0688db16941d285a708fe019c3c2878703ae1a542d48c8702da0ec461f85dd093228b4069880721461e1423f864b0a650e960eb869500ce1e1c3c1847f08e20e949428553275a07a40f8846d161111be2a981e90b9111b623f85c903ae1adc2d485a5102a324c58a8bd50b020d841b88d0c874b019c0eb85dd074a143c0eb87511a9d0e9603381d70ea20e94236846e88e311d4517880688df16a42d28c8f1926177432c8b1288db019c0eb87510f661b0a1d2c06703ae1d4434a87870f061e1423f816d076228bc40392cb072a332a0b6d58708f5019e0eb847f00ce05b41d2846f08e21a54348846d2b120ec42a58bf10a65152e0eb85a70b46169463c8c3f0a1e1ad4a7795250c162e9a236c1d708e21a541d285a308fe53bc2368bf48a5b2bec5dd8129152511c623f83a508e2152c2d1852c8a970e2c1c48387204914b6031854d251a1c942f18413100e289c3cb447188de0e940b6806703ae169c2d185a508fe25e463c85050a1e2fd41d883bd187e549403185e308e21e2c368949c88e314cc0fb88070c7e1e5a237c3a502da169c2d2846f08e20ec4ab94471874a075c23f84710d2a2fd2238c47f0b4e05b42d2846f12f20e940338c7900c611ec0fb847103ae2fd4a7f8509136a2852238c16d0b4a169c2378979074a075c23f84712b1211d434a806288e305b423785a700ce169463c81d70efe1dd423886b70d6a2f6464f8c9d110e2aba238c16d08de16942d3897900c61694237816d0b4e0e941d88c3f08fe562a237c3a503ae11fc237854f23661a5429484710a96201a238c66b1c2911be1d281d70b4614b4238846f29de2f3a296c413074a075c23f8a090a5a1a4c337452d8b46075c1d2852d08fe2824209866f8712178a296c6950aa607c4aaa94ee874b05b403381d70b4e16a42d2847f190e25cc6398a17074a324c35b871d00c647e420985e30a5a55d423d452d8b4a16a40b6897300ce31cc0eb83a519261adc2d38c8708fe285c38e806323f2104c2f185a303e611bc2a993b92af214241fc43a582da16a42d28c8f0e5a285c0338c730b4e321c0eb847f093e2894069852d0a9e14241d2452d82da019c2d285a918e6285c54d8c8f0cde25cc2d38c8703ae168c209846d0a592a6e2d285a9191e127c51280d30c9e1cb42d38c8703ae11fc587847b08261e3432c8a151aca14242c093ad162919be2d285a908fe19bc24b849f187628941d9952894471c942f184130aa9285e0b685a90b4a019c63985a7190e162c58a85891926075c2ac86a50ef61dd423f8c8f0c9e125c24f87391876289447487f103c2076c03f835f22e905b68ce816d142e160c54d4a1782da019c2d48c75092e127c6179143142d11ce2d385a906322aa21f7c12b17f9019e23f8aab0b8e0fbc55584730b4e16a42c28c89093e125c5118c390432019a23cc4791ab930c6349869527592aae55583ef87de1b842758c198d86075a524c18d233613945244b138c9e3572555c5a90b4a11cc2d38c8708fe075c1f786e109d62c4c555858d162a1d6c5ea813102822ff60eb8ce7088210e465d92cd19ad2aae2d385a50b52321c38e897309d6168c555841317fa2c542be8d0d18624a1460c834f17a930c6275928897fb1c740c190410d2a4b8c2f18063039a07b4a4f847a9627169c2d285a9190e) (ReplayFast.packedGroup 6 0x341ca92cd070a019c2d181e903d61714885866b0e4a4c8c2ab869525d6178c36886330f2d05b60eb836307aa4b340b6875b0cd505b61b181d707aa143c23f877503b607842d385ab0ef6019c03d92cd0d4a319c0b6943925e619aa1b1c47f00f6019c0eb86a50ef616ac2d381e103b61dd42d4836318ae0f5422c8c6702da50e463283a503ae4bcc2368476874b1564352923f0a0a41a458183a50a9511b60338419216218dc23c445980ce075c3ad8477216211e20b6c21716060864506855906be02940b643d58b56019c2d3847f00f6172410c957c86c711fc03d952d0d0e019c0eb877b0b5607840ed87750b520f542ec80fd06c607ac22c8b0122162bda22cc47f00f6105c03381d70d4a1dec2d581e103b61dd422c84cd2216308c61688fd1519116623f807b082e019c0eb86a50ef616ac0f081db0eea16a462f8a9906be23f462785832aca0c643258c5a87ab11fc03d952d082e019c0eb877b0b5607840ed87750b520f54349869508b22c041f7858308dd11660eb869100f611fc505845887df317c62786a507dd11660eb86910d2a1a4c2ee847f00f6105c033892d0a6607c42ab8e2325e611e21eac47f0b521dd40ed81e10b561dec0eb806700f60d8c1c580fd03d2105c39285e307aa160c2368a14882f1ec42c285c687ab11fc2d4877503b607842d5877b03ae019c03d836301fa1a942d186bb0f66171c2a083d508ee18cc3cb86d1189e317c1f7c8fd15310f5603d82170432019c2d589b1093e2c1a1b1c0fd042e07a4352813f03ca160c35d892d189e317c54c88fd160107962a987830b8d04fe2c2814681fb173c2e494390ea2160c35d407b80ce075c2d585a90b4a31642a68b0507aa03f41db807b027e2a740c5c5ab0b4a2c1431381e4827f182c2d585a70b4a31842d48c590d4a07840ed8775099a41a45fb8a9d027e1adc35a8815178631b463581f102520d8493090a111b215648fe413f8b4a16ac4b085e30b5231642d38c61099a41a45fb860b0e4a1a943bd8775027e31ac93088d111a620a44579427055e062c0c68d3b1819062e4b087250aae154c88285590b120d0c6368c0d06a61cf209fc4cd0b461b443f481f120ca18ec2ab407b80ce16ac2d385a518c225842d48c5907aa03f41db87250a9a2c140eb807b0da204fc26686b50fd22f0c0f88a9d0252155c2a989b50a262ff209fc5a90b4a16ac0338c5900f61b442a68b0503ae1a943bd81e103b61dd4629813f294631b45e18adf153904fe2d585a500ce314c07e85a918b201ec36883d5076e153458289610b4e31840eb86a50ef6168c0f081db0eea178c54e812b0282339409f8c6d219218cc634867b19cd04fe515834506c60d4c5b68c0d04c24cba03dc5a90b4a16ac0338c5903ae01ec09f81f103161afa0f2c5ab0b4a314c63585a918b21a943bf81db03ca1dd422c8305061a2fdc914907283171a543488532827f019c2d585a70b4a31844b085a918b20f5407e83b70e4a062c2ab813f001a01ec0eb89e70839062e0eb807b251104fe2d585a500ce01ec62985a718c225842d48c5907aa03f41db87250772153458281d703161a5426d85e3003a105c2aa8a9d027e4bac1f7418b83ae019c2d585a70b4a31842d48c5912c20f5407e83b70e4a01ec1ce854d0aa616843ad818a88f319bc2958d26831716ac2d2806708f231a203dc0670b56169c2d28c6112c216a462c83d501fa0edc39283b903ae13340c5807b1539062e28783930aa6058e0c590c080f716a42d285ab00ce316407e85a718c213341ea83b90a9a2c144b081db0eea11fc2018163031606340c38c0d003a00bc03d802d0a32283c2ac858918da19bc8bd41638b5216942d5806718b203f42d38c6102c62054266896107aa0edc39281d70aa6162435e41638b4a16ac03385a918b203f42d38c61099a41a45fb830d12c20f541db87250772153458281d70d4a1dec0ed81e50eea11fc0f881530aa6155c2ac850f0b12100c6368061091219bc39c88e70fc6058c0948bc2891300b4a9140fd8b4a16ac0338c270d0e0e542d280670b56309c2d48c590b4e31840eb847f099a143c80a92c920c603f48b192090fd10f562d585a500ce12241ea8c268913019c2a681d708fe12242d585a50b4e31842d48c5912c21b9c629920f17ee2c14352877f03b607943ba8a9d0a9e0c3422c8c6a8dcf0e4c631454f8b4a16ac2d48c59241e2fdc54e830d160a169c63086d100e2491c0a98c530256153c66a86fb1855153e01e813e8913019c2d585a70b4a31844b0854d160a11fc1fc854f0e4a0fec03085a918b2483c5fb860b03ae2a7437384890da2417c63544898b56169454e860b160a16a462c85a718c2168c29a924703d607dc629812b091231ac37d906516aa3352373c3112a99153e2d585a50b5231649078bf70c16169c63086d90c42491c54e8c6b2b2e314a2a6c54d0bb21b9a2a6c8870a9e16ac2d280670b4e31842a6858d18da15640c189610b5231640eb86a50ef61dd439285e30d2a4c7c8348e2320a62fdc54e866f21ba1ce460688eb1092076c3ba830d069a0de2443c5a500ce16ac2d38c610a9a16342c581d710ef177436046e78b56169403381d70b4e31842a6858d0b161b02343c067184a54949fb91ae8cdf110421c8cc08a9f019c2d585a70b4a31842a6858b073a00340eb8395259a)))) (q (q (ReplayFast.packedGroup 6 0x25f420385b799162592260c5590aea15744c68c9112f9064e0af937508fe0e240c988d9114654eca6094bf288e081c2ae8909122e4f444884193870e0e141ff860b0bc2177c2ed81930d8a1b1c47b84c112ce16dc18c890e8b6f1bac35589468983064c36288f70d8e1ddc0af87a9070e0e141ff860b26ea11fc1c584c10dd61a94887851702461564a5f889b24d6223432789770b1216544b8891d02ee226421a88de89831b1447b86c7062a251a22bce711c15064e0af87a9070e0e141ff860b0dda0e1c1c283ff0c4e24320afc387070a0ffc313860b26ea11fc1e58389071626143088193120632ec2588963130225fc0af897b0aba101c2db8db71f163f347da889f008e235422b86e482bf0e1c1c283ff26ea182c3138193120612c44bf8981130a184423f83890716466c4aa815f123e4f44639898b0b1654ec4b6889f0d4e524a0afc387070a0ffc9ba860b0c4e064c48184b112fe260465d8963130a184423f83cb07120e2c10385bf113e227446a87ed0dda1b940af8db71f163f347da804708af17bc27990ba82bf05d42bb8385070e13047c18dab08ae23940af8912898310bc8e7419391f625fc2558963018e037c4c2820f03260c6448941938f4e12ac30886ed180a236446888890fca20a447f891312ea0d144b185ab029a49bc9cc87c70246064c0b7891f042e32340e69409098123fe1c3838b24ba23dc2988951029207dca8246118d8a1b1c30848fb81be16d464584b891eb0e1c1c582ab120a240410994c1113e2354aae88fb24ba23fc66088f499ab1e2c3c18702845f17d41174cd1a23e3e9c75084f51fe5332e3808cc38f161d92660c3190fe932ee1c38389095a2c3a650c5851921327606885e1003609641b3829b222e08c41614c998f220a724c0cc9913021ea44c24c998f461e944bf4c97885a3f22649c0190bbe1e3438f8269053d32461c4838b264d24b6052892c991b161c6394c8b8ce60e1c1c480dd08f932260f881eb039931e67f68fa109e63fea63bc4f51d3531ce0c1920690bf037442f4c6da5860742635d3532086046c0a34c698d3a13825dbc34d0e22455a4b4c2cd15811c5e38b8969176d319e1a68e26906b46fc41a9484864f1c441934c658f42338a631cbb317d20d34a664c5f8eaa1d243cb43a386a60e8a62ec69909cd315e7c98fe709fe3a2a629ce9309ea3f7a2bcc579040e42b2627c7b30e0d311e30186d1259d311610c9438945f0e1c1db92f9145d310e31986350f2d30fe34a86c0987743ac96f85e298735424526813114f130de3a787550a4130be3698c2d8f5e1c1a613c6330c724542612c9cf27ea2e42606d2050ffe3032611c5c90b8e07b43c3829e983319cc6f24c0da0a60a725fec8b3224d2fde3d9916897eb13445f8c153145d2fbe38387af0d812f5635985e297a72f8424e89e4979f50347fe410184320402543ca87061a0c1c53c4bbba8de0a9ca054ba7a40a414a5aac35f0e2d2c5680d8dca9627134428e4b098f1a0a72543cba506262a1a582c28104492c0e30186d1079109561358224800b09c43168fbb000a095237ec6fd1c821bf471886fd0872386a580c5a10b3a2bde2a0851c95bf49442d04ab38a2650b230dc5dd0c352abe0fb82a0955718dc7914aa99e5210e479d44dd870e0edc0a9853309ba178a04ad33d012a0a8254dc75b0cb12a663d98a918da21c1a546c0d105412a0e0188080945f1b442994a2b8f6652da405c6dd2a15186e12e90ec875b4ca41d6422b8cfa17cc2f293c1101641443de822b061e186a22cc02108b1289e31f8547083d285e2309500942b4c84873841a941b025c232841a9417151ca2f4a098a220e5a4d8c4610732002c00692db078925e623083c492e708c415049618d8e51b2496c17506a6068a30ac30d0c2923f621584311f4923ae86a86bc91270a34a8948738a1e440a38bc96925691c562d891e08a7f15f438a41d9880e1c5c0bc91830a7e224c0ec887308b90c960ba832482b3056436e82310605236e287839c911f08540e6487f808e17d40358cf3244d032e0658ab5090a2a72065c4830195140689f850110fe227229fc5bd111e14fa469c777065123263ce9258910f17a41ee90ba8eff1764360436386a20d8a3bdc0dd0d3251fa3bac6d30e0d1ce621f843d1c391bf637e843b088e3faa37ecfaf08823e5a373c637083d1aee7a78f4907a63d12343c6230bc514ae21c852a8cdf3c4c79984f51cb919ae85984410872385a325c64b27e23f1c21a8e2c8c973f9471d84291fa518762ef86588b8b175c31445a3a3da07222a7d317045915365a5830d14c9152e2f9861c8a570e3446b843b086e38fa26dc87d005e050a23cce9f1f4a13d47f844778416083c4d1446f807e0e62236c21d2111116607292fe882f126c5b643ef893654421eac10b09ee1a2426443a5807202ea1b1c30b05621b24388836311a2512a1b1c82910664a8a0f2c56511910786368852e83b704bc106816683af1ad42f1416d8ce21e5a07ec215016a073a03dc5fb0781019e03d81d708fe0d8c0b68067082e17242e381e90f66079434a85090d75019e23f807b02da54b420b81d700ce1dec2d581e103b61dd42d4858301fa0fbc58040fd83ae0d8c03d816d0b060e74006806708fe0e942e780fd0f0a1e0c2ee8695083a1bf21d2c36303ae01ec0b68583073a) (q (ReplayFast.packedGroup 6 0x44a86460f8022183a5dac011213529ee0088a7a80c700440314b858022420a5b5c01127412d5600892969657004481b4b0f80224a02554c011252926c60089094931b0044875471380221c4a4c5c0112331261600890ec8edb00443b64983802243224c0c011217d074e00881d292ff0044854497d80224112477c01111dd25ee008904692ef004481d401d802200722f1c0110bc50d461a8921291a7210c41f882d1066234a4bad053142a3e3ca784973829a52ba4b8c01120ca19040eb496f86ca04f2295c47f0a5525863d1896092db1c7490649398f4e24e223bc21308ed01be0c3806e92d71b34a5148df8122237a4b3c3e51361019e0338d4692cb019c6a0496380ce350a4afc011224900262d3800891e71e84479421184224122342c5d90d090c2e1858b6a92bb0e346da495ba8063a5a4acd3cf2a5124e618c8938834f082c0d349578dae25aa4aac317165510261b0840892a70f5c66649518f4254f24a3c31925ad1d062ba8740928b1e9caae4943a1ce51da403c0d3100d25063d891d2927f15b490f493d8e2215a4203917291a7234c175492184324f0a48fc66d05452476275839d0cdd245e10b85910395244e5d393ee922319cc3ff490f80221ae43c594bd26f524360e18093231d09c6138881692130fa4237490789f613d479a49058d9e1822481c869118911b62fa846c920320b43e048ff9c123da40cb8e6491fb155c2a8871d0b4123ee47d835906ae2c4247dcbd106be2b7247bc49f090a266a47ac0110d6a4a52472c3d71e15237e143922091b3364c1e78d98917f0f441ee8f209143189c128483b8f1a1d9a40fc7b32ad9203636983008dd31b2418786e8900340ac6fe47f78f161d9a3f9ce431c563e4421a8e1e8f8f1c441098c668f874e4c7b28f5108563df20ecc55d0906076239ec20d28491c5e2f493430be21fda376c215016a4fea372c3170fc623540b382d90dd11b1606889728d0721d441e8485080e50d48b0464d86325212308c0230bce20ea15ac68f056916de069847c8717123c33493ec87131fc49d3438786be487c5da923c870b08140bb81a082bf1c3c3d0873c80371b4c94140198da60bf2008c15f070a006c11f8eb704923c4c1268fa3003200441c39357044a3e94140822b1d9d0e1e1c2815f00360924308415f82be0e241c386831ec10e1e0af801b07120d1412485b6856b043419082b5103e43620afc42f0033006c00c838500220934124838b1c2e3e8c7898387017a0a2c0af4387870a0e247c583871f06006c03f80f51f262c3c1e9938e87171934008822507121a0c7b08e0b051e0e2a341c011044a0e141c490d7051a0b92326c377003609246fd801b04920e2479192c3085a3cea324cf57079e3dd21e6d533079a0f647e044cb8b52169c265461d893a08448e645e195523c4a2efcb550e2d0b9692782e51f1610d470b44578b3a466c1b8437ba82a0dec7c584331c2d057e1c285da8037057c1c3838508ae041c00d85df0d0651f22efc15f070a115c00d83891f1610d470b85df1e260ddc1458f4a8bbf0e1c1c2824b020d057e0af8387070a115c08393a916ce006c69083891f1600642ef80110cba51f447e8435170a385c06080bd01de071c7a5827b06ee24f40218f130c9e4314649894088af006c1c283871f060e247c5815f1916256422a8f9308ae256c4ae84b31942257c30e864f1f49115e0af838500360e247c58407191625621bdc42b088a389200dc01b02be0044112837b128a1fcc1ac834712be47d44a9437b86f60e141c48f6108ae0e247b092c3071710b47bb437b8022089486b828d070a0e2492782e5885a111c712401b870e006c1e88385020e092c78f83771eae0e1c1c48fb521ae10bc710401b85ca0e1c1c2810702be00446d8837b005235dc12582411b2e361c1178801101a4ea4112801b21ae19246c682c71b3d0dee1c38385020e090417283871b62361c1178801101a2014025821d071236dc1c58dc1070a041c0af837b00224ea41258d97044a192400d8d8d021a0b1c3e18d9f01160a046c5401b8022089413583891b6e178400d82c5063e436412c8d8a8c93178400d89430da60bf4162825923090b962f082e300360b0c1c38385020e090412583870c920f447788f1f05ca3ae2324cd8d1b2e0b946c344c18a3a1d7c28c41939b5636dc2168dc682bf4dd40af81930556130430e86c50c9e260c25889068983057c1e58387070a0ffc155862706f60e241c584c10d8a192432686e51f063e2c7cd84311f4209041258eb71e2608742fa932d06ee41447a585d50ebe1a247d346e58bc20e1c1c4838b085a36dc7e68fb5008e42ec27584f30d7e3f52362c15f07960e1c1c283ff0556371c7e18fa5008e009403587cb20964cb41208ebe89830e1c1c283ff0bbe1974260868384960a34308cf130bb70ddc7a544c1870e0e141ff85df0cba0e24125828d051e13042dbcf2306ee3d82260c42f08ae0ddc6fd419382be1ea41c3838507fe189c305937508fe064c26094bf114222fc2db86830bb6193c4c645db870e0e141ff86270326057c305937508fe1304a5f889d0fda0e241c585db0c2225f48cd85892082255c4b78921040e14fc0f14611898252fc45088bf0f5216dc3418651127e226c44685b5191623d464e89652306255a2dbc6690b6d176e1c48fcf1922) (ReplayFast.packedGroup 6 0x309e613865c817b00e405e4d578f1e178a6a5c5e90ff93516aa386289a6f044c00e4c3f8a1230fa698cd311a6e264c098898e9a6f04ac09789ac9a6326744ee8129136534be9a982c102a233f2690c7af1a1325fc3b14d0582c6154a04fc09f0039340608b815a99fb20341808cf18bf218a2675c0430541338609083410581336608b81fc90431b444104cd783ae07e2358c6b10585332631f8420998b1c942aa4cbfa086457499d4189831232b60c2801c990f367c1e88f5698bf12848dd4c5d86364612621c2150c3d0b7e09783130f5a0d5c16f49b184ca06248e1829e93071ec48cf405988c2449a02ac05900aa07f24b8c28321a524be282948e882f121420b45ef8bde44d2495c513257522de2998153028522b61839006912f225c4568e9909f239da456c4ed09de3a0244bce7b1d4d2256102831325211946328943d16c51946328946480b7107420d863f0aa50026004805a90fb002466c48558012335a428c00912e1213e00494f69037002462147dd801231723e6c00918bd05b6004816c89b7002426d47bd80124eda3cbc00929e51e56004939c8f270024a4e408f8012023a34cc0090d311e3e00494ee8f130024a83478180124eea3b6c00927711ac600491dc8d5f0024919461f801248ea302c00913610476004811c8c0300248ef45b3801242322d8c0090c0116be004876c8b5b00244c1453b8012419222ac00920a90ace004887c844300243cb41fd801207f20fdc12b125d07e6645870283eb00240d4905483df002402d83c480db179c35788b70c3d002622a800908761e52004c00908aa0e342d985b100da0f2c9998d2f197e09346ad400988aa01b429d81fb03f207bc0fa87891a8a0fb41fb8d2f1ab64dcc2f480091a961e3c6dc84f526862134427904b0f7a0884a1d82491a0a43bc188822e8443358c22a84f30bd24d0c42a88510fba22b435840098f1201b46a283f71ab60fb4697845500c214ec1108d570b5a16c42d784bf0c0a47049a68d6319c233f401584ff26861e04345884d10aa214483d881b0fba22b437180090566225492b814b0402321c495816a8d63115427f802b02460e3429d82211aae16b42d784bf20d61ac428e8d308f0311541108d570c0a4d346b1878119f91e262d685b32179115669088971a8a1e243e687931a4201b465692ad0dfe356c2d985af266a4d746978d3708aa0924340936918dd32ce91793e0995b348444b8d5f1a8a109c69b933f0882332244bc06d0b5a16cc1f984b28f9b33ac6904795999216bc2d9842326051e062f78d0880db1e54662806d0f2a14ec0fc87890f261c0c0f18a6b26d20c041208d5a80db01b43e68d5a896b0904150406d8f2a182c3c7878119e21e54305878f0f0208846ab806d112e3402036c7950c161e3c3c084b5195a182c036878e896b0f2c1ca8d2080db058425a8d8b0046521c0364cad8f2a182c3c78781044232b46ab4781896a08846ab8605196607ec0fc81ef03ea34146a592f70f01022e0858381043a022c2a74d2b8bb21afa68cc67d04e13456287839499e308846ab850f1a41230e98388c2995b225c656453b8a761e563ca81fb047a0a82669c085043e0114669453b8a763312675c221112e355a669d0ab278132e600591fe8fa70c1c4ca453b8a761f361208cd28a771e540fd8d5b0a761e3c16b82d31b0e50ec6788d1926ce345465195131a560f3c9a188550fa608fc1828ceb0f9a32e26c3c3050f2607e411383010f121c1c5444d0985a244b23e6c02300da343c3e64ceb9a1233ac0b08cb89a7b17ec1e44d1b805e04f2518c20b1a79286650c8571146133160fd81f903de07d468247cd808a4d9a212c14d0e7910362ee865c844308846c38d36844316b42d98425086610ac11084b31a36418c66242218856348411083f126c508866c38d37085634846c38d37084a08846a285ad0b6612cc1f28d2e8443361c69b85ad0b6608849b184b307e632ca110c39f1b0e34dc21984251ab60184110943b0f1e103466285d58802418a206c02307ae011c2d685b30972037c9eb42218f1e356c1eb80471b0e34dc21984250ab2008c091838126e616b42d98d451992358c25c900d0bce037c28d934d19fa01ac110868b02121f2c3e685d5081a1eda6c3d3371b0d362e022804726cd361e2d785b32162357c2248cc88ef719cc2d9877a810f0c5c0434d69931a33026b2c3150d52193c4794d4f8f42160405281a69a8f15d4a6646d58daa054c2984d438aea15a45ec4d418da21c0a69ec14d1aa524fe0bb893e9a77202c18e4d398a1e100a496c2030b0224b202dc05b1f01188631085e29a4f1ea48aa40db81b60072425c90f1095349605893d29a4702449ac46d58a5e483c36a82c28993042c2644d179b8e3e941ed8fe49a2300d408881a90279343638e87649a0f1e9c4a2830f0d9250ca341c5690cd21a0a673c79d0c9e4872672c7910f0e1c02671c5830b9607ac3f44cdd86d6074266cc5fd0dee4194a7786410bc5335e2ff949e98770c5493692a88023004461d4bd580222f52666c01129b13306008920a8c37004430d468780221a1a0ebc01103ad1226008848894470044511472580221c9265dc0112a81058e00881628b4700442d14ca18022538a64ec011215d324e00891ec99230044a5e4c8d802252b2645c01129c131ce00891a298cf))) (q (ReplayFast.packedGroup 6 0x1c5638a86d90bc50f8e5d4831114f90cd64c9830d13a90aa61db8608854f13ac3ee8cd084df0b5c0f14255866a0dba05cd05b1aed022650c855b0abe288200fc255003e46147498e2704dd007e135951304aa46c405c90e707c608f49f7829d0536434c06c91db1d02007ca3d939f020d007e00f826b01120a6c0f681cb27de518c87383cb080650244e3812f1ad609f415440b984d609541f1801f06da0dd438f8dd1230a094411a8dd922a20a7ca3181f301aa0d0c05c8e490e0a0a9a724d0dd16fd0a9e13582a69bb301243368bd519c9374600f826b06ea095411e8e49053937368c583431b071c9c2f14ab190aa42e2154cdcd1562360c1548e7e9ad737346ec8d6b0552374273dce7b1b8d3a1e8728d769ce337646b583dd1ba12ac66ec827d1d512abe01b8fda854f2eec18a8e8684ab3c2c135951307c6007c558825506d243d4153823d0462389c86b8f6e854f09ac00f836921ea544c9028225006e23147098593097109565588f0b1d02518c135951307c6007c1b7832f04ce0cd47608255007600c401b8251155e0c741538ddd1c1e26344e38695025e11e413e8dd6854f481400f826b06de09941538e8128c63c6c4e38521281239c278dc12f0d5a3a82760cf0b07c608f41188255006e3b02558cf0b04d6544c00f836d06ea0cbc133833504aa002c0188ab104a24814557831d1c0a3c82557c60d0dae01245578302956309ac7858ab11e353c869bd8b0307fe51ec25b8b669e370f8c11e82311d813c2e00f826b01a246c47788f0b04d646c41f1801f06da099c12a80371e42094411a8231052a358c78d4f2184d6034411e82a11c9301244b5898c9b9b373413e8e489e3729ac7434f0b84d646c4068801f04d60dd4778d0d727913b06a3a8e869d331a6408e90fa9bb71d641104d6f9bb643946b74e879bf6376e13e8f3a9b7f36fc7434dd39ba2376c2168dd2854f0a941538a3a9d2f2a941868bf89cef39dc27d84fd1e3539de78a84ff1e81399627c8e5e9c3b13fc27e8fa084df3b141378dfa87c709ac00f933921ae08940078ecf1cca0f8c8c2829f03e607b470e907d03953996767826b047a372a720c855078938761b683750eae1ac4a7546d78db61b5c2f14de38936378a707c6710cda075ca024e058f5e1bcc0b68bd49beb18fc1104de3893a4dc26f0c8db0e09377637986f90441348e0168d229b9f45940834095812a0a726b6c6390bc505a609781689a9741f42904c878936278a357c12112bd09e635781b703563632136d0572995053e6438f4a803f3a4c1359513029e09b47788e9904f20934120824b044a476c7a292051bba3994005801f2656011470283d1265a20143e88d0f00d63a5c6e7427984d646c47788e9304f2399473b825084f33bc41368e9304d6544c0a7823d049248147a28e0f04f20344a27427ba64a439a13cc14f28c109b6749826d04f20ddc732427984f6053c135822500160904902932b04da00c413c8e932a26309ca3d8df51a9607dc67e8e2684f709b41358225006209e4749951304f60ddc6f1427b84d6053c613947a84db09e413d8e9304d6544c125823d049209b470e8e411d820f746bc426d84d608940058249047a092c13c826d1d26053c6f08f0b240a4e7c6b682971a953c2e135823d264a0a726f0c26b2a263a4c13d8279049608f41248de1029e51ea6f0c0df01a2352c70e8e411bc24f6c6bc4e2b9c56367a702cf5d04fa381274ccf5104fa380a6facd6f1be60f446fa46bb8d763d6c7b583cf1ea904de89581369ce330347094e0f9ce209f470783dd1c0539c67bf83dd1ea1385e2e082209bff322c38046539c72194c70b4de3a7aa37fa0a7ce93029e3c2c6f1826b1f2e093431391db1e423a647388e649f2f3c2c6f1826b236209427c8d3831e013c2e0a78de304d6092c12495131d263c2c74cce991a95197e40d87cd0cbd3e3e124824b08053e06399888e9e433ecc9e94f0b9bc60f2c7608f451bba3c2c13e8f7f05523d425bfd1910449053e6f1826b029e092c313804916fe3c8414e8e71264a3992738c2a521e12dfe135814f0c4e01246f18a8c829f09ac8d8814f1de209aca898de3079648147908b7f20a63b047384f459b4a09f46b84f35a0a6384a790c03720b13c2e70782a91c053bc61358de31b963b3e13593249b3b36747044ec184f609e46bc8e411bc20aa470e414f80fe09ac6f18a8d01a21e34024898d21a608947d9800d235a0cfc34b814e9bbb377413e8eb487c719c41f14ea7a0a60b926f1ce93047a378c73b8e649b3b03a40728d9c9d3307cc0f691db03913a5e13e80e51b49378e135823d1d26378c73bc2311c4d378e9928de29ccb39dc13d82791c01378e732826d04f2378a749c26b21a53a0615394fa9cf7058474f4e779be209f47834e71891609f47034e659be209bc7604e43a24e0ffa71fc8fd0b3138ae0b08e669c4f0a9c5434e1f8f5e1d9270dc97d03f938563d681a69b97551414e4db983e607b40e64db58f161e0c3804db1837a06c40fe47138dba206a30fc02325fd015606880b1030238a430f871300aa25ec680463399a2271a1f1c7910f0e012431983e317aa1c026c9c3d725f9352eaa282a08553352c15493da9b1b056c0fe4d8b9b3e0f747ba4d87852a17f46c342bd857a178a6c3c6291ac7322c2d64d5f8e9e1e3a6adc47d0971) (q (ReplayFast.packedGroup 6 0x4c8445941b3837e06cc0fe51cd892a2f822a2c5210a8a14728e3c637270145cea268a8ca1a3010c5464dcd830a37320ddc7250aa506be0dd81af03f940ae141829a9fb71e447ed4e73805643425b7c48316dd37de66c801c9ad7447c3304ba99c1e2a3244bcba9112e13f46b549818e8616c44c047758f661dd26e9d17503ad2006815880122e610ac6fb4dbf9ba636fc21a84471ce5196e40d87430cb5470631d8418a3670acc0a14cd9823633622a2c54509d146be31d841e9f534eb41b84eab8b0e05ca6fac7af0e0136a67558da91f512a3e5478bb902522be257bcaf70a4118ee31d8df485770aec1814cc999924e8c3c451a38a82138a8cfd2e50cb146768ce849f090a276a8cec9e5090e2f12248c4912a1e321a8cccbe109062f128c8c8770cb146363a39448a3071ae4382500592d62634802517b82264d928bac6410c7a37728acc5950a2d246637c89188f2f45643cb4fc79c5a3f1c2198fe0a2e740ac6f950038aee2bfa6d4ceab1b5213ec801516f8f5e37fa746c7af0ecd38be7b48e2f032a3a328b4c7af03f1458e5519320a2bb1ecc25c515b9c6e065474d5157a1f633423ffc7ff144e08828aac58d03a1451687390f510bd44f691a9052a2773a2c71681951ecd44d62768ff2a00b1ebc8024b1195de0d34588512d9fee3e841e78fbe88f7018c23d512b931a0a82892c78b0f1a18227d8d00f16553ea67d884fd1f51447e3a7903aa2371b5c639510f8f220c0a56cc4eb15b12466379881b03ad07ee10081fa86930d2448c508386aa420a1a4c355069105a618b816899cf15a467346e98f4e1ba2646cc9119191a162ee8684855b007c1564aaf85062aba4d8c0d5136101be390806e945f01f403b801c8a9f28bc038421d843a153a6a9c20b1aa5205e00f8816987313ac61c4043803e010a2bed2430afa2c2a214cdfb08523c8a335c66b1f4a38ec21d8fe4857b061415e50eb9f423e9c27e8e7897472e8c8755109a65e4cea877cfa51f2610f47d050b98a3a14842c584e89e633c3c72d84ff1e612b8634b90b880cb0804032479b8f360d641af8ae0a1db25f417f4f9f8aae155428185a09e5f1edc42683909ad713c46b58f9e97472e8c21b843d1e311e6e591835717c911ce3cd84729e57155c2818cc489830d9c82184c098ff0c541898aa6952f0c4c54b4ba39e5e3c3c2218f2a887f3cb463f843f1be52e7e34c853290070a044014a85973e29dc1838a84973f0c341898ba294ff2e7c183831314fd3c962168f24857b0af41a050eb9e7e3c5421c8f2aa1d33c4c6fd843b1e51439634b86c084e301142f9827098ff3cb478a4af195e24e341ab8bb095e34e34578457d8afa160463f50dd840a314286cc34d18a1435615f92a1058131463d08c50a1933d847bb842d1e9543163d09351219543063b58d0d0b310af613082bd067d3eb64bd853297533eb45d4911b112d2f0656d835f178142fe08e87dca17b1b4461650a9aa3e4f9284ac3192a71419685490648e2b1c54110506ba10641aa5c4d3d117112cee84a8b3a9f0f3e1c15f506ba0d62cd285cc69502414016645900521671d0c110409b8136106a857c0ab016200724aec95d1b55310e82f8b7686df0dd4621836ea1570d7ca0f50a9958e0d5c596509b8f1e1afa84ac35f158142363c68768a11329a41af8a3ea1070d641ab8ad4a0f7367c7ba83df1ecd38267b68e09088e3d2280ac78b2029380e21c84411c0541ae59d94ed1581419e94284e51fa94196a0f8b60a0bf15bca59505b839e07440178c9295cf0d541ae8ae687a7005c04d83d2a0af02ac058905695b31394668434986920d6c56c505986820614358833ca0af25f400e81fd02360c0a82ac01d264601ba828c1632ad5363600b932287a716cc6c643cdaa660f347c183d31f451e5e3cb94ff0bc50aa636c82a89e5b5044795843b1bf93b2626f81469bd305344a34d9997aa1d9217acf2d05ea0f7c1ed8f1685eb36441ec8d9884ff0acc08e851c84ef0bd40ad427584ee09fc13a8de884ef382413b8ec8a0931074709446d86fe11b277ac6410441381e70384351de9411e68685a0a08b17e436f4ecf80be324a6e5c6d102b52c3e58793c880931b7418e401f9d9e012400f824104d6372a767cecf00913a4e36b82fe9d0321f43814d6f8cda335a024c01f0496012213ec6d70605012600f826b049a476c0248e811d2609f2391d14f06dd09f613e8d6e8133026413444dda77a137491546218e4e1c8c310407580ea463213ece8704fa39ea6c1c7470f250d0e1a187231b0540ee40d865c80933a4c135801f01a209341209205151a513c31380489fa710ac7e95037951a40a63c887870e05409639187270d0d406e2fd94fea02b191465d4fdb8f163f6a802cc8b0dfd3f7e40d865a993b02ac64e4fdb8c8a1b5a7eac72928cd3f26972865a9f7706140fe81170685019609480649f5f1a6487d4f219e421ac27cbd50918722a927b5c78f0d793d76060803908053d6e58e942e9eab00241e34f45842a072a7a0c74d0e3a517c4624f2185f20bc41284a198ec2286278dc05b1189376e3a68dda9e1703dc07781fc9d831b5c1104ea980120f0a73fd205097139261e381069c4f371c7d283dd1ff9376698790849ba30a4c18146d5a1161b526b5c4fb112d2ea644b84ff1f5928660f681f3269d275631a87230bc5) (ReplayFast.packedGroup 6 0x13dc7f6447d87ca11f425c4a37846628da280c5710a014bde1198b2a945b305ca1b4089811228b26adc3e51ab516be09c85aea51b1fdc9464f4ba80a2412324c6491e954bce90b81b7035616ca975ccb9242d4b7e00794909423125c240849914214176364814b20b9058e0b18f02a5bb096c5d841b98f0a06e256fcadf0a394b6e1f684bca5b3136c0e452d78966090c9024489a60a1222967c053219d4afe9cd8ea8a10b42142ef52518f62451a7bcd0e7096513a628b8f7909d1462ea4d80d901ba0f0a85cc98523162ec284ed0e7096d405e2548a1d090e3152802c1ed0b95327e2b58c9e9f0f409c816805e9bab135c357419b8332066c6ea4f79a13a148215cc6d70572536c87e4ee98496401214cc84f05323e1a728ce511ef23a841668ef889af261426b8bb192be0a6a51bc295165528b650d8a370aca28b25cecb9d14da532c5d84a01a02e127c24d8a009ca3394416c82d11dd1394672882cf1ccd09fe13f90b899532a94155899c947b32a41558a3ca00b08f4802928f24a14aee2908517257304548704bbf89d605045df525984324fea5fed0e722a20a7c25b81ed28710ff65fe83fc90bf439c990885ea00b195c8028be1850a4962587cfb3161e4f4a4adc2ab17c118be4ad849b0c5d4ad61558bf2a54702bc950c0b70039421601a908526da044419d4919a5e24bd448c91909cd74214722ccbd021e04447854bab97560d2c56d4d7d9cc639ac6be93db1c894a5ea0f8bca8fbf439ca8089850fbe0a6a94ac03b047a32126f1c03b15c9283e6f18a0ea52323ec2ef833d112d4a36666897f0d454a2e2ca8cdca5034d04870810f060549b6972827d06391abe14d81f303ee1aba935c01124d307cc930c1ed0391496618e8223193308f415dcc99057549468a6829c88d3100c23483fea49f383c14e4b0f827204ec5874eb39d6636847a693db1ef5321614e898505361e443c6895f02263212923ce0f2487257c14f523ba26a050c4be811306050aee4c2829b03ee0aec4af5159a0864d848ac936ca46745ec181491992321af2917c9d905562ef2545c34706b22a2a70cd02f2116146223ec0d708f9283e70c8a0f090a4dc206dc7a70f3e1ea465440d781ae036a576c34715d948ae24d886290771e1c41d5227a212410a8e8c7870c111fde3c287f6967b2cf425b5129a2524cd26c6c4e121f63634a6b50ef8b62333278cd3811e3106e68778532835b06e40d681fca31f463c8345135801a4afa3e6c5f90f993e768e88c82813f0ed42348461013d3e364bf87669e8f484481e869f2471287e64082ab143d26ce58682ab13653b464be830298d31c746344e718332066c73842b59dde3b447ce82b51f1931e67a38c7897932f442af8bc8982f0d641a38c169e8f44d427c8f46a26b44d47d3455b8ab615c45ef4c1b868e306a862d0c5183f0d641a38c1ea4131e14877469d94da0d3453e433da65e44e419e833b0d3a5262903cd4317c947be0c18550a31f44e49979042a1df1e2c3c887149f3733641614f4789de3e6a643c8550bc52f4e6438bd28c7f18fc7114a7183c60c645384f038e4a155a5fdc1c5222511b6347846c861f0c3c18a830717f53bae21c84271e8d39be4e680a5159d39369048f029b1f363c0728df0861f078c1878ba085930b2416b82cb1c990b2673782c91dd5180630092071ebd41be4bf87649f5f00240fe81ef01ae00726cecd9d01d203ac6b84f5f8c0247ba528c35b14a12a9e553831514e53d260078fae8fa71f4c19a48e587820f0c2eb931291b341bc6fd48bf91ca22fc46c4ceb803e33aa5e0cd9717823c4a792c01f21513c6623281fc9deb28fc1868ac294a30d745284b5796ae296273bc63b21452a5e7a48f5f085a3db249ac935152e078a732c1c3231d2f061e88f1e92a325445e04e019cee395c7328e6096e326444e889cd16e226fa6c8cef526fd239678b88e51b2110de877843708723fe26fecf2506263c6265dccbb1bfa11142238f3e9bfb38042218dfca4431c7c1b6521fa4724cbca2f521da1ee4cbc04d4e4b859e0b647254f2583c60c6453b4f19862a2ada6f9cf191be6110c7924f278f16182278ccf191e7e10ac793520d806e51aa4a0c9411a25406e35b85e29e1b02dc0578c729be73c542188f0c811f023c05d4cbb9e323c542248df2973f406c2f18cbb173d482e34c84e084c7098c05d52099df6110c783520784c2178a8ffc46f1e25098e04982630c8947f67ea859ca3f7133c28e51f98eb619828f9c4cd0a524702743c0a71d0d2c0e2558b0290a3214486e50e3a1c649a25b2c76d0bc50f7e36b830087b719cc8f943d996ca0f6c6e283d91b550f6e1ef83db1f453f3e2168fcea3e7037415151efa3aa178a8f6c00f07311b7e11088550dbd477e1ff91df0805478636b82fc8c7b18f4320853aa3bf12b41e451dd895a529a8d5c0430b59437637b86f10b5a1e3c3604f2d82360d02787ccd9058932b6562880c887f10fc7968f0e990f127c6434c11867a0cfc1328cac96172c2c1a58c10a18b2ec41a68be49f5310ec7a8472b8df21e3c3954affa50a3ea24a8c35906ae2bfa46bc35f21b91ce62bd89508a57235c29587389f571a9c8624e19893e46aa588cb1106be0d2c60b47398e723eac2208e188953121425451d3991a08825e1c49b090a2f0a395c72b1bb947461a68c12a39f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec612483b1123e28b63138402923f0ec421f891f080628b43128c871b1a48a469d4d8d9f921adc5b58d6d0539321e21f891f1e220ec4201891f087e3f2435b83fb0e9e1d0c5168b6b15610d0e992865d26060d0a573c2312409247e6c782bd0eae0ec4201862512fe28b421f831d00863b0431c829c8e970d6c57343b1887e363c3a583b11e221d0c3a7843f0de636321d8cd8f0e9610fc35c83b127860c7432e932503da321c48f43b19b1e1d2c21f80431cae1ae43ad87430e9e1d7421f8e191dce09141d84d8d80860882643c2f3223d1d2e6c7874b0c4e4dec36883ff289250143d7823d15611d2e6c7843f057a1d5c3a58d8d081a0c7490786dd190d36366c782bd0e9643bc72c843f20be12ac2068d8d18f2271a877cd8f1cb210fc8ed8520a0bf0c741188e7e876310fc1d84b95a0be15ec5ca506b80b61542643c81b190d06ae0d5813c9e23103435f4ab195620a8272cc7610579395e25c9325223e0bcc1ed43b1881a0ec26c7c43f0cc1350ea0f8b7699c313c47884c59a3fa0dc258ecb1d240d24662d285a90b56316221fc28d041341ac1048ce12206246483582090cae1d0c3a78c9f2646338435f86950eb6357c33991290d2e4404142828f1b1e10fc25c8d431c0b453c0a04d8f844608fc8fb86af204e05026a1c1d11a8634c46c782ab10c5350e72f8e5708563962670cbc90d6e0a144c24c9f97aa322c0b64919841241ac3a186571c0a2f82104d06b193e30fc104891929a60a1411191910c4e23d435a92470a2a07cc0fb90df19c1327e104891920d60a1411190e70c4e4bc48c88985067a08fc5fa8e428413467c83540ed841203b25efc78523a1246648c906a9647177c7b94b1d9a8615745ef4b19993e2c745918569163142d611086090e493af698a81e291873e846e18ff71ff63a6c75e84ff118541ae15e8ee917b1415e32b91689a7b34f41fd447b812e11ea69fcb87163d2f9615b8d3e8dcf3cdc6fd84451e25051e9b79137028e1b9a5ecc6270e092f2635b87430e9e43ba2adcbc90ab62f942b28bd8a02b05049484dff8cae1d546ff462fa80618ba244d03f0911327e2bb8c9ea023414c90f4f41a0a64872764c7b124811b660c38ec8876f1b641db42a78f0a0a9a790c7851e4134be34b8d2e9e63085482b405581560152796c79120293cae3928f2a84e319f41384d838ea6360a6ccc74b1e8107d60f481f4918717cc4614cd38042334a38bc37f0e2d2f2e3d78d988ccf2b741ad92968ccb199433387fa97932f245e54e439c860942612c6250bc52db61f5805e93a7274c5cc4493984a52d44e6849316d93c2608f801c9dcf0a8404a81f321f93b7e64981ce9d8741ac7618ae69d9f04ec09c801c9c5f0b0c79682c08337066c7174ec386b641aa743c35706aa2b3a72dcad1055626aa61bc043012928b61228243080526268e783da8e27010c14e4349939a0aac5c842bd857a476c1a443b188060ffc25c846707621b7a2a2c2c30582046c87b4349857a2e742a282bd0cba08940079325145a10343898a6b063a0b0c4c4901106911c4e112800f264a55148d8840d0e2608f414e4713aa2602fc1188de721f6334499590f1154e3a1c8544545857a2e742a28a6b063a4caa2a2c2bd264a10342a2823d1309151615e8661044a003c9929513081a151487b82c520e608c417e90b50fed151615e86610cba08940079513081a30dc38985449bf3007c5984a2da58628b2675cceb093612744e74ceb939a127c5c84b9d803e506a516c2bd23b628b251ec2311bcd28b615e840d24d219742eb8010943f08c46754593a04e40b476781ce867b257c190c98d053d08ee807823b0f2231ca15ecee9057a0a1419086590c6a48e414792f125ea49ac01d833d03c64c8c0088c851942090488192af0b250cf619092f1057a0a1432c863524724bd4147926b00764c8c0088c851942090488192af067a164ea688a2d1f210cf651e8a1f06b21ab478443219dd20a14873828f057a47d4991833d0076534c6429211047e08cc6498321042e164c0e743218972283c8718eff1d863b7c773832113ad0cf60e8928b0b26440c19e49d593aa0d0215ecee929a60af4774828f050a088c53590e70972283c6fc8b9d1dce4d0480e4b9d94d63bfc0f18b9d1cb606544d682ab15c52e767618eff26da43846428edf0222089c190833b173906e67d6897b03710cf625c8a0f1e624074a1b42bd9dd20cf497892f5050a196431a918505794cb67c881e305930b244c442bd94d60af4808932ca66f0bf417d924d8f0a493299ac63923090af616182bd05814cb62ef8f00a64f0ffc20184ab07910cf619e93271dd24cb49e18a0103da4cce2ec8aa8a65b0504995cf3d1e024ca616c8e5c867b4c9c774833d278628040f6867126d50cf60a094371e7a397499484f704b20cf4799532982823c0472e8863055634c2993cee92647534c535518fa31e41ca98bc23906014c5618c8a40a627336415f4c9f8b02327a1dbc3b70a5d4c3e65f851aa60f0d6451d508fa11e4a2a981c2f1103540869d8829f1b7202ea23ac475141d356e6ad84bc947326b42bb89e29427284c24f848718dd284e51c8485142510ce7058f6108663dca69fd0210039149e363814d1a7e149a500c7b112fe490247fcdb31401066e0cd88fe975f4e2c5d752fd87ca483a97cce9b1ff6) (ReplayFast.packedGroup 6 0x2a341188ac7044e2b0c77a86cb24e620bc44487e5284605ac564806128a9150e6cd88dd15a636344d58a2b0f66451c1e586d100860884868950100e214bc0a986990a86139c2829283048a512246ec8dd1b372b1c56882ab126e26aa46ecad10c322b443d18043055626ac5468227046223745614d8d85562b426bec3131581354e567849b15a134f669e84029a97070c7354d3fa29e50fa283c507255d346617e86970bc5095e316825699c701fc3174445888a402239fc7a10e7d32fe7cc8f8908623e5264bc443192d07560ea8a8c97bf40cc79b4bbf8f0e4232222c4452a6a3e925d4d0b71fc9111622284431c7525e62fd83eb12f12e6e2c184cd19c6172c3c594fc909f0884178884e970f2d8c4e184a716c12c9e51f8acf1586532c5694b23817e539425e4203840602940cf4b21a83e2e42589c1c11cd522e6a2494aa80d701ac45c931a9117222c8ed804091171bb402081411972333c11e803b2682222a587cb191645222e0688a8d111644aa2e6c2190b992b7e5bc861916f5200e7ed83028f771eec401490f921e497c8ad490f9cce382c0cb8f728083092c02048fd88623e2a461c8c3158d23ee54a849b1525237e24b91cc91871284568488f803e2b445698ac3147e09b4567480396c6126c5b047dba12e2d823ddc495092e2e423cdc50307390a9e3c882a685df0bbc7cd47578f56354a397c4b12631147e3c688df22a10aa66c284b2819f34fc5c3872e8083033c961823d21a21eec399879b0eae033c01b823d016a02b4141880300820e643ed932f29d20cec1a087830f1a450c7af859d05524c3a020c7330a3e177c020451fa65e0d043c18521225e1672020c8f90e6613ac06f93cb1a32010400e8b150a3e0864622939b063a14842c190b11fb648ca28fc0df15be147c75984d51eb5200e11e8283016a1ccc93c80df171a218c703427f8a4236c44bd827e8fb7177c06782830eae08f406f8e068f371d5c067823d0f761e6c8688733111e1dac1419103202a1f6a3cdc7bb0eae033c11e879b21a202d4141859f22064cbc2ef87db81be2c547cb8d7c8f77033c11e90d101de3a323cdc757047a3c423abc0cf05160f1e11e90d086ff0a149f740cf819e3ba461342b99c6e3fe47fb8dc308b23efa067c757007e0ae4067823d2a2611bc1488b0f158a3ecc07f84b1095a0f948298c0306fe0f1c40185df0a36097c784879a878f2b1407f83e518060f2c1488b0f01be1dac4878d8d0a060c743c282e30606183c43188c129622f1c1e38ffd1c723fbc3ed8ffe86ff03fc1f284b1161e2b147d980df0f76200c28d88c32892155458c8e691ef63d646d08f7d06fe3832461c4b1063a4bf465f92771e562c647b948038b3a140c7958f9f17be1e2c6cd47bb81fe0f941e580df121e0c741718e0b1cce367c7ba8027078d1e6e19f878b28924d2a3abc23d21a20ae4067829105ca18e657b9320819f0ae4067828d2a26352a067c343019d0dfe01392fe843b0dfc02387ba80970dfc025821c819f08f40678f152a250f1e5cd806b0f96412c98e8eb925fe3afa067c2b9158a3ecc07f823d078e0864a7384b101f60dd41b880cd019e088c140801d22f62c4c6e688031cc644921e3c2b9047a2ea41e3459b90060dd22b8c4ad2aa50f1e15c8521047a0c747088ac5151a1e4402184c106050ae615c8343842a4fea15cd1030ae23ba4112800f00160ae433080ff26f625ac36886cf21f6166c1e38cd1020e3b1a15cc5711dd208940068343047a0c7433093ef0c724cf454682b91319166e25683ff2a8e0f222b8c23d0eae08f4868834324b20c1411e80ff22063c44148847f0b3623f45df88c312a223ec3cd8e71164236a42b88619164d23f625690531189166e1488223063a03fc881847f158a3ecc11e83050b3623f45df8c33a766177a5dfcb73177e30ca788ceef151923f625683ff1e221664829878511fa0c0c35084e5023e0b141dc860e868708f41a18757a80a2a321a1cf271f663ba418e837506da1d5caa383429e4f3c9c11e83751e9e4df45464f4f86ea3d3c0218dda9e9f1e445464f27847a3c5614093ee9b1b3bbc6c64f11a08e1662777c7870f1a1d92773c71f1dcb1ec43b24bef97de1c12765c98d1bb92eae42a83c695db2eac1ab8aec9d8f007c5ad4eafa91a1afa659ccb324590ad678a8f4d1dde0b1c15a4e8d847a40aa6ffc75b1bfd30cea0f8c329cbf18643754e1f86ae2cc236fc7430e9e1b7a6d1cf15120e397a6cdc5570f1a42d25cacb95188536264bf8e8c8a6f482429b4d85a316217a652cca5163d34666cd8d192176221c2f68f7e9a3336146d18d891b4a17cc68c4d9b9b363d42703cecb1eee367c75882711ee92cce5998fa29b373d3c6cd8eaf04e23b1a2a4d0830a912cee1ec92b316cd1d2e2218fd28a931d2c59d409b8a92026a57ac5df0915243e4878e1e8547459415183db15e9122e703848a9cc73ecc95f47f98ff203fa32dc78b0f06196a5e1cbc32331326e33095471f191fe63fc80fa96df262c5624417882e2dbc5c8472f8ad6326a33ac6750e5d39660fb812101ad395e7a98ee505a2398a708cb0105c9380e141829c84eb1ddc239427384ea09ca69dce031a7535e621c8d789b1b1d94793906e9a773ea47084c879c663a440ca8f6c98f34abc63c44d1802e13447d646d5a41e1b5248fc75b1cb1)) (q (ReplayFast.packedGroup 6 0xbc43584ad1899a160c942494b92964402553c7af218128fe3cd85031e9117be27f85ee9467050405a80b723220a42517c75d1f91260602383d12a2924be1f8846e923b007c3408b6283eb32e4026800b03ea06d42d948cd8492222a38bcdc91f4e0f747ff4579a086497486a43b98e220d4c2bc40c5a35e005c3ee40b7818a03341ef8931019a031446683b904123ce41ef8f131e760dac05b80af0bc2110c2168f371e4616343a881b1037a070c4979389141a4a7c20d841f08c21e3ca748f0f1cba3ccc48e8ec50c563c7c770868f043e1c5a1dcc3df13020ee42f0498187be24c21dcc209217a0dac8a780b5016e02bc4ab859523ce245426883b892af279c35f81d30d2a3eb21dcc01d077212f2466c36b019a1daca2d80c507be3c4c79e88cd1262070c9958e5d09fe50da466c3df016a24c2377c2c909b7392c5198e60818b0334104836b018a29ac3d784db199518761ff84610805138603184b889b7031453580cd0d662aa406a836b131a51743d790a70412285406981d31859034e38d917c818b03341ef836b018a16548f38daf01a608e44bf876909b602dc05785af21da51e400e44db86d603342ca91e707be4a2c816813b05fe2f948ac40d39e1a40b418040c5841230bc25a914f1bfa03341ef820909b61384834822301a6028405a80af21e225f42b7838f126a1bbc0308a2f0c3a05f40628db103fa3fb40da8c768ddf094420183ff224e01642348db10bb73f3c7fc40d389c241a411184db096a03341ef820901a6050c5729215047208fc97085da81a7088c82080cd07be034c66e45db8bb6392449a45db91da0b92270c223019a4abc2ed86ef09c2138c00b89568ddf163484f8c310d7d176e1b5918f20e60a0c8aa913889b70f7c1b585da896b2a9c63f831903c5034e23c8447087210b425a84f51d163a1406986ee896b3f7471a8fcd01a702bc0d881bd141a386a066c36b229e12d44c080cd096612f40698215016a2ed4039905b27a6165426d40cd819a12d44c082230102013414291f6819b453c25a8a3f13020824774865706d602d45da91a900e637b407e93d3019a2a6c6ff8d3722a6233251fc47f0c5e550c47f4981851e12d48a78a3f097a23fc1ef820906d60a148f582851dd2195c128898115a21f7c6d34ad1926a3bfc871910713b126063d7898122dd28fe25a914f042a02d43fc44b5887e01fc376843e87bf0dac1ef8a3f087e02d425a9141170a03f49ad8fb2896b0f7c51f843f016a0dac934928b25562d621efc36b096a0f7c56892cd1b7228ac35b8aa895a312d49459102896b21a41efc36b28b6440a104c36b04120f7c25a80b51dde0904557829c91b71ebc311906e896b08241b583df1dde236c93484b491b70dac10483df0ed60a449c4876b22820b921efc3df06d6236c8138209177e12d246dc22311b60f7c1b58209229e090412682910dda481425c8f34959f3b4418e43df84820dac10483df177e2b2e4b8829c958f186c2f143df8386165405b83df0c4e09044b886bf0d2a1a5c35743df87be2b34120861a87bf0dac1ef8acf15950f7e31485fd0b8a0dac8a78ac7159e33748168eaf0a2a092c1ef8a6b097a43a2563cac7159f16547574ac7849608248a784bd20c618a42fe85f91e1a29ac5d1420986d6195c563875b0e9e1d0c56582090f262b363598686959702d4126902716b12b1e563824d0dd92b1e7748ac6947f28fc1ca4ac7958e02dc1b582091596409c9998d890c512b2e1b587490eaa1db410487550cae07e43144ac786d62b1c1208285053632149344ac786d608241448ac7159318a409285fd05392b1e774905695871e146614ac18ea21d143c78b64947f418c8474a2b816e0e723fdc76b0ed234ac4bf466594f60c72264c763081e1c6c38c8686881f36d43b140c98216008c2f887b910f219943fd88cb0992103c064845c93571f5425d4973848643424b4cbb51f65251672e8ea11d3a1c1497348c3a1164a1490c488f98560e521b9c37310151e7e0bb90f88e7b211c1bc47018f12372a372c6d104422e7ca2141db896e17220b5ca3f0086076c569816b0c1b0c6c374416b82d62b3c568860d1356129c380460d911e18340b58043151a089c1188b268c1b1b94563862700fe1834380cef5026e2b540b58acf0a92351a372c6e515811ba636991a48dcb05ac567813715aa1e7c56884a122951a2e45388492479076e0b58d53063205ac56781371d8650c209bc88f0e022b4c6be816b159e1eb40ed84eb0e5a08348dd889f105a23543728ac30296251492b830b0dd2509c39e80230bce1a2c08481368dcb010c3628e5a8c2346ec44f941f0f5a08340a686c7108a4c2c3fa8973084a1b9430847019afa076c3d786b911865324566888f12d22b0c369831b0e0125a60b58acf0f5a46eca0f8425113e20b44b4920291871ebc6be816b159e1eb402186270c46230c4bf8e5b288a1e2444f8ac3105a03440a595050b59076e0ed8e5a911f05ac6a941db82d62b3c565888f118605ac5678ad10f52511444f87e302d62b3c0218a8d04622b0c77a814b03b62b02447c16b0086354c5158a8d044e08c44474a2b9afa05ac567820d15a21ea42df86270f5e01fc44f882d00860344546860d044e2b0c0a592732a0a474c56648dd829a488a2a1c6d3103d05ae72d820b0a862b340a68043126e) (q (ReplayFast.packedGroup 6 0x453431a853b233d3826307823704bd325e64b8fcb08563fa2395c72b0d85369645880059012412c00244f989f23a826c9c24d01fd312623f8681189133ce5c39497139d326e8a784b2991324448a84b6d8a92177c1a28af181a2096414f878d0309280612c90b88e7f15b43878177040a211c42087f1107a22bc0d19161086a1cfa12fc26104be446a4c0c3671dcd252e12c833b03e6252a0c2c25913620d040c28223003a21fe1198bb08ecf0fdc5b646fb8df60492090c509024108a611493c087c71b5491343c3878609241f187670b1e41ec44584bc87c70f8c3edc7af1586236c37f43e38f5e0c147749547193628041f147678f5e51243b343e38ab2007c3ed43c38f5e1bd446d86231b123ba4aa2865e81170f0c04586b72205022e1e186910d2e092411e95130116440c35a887f015a0f8c18e487fa2061ad4124823d158a3732439c0b509c325a47a2408b8786022c35a910287bf2b8400e408b811621cc6c9898119e608f49d28dcc8117440ca89828303520a2c1e1869510e6364c124823d04961ad41ef85df2ad2369475a8f7f1ee239b4766808b1ec90f7ea89828b047a32246e643c390fe0f7c1e186bd0d8238746c9898124fe13846ee49818bbe0dc47bb487f847a34ea1efce0907870f7c11e83c32206533c90289808787440c439823d007e544c12585090d723b6c4c2861b1ad2263490282810bc600548f3860907ca0f0a1efc0df10e6544c1ef8d93049208f401f8399220621a41e586b924a20c741718e9f15e20f946e38ebf1f86008c43f4af181fe0a2c5784e1d9b2608f401f951304961e2c3c68e1d07be1d1c4bf86090732440c1f294cf15e33ddc7f2922b15e1387623786bd0d82092c3c6878b047a38241f286091ba62612704c23d2a26382414189849c1321cc36085150492544c11e8e091c370a044c24e0981fe074470449238d2e248a704ce3b1b8e38247bb4e118a124a22704c0e51375364ea898259047a00fc85c4cf38a2a1b0a045c023008a17cc0454981941e3f92495c0e5045a33cc4c0437d86fa011c1e88f2e918f458c87a4879806e0a0c932422d808e17d4116427f837a024c2a092d109ce28342ee827e8f6f03ac4e741959b3e06546bb44fda5f213f42788ff28ba743ac70e84fb1ff501ae1eb804700d503162a092d3018910760118d928817114433043d58bc625fc40d876881af025c06b841c8183070c722892a812302440e3828701810e061c08fd108623fda1c0c38107aa3f4218fc31f208508a6826822887ab10b47d143819fa2109c7f1838126b637121d5c0f507e60f6a1c0cfd1086a38e401c83810a22070c722814487033f4474e84351c72418c1f28fc1259a00e43cd906307963fbc02380230702042c7ff88c70f7221e41ea840b080e1edc2e983aa918f231c83b90d71ee9381e0b080009bff03d41f981f5242d37de1ef95129bdb0a2ca03479fa492492a26ec5dd09b9015610a805488a31d6c22845678ace1e7a64bc439192d134600784d0960f1ec45834ad38f222b4a691c0f51a4537366b3926c9b970d149484da9868a4212131c263017d36863c88f20993b085464e47218e424152528ca512111366e24f8487185136365ea94aa9afb1ae4a554cc3843232962c19494960f1c7489148998d9e1c1a3bcc30713d5080e0638177080e080c3f5886f111a11743bc889888f7107c23d84188907329424d8483160d17362068661201a330c2e684169aa709344454d47850a4c9269dc0d1225533763d7916f0e86327a661d099190b018c4034a9381a22aa2301c5330a62180c1e244a7952626642538a9498ff13ac8ab4a839506094263bd0df289a1912273d2d10a82177450684e7275e0472624c0ff1405288e8508a22985f00b4a354ba388c24bb257dc6370a824efc96980170fba1d5496548cf886a3a12401c8030b0215d457d4803a00631223e6c3bd03c11a7609286290f9a4bd22d7ca8b0d390f6e86792d5009a013c6d842a383e607b40e54057a2ca0f6c02b82a28aaf1e349d693a28353476c2d781a9047a0a0c147828b1d1a439c94a861b130a0a74a1581f303da1a542ec8557084239945df86c3292a050451584b9141e233a2d7c1a9047a0a0c147828b006a3a3487392950576261414e942b0b5e07cc289902f0d6a42849d1880281a719b406945578e4a155c486855283530a0c873828f051600d465e81c3035202bc2d792af14562e8c02d83770f8516be0da81c3006a16bc6174ba3815e06d40d481c3006a4abc8d98a2b174530c6a26829c985f47a45d842c7858e0b5477c4c2d8fbe041a615c31d047a48ea401d0e1063a043c4014ba39be62e8c232805a975f14541cb4b89a29e2e224a2c25b052a1e441118c7287c73b4418180b3158907261f181e281334dfc04c81c89247143c360486b83023d1c19d4815a31648d20d5c1110355184641d915088a31144120837e88a301fc61389230ec21d243aa837f0b62309c6668b85230616542c7872d00fe0a3c1428fb321ee01fc56284ad08a2450440a8e4288a312b423f85590c8e30ac61681e3283a24ec03f83ff128a3e441c6886315e22ebc1f7889d10d611440ca93150c222902616c3e523f6449a615d19326550dfe1bf8c26970b01fc4454b65813a37da4b7c11312de4842593c18921ed2b962bd88c895ab34ec7044ad38f0a) (ReplayFast.packedGroup 6 0x9945a18d4703aa440c12a8b5b00fe24dc5bb826d16f6189c2d68bd50da2190c2b883fc84ab089c00f8a5d0086504c5bd82950b5a1bcc5f641d5a206007c86882311686010c8a8822714ba2de40ea8b5b28262dec14a82b5048637742be825516e50ad60ea804322a2434400f8a5d044e2de41188b4316b6504c5bd82951a8e09945f641d5803e2df402191511a8e43441188b4304ca089c52e8b7901a201fc49b8b7704da2dec31381d512e240c49e490ab02d507565be8a5d0d4a3774598870b18864d1204ccc9d279101560e98055056a075404c80ff00fe007c8688b7916ee2d6c11884a104ca507a04cc1d30132075449d82b500aa1a4c44586bb044e08c400f804316f229745bb8265168645447c2826d1a8e211c5bd94711146189c62f8b5a8d77034443c829a8d27074c41841d5856a431c11f81d4856b0ad435d869289a7134c540830714e51aee1828722856b0ad402a80990d761d9e4b9888a8d771aec25780d1003e43440218b7902d629741028b5b16d2089c11891511f0a341c5a188430296221441691972a0a3a045ba42b580aa1aec15a92d711150ad623f82b50d261c8e118903709691aee23f807f126e222c15a86bb0462228425a46bb97b20c3a349c01f04cb2d0c1868a5c8133015404c807f126e222c9f1847f04ca0ad600f8d4284cb2f6425a4099a1a208cc04c826501a208fc9e48c9d2316451439194508133099410a80d1005e0ad4546829b0cda026215ac21501a200bc132805504624c4c15a851f11160b246fc451f842a2ed407a92d8856b08540688231262608d401793e324020e6c1268243279a1aec1648bb884cb085402a80d10302099411982b5136200bc6929131003a336480f8c110f16147c11f93e28a3f03d444582410e064cb215ac265046608540688369056a4f249f180ab038e147c64e90af0cc23eec08e826715fe107c3498241095a222c8818e428d27222c118846f231609046f9810714fd0f7e2c384b2856b08fc132c21501a22a3414d87910f1a099415a832f1de225dc08e86a322550ad6068829b04ca2a343c68181042a0cfc66c89772b0101561a2805507be15f202acb53056a0d144d880550afb15f41aa835d17a115f65be83591661015610a80d100aa38a49e48cd912ed0ad615a835b1c3d0ad60b5835515b9074e15a834515e215f4588869303a60f7c11f834515e22c441ef823310c603448818aa90bb2090438284b50ece439c14f87911dde20ec8a487f501fe2b14a278599145215c23b3cd4717d90f7e0688a8d0536351c77741d3868a2bc42be8b110d26050406882eb1a5612d488182231552074c902829b12e20f7c03f824d279a3ef457643df9cc6034412880ff158a3ecc757876707bd074e0688aa90d2a0d14578857d16220bac4f381d3182a12d43528693047e0904415925901fe2b14585893b08fe14cc985938b181d20ae11191031a560d142be8af1015a0a0c4ab90e71c860f0445f8aec8d2723341758bdd063915f606882150dda02d44b492d8856b244c15a823f0dd9134e189830d17410ad6489823f122609040a0891310de440c11e82b50e0a0bac41588792586435c61684d31eed0ad643780d115521b34489823d2206506415a8df519ca1684978857d22a20a041418f7d1e9a111c70642b590de50640688aa90bba244c11e822322060504119826b05d6196434986970d2a16842be8d05105621e486b90a3056a3d8c7be482b81a22aa434b86930bba088c5628fb315c2166c51b882a922721bc6f88ecd12263b9c068829b1a8e2a34338878d0c360a045e585a09dcf034414d8edb90f24962489c0d10536351c7668edb1142244c8818e8d11893b6e068829b240a0a0ca274ecd951a0934124944c9be3034414d80b50dda08544b4828125b121be25a886f04620c748818f0105160a34498486f951a398c3c88df110de0c726f8c0d10536351c25a910305020a0c7838efb088e37c25eec231151a398c3c8886f844623349148ed08feb03446a392c323ee4962309c2210e3a4702017d1b3005e00d407d412d979a04b464040c9841a053436387a329822f748dc889f1136011c46a886f029a1b1c1068bdd108a1e8c92d87f5084a46e4344861300460324a2943d5a3ce18241ea4e9580860a7a27ec76b24421d8a277c4fd25f23a842778e949a0f2d0c4448d0716f51fa63f484cd27fd3b2e21f9062852b0a5443e44f989f613e2763ca670c32299236cc01713ce1afc36c842091132b7c5ad45458a8a445a3f2d273105e22243f2919507ae45b230ac20b0c29394e4c691509af73b0c77c82d91c9e35ec1ee8e529d870b341678ea09d031ecc7408a98801b003400b86aa9cc700347314eb586ca252a736c305128920de18c8e7c905719641484825847a088c500432986ce39b2175c6b315250b6e158834f02ea0804094814b06120b6c1758777065245fc41b42db85620d3c415882505b53ace3a386b31d9525168c28231128a2a3268dd2f31a3539c6140829c9cdb1c7c0c24e698502439a732c2170b2244348f492a103a1398e00b92dc9b4f54041208da68d574bdc66041fb8d5607ea0b4d23d224205a259cc14d0f5a2ce2730c31b250516c63b685b104a1239623088e49cb7177c4a585489c97218c24f89ba9c933ba48ed481b8dee1bc4311881b17aa3f7a70ec75b1536)))) (q (q (ReplayFast.packedGroup 6 0x25ec6c240ab842a433406880ab042a040c05a897719b238a411f91ac840303440d441a1a1d6174c27c8e9a80830c1400f827f040204ac02089cd064615cc2dc81dd113a1fb444181a0808301040fdc0430d890106182801f04fe0104191814b05be2ca2020c01f139a2d2400f8b91025613ac0c7804302822cd40fd8b931d0e2a34733824306ea0db4020871f1bb909fe00f8a630ae60c1400f8a650f52349c4538849165e294a0fdc7a303f508b6718867d1c6507be3a585da80f736ac6e184fb1b01000e13f89691aba0a246aa8963000608b40f78067074e14141d6807a874f258c001822d00ce0e9c1d7807b800608b44b183eb0bf6208403d43af92d235744b18003075b118456e43a7851225a46ae8963085a0f3a144c00312c628dc21584431a6a2e8c6ae4003800634b2116c22d146e435c47e422d849232c451b92c3047a09fc6ac8cef045a357213fc003146e34b44b183ab1a3d08b62f483dd0cfa1ff20fac115006a4b8400e418b87da4b3a033c5fb2611000e0018d4912c607bc34a83af031609fc0338559256e0f3c2168d5c80cf08b41d78b1100ce07d41cf8107074e1ee442682890bd20e442988cde8513019c6ac427f845a0ebc588806703ea0e7c08383a70f72213427583910bd235620c5c1ef031628da116c22d146e00b400181ef1a924ac466f422d875e019c0018a371a92258c6ac8831075a216c27584fb10ce0f3c21695511aba348c67b418b806a4ac2033c1f5073e28dc0f7827f045a1a540c58067072e0fec03f843f1b1e351c42c418b83de08b434a818b05120e5e5b583970bae17e497a863521650e5e5b58629072e178a144c27f1ab9062e13f8d5d045a28dc0f783d1051213148fc865b0cc221640f785ab0b4e169425684b11232318454e84cd22ce062a262ca3703de16ac2d385a5087e02d43de84b11232318454e84cd03150a261449324845b09fc0fa80031a3a25946a8824d195e1fbc42d8867045a0f4469995511a8e33d21e8ca370d1e4bb2116c00303ea34741268caf0fde216c43388610f9207bc6a38cf5045a554467685411a6509fe12681f512c60f4468f85ed088613ac13f800303de13145888391109a1ee43f78caf0a0a32d2262c1ef0a2614346a643d1875e10b422180031a920f3e51b8d5509ce34d21d7c1f51a3d09fe0fa8d1f07a232c20fac1ef000628dc80685091a91000e51b81ef097e000c96689631aaa21a48318cdf26b60f2c278827f1961000e68f8a3703de000c27a84ed12c6337c0608d548007000c42687b9075d000e2d385a90fd254741e784c7098a000c2e8839107960f4451b896319be32c467d803520da07d469b47e990f620741d7c7ef075e20c46588cef048e3562298c4fb1aa9140e5cd87850a0514be297924d0a611a3e3de90988c6b1d3c32c45ef879611ba2a0c5fd0c5218dc56686588a071e0c3f444cb88c2014c41543db8eb6363a1ebc4ab0b0e106a13fc27f10ba1fd46a443a7874e09fc65b43cf8d1e043426543ad879e22849a143a99416385a1cbc6350a7507be4668cc703de33fc0f7910312c607bc1d483970a0615046ae8d55086234d41d6935b19610eb64b181ef12ce34b42f883a91aba16ac46583d70f7222c483a439783de258c82783971ab207bc4b18d610b4e16a46a48689075a34b41d5c3e520c50e5e1cb851b12c607bc1d58cb0872f258c0f78dff07b613ac1cb8cb087b740340f743978a82258c0d481ef075235842d585a70b52357433e83971a921a241ed83ad1a590e5e2858397095a31522a0c96303de413c6ac43db83de258c1d483e512ce282469a8d550862357213fc5ab0b5254620f7c1ef1a3e244c2218d5483df347c51b89631ac209fc658802503de337c58583db21b617bc6a4884d0a821ee485887ef08c234b21edc3cb07a20f7469683db1ab107be6588025075235744b18b5307960f441ee8d2d1ab217ec2168d35121a118407b81ee96a7358486d93dd1a912c46012802b195507be04d81ee87b711844bc809b0966170c004427f946e258c07a827f07960f6a585c3a91aba2b762168d34950303d41ed427f875235744b18a3701ea00b46b08a8119be00ac86d842d1a9209fc69a4a81805a070c722813c84ff09fc2444a37998e23364b18913088e23321cbc50b072d233668f88cd08dd0ebe2d585a9075d23361d488cd1ab9244e1d48d5c919b244c1f283f107e634b44668d589227111c68f48cd88b232c21d4d2c3198e244c84c83a9119a347a1d4c963146e244caab83f107ca0f2c696935b0b5616a454083a70752011c65b4a8190b6219caa8932519ed28de2378d1f12d34b0c4b4842f198d28a63aa866092d334d431b89130cb9255e6a391509277468421f4913851a3ba447ecd0306ee342a466c42f1a69228683f83a690df1ecc6a0485990b2439c9764859803e02fc2d385a5171120c61e783a6905712cc50585c11c811fd642c951c8fdf16ac2d4804707a20ea23dec4ad087d1d2e3a588fd1f49176e2ed8fa08e570314172472387ee12f2385c6611ad637d235dc3811fb11a4e12693fa8afb0e047f5446b982e2eb41a68bd087fb1ef4905846b096d0ad643b872a852b194423c426d8af637aa132c4bf0a79095680683fe83ab0d9c38f87ef0ed1074e0a9898a80ab074c02a801f21a2010c5bc8a5d044e08d4118823322a2) (ReplayFast.packedGroup 6 0x16942e585a783da3a522d2c5a32286189c2c645a38f62167e3308d8f25e22a4a2c6c91f1b1d157647b8a9f090e2692265c01f0cfe1eda195c17503ce20e419543ed94f2193c53e433787da132a134c33704d113b67318c0c84cf099c1b644e189c213b45224541a8ae29aa298c5e711c5147e1838a5489f71d143a8822089f308548f490af03a204ec76f44f5a04a437a278c94714f113b6095813114dd13a66c090ff1b811386095812f15b5051601d86c1012a05120e9c16328b100be0a08215005d058e0b181d3205204920e9cd5302c717dc3c386fb024a35bc25782190f0e172c021869301de058c0598015050621fa0b1c24d0f0e04942fb8693016a1e440e9800f002e1ffc08e816305d6167a0e9c98b27f5055e562815703a5013e23184b2809b40fc027804c899b431458e855d0aea306a262c5170d3213a2260c78b0da22eaa248c61b2235103e472897908c2002c00a81570966026c2e18fae835f428c0f7404d809a06ba1e8cc97197d0f0621f903a874f09645ce42ef8d2e0bbc38f83a685df0bbc34b824901fe25c472942ef8d2e0f0417783d122ea327a1e8c6970f5e0f068118d3a874f204469d42ef85de07a40f58f0b074e0adc04a801f06820a440b5936107821d4448743c18086213a1d3c6970663351c72942ef8d2e34ec06882ee865f04a493e42f98f62460215bc75f056e1314840832f1c321a5c4c6898505f20eb215bc6970d7e1d7c3a9875d0e8e1a5c15b8789075a4b1416188c319160cbc00b8a150c890ade15b804285e31afc369831b081e2fba15bc69706ce0b14007839d0d2e0d9c16281170ebe31ac16083310ea61d743a382f10f120eb472a82f9074e0f4478582b72146201a1d3d20512ea2312178c69706ce0b1400b875f18d60b043ae86bf00c60f0446282b78d2e0b1408b80150582410c83482b706620f44785807f1a790ade34b82b70ea61d1c178878900c61d7c3ae8d7d0922435c1ca84c106ce0e9a260c6d321ae46c418d8bef048232b2248c2b70ea61d1c178878909221d7426283d10d2e0adc3a9874705e21e24031875f1afa0e9e1d388c485e31a5c96282c306ce003c11242b78d2e1afc15b875f098a386215bc697056e544c1b391ed05890ade3a984cd0e8e1a5c35f83ad0db60bc427083310ebe130484082b709da451c6c1822523b646c40058d131756288c59e862f020e24d479444ed8eba1d7c1e8844489830d9c9b084c089c31a5c35f86dd16aa0eb21d3c75f0ea61a5c1628c6b074d08ae7f18f291d763b547f2822b1c59131634b84c5058213341d682f90ea61d1c76080950c360db2266c6971319131e5278315148113161b3951289230d9c021442b89220c5451a440f8c4e1afa1e8c09507a20d9c05f43d18d2e025481a43c18ea61d1c3c48c6719910e9e00b8cc90db109fe23383c0812b09fc04a83a70eb61d748ed8c6c8007000c33a4191800606421e7c003254d038e00180e283cf000c0f343af800622a21d6c7530e8e08821d3c3a704fe434c6fb8444874f0eb46fb83a705c90eb613f90d2854f14ec84d427f816e025415385950ea21d1411e827f0d7e1bcc0b68ac684ff088c11e80950d22398c13f42a7847a3ba41534369a04e08046dc42a786d62efc14e82a10506409a13fc6970d662b3a0dfc9e7214506cea528a52815734dc8764095812a06cc05b8042812b06cc05b80ab037e06cc8d2823122261fdc1b48094815706cc05b80ab229e09fc1a28369054e0eb453594d52032007c5b882ab16410eb613f81b3016e06fc15e870506d2090404a42bd8f5e1322153c1bf03660a9c15e87af0c4e103a15eca6b054e06cc05b81bf036637dc8698cba854f09fc1b481b3016e025411a840d1432004213fc1b3016e06fc055876b0fee551c13f82bd0c4e37d213fc1bf0ed606cc05b80ab229e3624535827f1646476c0e8427f803e2e7414491db203906fe13f83a7054e06fc2ca80ab22060eb47099547081a476c93543ad806e208c9618aaf12be3bbc14f43a78b1a4e241a1d0e712e90a9e0d980b684ff06cc05b858d036602ac8a790f304fe1ebc3aa91f10972439c42f938907ca2abc153427f815606fc87981b305be09fa191d12715610b7e5ec82bc84ff02ac0df90f3229e503c2c681b315861d9413f91a50e321c6c61284b91bea439c42f93891b220f94153c01f1dae3dba0dfc59522060a9c0df8759038a0dac2ca858d0156453c25c877b0c650a9e3b081c706d20dac2ca858d240225d48818e12851333cc5c384a3094a2e420d9d14f015637dc0d9823d1cfd06ce7c7846f036608f4125824907b211bc055947b1cc630341b58e131dde380a0d9c23d03662f8499291eb186d06ce18d81b3019a08f4112800f019a1ebc02186b11c5230da104c01f19d506ce0d982090c461bd48d5427f8e3e54da0d9c7af036602aca02937b1586444c368836b0b1a165490595130c6506ce72491db06d600ec104945b03664dec61541b397f62b0a081c139198102ae05580b521a502ae6fb8343020606cc0e28595015603c428f41b3842a06cc81381cf176a4f220d9c36b06d206cc8738d4721ea23120d9c1b3193602aa081c4e1020606ce03f8342820716542c680ab042a453c3fc824d00f201cc07885a306d606cc08180170e9a1d643af8761003e010c6ed8701054e2224a4141038966)) (q (ReplayFast.packedGroup 6 0x3c4c498842d08860a0c01b8f231e6e024c94f915121ce28541ef80ba81cf023479d90631bf610d426e8f22817b02f4046860b01ce0f748ff40e797da007c5b140bd8c160ab407380bc87570f5c25c40e781ce3c8c30582ad011a3cec10e89671e26111c9068dfa81cf023479d80e7043a0f9410fc42d1e2508760468f3b0c16018478f83ff08b20eac6fd40e78c160ab405ecf29011a132c79d408d843a3ca4073808d213210a2046c0e70c16018410e93df1e52007c021891d055a100c01c80bd011a124a073c0e7051e37ea073c21d1e52039c050860b0a0601849ef8c48843b2f9c756860b00c21414789802507ba14bc2818285051e3b146fd88d9043e021421786e71e46285c78f804712a608744438523020a130c27591a31e6514be2828f130a524b0c6fd4529885e2aac32e45058c1611bc01f850304490eae79c906307560f2c1568f1f155e3b1431695130bca09ac1458f010cfa2f8c45a88bd0bd6195479e8737259a3cda281c2ad087d13764b384591e3d12762208f3a887b24bc2208f28855b01fc1e580df1e7210f40a884ad093a3cec0778251055a3c4c7218051085a02647918879253e0a7a156c67d07563c7c5f188bb10320ab221ec4dd1bf610f49618f3a887b3ce4794868100fe1ccc26e8dfb0a0602d4056828305163c0421e842710c63cdc7918a270681140e26e90d31bf5137603f88f0893b37ec0a88f3b093a13662238f12893b3ce403f8d970042037c0a883e51e764bfc78f448180aa32a222ecda3120e3382205c055286d0ea625583a8865734c41558f9683ab127463e416d954a05b41828e970632150c640416d895631542588a1d018e101423f83cb041e0cac0ea8c7502da210c423882d10ea2a9422e845b0efa0e7c907885723b22fe2195c34506562c348a790111f3907562558c55096228740639053080a11fc0ea8843108e20b443a845d0cc60a74113823124e62fe20eac4b1143a083c2558c55018e414c202847f219639f41bc8c83138e32043b98975087e317422e858503aa2f345fc88711202304a195c34506be0d2c6418f41182505b601c84ab219639f41bc8c8319021e644ba86d1191a05b42c2863b1b19079e195858f081614649e181eb2216079c01c86b90f6205e4a548481241e47cc0f7448194d60c7465d90b11be5102e9e181eb2216079ca67858f07ca1424297432ba99e163c8a78179295200e47358ccf0836240c9e181eb2216079e2c787b1007234220bcc5830a0502de51e8bd7046229e4105814d016e2b8c20589e5003e2cdc9028179230a2f141298259018e2ecc43181750656079c3b7873c88a35424346440b8d8a251402140b7846202dc06886c5128a1e44a008daf1e6246c456240b7973a05e405b43c9812a2fa205bca79041608c405b91850c362fa4129825917660d34865883f1066549c15791e082f327945738bc5018e083c8c28259176628f45eb82530462398c205809517d20d349f483c903c605e4369801917b64694821878d181a4c7a205c9e515ce2f14063820f230a09645d98a3d17ae094c1188ae310c605d41e4ca7927d205340f181e7003220e47eb43c18f5e25b2198d3c7092e120462d8c6f153e185c63842fb8aa615443c680932a52016a06dc0db0b7d05460378c2681fb02540a040cdaa2601be21f80cd25ea351c03f806f00720a3c1468fb32596275466280fd161d051e0a88b6e819b3ba4146806f019a0f0421f40cd828e0fc40668657087e351c0378331199a2f5434a93ef23262f7c02a4147819a051c17d8657087e351c03f8ac522060ffc1988ccd0d2a1a44299894285f7195c21f8d4700fe02b4059900d04aa0cc4666869109ba250a0a3c43f00de0f02066c0cd0cae10fc03f806f028e0fc417d83c19076255a17dcbc904a1051e29083312035033621f8d4700de03344348610819b10fc03f828f0cae3ecc03782fb199a0cc401d828f019a4aec0a3837a866301fc31a874308150bee32b8d470bb20bec80d8a3285f71764066934125724a32037c3c1079201bc1988451028101be17d83c9078201fc01c806f0eb64b2c2ce92f50b421414781828f1f6501be1e0833108a2440c0378afb19a20152037c33105f60f0403f87550e92351c2289103081633341e480390b3212b403785291f6638fc26c93ef128609041ff452980fe1d543a48d4708a2440c2058ccd015a02cc43f872088171db442a83fe86630f04978833085f70f0403f91f911160f041e4840b02820f041e4907d23f2169c03f8bd90072102c20695470a5241f46a38599265e1034120822521a6003c56282c505f629ac72e801f2a9d14a65148d470072102c2cc932f2a8a197c03f83ff17b211fc01c82250016003c2b882c50dba14a453594d10dde199c59845a78816440a1e4c3c10b5201fc37643c1807210fc6c783db0b1a4c9451483c10da61b445ec8095087e197431b95451b1e1d242068a2920fa12e41d88d5b228228fc71781f31c7e0e4c72c4039807210fc1e4951307610f262d185a70e0a00e421f83c90f6216342d245a9812a19822d3c039087e0f243d8875b0b4b172c99285a6879300e46c74027804e008c6b840758f621d6c2e340398b4601fc8a1894f096208643c287870802100c23892cb0cb2201c2eb866100fe03fc03a8039015a0f243cd8fac8b47168c8a1843f264a) (q (ReplayFast.packedGroup 6 0xbc0218a8d046a45448d880b11ba6222a058d1b100864544058897127f502c605880f72362085400f816b03d603441b7854923b6399c7808161032902c68d88215008203fc6ec8b5c8083010c00f847f01fe4ec43dd86271eb900be068802f00810266159860512ee03ea020c05500de052c0218a8d22a21b144ab80410122026476d80b0819321e49fd40b1803e2e540b5812b0b423a9432890c30c4e1eb47518ff50cfa153204cc04301a24f24806821501a22a3411993c9215e04749f1809900aa08d44ab82950c4e15c2048c01f00fe090c5ab8e5d025e2cb2020d1b100aa0e3c064801f172a0f2c0378043151a08cc8a880d10082085404c94512792462c2db91b501623e845b28091118d010600f83cb0f76037c0b5812b00820c3472e40c984320f2c064839b236a4fea064c043151a08d411980c9048a25cc863872f020d032602a838f00de010c5468235044e45443628957003e03244288a99166615345c1820b0fca3c5a064c0550f66086402180d110de3a64668406f80861b1400f806f294a2952037d1b1003e010c3628b4b00de2d343d58a55151a255c11e80c9012a04dc3d78b2902ba04a4597835712421ae44b6884716920e245a340c980861b1400f8b29003e010c3628b4f151a01bc5a6823d14aa082c1ac92a91086209c06482e10d4a090438240c980861b1400f806f169a2954094812f02d62d0c9f1927f08fe507c5a4406f80862a3411f80430d8a007c52a820b06322d2c06483ab1cfa210c46a806f1cbd032600f80430d8a295418c8b4b151a08cc0688b3f126e2d240648b4523ba02645a0816b091e0e5ca0f40c9803e010c3628b3f126e2d2452a820b06322d2c492892701be1b1c064847f0d024f8ca5d8c0481931e8c21280c9261613dc42243ab80861b1400f94bb003e02545a7835916510e5e1ab8b2880df1a94037433785562d2a166ca6b0051091e00f89d2843f523435e419b84924d6c955821f255a066c382850f2ab23d9c6718a0e833711bc10f92ad03364aac03f83f3048e3e442878f67162a283ca6785c90b8e359c0f587851dc60ab6a398028848f0fcc03f821f14263d9a10fc46f07e60fa491a419b843e4b2206bc1d10336035a10fd35b1ece01fc21f8039041108760f18a791bd22f5a0a2c1150d2a0512053c0a5014e05aa0fdc02903f61d543ad8a6b043a195c0fc421d805207ec53587610eb6103499285450e0a090461b41fba66a534c32e41bd89c22a3a0c5ca050556312a0aed54f1025056e18b80288233294c8dd88a71092056c04a816b138204620adca6906b222b408cc1fb14a903ae854802881d307740ae937881af007c0b5408d94ca242c52d406f911600a2025c6c329ea3a82019c2d505a63a82014c00500de46c46cb40058052023479c8f2900de365c3408033079601fc21f8f3b0bca035c756804b0a960a0c45880051d89035e037823f1b2d00ce0378d97047e00a40468f391d5a17cc019804b051e0a0c79d8ec51b4a41d2025cf291bf603a421d8f12806700a40378d9701d64b24789402980de365c126806f1b2e00a4019935b01ea24c2014c06f1b2e00c4281828f073237ec78990791e2600a4050806f1b2e00c479c84d91e760a1431b8ec50dce021419b8f1f0be208fc756804b020a035c8fb403380de365c01983cb25923c4c07584b702323ef42308f23085e062c6fd411980de365c01983cb25923c4c07584b7048e4812075cf29011a41c2019c0eb00de365c08c8f1326b600cc956839d25923ca491f85031e7611042138dfb2ad23c8a08cc0eb071a046479d843f051e37ec373843b085e3ca479184b70b86170431b92cb08c6471c232898315361d248a7858f0ec24c8485f94d10682302457c834b1e0104661c6806f1b2e191c21684430bc224c47918f37012612241eb8a8081d701bc6cb80eb0e464d6c96d84bd09723ce47898fbd0a0617a479d8931085a110c0168f231e6e11940498489121a071c0d881bd1b62063c72e8f010b6625ec4be815b1a0204640828ee10cde0b3473940eb9e5202346d988ff141e140c2f0845300de365c1f48f1f011a140c79d8f391e5201bc6cb9301116208fc3dc88911d5903a6046806f1b2e00cc07482ad073103a66fd8f2901d2023479c8681003e01bc6cb8033139e0e64794808d0a061272046c06f049a365a037c0471e2603ac79d806f08723ca2037c08d1e720904037821f05060874791929f0539087e0238f1301d63cec0468f390482087c5d3842d1e45087e021808d1e72090414e421d81d63cec023821e81d74b0c03740e7872e523435992f0808f023479c846f07ce01bc8278f29003e011c79d828f2132168c2e680bd808611d2023c08d1e7211bc1f38f1f04823ab42fa804700de413c79480eb0cfe205a037c06f1e5202f4789843b1bf502f603780bd1e76544c49d846e80df023479c892f011a3ce405e8f3b1bf63c4c073806f04823ab44958f1f0bf63c4c6fd86e7085e103c79140e7817a3cec2948dfa817b37ec0468f39087a24a2046c3df0c16039c15680bd011a3cec030821d04460f94789842d088624c47918f37012618741d580ba87bf023479d8f2907be11046fd43df81ce182c0468f3b1e5219ec15680bd051606a47808e5d01d626944f28129136e025498340e781ce023423785e081cf02f40468f3b01ce) (ReplayFast.packedGroup 6 0x130696f8d1a893b38f42238fa689230b4c09a443d8cfa0f0e00f8064870b461412d849086eb38ac7804151984e0544147893a862348240dc84d1099e35a20d3cd731af235d2058c31120b9019621e8b9106da0e141e18b8300ca1ec40584065966e069c24e835502d60f0c5c18a6506da2e5c5cc837500ca11448bc8b8a893b0f0c5c181a714ca2cdc1b68b97012a2e6491e83590d522104457895516f245e45c584938ad2057a1e1ca6504162cdc1b68b970d8e24e461d8492870b2cdc1b68b97062a00a21b6c1a714ca0c6c59b83130051069e21e8b91093a069c8a7836d070a299459b835508a21ae42c7884b07850e1618e849c86db0d1421e8b91034e453c0b587b1093a0c140218205166e0db438f8221098215642c7858516f22e2c09883850fd61fb4446884106f239f43b78b970ace1b445c144c1887a2e440d3849d063a010c3d882211bba1b3c36694ab292a07b400841a7966e069c5cc849d087a2e4418e8a650982273c0b98d4f02d5069e5cc843d1722069c2c38b8b0e1e16445bc8a650ab22cdc3569344834f2e640d389cf166e1306532849d087a2e44017831d28322d8a0d3c16b16961274532814b0ab22e6418287a1290a210c3f18b37034e039444a449d969629941868028887b299459b8313087a12742bb816a893b02542ba8b988927124c0b5443d966e425c21e93e6892702545cc443da12e02541aa42c9887a0b22211ca971dd63d942118f5088eb111473b81ee878f1fcc6df8f6f19f21aea0e1c07f27f107061ac8474836b06a405a83c6806b06a40e081b5038600d427c8073018508064828dd2806b00d40da82012365123e0ac831c88fb496c88a85ba88eb0d345d941c983920c1c18a8c0688b32f3c014435586ae0d540b54091808202421b0c361127d08ee005823a8887002c43f4203890e080a220c4991b3510f601984da87831ae41e044399d9602fa026c0730099058e258816284ff17fc13f4437841620da069c65701a505162868144867748e40c0869f067510be3d786e4885311f425e4427a2a24082207c701044110366af86de800719e400142038ad6080a1e9c09707a510261e58b3a87bf1e3c4da43d783d607dc78740a9814e274405489b8875712ac91f43a18956533a1cbc5751b79067e44f889d0fc61fb40b381dd033d0e261d08fb886df094c8bb434988c212cc04d8a0b0b8617040048e40866f425455f831514f90bd63bc89d885db27bc25089f085c3081410789ac852b0c4c527428981ce4a0a134c1f71ba1099e1558c7c83470aac6474195981a0b920b4c09510ed04de2ec86cf17dd04ae31190dc823310dc5d440fb847a4fba06dc22121be21443814087819a11ba017c02f0796007c06d808717221eec3459446810f00bc30c808681b7036c07d802f0d52007c854820b06b24c3404387770d8e18642398b8302f215a45c540fb81b600bc00f90a901b61cb43618029003e48f404388430c322b7c3f18169025e499c030888b139d00be06d872d005e2eea06dc11901b603ec2ac817281f703ec06d811924fe271c356812f071e220491e41198e5a04641e5802f003e0c4c1ac8289283d0466396801f062648f442187e3005e273446e9237170214945a440db803e05ac06d806918c9036e07d80db003e05ac4e68313081103ee396802e81b7007c0b5812906c21cb43d983751cce333c0a080db01f644bc6619147296e19846a5841b0a22122a07dc12906c20c4ca4287a1108e1fc449f89cb173628c44e440db999e32e43968375003e05ac1e580df00d246f490b80a51ae101be020801f19d601045ce801f00de0d5c1ac816b012a091a037c04100de0356182941e8193007c19b89be8163010c18e8a1f0462056436e80d5053a088432082688123007ca108a64811b0104037c01f0691010602186c500820c7402186c5011a0106058802f00de010c54682350466454436289570f5e024406480410c4e036c548951323bd010602189570d8a2a34037802f01620244064801f012a2d5c02090648193007c030824d00fe090c52c8b5716c62d8481887ab210d0246058802f012a010c54680d10d8a007c10c89371242032452c805500f21e0404840c9812a032206dc0db111502c60218a8d047a02c206dd17517a902c61e5802f012a010c546915112ae02c406d887d11b6099c6c340db80861b14046c01f011902c6017809523620f2c0218a8d046a08cc8a886c512ae007c0588ed708de0f2c45f82f5078a118443c8f6e816346c401783cb00862a3411a82330162544c08340b18f5e13042d6408d9dae00a2017c02f00861b1418e80430d8a00bc00f808d258e00a2046c02f00862a343628957003e0234126807f048629647638ed70f3e3d0a046c02f003e29a404680a100de299c3648a65008645441298a8d0466089c06886c51dae02c464e93e314be11fc939882f1052228c468896114b224dc531821301b502c6534816b14a20814a428843108e20fc41687f1106649cc17691bf14be077452b81a324e215fc2b68a6314ba2b44530408d81a2010c362801f01f64f2407f8ed7043205ac23f90ab14c500be017808d003e298c532849b0231023600f802f011a015449b8a590086255c3cf838f072a3e92046c7b324fe330ca5b816b14a20232017c043005e02c493f91b10193086406491508163))))) (q (q (q (ReplayFast.packedGroup 6 0x3e48ed90d705023f8c75d8fe51b7636b41388ed4821b3e4c01e80f904a101167f08fe5089238b201ed0d71b2638b401e83f5098100f63f38fdd07063aec01e8dbb044a224c14080451fca3b546698229021a0b8c4b78ef284ff00ec69b422b80822e7207cd513047e092401492ad01f21c1413f846f00fe140c14a8fe31fce08ac67c81a91d150a56237807f255a092401480f90e0a132c9f5427faa2624241428283227a192a12fca010bbd03e68818249047e03e412f85510051097e287951304be0a049568285047e1adc8f38bbf25920fa43048ac684bf08fc12f86b71309097e17880f9847e143c28a9513255a1ae49278249007e0a0c14081d104fe097c48780f5845e00a2078c3151541026633e8a9480f32ecc9188bda80e700a4a4184590dc6127202ac0f123ee4d6c6a3807301ea03c407c80550132027417240559a8e03d4172829500e601e407880f9013a18e402a801d0132047466842d9928a29aa14ac29505b20bc611f82492362154400242d9849a092411f9172852b03c414a86b305b10a5614a86b701e20b6655491b0852b279c9148249047e1144014427f86e20f7a092cafd055626ba08cc2591fa9036672b8ec31df20b64727407b8242092c014811904fe01ec5358125043e17147578d8323c22b0427c851880f74fbc13f812100f6092c01486f70fbe461414e829b0cda036453f81f70f2e433c204427f849600a4313918514d5046605e812100f6092c86b90d3035228cc2898118824302f4966807b049600a413f824d11f21ccca89910308de145428483e70242189c17d869709ee0c2c26e427fa59a092c01490d72a2606a413f82950aa2030426192352a7e10ac27a42958c4e188c8da861b03ad09fe125809520c6189c2a8407ba1a601ec015922480f702d486b861b00f508be06d8a41061a2b5a06dc313060e290a03dc24d0056090403386f10dee092c014862304462b343438d191aae075c95e86950d2e29fc03d8467202501ee72d814e80cf01ec015824b00521714092821f012a360c5608067121e030675e84c7062e0a52033c02b024a171410f8ac10496360c75786290bfa019c03d8029209e146414183e308a101ee015807b0c5217f412580290ad629aa03dc07b050209040158ab30a0901ee31180bd028a090412686f10dee00ac03d803b175e092c01482910c7a153406d8d19116e09fc53f8377029d01ee015807b043e0254735407b8dee03042a48b3c8057189c1258029232602f412583cb07d60fdc1f88a6b0ae20b8c2b582f100f600ac75f84471bbe0ddc86b8eb080f73f0c2238e2106ee435c7ab402b805608bc40287d110a6343c6e385ed088e0e446bb842d09d601ec27484e71b6d0bc61258a6b0ad60f2c1f583f707e215c41718e471b023a7c741822f004a17b44028853072213ac178457185c636ac7c18eb7045e20143e88d0f1cf215ae2b58d67012a4d022b5d2150aa20254870456783a204ec2c942f194d60bc44f3869708a115466b392e508a1153631186f7049618f466b454b82820dd22a4c6230de21bdc12590e70ce6036a297cc670b5914a62e2871b0a751496359898d0b5913d67b38e8b227606649668fe082430fc41f388f90e66300c80681211315115601d845488bb117472e4451a3c229aa1a8c0950b310c2e4ac90b084cf108c8588ad481af12e406b41d586ce47920cec267143505b631090de825b0f0c2a481d5033a1cb40b6812d0d8605047cb8ea0833b075464087a7154a015450e816d161a320c5e68f9706ae11441b38c1302ea06720eac16d03aa320c2978aa502da2c3418d8bcd02823e5c5fc835705b6399c1b38c1283ab2a940b68b0d00aa28746a78bcc82db2a945e6805502da30d450e8069012a320c3d0820f06b248f41898843108e20fc42087e3114620cc45788dd24ea31d463e81d519020c2c4a38bf9290207740ac8a3d055e209493d8c1283ab085c04a8c8306b205b402a87b30da21494a1c9495250e2fe425b855918f619cc0af835104421a946099025289105b655281d518fa453c27a812d19062f3491e8841115e0d642498c7b0b0e4a1ca96878302da459a27ac52303aa31f48a78c83179a48f4423883d0f662fdc94384ab18f6315449e8c13104a13d4998452380aa271a0eacbcd0a52015450e81d5012a320c02a8a1d08fe148c5fb8c810a9631d48d38bcc8a4701542918a1c8a9752a480b4529aa2e14a2246c48d275915265528313179914be0a08f971cb914a604a8c828a47126461a419d814a067208fc11f0f2910fe11a920487bf177c0cd43b187623ba403743b19dd219843d883b11f6e3ba43b383b19dd24c941ef83b121390f7e77493251d2a3ba433087b112990ec606683b080971cb402543d18f5e236c66540e7828234c472e40d7941e0f4205ec0e702a210fc02180bd0c4e054421f8fc9049602543a78e1d0c4a0f7c05f8f25100102f63138151087e3f2470e892f00ea21a47e480950872130c4979099145e02f406b4505a7de481414e829b09761e1c802450382a210fa27cd08b2086379c88444f7860a46da270ccd1096913767968fdb2089136e2c6869c845b19b4814867103ad039667480e50459136636686a289a310f41c044cfa7d6126c6fe44cb893e43c2261c3e729110ec60a883b08943128425184a5156912864d284a11345) (ReplayFast.packedGroup 6 0x19c015800701320154002806d00be1684027859d0a8e08843da80cf026614ec57b40cf813201b402f804f000a00ac4a88041013211fc8c480ab02aa1b1453f40ab86e2177c733405f80be033a036c00700da017c172802b0082017c03684ad20a60a44033809918b2168400280070d0a394a002c06700be00ac020806d01324d040558005095a414c62c8290800b019c01d8507268205042898ccf0156289c35180990056167465c84b3000a104c07783050d0e1c12077c0290282019c28981608157019c01d8507013201b402f802b000e03ba002c04100aa222c00280ab14d503be2ce845723362bd2033c05f00da001c222405f808203bc02f828700ce177419040678082017c143802b016a0dc407780f708aa001c04c805500ce16742d08c59031a3c2c0a386851f35019e020805f050e00ac05a837100ce010402a818d1faa3c2c0a388c280cf428c036800703dd017e02080b5005601b4003809900be019c084859d035d019e04c800700da00ac02080b500be03bc07b84551cce015423f8067060a092c5b98155095a388c86441558a5a200ca664067808203bc05a80f708aa399c033805f00da001c02a8f0102aa1f0c7118461095a053c49a88f50379055602f8f01000e01b4864804101ee001c02a8e2308c212b478c814f028e29fa033c05f008203bc05a80f708aa00ac036800701320584033815500aa0dd402080f701de055c164828319b24cbc4c58daf2625055e02080b50056026423f8a7714fa0fb452083b915e229b20aac59d21461f0a033c161008202d4015806d000e02640338109808202d40158c3280cf167485183771be5017e2ee804101de2aa2015c05f00560bac020402b80be00ac177804100aa0c743628231028e443a015c05f02aa00ac3d786b90e0e04ac31381d28057055402f802b02ae019caaf86be80cf010402f86b7152500ae02a8067005612b40cc402b8056017a033c04100be019c0aa804100aa017c036800704a2088c0e581570212285ca808467077a4e5c11087510a661a542f188c5050619120abc04100aa055a084c04100aa14d40848914839700148b281071269055600380550f0a1e2c2d88155039629ac36e82370c5224d46e78250846f017c01584ad02aa072c53586dd00aa06660038e4282ab0104175805f80820664182894503320c1402f8a6b0f5e35045ec806d07820264154405f83320c14036805f02aa0f44535415580da017c04a8099154e01b402f8ac3033202540a083050082001c02a84b5028e0bfc668904309ca44e40aa8d0c80bf066402f80411cda29aa02fc05f03320c145ec405f846e0664182804100be376c3668a92846f1ebc0cc830500da13220aacdaf20e6088c5f2414782aa051a0e5c00500810666014816180aa222a09ac6730d8904ce1e58349020d04260568ac4819f01b400382e480db351c0a880991ef101ae339918880bf074c67240218d8e4c32003c46f00be2e14014910307ca12b40a883cb125e015406f802108b2001c288850b00d60e047fb84491c7242c40498d1120d501ae0a8845900521c140674007800e19f42f286e31b923a8420e8fc4800f007c88184eb1b8a3a747ff83810046381c0b082d720a61f2c3e78ed910121f6409a80070212042c12b8ef7063e3fba010c055125e11bc02f8b85005205441f2802100d600a438280cf1d3a09bc7ff406b9d3e3ff46e390011f8639ec0118530804311bc02f8b850052440c27583e502a20f2c497805501be142c0998ffd1b8e40047f88fc30bce1a242f8806b00da008416a8e3b16263dda099d1030a161444497846f00be2e140148705095a033c7fb8381089238e407780f7216218fc15993ad21c1033e33e93ea80bf440c23781510266022c1c9850f0a12072c06f8055125e11bc0a883e510d20bec099808b095a11240678e3901de017c85840cf81be0154497846f02a20f94099808b10d20bec22484ad013210f433e8199019e08dc6bb80ef00bf024c31f805b1a0a07c411e805e846f015443480df125e11bc0a883e50266022c21e819905f6026433e80cf250a12b482982371da609c411e8eb8846f19f421e80df25fe008c5e3828b10c6399a0e5c0df00aa24bc237815107ca21a428782fb070210c47428db70c3e3ed20ccc21516b202d40f981ca8267544c434846f07ca0544497809900aa037c881803f09d6143c284887304a200a417d830b046e52c41e588c102c2008c70387cf0fb206647f8810b026a04cc16981971eee435c71d4199889219f471c8fef21ae042c7ba8199026508de15680cf046e08e4114430b81be015417d802910e6026435c90df16322bfc682928511de29ec2ef9255150d0bee6e18e9b1fee3fe430f8fbe82a700540a9860282c7282c04d841b25a628340fe8013002e103a04cc099043201549fd4099808203bc74680b501de086425884af00aa11bc0b1825105060a3c145950108aa041c17d87750f66437ca268a7f20b22bb404c42fb84a2540408382f081333ddc1ba80991e090bc649a802882c709040b18a8c85bf12d401442cb9f2600f402282cb0ed6144407e42cb90d20a560a883b105bd01162378f92807b00f411e93391f2621a47c9803d048201140148fe722a61c146f181e305963bca022c51121ae0112114c7251a0904364348704807b3e4c01e810d0762)) (q (ReplayFast.packedGroup 6 0x399a074c0050979038e2bf81a48083001403f80ff05160102000c001008100ae015807f80fe01aa070d1112639037e5438bfe81a3537c0cb912c819f380497d845c818f314c27984ff1d1102b605280c081330ffc011407188fe01c404c80ad11fd02ce25084a6815b11fc03880990a06082204cc039299e0e5203dc2ed094612946004071807e363c1cc406d879a0fe401140558b7a22743f6889f0fc601a4074805502ca03840c8406b80820004002806d01fe03440808ce3026a01ac8b88023092e12546008ab5163e307416d88de80db0104000800522e2008c05680b3092e1254036920521ce22cc91a881500d6017412e828712f6414407990c7163e30741a5906304824f2a036c041015a0004068800522e2008c3178219218e25dc08e8c4517d6054c1984067847e369a011c023000a0104068806d01fe040411f920500cd01b6011806d05060102036c023008200148a890e70f0e44bc033c62f0001013e12c8365030247144359260808f096458493308047008c917804f00da51ec023806704b2317417a8105140e4aa442387f1108620b44f58071055e3ad408c812506c227fa038c7df24060b9c4fe8227053607dc0384067809e01b45018047245e27d41a3806721ce31744fd89eb05ea19a41588f851086211c41688750f82008c0a582e711a6215c0ef80ce80db082c0114067809e48bc1298067004627ac4fa820b00da02640774067a8f6096c12e80df008d013e023922f28f6083c155806700f6013c129825d04b6031c06fc23106361b4c8f882fd04762a0c69781f8818f2fcc183809901be313204cc2b1060e0d1c19392a8809f48bc033807b068e0aac107804721ce31746148bf3018e0c1c158804f15fa0254626871125524a944218847253620b443a877d00460b9c42b848708bd019e1558047245e51ec12c80f718ba0ddc0334047a8f6011c04c823101c6096407b829b053a0d140f991c281c702641188047055648bc0c580e3189a03ec40591a7187903ee917818b062a011c10782ab01c63134354807b068e1c4423985591cfa20fc419947b013208c47318ae7055e410c07d90932a4e2bf4620825323de155c14e40e3808e026411882ab245e062c04a8125004624e41b98c3c8133011c155820f245e062c18a8bf3021201ec1a382b106c639f46268843107e0254071882d1066049494e87c1064a026442b82530fbe3b72084c047055648bc0c5831501ee019e08283591899011e917818b062a246ca3d8067008e0414503835902123ad408c812513fe1cfc5974109a8f6011c412818b00ce48bca3d8315008e04145038a031ace22ac1b28d65024904160718028808f062c033922f062a011c06fc09501bd019e917947b00ce018204cc2af05564f145f9891b031648bc8458357165e03dc421807b05820afc41681750f8217642ee8015022e026461e83c50a6d03ee157834b02ea49ec41c87f1125903dea3d82ab041e09643ef80f718ba2fcc07d8c41031a0464694922f21160abc62683070f420de4421882d2406078461e40fb820a0494a3d82ab02ee03ec084894a81f704140928177055651ec07d810986ce48bc626856d070e008a07dc539055651ec8b58c2904b226c4084834103e60a7c9d180fa8213472412c878d06720a7411a8600820b0aaca3d916b18520d9499893b513621c9c2108c4101f712dc220952a81ef0aac5de818b062a00a4412947a80cf007c4e18067104a27d2077ca07012a26ba033ca03060a1eac1a382310636062c0118437108620fc413883301de019c0ba89af012a281c35482dc81df082c157880b13fa1b1c51882d12619019e93d8067140d038e04a947b104a0c1406fc125009f013c01140cf890a117a04cd20521ce089c129817f05d1013e036807b009e052c95a407b8556302a036c9eb05b627d2033c09528f60bc41d88223047a11bc731861b240a02ec25b904880c3088c118838480bf0c7401440558422077c9bb404f82520d3c071404793d628144ec89f506c6281a011ca9505562662000c0050046018407f802300c20004002846f008e0f6402a824105060a2c147807b11b6013a02ac0010046018400288f90496090467e804708de18a453585fb2915013e0118005000211bc023824105060a3c145807b009e018405a8f671a2e42dc6228da91601013e002828f000211bc85240478046018414782830516000423780050e6602b405a915119121e34211834115d9008e01180051f26000423740238046011c11f828327dd011e11f837f071a0014335400180fe0004011c0051b750006002802300fe00042014023809e0a0c12093ee8003008c0008047009e4b34011828b050603ec0028471009e02d403f8b5d149a2ad453c857706ae3da2023c02300020014027807f170a2f645ae8abb14f20c54145901c804700141c6804f016a21a401e82cb1ece0a0c6d4400180aa2e140278bd9000a05441458001162a3a3c8a9947105a6078a000c04f220613ac5c2828b0796037c002807f16ba00043e787d911f20f9c1208c031316041474580471ece008c2484055800a05445c6804f05060904090404f80fe00ae07f8005800a00ac3668a93008100ae02a80050f2200ac3c28f6b111600a402080050f0a01543c8802b1ed6222c16c4005808201543768004800f17642fe9348800b) (q (ReplayFast.packedGroup 6 0x1982053c1530a46054c00f806d0762029c054829501f20e3400080cd201a00f45ae8dad034903e603683b1014e2f640c880f9007606820c8c33900d902a603683b1014e2f6403e80a9067203e663c81a08153033407c40a782a6476c036832702a619840a9801f012a05ac0469387012101b60a9866102a6025403682e701d2351405f801f004638b403294dd015101b61d880a70792054c074870b0da245940369183111d029e3d7809502a60ec4323860b1036188c17380e92a8a426405f801f06da38b46a0816b05b2029ca3482070aee0e2c0c841538a0603a41d88153069e0a3c0148dad07490d3e12681538a060f6c111834f0732054a1edc50301010e961d883a529a6095a1d2c3db057f0afc18983a487b70ec405e90290dd10f260408250860f0c1c014434f8a0603a207bc6f304960ec44b58eb3131a0a446ee84fb04b6097438e80f686471bfca2494050da20c8a138c1c10792218a0d3c2ab0211064e0d3843b1ae9041613890d7229e163c11380bf0b0a1ec44c08eef1dca1f743ca871b2146435c08291b5044e402c668834f1ca229cc104806903250d3e0778af917720d3c6044271a29e04141ed92cd04961d443a2914f04e22eac1dc4009a64e00241ff429385262aa21eacbbf07a90f6e86b83db006e25c404a8271164d0f7e07482e700463e4c2be83dd12b90e461c8823d1cc50f6e1ed8095044e4d4c1d8848f0f5e1ae437986b3201a1494554898d0bae10fc0f681f7085e153c0ed861300090266083809887b7025405f43d98f8e07e2137c401171e008a026c04d04dd0f1624c849702410e1603583851f250ef6873804100da28b4a8043b9820e008a1d3d0e7008101c614580be8003000403840b3800202ca1d2c0010fa50e4600083a4870f00049754385800228420cec00103390e0e00084da81cf0004073438180021282170c00105c1032600080c880f7000403d40a9800202a21bfc00113550dd6000915c848f0004123432b80020caa1b0c00108710ce6000858c866b00041d3433180020ff2197c0010ab90c9e00083da864b0004725432180024e5218fc0011bd906a600081a8862f000461741db8002076a186c00108ed0c2e0008cea85fb000450942fb800228e2044c00101110bd600092de85df00046ad42ed800210a2175c0010911023e000808e85d300044d942e7800223fa16ec00117a50b6e0008cbc85b3000473742638002098a16bc00113750b4600084a88597000450742c98002467215fc00106690ac60008d30855b00045dd42a9800243c2138c001207d09be00090ce84af00044f9423b8002502211bc0011b65089e0009304843700043ea40bb800202ea05fc001017d086600084ba842b000410d421180022672106c0011349082600089dc83f300044eb41ef800227a20f0c00113b1074e00089de839700044f141c38002264a0d7c001137906960008990833f00044fb4199800227e20cbc001132d064600089c4831700044cd417f800226a20bac001133105860008a2482af00044f641478002288209ac00113b5048600089e4823b00044d641098002268a07fc001133d035e0008994818700044d340b5800226da050c001131d01fe0008a3a80d7000425b4041800212e201ac00113c100ae00089a0800b035c000c06b000250640204001808200ac0508001229e01fc0028035023a3e02050c001000a070c0e384708083001403f80ff0002085405a8120800305fc000813500820c7408440418002042403f824b111600ac002815720c617541d981468003030c00081090056120c0b080a1060a010418d8cb317861e9c398404181860004241862f02c2042403f888b000a010418e8bc3145a21a419741618212092c015817502c2030c00080cb156a01ac002807f0212092c20083b31496222c0a38ab703161adc53b8d651571062e0618001019601ac002807f0212092c20083b3190a44148734147821200140a3416180fe042444586a50496030c1828001000a05fc0b0818b0936125447d8a4d08020ecc8ee82070aee2ab43d6847d028e2aea0c5c18b02c2042403f824b000a01ac20083b3032215dc0b0806b23ba06640c580010936065c64a419980d6062c0b0810900fe092c0028401076606442bb81971672078a0cbc17f00fe042444583050d722db484b419182c205fc03f810911160004002849b164a051e0eb86f30df21ad40a3418b82c201fc084888b0d4a092c1828001000a064424d8495004610048ee839f03162c5a0c8c7a5041a058403f810911161a9401580a1060a15dc2dd847d033e04a40c891dd00d50646000849b17ad058606180010196120c01580a11786058470a418b8f4a149a0bfc109049600ac0bad00d02ad05965b383fb00450486000807f000a04820b0c0c3000215dc241415780fe00140aac40302a70f6401141519d3e38ec0cb8ff8823b042403f8005170a092c69c86c2821301ac08e80c3021200a208ec07f000a0474a898a2c828f18ec6424125862629c2090c8f90e66007c9cd8416823b00ac14180290186439c0008bc30626032a084c4cf0001030e10c807f000a030a082c07f25a903460689502810300c403f808100a60934011810501f20f32082c07f047e4892080c19b0c9103ee9ad80f881ef107c46240f380a601fc90b40218d4e0082077c141037a) (ReplayFast.packedGroup 6 0xa0c01b828b051e0254777822724850536096828321ce0b42033d103051e0a2c3b582830352055c0a6802305160a0c1b490e7053601ac0334157a2060a3c145876b050600dc0d48627029a0da42138e8d19c905366e58074805f091c048802f0455032e18687ad227e227c3f1814d019616bca66414d82ce052c0a6817b0556055a044c5590112060c0dd4137801e22e2095c78f2136014c360412586d6014a080c013002e025c13b81fc81fb0d340fc40f79bae233c74f40f5863a0b3203ec00f00f903c609280f114e102b605682a881df024c05d40d19c7638942188e36819f003c38240b38c462262043c305153101f60548053295632448c640598126285202ac037017500e62f7805300b2435c01c83b1079603a4335403980b20ec401c800f0f5e2c1c03e94cf27861efc2c781eb22261d8c37f871b00aa24bc262407d87960e5404a814100a6003c03e90d7093238b462b80a5148d01f61e5809502820ec40078b070f5e12040d08cd1020a170c19886d10e55016601c83cb012a014c00787af0022335438187630da601642c780b301d203d4052831f1c59016600787af0e061b340088cd50ec640a46a083cb012a050401c83950932120400787af19a231fc62b92e92416061ca1480e880ab1ebc5cf403980720aac1e1403980a6016402a8069079602540688039042a064431782190252033c542807d028200ec01e8387027a06ac1c68d9517ea3aa412583cc80fb39741248d7e807300441e5800f00fa54c48c58039071a110403580a5299e021a01cc3cb00710346734805280fb003c583807c80b3004402c407d8c4634842c7806b072a09344ba895c80b3025400f816b00aa0164029836700d20d140078b0700f9033e00787af0da62d4203ec2ab15c62c6c579807d15d61b4c730407d8c2a486c9094059812a0aac58f4055812a082c0298345001e16d425180010f5a0aaca0f830506260af42ac805515c5014e007805307621f6a029c00f00220f42016c3470915003e35c8053005a003c02c8bbf0255016601686b30de2033a016c6b9220601f411280530f5e00b40078bbf0ed2437c11e8acb01ed00b603e8b0521ae1d1c3ae802d00a61acc02c80cf931a0eb202cc7910da2322c379864504a214ac02c809880fb00dc01f8053001e1112016c1cb0d724aac3d7807d005a377438e86f30022014c23a407d8d7204aa016c0110d661ae45f78c8b21be025403e802d04c501f635c807d0736033a03ec6b900fa014c00886b3026e0e744629105047e2612067c6b30d722fbc36990bd21be014c0c980950346050417a80cf14fe034411740538d66263435c91030ebe1ae43a2853b0f5e014c6ee82210d9e1b4464580ef020208cc04a80fd0a9623b4069809082031d146ee853b04a203be3a287af0442322c368878900a6040407e86b9012a1d7c0cd87450eb601f4077819b0082098c24585850b860f4c20d40ef8956166413184130915014e08080fd0e8a1d7c35c80950f5e34540358c67044214ec36880ef03f619240298b7283471ebc42a93cd188e14ba080c0fd0eb61d7c0c986b9012a040431381411cce2c5461c410181fa1d143af86b9012a1ebc0e582210a7603bc83d8c47020103f6359898d0d721d143d782210da21d7c1308c8b0f121acc2a286431492523c0d180fd047237740c9809504f608bc1ad81b284f7440c337426181fa1d1429d875b0d720254431832b118103f635c80fc84731d143d78ddd0f121d7c04a8355068e0d5c0d1830715d107ee1e58bab0c91064e35c819303961ebc6ee878909a600a20e5c6b31319068e3c4822120b2098464541938d72102c38f87470d7202540c9814100e9064e1a3835715dd019e1e580668323256c0e5404b89d6012a0b0c31b0a85054e0da82da802b0054221408b8762022a012c02506f9046e0d1816081f3126c1cb40d9807e3782066c6fd1f260f740c940bd9af6362c06c40a786360182043ce2d236a3e4a03ac32b1ccd01b615480e68023000400783b100da004412092830d9a1b3c6b6898480db02a46a38ac9002302a40408010807301ac1e640118152004414287df004602640438b8e802309ec1d880a90002198403580cc801f02a400780110e9e1d6c2d28000801f11bc0088657076202f466e800100ea01ac007875b0e9e172c0f58e93007229ac7de802280731d0c3a784670e2a1032008d19f0002167c947914d17f9003e00083b10072046c0538775001e359c036846f0022410c162935f19a203e2008c00f0cc20a3497a865900da39d40f9801080db4bc4007c3b10072046c0538775229e4d0400786970d4211bc342806c801f1ec41d880390102046c0538153044a07ec00785cb03d636841d8940082a70ec46668153058a1c7c2d841538db6003c00b823918e5046e08d815305860b040078015044a4d5c1428b2682a7177432e83b10d361a5c941869f0236422c01c828d08de3b24014830f1bc6334208dd2f102a60a3416182c1023639d432c415399b62dfa07cd17b05bd03360fd953e815300e400040a78762029c3698288814f0ec43148cf10b8a17f418081eb0cb20e0c8f1406d828213840144001815202540a980bf0002029c03683390cba18dc1bd400181520254053806d02a6000484c80cd06c20ce47e340a7814e01b40a983b117b21ae433040a982a6)))) (q (q (ReplayFast.packedGroup 6 0x23e2cd818906e101ce8d8824900e602260308a6a80e708fc1248019150e0aac15f404f8152013c0448249049a03ec22c8073062e1342044c04f0492093438282ac809f09245ec804780c203d2016ca87093e0afa005c095042e004402a8047005a002c027927f0f6652540449287038e019c07b400b848e085c04780890b22424473291e90f0e002c355408f848e399c1bb83471cba209406c402d808e004404a808f038a00b2047c173009f0cdc02f402d812a015412385910b0e4b04033804f01b2440c0164047812a015400882470462398c30d804701b200dc2c88c0d068e0224047803b0dae48ea047ce67038e03da044c089055605fc097814681132af4097812c80ab055c5f440379cc644643c28787201e0a74150826904fe36e414382a28013023c04a8037259a0bac0048154806f1d6c3af8751001200dc02a8589012a0224488812a8113105404e936f059609cc1488e2d02d60224643408f80aa162400787510ebe025401b80090e8a1d6c12582a7011e244420a809d059609cc14891851dae0572047c0931221022688184471f250156990875f0eb6003c04489e70b2a023c02a8290811f003c04489e70b2a143c289803700121d7c3ad80bf003e05ac1858e2d1f26111c6434089806e00243a2875106a21adc80d885508f5019e990834280ab024c02a40378b0a163c00781bf0b0a00243a8875f0eb64c842e781ed05224c8474a4009806e00240204037812a00dc3af875b08ca019c1488e94806f00dc077406780261d443af93210b1204aa02ac0550521004e231801325a500263a8875f0b1e170c977812a800b054c00280090281004e2c280408013144c28a83b10a561454004850d0a2600141d888c508c20ec4462803b199e04f4088805a8013144c28a80050112090c66783b1181a2312002c0670a1a145404a824b049208f4002927f042e44cc18e8dcd20d207c40048f5501310016033813b047a092409c85130a2a06d404a824b0762023c009800507be0ed47c783b31926027c5828dd3205a3732009c08f23b6019c11e850d0a2614540da83b1015e1be437986b5063618ec2f180131d9e0eec1df82190a55004e009809d012e0a440db8279076e1f341bf852a815f476c04a86bd25ca1c34731841e811f019c12480898a2a092c04c4067812a1b0c37992e1024600ec18d92b1116e019c1a281c504f205cc0378365011203741654089861a1b0c18d83050112037ca0f811b194e30749528c00811303540c881a727e61d5a033c03b0286043c95880950d861bcc45b831b0df21dfc97081b50246092c35283b1060a019c047823d052209240959205052e306415981ad013207fc10b8229071a022c1658089025a102c60b92528113022405790c50ab6032a057ca8b183e1eb40658501084a4d1a044cf7320c20222047c0950d86010c0378eab0569019e04a86c30de6378c37c9135036a0ec44348aa3235e0b9202cd4a50a3d00be0178022803b005404a8227002a019c141803724862d548a4401580b200740478067050600dc8738015015e089c5d8833d2486090435a9404815f019c01b828b051e02bc93f92a3192601040a6826680b30a0c01b80591932018202cc31d01760074047828b051e031c0b3864f28e601620b3ca6b1e0d031e00e808f00ce00dc145828f14d6031a05dc01d011e019c01b828b051e02ec18e81c9018f3bf4726858b01dd02ee063823d0175031e00e808f05160a3c0e4805980b23bf205dc01d011e0a2c147831d0176072477e40bb8126303200ec0bb015e019c1418037051606a406390e7002a399400e8c93218a0b2c0a684cd02ce07041ac834d055607e20b3c0d906ee0d1c6318157855607ba0a6c58b09aa41aa06cc19905563082063c0bb05060a2c0c08156817700dc14580bb1362177a047c0fb00ce0a0c01b828b0352023c28480c721ce0b2c02080d90d6a0cf44c28bf1048208d44a1826e81b3359c4a58dd5047a08c45ae8a6b0b5e3bfa063c28b00ce023c9668283006e06a400a8c231cca418c1f88391084e018470780f4811f019c141808f0496090403089850c360a742ec878719ae03d2047c28300ce00dc04784d7047a08c438280f4811f0a0c03380370352023c6ea823d0462031c28d408f80ce06a428d8283002a0a2c07d8067006e418c047840101b20a0c8738067006e186c14e942b0622379206cc23d0462031e06c80f4811f439c020823b0b82170c11380bb011e2ec44d882f70531019e14180370352019c0638a2b012a43940b486c10d86322c34a814d0d5e08fc1208c4f07790536360869521ca08f435740c780ce0a0c01b828b035202ec113814d02ce014c0638bb082cf439498885de829b0a2c0d4807480cf0a0c01b828b0352019c0a681670656399c055801504be20940c482411b6a0d020a6c1a9051e0a2c14180671dde014c14e80c7865608f41188a6b1cb9019e0b3806703620534141828b0352439c00a8c5d02ae4a8c063837500d62f64313824906460952063c559220602547c98bf70b2e05ec063838f09be008c4c28627047e0ef20bdc19d08d6134ca664167850600dc0b382bb01e9059e11e82310599055e19d804723aa08d42f1414d82ae0a2c1478167029a0a0c0d490e708fe0b2c1648bf705fa0ccc197416788fe00dc88180bb01de26c4192842282af) (q (ReplayFast.packedGroup 6 0x661188036802f004c0e1820b03c600240f782090d8653d479e882503f21c441a684728027018c00982a900c600640f7805b023a020400b401980260c1401680630412012400082a90f5e0f0411680670166034c6b1401780c607bc00c8191023a081c0fc871106a603e2009c0630032004c0c8801703de42ac038811c802f018c0248019002606440008095002e04740fc834b05f65332040c0630032004c0c890ab066a0c148c282be80e301c402dc06300b602040fc405b8092000402d408180c606440248213024a07bc00c834d00eb1c4407c407183c6018c02480190026064400081c328620d1404a804d03de096407e406d80620942024c019003e0122016c019003e00b4024c2ab035d00b601680010092016e1b2805e809300b404a804903c6064403183d903dd0126016812500c607bc02481910032004c1099511113a22bc02d834506ca23240fc405b80c600b409281ef0092064400c80130426544444e88af0002013412c81f9069a2322016c019005a0aac08e40498ade0642016c191040e006400985732a22229c4248001005a42ac80382ab0456012402a402d860a016c0f18019005a1ebc007870305561b4c15f402d803213ac155818f02820c1415882bf005a02aa02fc2590099016e0c882070032004c2b99511114e2124000805f00da016c73e406d8dc20aa4031c2ab0031017e0c8801900aa1a9c1af874080b70aac1158049802e0d2c0fc401985ba006200bc367002d00b619a91848033064400f80650002006c00c941e80370c1405b8a8680330d141388017866a0132009c49f0026078c23f801704120b74004955917ee07bc2ac858306420b5c01a82c90c9e1c3c628802d0ce6183200bc01703de002416e401789d6004c0f18017015211fc16e8bf7056205043278e9e802f0f140f04013893e0b7400481ef08fe0044327800903de1b840e182a90026047491f82090d8653d48004013801207bc2c085631ff2235c104870f0b0600d2004c097002e170c69f80170f62002404f801b0026003c3af87450f260124733401380b6027c00d8e5d0026005c0048097125e004400c87b119a21c0c0628dbf002e00442c28019229e02fc11389810a82138a02dc013013e005c0048097125e00442c285c300321ec48a7878b0f220a9c66890bf0fba28341138dbe8027004c00dc24b0011004e04f80191cba12d4269800f0035002600c8009072a0064004914f00b606f400b80110026041402f8097002e00c4099405b802e025c00880090026041402d8dbf0692537c01140138012004c72e80cf0032453c03682ab27d5004e0678019229e3e5c04581bd0c3200a425a80ad071e3e8c8da8e38801300648a78009019e004c03a8049a29e006402481e3011639741ab80c08093453c00c806d012e12ac00b8585013e397406080f104060c5418c8a748027005c004858500321d7c067801122060c7c03383c6801302040088019229e004c00480930022018a009c08100e2025c25580170b0a170c86b805f00260ea404d841b00920402040c019220501c600b805321ae025c00c85850f62170c2558163229e004419580f680c70cac6df40318062020202fc01105c9002600b80970012004c56183a8802f005c00c87b100a600443fd404d803a0a4200bc011009a005c121801900be091403190d7072a02bc04b406380c6017e03e804d2882005e00b800f29561c6c38c8687026d005e8a7804d012e017c03887b10956006472a8e05063a172c0f481eb0106444c3b1937d160e0c0c38f8719023e30942778d99248a0f9400b815105d1020e72a82b704f9017e04b920500d5013600c9103009a003c15e404d809a00a400c87b10106017c04e84b480bf00a402f8de714d5020e014805f056e4cdc535405f810608d402f4083809a020c72e809f8032453c195408b930e078a041c231001e29aa031c06b012d017e3d88d0880b700641ca404d9c0a00662c7809f001e00641828a6b009a0adc1189336809b027c007801914d60c149e181eb0022163c17c91e7262e25fa00cc019278607a404f801103ce0e842c7914f009a016c971805f044e435c4a0405f8022163c222405b8a320b6c6678f1a809b027c007801900521ec42c7831d04964f0c0f4801107421adc04b83e50a1204fc02690d704620f52026c50907ca0fcc28a824b0022022c00bc01708920ae200bce391c6e35dc71a8dd71c4217942188bc70216389402d91c10832020c00b8ad305e618ac6f7846d1bbd006605d8029013e163c05c805f0022075484087b10b9607ac05d86b7012e01ac031800f229e29ac0568935003241cc74982ff22ca14a48f38107009a540a05cc0bb013e003c2c78097229e418c96482f1002224bc03580b908c200a405680d0817302e40568028817711bc124805f003a163c1d8824b012e01ac057c8c508c20ee202fc01f013e003c04b806b21522b9c02f409f8b1e1ec4008914f09fa00442c7876b26fa4f0c0f68ca2813b1d8c6348896812f533c881914f002219ac049c01d017d01de990864a80e7167c2558fe8809f08c42764031849200a48d8824900e6022402782492362093403b823f0d2e007407d80310152033c86f90e501260a4404b81852589025e406860f022e4d7c78e4093a3620a0411f824d049230c200cc01923c24cdc2a8858f13cd) (ReplayFast.packedGroup 6 0x546c22580850c62229440787c50822114c2378384804b005c084802502f200d40168196806b005c084802502f20844281820d0c9e008400980a10232000c15881410daa1ab4748804b07d6021c47940258a060834327801702121cb400980250b06084401681970232000c158814109ca1ab4750892308f100b600980a106a608441068ae511d21fc42c082b12239009607f801301421604106864f0042005c084879d0e5a01cc0c58669004a084401681970e220d4c57283a311c2094c1d786c70d96030c62e80d6805b09648334025841a005c084864f0e5a004c05085810a060d7c7be80250186189ca4a8e0f03da461c1b84025802602841068d650005008600980a1041a0cbc3278581003319cc06e820d0f3a004c05090e7230e094c1d18196802f083424d8013014242ac00b82a88027083400180130212006404a817f00360c341ac93b500ea065a00cc025041a193c0098109041a126c00981090056157c38780130212000c18683592159005e05382be802700240bf800306b20244010802b0032084400b80130aca1ab40cb815f11c220cc909909301ae0abc0ac4019801205fc001859124fe030c84887832662065c1b1801901ad00860488021042200b43c190908043161c004817f00061ab40b98020805b475c9da8197001205fc001927f01860d8c02780d6804b02540bf4021841a13ac39686c30b0e00441364013841a193c00986ad0005004e07f80210f66005c0cb8711002608343ce873b11d220f40f292870055008600b81970e22004c106879d01861a9c363873b11ce238446a83af006a19a412b8ae70315005e00b801b803e069200bc36504b20044026401386b2000e00182ab005a008400b8003041e004c004894917d22b8c1af801b1086211c44287f10fae21d443680a50b024a64051892d01c6077c0b7817702e22ecc0968bdb0e52160c0bc85530aaa2f5c25f840524de078caac94a108fe2f14076845b089a113c2f680248037004c0048be900422b8c1af87a1005a000c107843706f2078c00d8a86805b00b453c40358d8e1f82010c00300420aac53c4021806e004c00b803509562fdc0f183ab2952000c107909504560aac2058bd722d6070401040378026002402a40358026002c0248003055600dc3d08003041e004c02d81e327d20de442088af108e20f44218885054a019401a8bb3127a2f6c39c8587025a004c53c909102f21e0c2468bd680b71e8401b8013002e000c10787b3250e05cc2ac8049005a2f6c152840700ca05845438379108e20f403c803586ca00d2024c00305562f1201bc013001608ac1a68003068a00d41558bb2806b005c01a882502da4cc201ac0030556004c01a91c9212100d600981e327d20024361812d29ea209479e402d8556000a00bc0030556000c011801703c629e40348035005a016c10e402d94f2000c03493e9002600245f4802d15c6085c02d84f1086e052442188410fc621944579267024600dc35286a7025a16449498521247e0e7c1c6847f07c100de009800917d2000c1078049006e04b40bc849317b5016e009800917d20d740e0916b00c9012613a930c806f004c004857b17d100d6011801703c629e4001806927d2004c0048be90f42083c5e2877107862f5c0168ae3006a04b4a7a80b1174a02dc0ac8825055e15e45d981c10fbe1c44278843704a60774196883e806b085c2c881da805b29e49f4801300122fa42b1835f290a04b4278884702f2052c41e8bdb174a498c29e401b863602da00bc01b14f2008c001806900520f0c009800917d21e8418d8825174a0704a7c4003802e004c0018121001207bc008864f006e047416b8581009200b401a8ca50b0655c415f8f3e806f004c00481ef000649fc104857b002208ac7558035006e01260098121001207bc32781c304161c3c6738c5111d20afc3418ae7026900b60098003002e0024195814101ce02ac15f833518b9005e1828013001207bc00b811d290a210445782d7045604842c088c9104a07e200bc013000649fc10483050026070c1058121001207bc2bd864f045620940fc871121b1000e0e1801703c60484009800903de1e7400882a9005a012408e82d70afe19342b68209108620fc01a88d502f2074c363954924b6000c7bb4049805a004c00b8559001207bc88c804906ba0d340d791c903f1012600980170ab244643c38783042e00b4154801103c600240f78437107e20cc115804d266240e412981f922ee01245db803503a6154c0e781cd239607d2016c013002e156401691190f06078c1a284371086235410582a9001207bc090801f035e0d940fc87110092074c02d803523960824a7a8fab0cfa1baa02dc013002e00242b481ee809310dc42188d5107e0484009800903de1e7436395490cee0f3a016c1e30026005c2ac8345086e210c442800903de04741b8857f0ada082401a8179005900de1a2834d009a09640fc402d8e12074a00bc22b002e078c0e182a900520c74171811d0026002416b8029076207bc3268847107a210c46a87e30ac6082417081210f3a08c401683cb006e074caa4916d049e19f409380e11d7d00de009800903de05e48348265006900b61188013001207bc0f0861703a60dcc90783350fbd005e009800903de048415480170b2200b418e80110c9e3cfa016c0130b22))) (q (ReplayFast.packedGroup 6 0x6a009c00d0046003400380090032009c1c68036800f002c00680150062000c00980352912092c10f800700462f04163814e800f002c00680130c52092ca46801500220134007803b000e382481e4013802a0034008804d0062003c01d800b002e2ebc002814525ca0f240098098802f0034011800d08de005c0018011003a00c400a802716e6389c3298717059e00842238eec802f00540068003006211bc00b401b80760974009401796e61c5c16a8028801f0034237800e802700348b2825b0371003e006801d0062003c12580130062006c007824b013205540068011003a002c00b88ea801f0034011800f000600c4005802529122f045af82d3029d00960068011003a00c412881550132285c172401b801a11bc00d824b001a008c00a8003006202f40838021847a088c00688251cc6186c8c590430371006e0068003002a11bc00680230062002c00d9489178200cc0a7401b80620034011800b0e2e2dcc0449328802b0034237800f801e003414080310fbe0262009c0090035003e005800d0482523470d400b801a008c00a824b001a002c2378026801700342378015001e0034079800500760ec411e801d0032014c5b9804904be002c010400f802a092c007800d08dd003e0138015076200340188155003a088c11e8013001e00645b9825f002e074200cc00d05021f7a009c155001a004c290801786920b9200ac029001a005c01a8623004a014c0018011009a017c12e80150482018490280210f66006466b80db028202ac09884d2804300440104025802e00d4006801105020a2c120822300c242e487382bf00720dc400c8020802f0034036802d002201340188025153245940838395002e1c12012c02d001a000c0088053002a00c405382bf150e0094015402d80da0034008803105020a2c62e87df046a0afc543802d020e0e543828bfd0cda075a016c4a5001a00ae07480e4804f00c4083400d801a009c3138046804f092c006c01d004e00b4015800f007a21dc6458c4f00620034281815500821874172403d804e00340168031080601b402883ff00ae00ac35a804108d22aa2015c02d0e0a009e0068503003a08f4731819480434814731861b00824122009c223003a501402a828100a6009c025400d805a00340869103005a0034002940528920c1401d85030a22054c03e8013006208f40108103009a094c01d9341027a097c0888d9d162a0cfc01540218a22556403e87e7071a2bfc01e4013805a00342888153000a5014a2487e70076140c1f983e5047a39c402680211a0a4c84009927f02720bb2009cf4b28924d0426c8ac6801b440c0168503001a0134009870500da005e35a8292801b00b40098705289a437c067806d001a4394360803f050208cc595829f011e05f40fb8ae0801b00b40098705008a513486f80cf00da140c2878aff00620a0402d84010c0e005c0068a1480b70e9ca2690df103e12ac64589750c89004e009910280970cac12f8e66804f49a41504013805a012c0298503009a08f401f801d0062000c013850f03a2097c00983e504024ff421940278a06000c018801d009600b4029804d047a00fc013801303a2162c03b401384be399c6ce8b15002604a405a4027805a50142818031003a012c026823d007e009c93481d124fe162c99082ee804f00b402983cb04be399c7ba8d9f004e3ac483093d880ab501414e404ba20600b4140823d249d00b60168305232601b2016c029063a5104111804b000a01546f19135005a097494a405580960194281804d000a088ca20801d00620c74412825d15ce096c36b802d12fa4a04089904319423ec40d685570a2e0154033404b8a06000c18e94410446012c031804d104a097412d8373005a48a402d809522062b640968c1724a9016e1958e671182218a025c50300ca0134025822328820c74412825d04b61b5c016897d0d0a410c4c6851d0a3213ec6e6404b8a060194a20801d063a209457384ed00ce002402d804a80cf0104325404b8bbe012a032c22328820c74031c2810575016e1c98917247e07cc64983f307ca199202bcb03103d015610b923f07ca159a027c0e902c900f601e89890595012e7b08f77086a382a024cb730e2e1cd471340459c22003c61f403781d20b9c0224035800611bc313824b2a2601845448028805b1b5c768402b816a067c41a807e800f17e41eb8006804b0e04184807a80433e1c65c401b8046000407482370199006610b821a802f31dc0eb4013803600640bf820d004a04243d480170056004c03388b3031619a40ec8329032d004e0128041002602841028021041a04241f7889b1066005c015916b032e439c1a5836e804b00240bf8019841a193c01080170056004c050835f22be024400c818a8043005c0158013014215842b68109001205fa00bc01b002e05fc01281970026028400482050212083424d857707de008444e821100061fb429f4025831a34a2010c0090212000400980a10782000c15494b8802f004c050820d002e0424010864f004a00b40cb811904b2000c0088d650186439c9a08c5d00d63a444618583056100b60128175002602842c0820d0c9e008400b81090f3a14e41d18253005a05e42c180ff00ae439c0c5806b071100b600980a106a6160410688c911d221b43ce864f074605d41358211071e) (q (ReplayFast.packedGroup 2 0x16000800500de002401780112a26000403783c3171a08f4255871312e23a9a002c01f000601b411880050051001e31380ea800b0164000c001006a001c004800b001a00c4a44804e8003003c0068017175e000401380228003001c004800100260134006800f002e00141e4803b2a0201743398b2b022a) (ReplayFast.packedGroup 1 0x141258001000a007c00380010786010c048801f000600bc0048095011a1eec0b587a902b624cc156860d0191)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36255 : (runProg 6 (evenMask 217) (s36255,get4 s36255 0) p36255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h84 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s36255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R (R Z7848 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4864,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1869 u108 108),(R Z5647 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2633 113),Z6980,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3710,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u82 Z1107 82),(R Z4984 u76 76),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u38 Z2031 38),(R Z5850 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u24 Z2878 24),Z7136,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z403 u88 88),Z4036,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1392 u95 95),Z5166,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2162 u44 44),Z6456,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3119,(R (R Z7638 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),Z4716,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5404,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2368 38),(R (R Z6743 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7734,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4888,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5706 u120 120),Z1923,Z1923⟩,⟨Z2681,(R (R Z7004 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5034 u76 76),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2047,(R Z5866 u120 120),Z2047,Z2047⟩,⟨(R u113 Z2958 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4184,Z455,Z455⟩,⟨Z1452,Z5188,Z1452,Z1452⟩,⟨(R Z2188 u108 108),(R (R Z6552 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3162 127),Z7657,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z4746 u76 76),Z694,Z694⟩,⟨Z1770,(R Z5514 u90 90),Z1770,Z1770⟩,⟨(R Z2400 u102 102),Z6835,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7759 u44 44) u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z4907 u76 76) u90 90),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u38 Z1940 38),(R Z5780 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2744 113),Z7034,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3828,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5074 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2084,Z6063,Z2084,Z2084⟩,⟨(R (R Z3016 u90 90) u114 114),Z7423,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4312,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1497 u95 95),Z5344,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2326,Z6631,Z2326,Z2326⟩,⟨Z3203,Z7684,Z3203,Z3203⟩⟩,⟨⟨Z714,Z4787,Z714,Z714⟩,⟨Z1812,(R Z5550 u90 90),Z1812,Z1812⟩,⟨Z2494,(R (R Z6869 u44 44) u108 108),Z2494,Z2494⟩,⟨Z3324,(R (R Z7788 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z1058,(R Z4947 u76 76),Z1058,Z1058⟩,⟨Z2004,Z5828,Z2004,Z2004⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z7117,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z3873,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1314 u18 18),(R Z5111 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2130,(R (R Z6152 u44 44) u108 108),Z2130,Z2130⟩,⟨Z3071,(R (R Z7573 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z579,Z4636,Z579,Z579⟩,⟨Z1519,Z5378,Z1519,Z1519⟩,⟨Z2352,(R (R Z6687 u44 44) u108 108),Z2352,Z2352⟩,⟨Z3223,(R (R Z7707 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z734 15),(R Z4821 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1840 u44 44),(R (R Z5581 u90 90) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2537 113),Z6930,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R (R Z7823 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z4876,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1874 38),Z5665,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2645,Z6985,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3722,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1112,(R Z4989 u76 76),Z1112,Z1112⟩,⟨Z2035,(R Z5854 u120 120),Z2035,Z2035⟩,⟨(R u49 Z2920 49),Z7152,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,Z5172,Z1397,Z1397⟩,⟨Z2170,Z6492,Z2170,Z2170⟩,⟨(R Z3123 u108 108),Z7642,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4727 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5408,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2380,Z6782,Z2380,Z2380⟩,⟨(R u127 Z3251 127),Z7741,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z938 u20 20) u23 23),Z4892,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u38 Z1928 38),(R Z5765 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2694 u114 114) u120 120),Z7014,(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨(R u38 Z267 38),Z3765,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1198 24),(R Z5042 u76 76),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2055,(R Z5872 u120 120),Z2055,Z2055⟩,⟨Z2978,Z7170,Z2978,Z2978⟩⟩,⟨⟨Z471,Z4264,Z471,Z471⟩,⟨(R Z1470 u31 31),(R Z5327 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2229,Z6564,Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R Z4750 u76 76),Z702,Z702⟩,⟨Z1787,(R Z5520 u90 90),Z1787,Z1787⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6841,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7763,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z4915 u76 76),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u38 Z1944 38),Z5785,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2756 38),Z7066,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1291,Z5080,Z1291,Z1291⟩,⟨Z2108,(R (R Z6084 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z7437,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R (R Z4409 u90 90) u120 120),Z512,Z512⟩,⟨(R u32 Z1502 32),Z5348,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2330,(R (R Z6655 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3211,Z7690,Z3211,Z3211⟩⟩,⟨⟨Z718,Z4793,Z718,Z718⟩,⟨Z1817,(R Z5567 u90 90),Z1817,Z1817⟩,⟨(R Z2502 u108 108),(R (R Z6877 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3328,Z7799,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,⟨(R Z1074 u81 81),(R Z4951 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2010,(R Z5832 u120 120),Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z7124,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3878,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1363 u31 31),Z5115,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨(R Z3094 u44 44),(R (R Z7583 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4661 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1536,Z5390,Z1536,Z1536⟩,⟨(R u38 Z2356 38),Z6703,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3227,Z7714,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),(R Z4825 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1848,(R (R Z5585 u90 90) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2544 49),Z6939,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3445,Z7828,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4880 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z5689,Z1897,Z1897⟩,⟨Z2655,Z6990,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z226 65),Z3737,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1126 u88 88),(R Z5016 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2039,Z5858,Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z7156,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4104 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,Z5177,Z1404,Z1404⟩,⟨Z2180,Z6527,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z7646,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,(R Z4735 u76 76),Z676,Z676⟩,⟨Z1736,(R Z5412 u120 120),Z1736,Z1736⟩,⟨Z2387,Z6819,Z2387,Z2387⟩,⟨(R u127 Z3257 127),Z7747,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3579,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u87 (R u84 Z948 84) 87),Z4897,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u38 Z1932 38),Z5769,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2719 49),Z7019,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z284,Z3793,Z284,Z284⟩,⟨Z1236,(R (R Z5048 u76 76) u120 120),Z1236,Z1236⟩,⟨Z2074,(R (R Z6011 u44 44) u108 108),Z2074,Z2074⟩,⟨Z2990,(R (R Z7348 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z478,Z4292,Z478,Z478⟩,⟨Z1479,(R Z5333 u90 90),Z1479,Z1479⟩,⟨(R Z2237 u108 108),Z6596,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3184,Z7672,Z3184,Z3184⟩⟩,⟨⟨Z706,Z4760,Z706,Z706⟩,⟨Z1796,(R Z5528 u90 90),Z1796,Z1796⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6851 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7767,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4920 u76 76),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u38 Z1950 38),Z5818,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u38 Z2769 38),(R (R Z7102 u44 44) u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3858,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1298,(R Z5085 u120 120),Z1298,Z1298⟩,⟨Z2113,Z6095,Z2113,Z2113⟩,⟨(R u127 Z3050 127),Z7449,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4460 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,Z5353,Z1507,Z1507⟩,⟨Z2343,Z6667,Z2343,Z2343⟩,⟨Z3215,Z7695,Z3215,Z3215⟩⟩,⟨⟨Z722,Z4797,Z722,Z722⟩,⟨Z1822,(R Z5571 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2511 49),Z6891,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R (R Z7809 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3683,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u24 Z1080 24),(R (R Z4971 u76 76) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2019,(R Z5836 u120 120),Z2019,Z2019⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7128,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨Z1371,Z5134,Z1371,Z1371⟩,⟨Z2143,(R (R Z6276 u44 44) u108 108),Z2143,Z2143⟩,⟨Z3099,(R (R Z7600 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z619 15),Z4676,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5395,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2360,Z6720,Z2360,Z2360⟩,⟨(R u63 Z3233 63),Z7721,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4835 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1856,Z5613,Z1856,Z1856⟩,⟨(R u49 Z2597 49),Z6971,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R (R Z7835 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3551,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z4884,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),Z5694,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2664,Z6997,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1174 87),(R Z5030 u76 76),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u38 Z2043 38),Z5862,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2952 113),Z7162,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4128,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1413 32),Z5183,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2184 u108 108),Z6540,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3151 127),Z7650,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R Z4741 u76 76),Z690,Z690⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5416 u120 120),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2396 u102 102),Z6826,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3264,Z7752,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z4901 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1936 38),Z5774,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2733 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z294,Z3799,Z294,Z294⟩,⟨Z1274,(R Z5053 u76 76),Z1274,Z1274⟩,⟨(R (R Z2080 u102 102) u120 120),Z6028,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3003,(R (R Z7365 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z492,(R Z4301 u120 120),Z492,Z492⟩,⟨Z1492,(R Z5338 u90 90),Z1492,Z1492⟩,⟨Z2295,Z6615,Z2295,Z2295⟩,⟨Z3198,(R (R Z7679 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z710,Z4766,Z710,Z710⟩,⟨Z1800,(R Z5544 u90 90),Z1800,Z1800⟩,⟨(R Z2476 u44 44),Z6861,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3318,Z7778,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1051 87),(R Z4942 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1998,Z5824,Z1998,Z1998⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z7110,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3863,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1307,(R Z5103 u90 90),Z1307,Z1307⟩,⟨Z2121,Z6139,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4560,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1513 32),Z5374,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2348,(R (R Z6679 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3219,Z7701,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z728 15),(R Z4816 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1830,(R Z5577 u90 90),Z1830,Z1830⟩,⟨(R u113 Z2531 113),Z6898,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7815,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3697,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1090 24),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2027,Z5843,Z2027,Z2027⟩,⟨Z2870,(R (R Z7132 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨Z397,Z3988,Z397,Z397⟩,⟨Z1382,Z5150,Z1382,Z1382⟩,⟨Z2153,Z6344,Z2153,Z2153⟩,⟨Z3110,(R (R Z7626 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),Z4696,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5400 u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2364,Z6729,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R (R Z7726 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4848,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1865 u108 108),(R Z5635 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2622 113),Z6975,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R Z7844 u44 44) u108 108),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7850,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4865 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1870 u108 108),(R Z5650 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2634 113),Z6982,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨(R u82 Z1108 82),(R Z4986 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u38 Z2032 38),(R Z5851 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2880,(R (R Z7140 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R Z404 u88 88),(R Z4040 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1393 u95 95),Z5167,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2167,(R (R Z6475 u44 44) u108 108),Z2167,Z2167⟩,⟨(R Z3120 u108 108),Z7639,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4720,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5405 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2375,Z6746,Z2375,Z2375⟩,⟨(R u127 Z3248 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z902 82) 84),Z4889,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R u38 Z1925 38),Z5761,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u84 Z2682 84),Z7009,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u38 Z256 38),Z3762,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5036 u76 76),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2048,(R Z5867 u120 120),Z2048,Z2048⟩,⟨Z2961,Z7167,Z2961,Z2961⟩⟩,⟨⟨Z459,(R Z4260 u90 90),Z459,Z459⟩,⟨Z1454,Z5189,Z1454,Z1454⟩,⟨Z2189,Z6555,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4747 u76 76),Z695,Z695⟩,⟨Z1782,(R Z5517 u90 90),Z1782,Z1782⟩,⟨Z2401,Z6836,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z7760 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1004 84),(R Z4908 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u38 Z1941 38),Z5781,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3829,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5075,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2087,Z6071,Z2087,Z2087⟩,⟨(R (R Z3017 u90 90) u114 114),Z7427,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4372 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),Z5345,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2327,(R (R Z6635 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3208,Z7685,Z3208,Z3208⟩⟩,⟨⟨Z715,Z4789,Z715,Z715⟩,⟨Z1813,(R Z5562 u90 90),Z1813,Z1813⟩,⟨Z2495,(R (R Z6874 u44 44) u108 108),Z2495,Z2495⟩,⟨Z3325,(R (R Z7789 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3652,Z146,Z146⟩,⟨Z1059,(R Z4948 u76 76),Z1059,Z1059⟩,⟨Z2006,(R Z5829 u120 120),Z2006,Z2006⟩,⟨Z2806,Z7118,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z359 24),Z3874,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1341,(R (R Z5112 u90 90) u120 120),Z1341,Z1341⟩,⟨Z2131,Z6156,Z2131,Z2131⟩,⟨Z3086,Z7577,Z3086,Z3086⟩⟩,⟨⟨Z586,(R Z4640 u120 120),Z586,Z586⟩,⟨Z1520,(R Z5379 u120 120),Z1520,Z1520⟩,⟨(R u38 Z2353 38),(R (R Z6688 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3224,Z7708,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),(R Z4822 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1843 u44 44),(R Z5582 u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6934,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3434,(R (R Z7824 u44 44) u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4877,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1880 38),(R Z5669 u120 120),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2647,(R (R Z6987 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3724,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1119 82),(R Z5001 u76 76),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2036,Z5855,Z2036,Z2036⟩,⟨(R u49 Z2921 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4060 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,Z5174,Z1398,Z1398⟩,⟨Z2171,(R (R Z6515 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3124,Z7643,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R Z4728 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5409 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2381,(R (R Z6788 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u127 Z3253 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z939 u20 20) u23 23),Z4893,(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨(R u38 Z1929 38),Z5766,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2700,Z7015,Z2700,Z2700⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5043 u76 76),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2061,Z5959,Z2061,Z2061⟩,⟨Z2981,Z7171,Z2981,Z2981⟩⟩,⟨⟨Z472,Z4276,Z472,Z472⟩,⟨(R Z1471 u31 31),(R Z5328 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2230,Z6568,Z2230,Z2230⟩,⟨Z3175,Z7669,Z3175,Z3175⟩⟩,⟨⟨Z703,Z4752,Z703,Z703⟩,⟨Z1788,(R Z5522 u90 90),Z1788,Z1788⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6843 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7764,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z4917 u76 76),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u38 Z1945 38),(R Z5786 u120 120),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2763 38),Z7095,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1292,Z5081,Z1292,Z1292⟩,⟨Z2109,Z6087,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4413 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1503 32),(R Z5349 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2338,(R (R Z6656 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3212,(R (R Z7692 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z719,Z4794,Z719,Z719⟩,⟨Z1818,(R Z5568 u90 90),Z1818,Z1818⟩,⟨(R Z2503 u108 108),Z6881,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3351,Z7801,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3672,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R (R Z4966 u76 76) u90 90),Z1076,Z1076⟩,⟨Z2013,Z5833,Z2013,Z2013⟩,⟨(R u127 Z2846 127),Z7125,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3879,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1364 u31 31),(R Z5124 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨(R Z3095 u44 44),Z7587,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4663 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1546,Z5391,Z1546,Z1546⟩,⟨(R u38 Z2357 38),Z6713,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3228,Z7715,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z743 79),Z4828,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1850,(R Z5586 u90 90),Z1850,Z1850⟩,⟨(R u49 Z2546 49),Z6943,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7830,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4881,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1911,(R Z5690 u120 120),Z1911,Z1911⟩,⟨Z2658,Z6993,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z227 65),Z3738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1167 87),(R Z5017 u76 76),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2040,Z5859,Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z7157,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4112 u76 76) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1406 32),Z5178,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2181,Z6528,Z2181,Z2181⟩,⟨(R u63 Z3137 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z677,(R (R Z4737 u76 76) u90 90),Z677,Z677⟩,⟨Z1753,Z5413,Z1753,Z1753⟩,⟨Z2390,Z6820,Z2390,Z2390⟩,⟨(R u127 Z3258 127),(R (R Z7749 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u84 Z949 84) 87),(R Z4898 u120 120),(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨(R u38 Z1933 38),Z5770,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2727 113),Z7020,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨Z1259,(R Z5049 u76 76),Z1259,Z1259⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z6012 u44 44) u108 108),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2992,Z7349,Z2992,Z2992⟩⟩,⟨⟨Z481,Z4297,Z481,Z481⟩,⟨Z1481,(R Z5334 u90 90),Z1481,Z1481⟩,⟨(R Z2238 u108 108),Z6607,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3187,(R (R Z7673 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z707,Z4761,Z707,Z707⟩,⟨Z1797,(R (R Z5529 u90 90) u120 120),Z1797,Z1797⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),Z7768,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R (R Z4938 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1977,Z5819,Z1977,Z1977⟩,⟨(R u38 Z2773 38),Z7104,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3859,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1300,Z5086,Z1300,Z1300⟩,⟨Z2115,Z6096,Z2115,Z2115⟩,⟨(R u127 Z3051 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4476,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5356,Z1510,Z1510⟩,⟨Z2344,Z6668,Z2344,Z2344⟩,⟨Z3216,Z7696,Z3216,Z3216⟩⟩,⟨⟨Z723,Z4798,Z723,Z723⟩,⟨Z1824,(R Z5572 u90 90),Z1824,Z1824⟩,⟨(R u49 Z2517 49),Z6893,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3359,(R (R Z7810 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3684,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1084,(R (R Z4972 u76 76) u90 90),Z1084,Z1084⟩,⟨Z2022,Z5839,Z2022,Z2022⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7129,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z390,Z3885,Z390,Z390⟩,⟨Z1376,(R Z5135 u120 120),Z1376,Z1376⟩,⟨Z2144,Z6288,Z2144,Z2144⟩,⟨Z3101,(R (R Z7613 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z620 15),Z4680,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1550 u96 96),Z5396,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2361,Z6721,Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4836,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1857,(R Z5614 u120 120),Z1857,Z1857⟩,⟨(R u49 Z2598 49),Z6972,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R (R Z7836 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4885,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1919 u102 102),Z5701,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2669 u20 20),Z6998,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5031 u76 76),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u38 Z2044 38),(R Z5863 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2953 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1429 84),(R Z5184 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2185 u108 108),Z6544,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3152 127),Z7651,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R Z4743 u76 76),Z691,Z691⟩,⟨(R Z1762 u114 114),Z5417,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2397,Z6829,Z2397,Z2397⟩,⟨(R u63 Z3265 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3596,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u87 Z960 87),(R Z4902 u120 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1937 38),Z5775,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2738 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3800,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1277,(R (R Z5054 u76 76) u120 120),Z1277,Z1277⟩,⟨(R Z2081 u120 120),Z6031,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3012 u114 114),(R (R Z7378 u44 44) u108 108),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z503,(R Z4303 u120 120),Z503,Z503⟩,⟨(R Z1494 u95 95),(R Z5339 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2300,Z6619,Z2300,Z2300⟩,⟨Z3199,(R (R Z7680 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z711,Z4767,Z711,Z711⟩,⟨Z1801,(R Z5547 u90 90),Z1801,Z1801⟩,⟨(R Z2477 u44 44),(R (R Z6864 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3319,Z7779,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 Z1052 87),(R Z4944 u76 76),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1999,(R Z5825 u120 120),Z1999,Z1999⟩,⟨(R (R Z2801 u114 114) u120 120),Z7111,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1309 u18 18),(R Z5105 u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2122,Z6140,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z7567,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4572,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1514 32),Z5375,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2349,(R (R Z6680 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3220,Z7702,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z730 15),(R Z4818 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1831,(R (R Z5578 u90 90) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2532 113),Z6899,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7817,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z180,Z3699,Z180,Z180⟩,⟨(R u24 Z1091 24),(R (R Z4977 u76 76) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2028,(R Z5844 u120 120),Z2028,Z2028⟩,⟨Z2871,Z7133,Z2871,Z2871⟩⟩,⟨⟨(R Z400 u88 88),Z4000,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1388 u95 95),Z5153,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2154,(R (R Z6431 u44 44) u108 108),Z2154,Z2154⟩,⟨Z3112,Z7633,Z3112,Z3112⟩⟩,⟨⟨Z643,(R Z4700 u120 120),Z643,Z643⟩,⟨Z1659,Z5401,Z1659,Z1659⟩,⟨(R u38 Z2365 38),Z6735,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3239 63),Z7727,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4860,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1866 u108 108),Z5636,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2623 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R (R Z7845 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7851,(R u1 Z8 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4866,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1871,(R Z5651 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2635 113),Z6983,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1109 82),(R Z4987 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u38 Z2033 38),Z5852,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2912,(R (R Z7147 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,⟨Z1394,Z5168,Z1394,Z1394⟩,⟨Z2168,(R (R Z6476 u44 44) u108 108),Z2168,Z2168⟩,⟨(R Z3121 u108 108),Z7640,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4724 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5406,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2377,Z6768,Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z7738,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z4890,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨(R u38 Z1926 38),Z5763,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u84 Z2683 84),(R (R Z7011 u44 44) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u38 Z262 38),Z3763,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z5039 u76 76) u120 120),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2049,(R Z5869 u120 120),Z2049,Z2049⟩,⟨Z2965,Z7168,Z2965,Z2965⟩⟩,⟨⟨Z463,Z4261,Z463,Z463⟩,⟨(R Z1468 u31 31),(R Z5190 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2212 u44 44),Z6559,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),Z7663,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R (R Z4748 u76 76) u120 120),Z696,Z696⟩,⟨Z1783,(R (R Z5518 u90 90) u120 120),Z1783,Z1783⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6837,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7761 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1005 84),(R Z4911 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u38 Z1942 38),Z5782,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2750,Z7057,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R (R Z1286 u81 81) u90 90),Z5076,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2104,Z6076,Z2104,Z2104⟩,⟨Z3018,(R (R Z7429 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z510 u90 90),(R Z4384 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1500,Z5346,Z1500,Z1500⟩,⟨Z2328,(R (R Z6636 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3209,Z7688,Z3209,Z3209⟩⟩,⟨⟨Z716,Z4791,Z716,Z716⟩,⟨Z1814,(R (R Z5563 u90 90) u120 120),Z1814,Z1814⟩,⟨Z2496,(R (R Z6875 u44 44) u108 108),Z2496,Z2496⟩,⟨Z3326,(R (R Z7790 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z150,Z3654,Z150,Z150⟩,⟨(R u87 Z1063 87),(R (R Z4949 u76 76) u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2007,Z5830,Z2007,Z2007⟩,⟨(R u63 Z2808 63),Z7121,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3875,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1343,(R Z5113 u90 90),Z1343,Z1343⟩,⟨Z2133,Z6159,Z2133,Z2133⟩,⟨(R Z3092 u44 44),Z7578,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4644,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1534,Z5380,Z1534,Z1534⟩,⟨Z2354,Z6695,Z2354,Z2354⟩,⟨Z3225,Z7710,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4823 u90 90) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1845,(R Z5583 u90 90),Z1845,Z1845⟩,⟨(R u49 Z2542 49),Z6935,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R (R Z7825 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z4878,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1881 38),Z5683,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2652,Z6988,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1120 82),(R Z5013 u76 76),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2037,Z5856,Z2037,Z2037⟩,⟨(R u49 Z2930 49),Z7154,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4068 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1400 32),(R Z5175 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2172,Z6519,Z2172,Z2172⟩,⟨(R u63 Z3126 63),Z7644,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4732,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z5410,Z1712,Z1712⟩,⟨Z2384,(R (R Z6813 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z7744,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z4894,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u38 Z1930 38),Z5767,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2707 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z276,Z3773,Z276,Z276⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),(R (R Z5044 u76 76) u120 120),(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨Z2063,Z5992,Z2063,Z2063⟩,⟨Z2984,(R (R Z7338 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z473,Z4284,Z473,Z473⟩,⟨(R Z1473 u31 31),(R Z5330 u90 90),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2235,(R (R Z6583 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3177,Z7670,Z3177,Z3177⟩⟩,⟨⟨Z704,(R Z4754 u90 90),Z704,Z704⟩,⟨Z1789,(R Z5525 u90 90),Z1789,Z1789⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6845,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7765,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z4918 u76 76) u120 120),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u38 Z1946 38),(R Z5787 u120 120),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2765 38),Z7096,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,Z5082,Z1294,Z1294⟩,⟨Z2110,Z6088,Z2110,Z2110⟩,⟨(R u127 Z3045 127),Z7442,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4415 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1504 32),Z5350,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2339,Z6659,Z2339,Z2339⟩,⟨Z3213,Z7693,Z3213,Z3213⟩⟩,⟨⟨Z720,Z4795,Z720,Z720⟩,⟨Z1819,(R (R Z5569 u90 90) u120 120),Z1819,Z1819⟩,⟨Z2504,Z6885,Z2504,Z2504⟩,⟨Z3352,(R (R Z7803 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3677,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u24 Z1078 24),(R (R Z4967 u76 76) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2015,Z5834,Z2015,Z2015⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7126,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z375,Z3880,Z375,Z375⟩,⟨(R Z1366 u31 31),Z5128,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2141,Z6271,Z2141,Z2141⟩,⟨(R Z3096 u44 44),(R (R Z7592 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4664 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5393,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2358,Z6716,Z2358,Z2358⟩,⟨Z3229,Z7716,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z744 79),Z4832,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1851,(R Z5595 u120 120),Z1851,Z1851⟩,⟨(R u49 Z2547 49),Z6944,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R (R Z7833 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4882,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z5691,Z1912,Z1912⟩,⟨Z2659,Z6994,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1168 87),(R (R Z5018 u76 76) u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u38 Z2041 38),(R Z5860 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2946 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4116 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1407 32),Z5179,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2182,Z6532,Z2182,Z2182⟩,⟨(R u63 Z3139 63),Z7648,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z688,(R Z4738 u76 76),Z688,Z688⟩,⟨(R (R Z1759 u102 102) u114 114),Z5414,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2393,Z6822,Z2393,Z2393⟩,⟨(R u127 Z3260 127),Z7750,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u84 Z950 84) 87),Z4899,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u38 Z1934 38),(R Z5771 u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2731 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z287,Z3795,Z287,Z287⟩,⟨Z1260,(R (R Z5051 u76 76) u120 120),Z1260,Z1260⟩,⟨(R Z2078 u102 102),Z6015,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2994,Z7351,Z2994,Z2994⟩⟩,⟨⟨Z483,Z4299,Z483,Z483⟩,⟨Z1482,(R Z5336 u90 90),Z1482,Z1482⟩,⟨(R Z2240 u108 108),(R (R Z6611 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3195,Z7674,Z3195,Z3195⟩⟩,⟨⟨Z708,Z4762,Z708,Z708⟩,⟨Z1798,(R Z5530 u90 90),Z1798,Z1798⟩,⟨Z2454,Z6856,Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7771 u44 44) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1046 u23 23),(R Z4939 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1978,(R Z5820 u120 120),Z1978,Z1978⟩,⟨Z2775,Z7107,Z2775,Z2775⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3860,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1301,Z5087,Z1301,Z1301⟩,⟨Z2116,Z6123,Z2116,Z2116⟩,⟨(R u127 Z3056 127),(R (R Z7469 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4504 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1511 32),Z5361,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2345,(R (R Z6675 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3217,Z7698,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z726 15),(R Z4813 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1825,(R Z5573 u90 90),Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z6894,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z7811 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z174,Z3686,Z174,Z174⟩,⟨Z1085,(R (R Z4974 u76 76) u90 90),Z1085,Z1085⟩,⟨Z2024,(R Z5840 u120 120),Z2024,Z2024⟩,⟨Z2860,Z7130,Z2860,Z2860⟩⟩,⟨⟨Z392,(R Z3976 u76 76),Z392,Z392⟩,⟨Z1377,Z5137,Z1377,Z1377⟩,⟨Z2145,Z6327,Z2145,Z2145⟩,⟨Z3106,Z7617,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z621 15),(R Z4684 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5397,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u38 Z2362 38),Z6724,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3235 63),(R (R Z7724 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4839,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1860,Z5627,Z1860,Z1860⟩,⟨(R u49 Z2610 49),Z6973,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z7839,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3555,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4886 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5702 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2670 u20 20),Z6999,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5032 u76 76),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u38 Z2045 38),Z5864,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2955 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5186,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2186 u108 108),Z6547,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3153 127),Z7653,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R Z4744 u76 76),Z692,Z692⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5509 u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2398 u102 102),Z6832,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3266 63),Z7755,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z4903,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u38 Z1938 38),(R Z5776 u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2739 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3813,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1280,(R (R Z5055 u76 76) u120 120),Z1280,Z1280⟩,⟨(R (R Z2082 u102 102) u120 120),Z6032,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z7388 u44 44) u108 108),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4304 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1495 u95 95),Z5340,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2318,Z6623,Z2318,Z2318⟩,⟨Z3200,(R (R Z7681 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z712,(R Z4785 u90 90),Z712,Z712⟩,⟨Z1808,(R (R Z5548 u90 90) u120 120),Z1808,Z1808⟩,⟨Z2478,Z6866,Z2478,Z2478⟩,⟨Z3320,Z7781,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1053 87),(R Z4945 u76 76),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2001,Z5826,Z2001,Z2001⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R Z7113 u44 44) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3866,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1310 u18 18),(R Z5108 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2125,Z6147,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z7569,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z568,(R Z4580 u120 120),Z568,Z568⟩,⟨(R u32 Z1515 32),Z5376,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u38 Z2350 38),(R (R Z6683 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3221,Z7703,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z731 15),(R Z4819 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,(R Z5579 u90 90),Z1834,Z1834⟩,⟨(R u113 Z2534 113),Z6921,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R (R Z7818 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3703,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u24 Z1092 24),(R (R Z4978 u76 76) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2029,(R Z5847 u120 120),Z2029,Z2029⟩,⟨(R u24 Z2872 24),Z7134,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z401,Z4024,Z401,Z401⟩,⟨(R Z1389 u95 95),(R Z5154 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2155,(R (R Z6432 u44 44) u108 108),Z2155,Z2155⟩,⟨Z3115,Z7635,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),Z4704,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5402,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2366 38),Z6737,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3241 63),Z7728,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4862,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1867,Z5639,Z1867,Z1867⟩,⟨(R u113 Z2624 113),Z6978,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z7846 u44 44) u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4867,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),Z5652,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2636 113),Z6984,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3721,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1110,(R (R Z4988 u76 76) u120 120),Z1110,Z1110⟩,⟨(R u38 Z2034 38),Z5853,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2917 49),Z7150,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1395 32),(R Z5169 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2169,Z6487,Z2169,Z2169⟩,⟨(R Z3122 u108 108),Z7641,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4725 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5407,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2378,(R (R Z6774 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z7739,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z4891 u120 120),Z917,Z917⟩,⟨(R u38 Z1927 38),Z5764,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u84 Z2693 84),Z7012,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u38 Z263 38),Z3764,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5040 u76 76),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2050,(R Z5870 u120 120),Z2050,Z2050⟩,⟨Z2977,Z7169,Z2977,Z2977⟩⟩,⟨⟨Z470,Z4263,Z470,Z470⟩,⟨(R Z1469 u31 31),(R Z5191 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2214 u44 44),Z6563,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),Z7665,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R Z4749 u76 76),Z697,Z697⟩,⟨Z1786,(R Z5519 u90 90),Z1786,Z1786⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6839,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7762 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1006 84),(R Z4914 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u38 Z1943 38),(R Z5783 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2753,(R (R Z7063 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3842,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1289,Z5078,Z1289,Z1289⟩,⟨Z2105,(R (R Z6083 u44 44) u108 108),Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z7434,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4400 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1501 32),Z5347,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2329,Z6647,Z2329,Z2329⟩,⟨Z3210,Z7689,Z3210,Z3210⟩⟩,⟨⟨Z717,Z4792,Z717,Z717⟩,⟨Z1815,(R Z5564 u90 90),Z1815,Z1815⟩,⟨(R Z2501 u108 108),(R (R Z6876 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3327,(R (R Z7798 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z156,Z3665,Z156,Z156⟩,⟨(R u87 Z1064 87),(R Z4950 u76 76),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2009,Z5831,Z2009,Z2009⟩,⟨(R u63 Z2811 63),(R (R Z7123 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z366,Z3876,Z366,Z366⟩,⟨(R Z1362 u31 31),(R Z5114 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2134,Z6163,Z2134,Z2134⟩,⟨Z3093,Z7581,Z3093,Z3093⟩⟩,⟨⟨(R Z588 u44 44),Z4652,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1535,Z5381,Z1535,Z1535⟩,⟨Z2355,Z6696,Z2355,Z2355⟩,⟨Z3226,(R (R Z7713 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4824 u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1847,(R (R Z5584 u90 90) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2543 49),Z6937,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R (R Z7826 u44 44) u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4879,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1885,Z5687,Z1885,Z1885⟩,⟨Z2653,Z6989,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1121 82),(R Z5014 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2038,(R Z5857 u120 120),Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z7155,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4100 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1401 32),Z5176,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2179,Z6520,Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z7645,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z671,Z671⟩,⟨(R u38 Z1723 38),Z5411,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2386,Z6818,Z2386,Z2386⟩,⟨(R u127 Z3255 127),Z7746,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R Z4895 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1931 38),Z5768,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2717 49),Z7018,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z281,Z3774,Z281,Z281⟩,⟨Z1235,(R Z5047 u76 76),Z1235,Z1235⟩,⟨Z2065,Z6007,Z2065,Z2065⟩,⟨Z2989,Z7343,Z2989,Z2989⟩⟩,⟨⟨Z475,Z4288,Z475,Z475⟩,⟨Z1478,(R Z5332 u90 90),Z1478,Z1478⟩,⟨(R Z2236 u108 108),(R (R Z6584 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3182,Z7671,Z3182,Z3182⟩⟩,⟨⟨Z705,Z4758,Z705,Z705⟩,⟨Z1791,(R Z5526 u90 90),Z1791,Z1791⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6849,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z7766,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R Z4919 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u38 Z1948 38),Z5817,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u38 Z2767 38),Z7097,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1295,Z5084,Z1295,Z1295⟩,⟨Z2112,Z6091,Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4416 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1506,Z5351,Z1506,Z1506⟩,⟨Z2342,Z6663,Z2342,Z2342⟩,⟨Z3214,Z7694,Z3214,Z3214⟩⟩,⟨⟨Z721,(R Z4796 u120 120),Z721,Z721⟩,⟨Z1821,(R Z5570 u90 90),Z1821,Z1821⟩,⟨(R Z2505 u108 108),Z6890,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3355,(R (R Z7808 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3680,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u24 Z1079 24),(R (R Z4969 u76 76) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2016,(R Z5835 u120 120),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z7127,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨Z1369,Z5131,Z1369,Z1369⟩,⟨Z2142,(R (R Z6275 u44 44) u108 108),Z2142,Z2142⟩,⟨(R Z3097 u44 44),Z7593,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5394 u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u38 Z2359 38),Z6719,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3232 63),Z7717,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4834,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1854,Z5612,Z1854,Z1854⟩,⟨(R u49 Z2549 49),(R (R Z6966 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R (R Z7834 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4883,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1917,Z5692,Z1917,Z1917⟩,⟨Z2661,(R (R Z6996 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1171 87),(R Z5019 u76 76),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u38 Z2042 38),(R Z5861 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2947 113),Z7159,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5180 u120 120),Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z6539,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3140 63),Z7649,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R Z4739 u76 76),Z689,Z689⟩,⟨(R Z1760 u102 102),(R Z5415 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2395 u102 102),(R (R Z6824 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7751,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3593,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 Z951 84),Z4900,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1935 38),Z5773,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2732 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z290,Z3797,Z290,Z290⟩,⟨Z1273,(R Z5052 u76 76),Z1273,Z1273⟩,⟨(R (R Z2079 u102 102) u120 120),Z6019,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z2997,(R (R Z7357 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z484,Z4300,Z484,Z484⟩,⟨Z1491,(R (R Z5337 u90 90) u120 120),Z1491,Z1491⟩,⟨Z2241,(R (R Z6612 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3197,(R (R Z7678 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4765 u120 120),Z709,Z709⟩,⟨Z1799,(R Z5531 u90 90),Z1799,Z1799⟩,⟨(R Z2475 u44 44),(R (R Z6858 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,(R (R Z7777 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,(R Z4940 u76 76),Z1048,Z1048⟩,⟨Z1990,Z5823,Z1990,Z1990⟩,⟨Z2788,Z7108,Z2788,Z2788⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1304,(R Z5102 u90 90),Z1304,Z1304⟩,⟨Z2119,Z6131,Z2119,Z2119⟩,⟨(R u127 Z3057 127),Z7472,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4508,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1512 32),Z5362,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2347,(R (R Z6676 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3218,(R (R Z7700 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z727 15),(R Z4814 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R (R Z5574 u90 90) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2530 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z7813,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3690,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1086,(R (R Z4975 u76 76) u90 90),Z1086,Z1086⟩,⟨Z2025,Z5842,Z2025,Z2025⟩,⟨(R u24 Z2866 24),Z7131,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z394,Z3987,Z394,Z394⟩,⟨Z1381,Z5149,Z1381,Z1381⟩,⟨Z2146,(R (R Z6331 u44 44) u108 108),Z2146,Z2146⟩,⟨Z3108,(R (R Z7624 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z622 15),Z4692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5399,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u38 Z2363 38),(R (R Z6726 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3237 63),(R (R Z7725 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4846 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1863,Z5628,Z1863,Z1863⟩,⟨(R u113 Z2621 113),Z6974,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,(R (R Z7843 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4887,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z5704,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2671 u20 20),Z7000,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z244,Z3760,Z244,Z244⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5033 u76 76) u120 120),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u38 Z2046 38),Z5865,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2956 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4180 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z5187 u120 120),Z1447,Z1447⟩,⟨Z2187,(R (R Z6551 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u127 Z3154 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,(R Z4745 u76 76),Z693,Z693⟩,⟨Z1765,(R Z5511 u90 90),Z1765,Z1765⟩,⟨(R Z2399 u102 102),(R (R Z6834 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3267 63),Z7758,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3614,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z4905 u76 76),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u38 Z1939 38),Z5779,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2743 113),Z7032,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3823,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5056 u76 76),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z7390 u44 44) u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R Z507 u76 76),Z4308,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1496 u95 95),Z5342,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2319,Z6624,Z2319,Z2319⟩,⟨Z3201,Z7683,Z3201,Z3201⟩⟩,⟨⟨Z713,Z4786,Z713,Z713⟩,⟨Z1810,(R Z5549 u90 90),Z1810,Z1810⟩,⟨(R Z2479 u44 44),Z6867,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3321,(R (R Z7787 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z139,Z139⟩,⟨Z1057,(R Z4946 u76 76),Z1057,Z1057⟩,⟨Z2002,Z5827,Z2002,Z2002⟩,⟨(R (R Z2804 u102 102) u114 114),Z7114,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨Z1311,(R Z5109 u90 90),Z1311,Z1311⟩,⟨Z2128,(R (R Z6151 u44 44) u108 108),Z2128,Z2128⟩,⟨Z3068,Z7571,Z3068,Z3068⟩⟩,⟨⟨Z573,Z4588,Z573,Z573⟩,⟨(R u32 Z1516 32),Z5377,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2351,(R (R Z6684 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3222,Z7705,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z732 15),(R Z4820 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1837,(R Z5580 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2535 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,Z7822,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3708,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1096,(R Z4981 u76 76),Z1096,Z1096⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,⟨(R u24 Z2875 24),Z7135,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z402 u88 88),Z4028,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1390 u95 95),Z5156,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2156,Z6444,Z2156,Z2156⟩,⟨(R Z3118 u108 108),Z7636,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4712 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5403,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2367,Z6741,Z2367,Z2367⟩,⟨(R u63 Z3242 63),Z7730,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z758,Z4863,Z758,Z758⟩,⟨(R Z1868 u108 108),(R Z5640 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2632 113),Z6979,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R (R Z7847 u44 44) u108 108),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36255 ok36255)
