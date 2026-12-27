import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s15439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 846767996390572070) (lf 57349) (lf 57349)) (lf 133053390676114) (lf 138555110105330) (lf 136352327729216)) (node (lf 2214731785) (lf 105565801365660) (lf 9335178535360133824700) (lf 12818513928)) (node (lf 12550627467) (lf 66526963769431) (lf 3359023) (lf 105015977771068)) (node (lf 12953329809) (lf 1621361844068098150) (lf 113259361976336) (lf 6789167508031340363788))) (node (node (node (lf 1543577607) (lf 1062942977796276266) (lf 1543577607) (lf 1543577607)) (lf 9076653868811560468630) (lf 66528306077785) (lf 131953610063926)) (node (lf 1220629) (lf 11806492703664705601568) (lf 1958079) (lf 1004396185324437524)) (node (lf 88521223348365) (lf 16980353243) (lf 3506497) (lf 129755190755416)) (node (lf 1507494) (lf 1941613) (lf 9150593946049359642640) (lf 846753702739410956))) (node (node (node (lf 10403029131) (lf 846777891995222072) (lf 10403029131) (lf 10403029131)) (lf 1116998273120780440) (lf 8255266875) (lf 123159127523406)) (node (lf 14429659287) (lf 120410416439435) (lf 17248952545) (lf 1004400584578973734)) (node (lf 1319067) (lf 6510321753) (lf 3260777) (lf 846758097832804360)) (node (lf 892989) (lf 16040911023) (lf 123155503644696) (lf 8707628896098669903892))) (node (node (node (lf 10470137994) (lf 129749620686936) (lf 10470137994) (lf 10470137994)) (lf 9224227824150619963546) (lf 139105067245805) (lf 136355548954736)) (node (lf 101715631349909) (lf 14430134419) (lf 3277077) (lf 1062972119015325738)) (node (lf 2214830105) (lf 860261) (lf 3383707) (lf 1062952873400696840)) (node (lf 16174669969) (lf 16846332147) (lf 136349911810076) (lf 8707709960891962720276)))) (node (node (node (node (lf 1161938600137375748) (lf 6936777505910978658346) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 93696104730989123407757334) (lf 7986667575) (lf 1785946)) (node (lf 1204243) (lf 532543) (lf 2105591) (lf 134155384815624)) (node (lf 51129237069845) (lf 51133398278219) (lf 3162419) (lf 1004423676739420234)) (node (lf 19596607492) (lf 7315742763) (lf 105562780467216) (lf 765688909446594572))) (node (node (node (lf 11208417415) (lf 9003074050948594499626) (lf 11208417415) (lf 11208417415)) (lf 66524279136281) (lf 66527500640313) (lf 113262180548666)) (node (lf 1243008891927830532) (lf 17248559293) (lf 8658067521) (lf 1004406080929234964)) (node (lf 103914386137229) (lf 139103322218653) (lf 3359063) (lf 1062972122370768988)) (node (lf 129205167055019) (lf 138554573168874) (lf 100065759117336) (lf 990868890010189836))) (node (node (node (lf 13624270987) (lf 1062950674377670712) (lf 13624270987) (lf 13624270987)) (lf 67623924949035) (lf 16980599003) (lf 119861129461846)) (node (lf 14429642887) (lf 128656686538890) (lf 3195139) (lf 1004418176765280294)) (node (lf 1826977) (lf 1153045214564941984) (lf 3482023) (lf 828755793682972680)) (node (lf 11142328850567594852390) (lf 7584211049) (lf 102265050841116) (lf 7453313349478921994260))) (node (node (lf 9731956875) (lf 35738222026781) (lf 141304224719085) (lf 8855446081551400173658)) (node (lf 101165338640532) (lf 2007251) (lf 3408159) (lf 1004423675128807474)) (node (lf 4362346521) (lf 1892455) (lf 83572547584016) (lf 6789068428839538032652)) (node (lf 131954281660560) (lf 16846315731) (lf 113261375242286) (lf 1098959680724205588)))) (node (node (node (node (lf 9799024774) (lf 8707691958588081111082) (lf 9799024774) (lf 9799024774)) (lf 135802102669463) (lf 16712130743) (lf 2064508)) (node (lf 10134659219) (lf 1581247) (lf 2056439) (lf 122604942458892)) (node (lf 51131384569869) (lf 9224371956933029609626) (lf 3522871) (lf 122609640079442)) (node (lf 1324114369164197927) (lf 15906726091) (lf 119856431841296) (lf 9002812825677532119052))) (node (node (node (lf 1188963496369373188) (lf 9002857882564526833714) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1405189058262908952) (lf 140754200477940) (lf 113262583201856)) (node (lf 10537345173) (lf 1695879) (lf 8657838145) (lf 122605479329812)) (node (lf 6936696433977169445004) (lf 778331) (lf 3490145) (lf 666609712007053320)) (node (lf 128655344124075) (lf 1957999) (lf 123155503644696) (lf 8707854071681992327180))) (node (node (node (lf 7453250302387237781643) (lf 1062952873400926268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 138001394393267) (lf 16846250203) (lf 138552827412566)) (node (lf 48929945346069) (lf 1071978770998050958) (lf 3211529) (lf 105014501376038)) (node (lf 1826971) (lf 942183) (lf 3252619) (lf 846777889042399240)) (node (lf 11745452175) (lf 17248952557) (lf 123155772080156) (lf 828743702276407316))) (node (node (lf 13892706443) (lf 4362575901) (lf 139104664527069) (lf 122604941836296)) (node (lf 6107144219) (lf 2007189) (lf 3195173) (lf 122607895248952)) (node (lf 6510092321) (lf 1958119) (lf 9150269686876188377104) (lf 8707529812508821061644)) (node (lf 1378164162030911539) (lf 2007157) (lf 1490998) (lf 9003074038853966594068)))) (node (node (node (node (lf 106501) (lf 846770195413827626) (lf 106501) (lf 106501)) (lf 7010591510958326464662) (lf 16577781943) (lf 138553095848026)) (node (lf 14161207443) (lf 1581121) (lf 2023663) (lf 1098955282677489676)) (node (lf 85837127663781805736230924) (lf 53332555816989) (lf 3350935) (lf 120959097602136)) (node (lf 12282290311) (lf 16846250187) (lf 138548129792016) (lf 8707691942095406694412))) (node (node (node (lf 2885787659) (lf 1062947375842918450) (lf 2885787659) (lf 2885787659)) (lf 12416639129) (lf 140754200477880) (lf 131954281152576)) (node (lf 5838921751) (lf 126458200178822) (lf 17249050817) (lf 1098983322371915796)) (node (lf 8117414155484147122316) (lf 1827035) (lf 3260771) (lf 76972793364488)) (node (lf 499755) (lf 16175194319) (lf 105563317338136) (lf 6936723450620822208532))) (node (node (node (lf 86321394720907) (lf 1098981670956892220) (lf 86321394720907) (lf 86321394720907)) (lf 138001260109995) (lf 68727329366077) (lf 138553095848026)) (node (lf 48932092846101) (lf 7584096273) (lf 3326217) (lf 105014769680426)) (node (lf 1564815) (lf 1990891) (lf 3187075) (lf 1062950674377408520)) (node (lf 8781505959233624260750) (lf 7852679219) (lf 8265006121918684200988) (lf 7748479269057321205780))) (node (node (lf 7600842263877932630150) (lf 106115557187741) (lf 9445872513900345131228) (lf 122606686879752)) (node (lf 12550643867) (lf 16577650899) (lf 3162407) (lf 105015977639996)) (node (lf 15100813469) (lf 1892519) (lf 95667175669776) (lf 747674509863337996)) (node (lf 133603213631667) (lf 139104933028083) (lf 1523770) (lf 9002812839971183280166))))) (node (node (node (node (node (lf 155653) (lf 8707709970787567370278) (lf 155653) (lf 155653)) (lf 1089973376620322962) (lf 2023543) (lf 138551351017536)) (node (lf 9731956877) (lf 138551351550138) (lf 9445872510601273245884) (lf 14965997576)) (node (lf 14698111115) (lf 53332287348761) (lf 3408175) (lf 1062954528037240892)) (node (lf 15100813457) (lf 1621361844068098148) (lf 117657408552976) (lf 6936741460621285212172))) (node (node (node (lf 2617319431) (lf 1098971775352111146) (lf 2617319431) (lf 2617319431)) (lf 1515577) (lf 66528306077753) (lf 138550679928886)) (node (lf 1243008891927830546) (lf 11806492703664705568800) (lf 9445859000902036996286) (lf 1004400583371014164)) (node (lf 103914654638229) (lf 139103053766813) (lf 3522881) (lf 134153237332056)) (node (lf 1400875) (lf 8389533805) (lf 9150666003643397701648) (lf 8707709956493916209164))) (node (node (node (lf 11476770955) (lf 8707709980683172020280) (lf 11476770955) (lf 11476770955)) (lf 1531963) (lf 8255135803) (lf 131955220676686)) (node (lf 12282159251) (lf 129206509461643) (lf 17248952513) (lf 1004403883113906214)) (node (lf 1319063) (lf 106390194929471084095537184) (lf 3309929) (lf 990873288056143880)) (node (lf 892941) (lf 16040714415) (lf 131951596797976) (lf 9002776801278559600660))) (node (node (lf 10470162573) (lf 9224227823600260169882) (lf 139105067245757) (lf 138554572243056)) (node (lf 828750302635278484) (lf 16309248211) (lf 3293461) (lf 1099000916034355242)) (node (lf 2214830097) (lf 7852630117) (lf 3441023) (lf 120952453791752)) (node (lf 1581201) (lf 16443662515) (lf 138548935098396) (lf 9002857866071852417044)))) (node (node (node (node (lf 1138823) (lf 9002812842170206535722) (lf 1138823) (lf 1138823)) (lf 101717107957927) (lf 16712130803) (lf 1835104)) (node (lf 3422724115) (lf 516155) (lf 2105583) (lf 1004384090159480844)) (node (lf 33537050976269) (lf 9224371956933029675210) (lf 3359031) (lf 122609103339594)) (node (lf 1368103) (lf 7181262891) (lf 8265006115321614434320) (lf 8707628891700623392780))) (node (node (node (lf 1237127) (lf 828760193877082162) (lf 1237127) (lf 1237127)) (lf 66524816023577) (lf 113643749955258445950812216) (lf 119859250413626)) (node (lf 86321931657363) (lf 9445602264933595545760) (lf 8658034785) (lf 1004413777510744084)) (node (lf 121506572181645) (lf 16980353181) (lf 3424599) (lf 1099000919389798492)) (node (lf 129204361715851) (lf 16108069098) (lf 105563317338136) (lf 76972793987084))) (node (node (node (lf 11476885643) (lf 945859281747066940) (lf 11476885643) (lf 11476885643)) (lf 94905178124558541550600218) (lf 16980598971) (lf 123159664394326)) (node (lf 14429905047) (lf 128657491845258) (lf 3219847) (lf 105014501244966)) (node (lf 1269911) (lf 1153045214564941984) (lf 3178869) (lf 846770192460890120)) (node (lf 11142328850567594852366) (lf 7584194665) (lf 105563585773596) (lf 7748461254658811691028))) (node (node (lf 9731956871) (lf 68723839311931) (lf 141304224719037) (lf 9150593986731289870426)) (node (lf 101165808427158) (lf 1728661) (lf 3490079) (lf 1098983324385181746)) (node (lf 6509830169) (lf 7449944167) (lf 83572547584016) (lf 6936642381429482881036)) (node (lf 1466419) (lf 16846315699) (lf 123156980039726) (lf 8707854076080038838292)))) (node (node (node (node (lf 872488965) (lf 9002839863767970807850) (lf 872488965) (lf 872488965)) (lf 100617327796375) (lf 16577880279) (lf 138552290541646)) (node (lf 10403094675) (lf 1564859) (lf 2056431) (lf 1004423672578670604)) (node (lf 85837127663781805736280084) (lf 9224371956382669815962) (lf 3277113) (lf 1004423677276291154)) (node (lf 1324114368627269638) (lf 15906726059) (lf 123154966773776) (lf 6936804511016068513804))) (node (node (node (lf 1188963496839159814) (lf 9002920932959310135346) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 12953526455) (lf 1153058410315284664) (lf 117660629778496)) (node (lf 85772108734610) (lf 1892567) (lf 17249050873) (lf 1004423673115541524)) (node (lf 8117288054694580748428) (lf 778327) (lf 3514795) (lf 765688905285599240)) (node (lf 128654538793098) (lf 7449731119) (lf 131951596797976) (lf 1062926485121990668))) (node (node (node (lf 1155085) (lf 1098981670956761148) (lf 1155085) (lf 1155085)) (lf 103916399583387) (lf 16846250171) (lf 123159932829786)) (node (lf 31337759301641) (lf 7584096335) (lf 3227913) (lf 1062972118746890278)) (node (lf 1237135) (lf 1594336947366314084) (lf 3375481) (lf 909828284765110280)) (node (lf 16040452267) (lf 140753663541484) (lf 138548935098396) (lf 8707691946493453205524))) (node (node (lf 11745222791) (lf 8389140541) (lf 139104664527037) (lf 105013292728328)) (node (lf 6107389979) (lf 134155184259220) (lf 3260709) (lf 1004423675531460664)) (node (lf 10805813401) (lf 16040911015) (lf 85771570872336) (lf 9002677717688710758412)) (node (lf 1378164161762451474) (lf 13724936103172250681444) (lf 131953610063926) (lf 6936741474914936373286)))) (node (node (node (node (lf 172037) (lf 8707709972986590625834) (lf 172037) (lf 172037)) (lf 9076653869361651925158) (lf 16577650871) (lf 131956428636256)) (node (lf 12013756563) (lf 11806208975238779568160) (lf 2023647) (lf 1099000914021089292)) (node (lf 86322065875085) (lf 68725718605853) (lf 3375425) (lf 122610311200856)) (node (lf 15503646887) (lf 16846250155) (lf 9150512881256066826256) (lf 9002839847275296391180))) (node (node (node (lf 5033271307) (lf 1098976173398753330) (lf 5033271307) (lf 5033271307)) (lf 16711622839) (lf 140754200461496) (lf 138551351017536)) (node (lf 10268893331) (lf 58829979639883) (lf 17249018097) (lf 1099000914557960212)) (node (lf 8117414157133615890572) (lf 1827031) (lf 3342691) (lf 1062926485121237000)) (node (lf 352269) (lf 16040943823) (lf 8265006119719660945432) (lf 9002758786880050085908))) (node (node (node (lf 85771571798154) (lf 9003074060844199149628) (lf 85771571798154) (lf 85771571798154)) (lf 7010609527555859234970) (lf 68727329235005) (lf 131956428636256)) (node (lf 31338296188937) (lf 50033618214931) (lf 3195149) (lf 122606955724842)) (node (lf 1826959) (lf 16242262246) (lf 3219847) (lf 103359999082504)) (node (lf 1581231) (lf 7986896947) (lf 119857237147676) (lf 846758099712180244))) (node (node (lf 1187857) (lf 139101174472891) (lf 9445872513900345131196) (lf 105014769303560)) (node (lf 14698127515) (lf 14430134423) (lf 3211559) (lf 122608163684412)) (node (lf 10805780625) (lf 13282196226605860044900) (lf 100065222246416) (lf 747674510937079820)) (node (lf 102266796662930) (lf 16712114419) (lf 138550948364346) (lf 828753596807315494))))) (node (node (node (node (node (lf 155655) (lf 1062940778773020710) (lf 155655) (lf 155655)) (lf 1499191) (lf 8121147479) (lf 1687630)) (node (lf 10805715085) (lf 1135012671898730652) (lf 115457138689183988937637950) (lf 122610311200776)) (node (lf 14698373275) (lf 66526426882073) (lf 3440943) (lf 1099000917242314812)) (node (lf 15101075617) (lf 1925227) (lf 123154966773776) (lf 765688908372852748))) (node (node (node (lf 11208351879) (lf 8707854088174666743850) (lf 11208351879) (lf 11208351879)) (lf 35737953558553) (lf 66528305946681) (lf 105565599039546)) (node (lf 1243006692703223812) (lf 12953559225) (lf 8658067569) (lf 1004403881905946644)) (node (lf 103914654638221) (lf 16980386013) (lf 3547567) (lf 134155384815704)) (node (lf 3959808043) (lf 139104396091627) (lf 7084252369413516525592) (lf 9002857861673805905932))) (node (node (node (lf 13624254603) (lf 9002857885863061717048) (lf 13624254603) (lf 13624254603)) (lf 33539064487979) (lf 16980599027) (lf 136353267253326)) (node (lf 14429642899) (lf 128657491869899) (lf 17248821441) (lf 1004406082137194534)) (node (lf 1319055) (lf 140752589668572) (lf 3342697) (lf 1098959680723648520)) (node (lf 1351139265865924620) (lf 8855513644349823500462) (lf 136349643374616) (lf 9002812830075578630164))) (node (node (lf 3154255887) (lf 1548349) (lf 139105067180253) (lf 9150593980134220103758)) (node (lf 87971199107220) (lf 1089990970954113170) (lf 3391773) (lf 860290894866645042)) (node (lf 4362346525) (lf 893029) (lf 3506559) (lf 129749620686856)) (node (lf 1974465) (lf 16577880275) (lf 138550143057966) (lf 9002920916466635718676)))) (node (node (node (node (lf 1204359) (lf 6936804527508742930474) (lf 1204359) (lf 1204359)) (lf 101717107957911) (lf 16712130791) (lf 1966192)) (node (lf 5570207763) (lf 516151) (lf 2105567) (lf 1004393985764278284)) (node (lf 51129237020685) (lf 8191345281055680184474) (lf 3424567) (lf 1099000918181838922)) (node (lf 30239724199943) (lf 16040960235) (lf 113259361976336) (lf 9002776796880513089548))) (node (node (node (lf 1368199) (lf 9002839868166017318962) (lf 1368199) (lf 1368199)) (lf 1405158271937331224) (lf 136905775554745) (lf 123157785346106)) (node (lf 10268876947) (lf 1761487) (lf 8658034753) (lf 1004418175557320724)) (node (lf 121508719730837) (lf 1135030266232520860) (lf 3318163) (lf 129757338239080)) (node (lf 129205167022219) (lf 16913375466) (lf 1245208) (lf 1062926485121859596))) (node (node (node (lf 13624369291) (lf 990895278289256508) (lf 13624369291) (lf 13624369291)) (lf 103916399648939) (lf 16846315739) (lf 131955757547606)) (node (lf 7896026202252887867526) (lf 1053962173398212746) (lf 3285391) (lf 122606687289382)) (node (lf 1269903) (lf 140752589668512) (lf 3277173) (lf 1062942977795899400)) (node (lf 11142328850567594819598) (lf 8657969257) (lf 1277980) (lf 828743701202665492))) (node (node (lf 13892722831) (lf 4094124061) (lf 141304224653533) (lf 9150666047623862812768)) (node (lf 101165808427156) (lf 2007261) (lf 3522847) (lf 1004418177973239864)) (node (lf 4362346513) (lf 7986815079) (lf 7895891089861657165840) (lf 8117234002149041668108)) (node (lf 63225878470707) (lf 16309182643) (lf 8043744282121173909550) (lf 1062930883168501780)))) (node (node (node (node (lf 1409359877) (lf 846770194340085802) (lf 1409359877) (lf 1409359877)) (lf 135801968418983) (lf 16577880247) (lf 123159664394326)) (node (lf 12013707411) (lf 1564855) (lf 2056415) (lf 105012756545548)) (node (lf 85837127663781805736280076) (lf 1810525) (lf 3391803) (lf 122609640210514)) (node (lf 1324114369164140550) (lf 16040943819) (lf 131951059927056) (lf 828739303156154380))) (node (node (node (lf 1188963496839159812) (lf 945853784188928050) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 106115288719513) (lf 1153058410315284664) (lf 119859653066816)) (node (lf 3691192343) (lf 1761415) (lf 17249050865) (lf 122605479460884)) (node (lf 8117414157133615939732) (lf 778319) (lf 3162467) (lf 846753699786227720)) (node (lf 128655344099466) (lf 16175194347) (lf 136349643374616) (lf 1098955282677825548))) (node (node (node (lf 1946296333) (lf 990895279094595644) (lf 1946296333) (lf 1946296333)) (lf 138001394393259) (lf 16846119099) (lf 131956025983066)) (node (lf 31337759285257) (lf 6510206993) (lf 3260681) (lf 1098983323579875366)) (node (lf 1564823) (lf 1925351) (lf 3449251) (lf 990893079265738760)) (node (lf 16040452263) (lf 1990771) (lf 102265050841116) (lf 9002839851673342902292))) (node (node (lf 13892706439) (lf 68723839311901) (lf 139104664395965) (lf 122605478772744)) (node (lf 10537361555) (lf 1761367) (lf 3309861) (lf 105015709335608)) (node (lf 10805813393) (lf 2023655) (lf 7084252365015470014480) (lf 6272640659568023879692)) (node (lf 1378164162030886930) (lf 1675405039932162148) (lf 136351656640566) (lf 8707628905994274553894)))) (node (node (node (node (lf 1105927) (lf 9002857878166480322602) (lf 1105927) (lf 1105927)) (lf 9076653869361651925142) (lf 9150697582724241866934) (lf 138553498501216)) (node (lf 14161240211) (lf 11806492703664705601592) (lf 2023615) (lf 860278798225293332)) (node (lf 103914386186381) (lf 68725987057693) (lf 3408193) (lf 12818645080)) (node (lf 1035927981531652230) (lf 15772246187) (lf 8265105194513416765456) (lf 846753701665669132))) (node (node (node (lf 5033517067) (lf 9003074055346641010738) (lf 5033517067) (lf 5033517067)) (lf 12953526425) (lf 2056315) (lf 117661569302606)) (node (lf 10268893319) (lf 1486246157188972619) (lf 17249018081) (lf 1004396186532397094)) (node (lf 270363) (lf 1827023) (lf 3178857) (lf 1098955282677071880)) (node (lf 892971) (lf 16040943791) (lf 113259898847256) (lf 6789167512429386874900))) (node (node (node (lf 85771571798154) (lf 1062960569982451786) (lf 85771571798154) (lf 85771571798154)) (lf 9224227824150620029098) (lf 114852675792889672658419772) (lf 136354475212896)) (node (lf 48932092846089) (lf 14698602707) (lf 3244301) (lf 1004423674591936554)) (node (lf 8191210140627507527822) (lf 7315726437) (lf 3391869) (lf 990895278289027080)) (node (lf 1433745) (lf 8255332403) (lf 123155772080156) (lf 8117414150532183326740))) (node (node (lf 1140973577) (lf 139100906021021) (lf 9445872513900345000124) (lf 122607894986760)) (node (lf 12550627475) (lf 16577650839) (lf 3391789) (lf 990896933999181884)) (node (lf 12953329817) (lf 1621357445551800420) (lf 105562780467216) (lf 8707610877302113878028)) (node (lf 133053390700723) (lf 16980549875) (lf 1572928) (lf 846767995316830246))))) (node (node (node (node (node (lf 155659) (lf 1062940778773151782) (lf 155659) (lf 155659)) (lf 93696104730989123407855638) (lf 8121147447) (lf 1753174)) (node (lf 87970662170764) (lf 138551351550108) (lf 2105595) (lf 14966128648)) (node (lf 1286173) (lf 66526963769369) (lf 3457327) (lf 122609103208522)) (node (lf 8265006124671490523280) (lf 7315742795) (lf 138548129792016) (lf 8117333081340843999244))) (node (node (node (lf 1171591) (lf 1062942977796407338) (lf 1171591) (lf 1171591)) (lf 66524816023607) (lf 70926621024313) (lf 9298023806540972556346)) (node (lf 1243008891726479364) (lf 12953559201) (lf 8658067553) (lf 860290892853379092)) (node (lf 121506840682637) (lf 15101304989) (lf 3342667) (lf 122610311299164)) (node (lf 102816082649227) (lf 138554573168874) (lf 8264843990133075312664) (lf 909804097522712588))) (node (node (node (lf 11476787339) (lf 101162049798200) (lf 11476787339) (lf 11476787339)) (lf 32439015923739) (lf 16980599019) (lf 138552290541646)) (node (lf 12282159239) (lf 119860593516682) (lf 3162371) (lf 1004413778718703654)) (node (lf 1564833) (lf 123709958095008) (lf 3285391) (lf 846767993437601800)) (node (lf 1433647) (lf 1974385) (lf 9150666008041444212760) (lf 6936804515414115024916))) (node (node (lf 5301985295) (lf 4362575931) (lf 139105067180221) (lf 9150666037728258162766)) (node (lf 828750302635278484) (lf 1810643) (lf 3490077) (lf 105015306551346)) (node (lf 6509830173) (lf 958565) (lf 3539327) (lf 6272559594774731063308)) (node (lf 1974417) (lf 16577880243) (lf 105564793733166) (lf 990873288056700948)))) (node (node (node (node (lf 1204363) (lf 828755795830571050) (lf 1204363) (lf 1204363)) (lf 135802102669491) (lf 16712130775) (lf 2031736)) (node (lf 3422773267) (lf 516143) (lf 2105535) (lf 105012756414476)) (node (lf 51131384569877) (lf 9224371956933029675162) (lf 3473719) (lf 115461539430482)) (node (lf 56628540203047) (lf 16846266603) (lf 117657408552976) (lf 801717706465624076))) (node (node (node (lf 1188959098322862084) (lf 8707709977384637136946) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1405189058732695606) (lf 141303956283577) (lf 138550948364346)) (node (lf 10537312403) (lf 1892559) (lf 8657969217) (lf 105013293285396)) (node (lf 121508719730829) (lf 794719) (lf 3408225) (lf 134153237332072)) (node (lf 102266259726474) (lf 16913400045) (lf 117657945423896) (lf 1098955282677694476))) (node (node (node (lf 13624500363) (lf 103361073053756) (lf 13624500363) (lf 13624500363)) (lf 103916399648923) (lf 16846315707) (lf 136353804124246)) (node (lf 1253401) (lf 5302214671) (lf 3178761) (lf 1004423674323501094)) (node (lf 1564827) (lf 843877) (lf 3342709) (lf 1098976173398310920)) (node (lf 11745452199) (lf 16175194349) (lf 113260167282716) (lf 8117396136133673811988))) (node (node (lf 11745222795) (lf 8389107771) (lf 141304224653501) (lf 105012755791880)) (node (lf 1269787) (lf 1810581) (lf 3178789) (lf 105015709204536)) (node (lf 6509830161) (lf 7047274535) (lf 8264825971336519286800) (lf 666609717644263436)) (node (lf 1378133375436873746) (lf 9224480056519836713138) (lf 105565330604086) (lf 1098959680724336660)))) (node (node (node (node (lf 73733) (lf 8117414162626811232298) (lf 73733) (lf 73733)) (lf 135801968320663) (lf 16577781975) (lf 131955757547606)) (node (lf 12013723795) (lf 1564847) (lf 2056383) (lf 122604942589964)) (node (lf 85837127663780156267462668) (lf 68725987057755) (lf 3522875) (lf 1099000918718709842)) (node (lf 12282355879) (lf 16040943787) (lf 136349106503696) (lf 828739304229896204))) (node (node (node (lf 1138699) (lf 1098976173398622258) (lf 1138699) (lf 1138699)) (lf 136902151184567) (lf 136905708437688) (lf 123158187999296)) (node (lf 5838675991) (lf 1892487) (lf 17249050849) (lf 1062972117538930708)) (node (lf 8117414157133615939724) (lf 1843423) (lf 3195235) (lf 990868890009567240)) (node (lf 1053944579064422538) (lf 16175194343) (lf 102264782405656) (lf 9003074034455920082956))) (node (node (node (lf 9887580933094851559428) (lf 1062952873401057340) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 102816351084699) (lf 2072701) (lf 136354072559706)) (node (lf 48929945329673) (lf 7583948817) (lf 3293449) (lf 1099000915765919782)) (node (lf 1826967) (lf 1990887) (lf 3539321) (lf 101162049536008)) (node (lf 16040452239) (lf 7852679251) (lf 105563585773596) (lf 7453331363877431509012))) (node (node (lf 13892968591) (lf 8389107741) (lf 139104127525053) (lf 105014500835336)) (node (lf 10537361547) (lf 12618104422856315822102) (lf 3326245) (lf 1098983324787834936)) (node (lf 12953329821) (lf 16577781927) (lf 8264843985735028801552) (lf 6936723446222775697420)) (node (lf 102816619585683) (lf 1675407238955417700) (lf 138550679928886) (lf 9002776811174164250662)))) (node (node (node (node (lf 1006706695) (lf 990885382684606506) (lf 1006706695) (lf 1006706695)) (lf 9076653869361651826838) (lf 2039929) (lf 119858981978166)) (node (lf 14161436819) (lf 96718788228421268288241696) (lf 1958111) (lf 1004393986301149204)) (node (lf 121506572230797) (lf 15101305051) (lf 3440961) (lf 14966128728)) (node (lf 1515687) (lf 9224444023324234301610) (lf 9150548910053085855760) (lf 8117414146134136815628))) (node (node (node (lf 9597722763) (lf 846777890921480248) (lf 9597722763) (lf 9597722763)) (lf 16711622809) (lf 8389615707) (lf 119860592590926)) (node (lf 12282175639) (lf 129207314800843) (lf 17249018049) (lf 860285396503117862)) (node (lf 86441664369572614215221262) (lf 1843297) (lf 3211625) (lf 828743699054886920)) (node (lf 499725) (lf 16040911055) (lf 117657945423896) (lf 6936741465019331723284))) (node (node (node (lf 9664831626) (lf 1062970465587003480) (lf 9664831626) (lf 9664831626)) (lf 9224227824150620029082) (lf 114852675792889672121417788) (lf 138553498501216)) (node (lf 101715094462613) (lf 16309215443) (lf 3195157) (lf 105014769811498)) (node (lf 1318945) (lf 7852597349) (lf 3416479) (lf 103361072824328)) (node (lf 1974447) (lf 16577896691) (lf 131951865233436) (lf 846758100785922068))) (node (node (lf 1140957193) (lf 139101174472861) (lf 9445872513899808129212) (lf 105015977410568)) (node (lf 14698111123) (lf 1108007568553951382) (lf 3522861) (lf 1004423675799896124)) (node (lf 15100813465) (lf 1621361843598311524) (lf 1179664) (lf 9002758782482003574796)) (node (lf 133053122240658) (lf 16980582645) (lf 131954281152576) (lf 8117414160427787976742))))))
set_option maxRecDepth 524288 in
private def p15439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x248e210860e9243010c0d7491f814a221444a491d8036246e052888503112466247849d0869245e1fa853b09e51afe14982950112022c0fd86be91b70fac46d491581820392489c01706ce2446018855b031121fe0ae809910fd243e0828455061d23f61ff843491df01a4035801091c3106411048d1897a220244ec0431139082611480b5080e0822336c4050855027618385c48133027404c815c8ccf0a4c07c815c8ccb03e4130440990d6238205cc0b90812168e468851e8b3706cc1dd88ee8ac30b4c32245158a2a19b42d182d50ccd145628a82d905ae199228ac5a105a6166a221c0b911f903ce0b881a504ce110c07985610496145428e490d8086242e1c981b291bf09f446f490981f222f2056c0ad0021241e16e82fe832b008c0ca4905873606d2481c2830269240604a81fa91ff144424248fd8812081a47dc48709160c440a6887c91f3132c29a48f782ea03b247ac79f00fe1d72479c179068d23c60c1834691df0e7443e48ed89820d12073c0bf01cd23ae0c1834891d3079c1d748e783ca0eba472c4e70a410f9e1f3841c91c703d407b801091c3084c0ff48df81f217d246ec0f5015e04d2209c4130945236e1f384a287670ecc0e548d986fe235e26584f0869312dc1a448d5872606c2469c4c1112d117e150845f0a8e1472468c52b05ed0ca625b8328919f115418944e9817e0872272c4e509d1233607984430495232e3c281c3104123261fe8478913302f40724863828a054c072460181f60c422b3c14d010d0c9e0bc8327068d15960b980b10265158e0828455062115760c1888086530ca42ae456189620a822afc04500c10d2e0c1834a8abb05e41a5452f82a603aa1a1c34308be151c2974559854a0a1a2aac047009e21f229cc13f0a7115460b988c88a9b0ee41e94549813e0fb41004349866e0d22223c447113114ce14786008a4b103421842a385120a8a0e5c28f039508261468208839b0a3c0e641c9851e0722291c28910c50a7e144829e853b0a2414e429b85120a6a264c5250991146629285228a2f149428b45118a4a144227fc52509fd04fe299813e89cf14cc27344f78a3213da26cc51909b1141e2a485068a57155429545478abe157228ac55f0a2913f62af84fc8a531584294450b8ac2142a29dc5470a99144e2a3851289bb154426e44ed8ab213b2263c559098d12162b384848a73159424245378ac612121a9c53906a514d629b835289db14d41a944eb8a760d4a09fc4eb027d1326276813e8013132400444c7898e0022125c28b04950bde19982f686870cbc1a1473782e21cda398c2930e61220e19c8882869b0cdc1a648bb852222ea45ac33b116922f614988bc91570fb4455489782f2225a171c33905c5076614b81d886170ce4185421b852a086a10fc295043d088614a822084c70a4c131425d8526097212dc29304b50bfe19d82fe84330a5410c421d852a0872155c29105550c4e19c8312861f0ce4187430d86720c32188c33906210d1e19b8346868b0cdc1a2434b866e0d2a443c33b110d222614a8888919302c407244e989d204fa286c5550a19231e0e888c5808e06ca1bbc3770865230e1d2835a8e8700b41bc82b880e701cc03780108e6f0cbc258834286930c941a4473188960972088c3b7076a0d6a086c10d0e6e043c08887308e6f1d0c0858736821b1d0439a810d0eb923060e781b0917f1224248847884bf0a4c12f40e38282052c071488d911a05cc0a5813486e70ddc1b984a2917b112c12f4899896a226245dc4b9055522e61bf8749806214b62a184d78a5a135a300c0650399098614982608beb0a4c22582608bdf03e409b45b5873a013c0da43bd87820ef41ad434d89820d322d5c7490f7a035c40745a98b5216ac2f7822b0be916ae11282290c0116a62da85a9044e16aa45bc491090e10e232ac6550cc60c5c32d48b581820bfa459c14102960392271c52d09c522c62398400915f12e423f48ad914212cc25144c5867a0cec15c4185898a0612284c5590a11061619b8185069903b6036808681d303a40a180ec9157027c1724207851a081a454c045058d229e19d80c5002203d40ae458d85b20b4c2c648a58a3614062b085009147051c0ac808689cb157c27248a1888e1116222835a85a30cf403b82d0913f011416542e3889a0b8c18745318a4214cc298489d8122004244dc29308a622661da84a2912f0cdc193834882770fb404f81fe827304e40a0813a912b0d840c44893805e156e27884d18ab6134221dc44b094510de21d8489086d224603d805e911f11dc1d7488d82e6039a445c45907ed1336266854d07ed222620d80cb0439221e20d80cb05fd029e053888589e613862a384e0910711241874881866e0d3243dc39d009e0b22049c043039e06ca02dc0b3001e0244042805a8123024c048815c8a7f0bf420e44f986de21ec1bf84838a7e13e2168c3c305a112062408487090521fe015801090fb0cf4168487b80020dbc0c9453f8ab214f2265c4cb0a7d13ee2ad84fa90f3156427c40c5818a03240084877818e030c00840bd817a02ec00842a185120a8243ac09503fd21ce1f181fe90e3050c0a581368b8b171432e83030c9d21be0b980bf01d521b60a2814d026d21ae1ab81f9033921a6012802902b9219e11c80bf01d1219600b801b00321cc2431c171053d) (ReplayFast.packedGroup 6 0xce449380cf0d0e0d844bd83f308421b6c38387110d060e2c1eb8017004613aa1f9c68706fe150429d8239092a054443a890107aa098409483f308ae156224fc3610d1a1a4433884210b610aee49186cc832306441a9854b06f60aec24f454b86f60b6c343848d066e0cec24d84310d2210842e2449f812a12542468151016604ac094826108fa250410042bb86a602540a48151072624340d882ef049a1b820c8c353012a25ec1bd82db093e12540ad848d067207644c381910d1a1b2436380b3025604a4367847d0d8a0c2422d86188323071c343836106f6123424d82bb084210c41bf853d10f2064410281db04810aee1a9837b05b61a1c348809512f6125424680b3025604a423e82bb07ae1c4215dc36105761bec22d871a85771c1c19c833d07ee1864309854b057613b230ac043036517861c980928b63005c01188b88a6b005c011891087130e2430a85b087130c0418385ae86f70bc41a9c2db0d160e2435b83530672249c35582ed0d5a1aca1a9c6bb0d460e2435b868706c2193c2f0853506a6132c29d86b108420dec1f983c708ae0eba2f0c33905b61a2c1c486b7124e1aac1c2838b0d42010c0d983ab03c3078402f43898cd21a1c1b083890c9e1aec351853509960f2c2f0837a8d5b0ba4356830912a90b3619c833d008a0b321c4c38707121aac4c386a08cd31c2c1d082db0d161a1c24f848d066e0ce417686b311521aac18483d3079624c43344955866e0ce4329893186821ac2454c339067a22a2351c33b06720f5c1ec86ad11561a8a473c04300c11cb60ef83a88e2f003c05946e1826e02ca16dc2db0e2e261c370472783d2067c0ec46e1838606ec370471792e60b6a32bc09501651456214851485b7195c17782da8d530e2c276469f82e212c415185310e6d195e029815b02ae0cdc0a486750d620394043807f0ad6163c18185928b7f10842df45e188421ac216dc0530292054435482db0d6604cc2f0464f86760cf41b787430d3d178635d8687091a0cdc24d86b10862108432b85e10632197216dc6a905b6193c38b82eb091a126c2188727066e0cec32b85c50cba02c418c85e08caf0ce432b472786721c4418486568e2f0b6c354864f05d61a1c38b84210e220c24029815b02920ce4341808700fe164238bc33706721c9438b83090ca60cec19c83010c91193e343870d0e4e193c21087068e4f123424d84308c9f1c1c19b83410cb9134e26980568b430cec19e87430d99150e19d833d0e861b5a16dc6a90e1200ec39686870e560d7c246849b05d61c4c218871b08421c9c19b833b06720cf432787430d9e1a14011837f0a7a150c26384d705b61684018464f8676193a396c0130d091c9e19d833d06de1d0c367471f87260ea2354c2f100a605240a8813303861adc354847311ce0a1a354c1bf0d511c2e17486ac8d6b0254100469787c62552343c70b0d2e0bc438f86b501ae1a1a269c4d3005d1c2e3858697066e0cec38f8305060e192a385c697019e123419b833b09361c7c21885c489d724c427546978e1616b40ab81490d2e039238ac60b0b9a0c64304470b8e4e0bbc4c046978d2e1c2c175871506120cdc19c871f0682194a34bc339067a1cb445486968e5b25cc0e1872c930f0ce419e804f073a0b324c2c09513070f8c10049818b5a055c0a480e492ff0b4c2e1497d849a0a0a4bdc33b067222aa4bcc24d05010ece110824080cf019c1d9458f8676163c19d833d12f20b5431e4979866e0cec32544dd85a618f2269c4dd09a525de139845e8c2b0c1430a49758e861a324b9c339067a25c61c882c492df1154082826088bf12a421f845e92db12ec21c443b896a10ea2cfc239043d159e0a085668b3b16742cf43f586be0fd2468c18311a125ae12181b492d3077c0d9496783761d324b2c3590369258e25d843112c312641e9495f87260eb24aec3930755256e0e7890a92b30e44164418f831e07d24abc36f0046064a4aac24d0401254e1b7819489f713ec0044951809a013c130418f8a1213ba0c6c67705260a5c0c7818d09d6131c1c28037036d253e06b80308aaf0e441d64519895a10ac2ab85190545253625682a29297041c1404949801e017a4a3c00b00bd251608380629287003c02e488b801e018236ac3d71115153e36a854e92830d641d6493f804600c246cc293052e0e4c46c493d87960df249dc297052207a249cc02f0a5b14b41be493788520dfa339c01b002e19ca49ac08d014924ce094806092631364018492f86aa0eb21d3c355074d24b61aa83aa9257006c06a8910923f0d6420048f988e6249246cc043036d235e00b88948b7f23e41bf42f591ae0df204ec2f50c9602742df471d89de062217ac2f50b8a0c0418285c08cef1c7433b466b86c2236444a45a1860619aa2cec305060e16722cfc59f0ae20c0c2d0472f8116247a38ec295052e1bde1bc802d03391bd637a86f70e46108c38e46f78852109439746f58dde1bd421086f69253006c06a891e924f0e4444f48e58016017236ac4f70311044e472811287eb10841fa43ed85260a5404f83ed04051b460c484cd09e51b2e149829712411afe149829711a91a761f181fc8cef1b4436a869d0d7e006c44a84f509c6029436580d70ced042e098810b04d7172c2e4826b0ba52496149829105051b56368848f093a0bc436a86cb0862)) (q (ReplayFast.packedGroup 6 0x127c1a380930de6108c27c866a868f0cd41b383330036062405384f304ee1332199c08d01160cca19ac3d907ae0cce374897b0e250cc61fd835a865f0a5c1e084a2820723ec19a83310c7e0ccc19a88fb065e040c16e863c82070d1c0a0831f061e121c1a240ff820603fa197c335065e190447dc2ad06660cbc47d864a933f11341ad82bf06210d1e18f834691f726bc18f8345068e23ec0a082bf05c60abc1ad40ff81fe0042467c4b7133d114608288ce889b1134228835a937f0ee443e49bd87220d6a4ddc4f711ad26e61e784a2936f23ac1d749b58772245e25d83d2912b19ac44a8351122d26ce022805e936300fc022887c935f0cd419883330c7e0ab432449ad898215324d5c429070526a6009802e8aab0ee42aa890a934f0a5420884a282ff05fc1a3486990d20672482c2551209269646d81fc87d30fa41f284a287c30f841ef84a2822b058c13b805502291bc622582628ddf1bc4377815c896308ac151c4b102e20a8c4d1c51f0a561b124d0c40d08160d6a4cfc325068926762078430933712cc1ff85250a6213141e9840b11851b1605b83050d8916d60f48077078616d41684479896611e237ac6f50c1d00d61fc84c4806700d40008032933312f41a2499786ea128a2dac5b503b121be11c886e932305b415042c587320b1236ac38f07511026249848707a506464448549110d02a61ff84c48147064434340038152000c051436386c61b52114c097081102d611480b486471124191418f8836063a484c27d1211206e40d878383821e0a4c0c9810f651e0e0e181bd0f05232e3d081bb1031060e465899081db060c07649958b720c0c31949938f3206ec408473383861cca4c8c82103761eb24c7c17b010d26361b38974931706fc0dc877493131e740dd881487ef0f5c1fb4733837a1cca4c0c1bb104d259e4b3873a92eb008c44948cb837a232a4b9c3651127005c44981888b7706e442845a586ca06222bec57d0b4a16ea4b5c1c30f41206e3d181bb103522f61368624895f12bc151473781ae1f1a388c7310e2222f22d3c14302a6021a2bec5a502d205942d34561920e0cb2287c5610cc1002626580088a0f141c287457b8e6e18ea2b4c60f0afa08ac2b442278afa183c113857a92ab0b6431c459d819e1672464c4930916232214fc4af053d24f61b882b88b4b05c40b3816b0b4906de1cb81b68b7716ec0b085d8926318e431b82d30c6124a6020803f02b9246e1cb81b29223012c0ae48b982360182454c2010441229618b860891230e5c0d84737863618d2397c3a30c211cb61ab835907891c4608081b28e1b052c441470b871a0ea2275c38d07550efe1df84ea8e0f047c030470585be221a371c17f06991b8603c815c8aeb059c2ba43238646180236bc24d03611b4e2f582d50bd11b2606582208a63122c24c8430840f0c7413a8530816b02d410346c789a20022362c40505ed1aee12b815c831f032c10f413d81361aea08cc3d9031d045e08b813d02311b0e1d1863a8d83041413146bd86de255c241c48306f91aee12782008d6f010408e80608d5b04bc03146ab812202ca354c32b00c514c639b85310a451a8e09486a1928602ca34dc09905c9142e021805e8857142c215468d812e07fa2a9c2610cca0404030442b8aa610aa345c395059514ce0b6853286bb0d7449e4409805210222a0c09b0a810d4e18c835288770a4c21d459f817e167a291c4b10a4519e61418671850e03e413146298c5a0b543144207880e081a336c02702b914ce14d88a50a6519a60ba806b02b9150e04580a68a8305440a7852991b60802275c3bb06b51316259843086a703c40b38114814f006c0538188859b19b42948552832315041a9819105d613aa0c8c6710a860f5c2a0835305b606441b0849f092a123419d8339067a1d0c16689270d8e1314276838507161af402181b505de0eb4030827d08f91316262801706c21c72166c6710a860f5c2a082db03220d8424f86d3059a13b429e8668859b0e141c382cd0d8d19c62a0837a8cd30d8424f893d0da515062d084c5002e0d8406b872f0a8225ec275808d1235193e1b08929000a24aa17ac2f50311186623983a88b8b04a402e45bf803606222a5c50909da07d41c2896a8a830cec19e8540893f0dbc2d0836f0a96127c2a1454b86de16fc2a5837a89bf134426f45bf86de13141a78017031213d427184d7006200141bd85b1803602922a5c0d7098915063a186c089d70cec19e87430d91131619d833d0e8619e224fc3f106de123424d84311246168215dc33b067a1d0c361419186760cf44ba409385b61a1c19d833d03220dbc4ba868703220dbc1b4835301260aec09484c507e7002c03042bb892a0544130890104161af40dc86c481271a1c1b7836906c2024c02184c5003a19e400b818909ea135c448802e83231a1c1a9809506f60b6c24a848d03221a6c15d86d707e602cc094812b08fa127c1c9872d1219127e38281b90dc50fce19c89270e1a0d840678689002e008c01884cf10f2064c4a981c7040a21d448683d50d521b8a15dc18b0a8506460cf81908127082c43a8359012506461a9837b05b61a1c246849b0322033c218849f07e624340e382bb09d6005c0118031032621e426744eb92461a0a1f9c339124e1a1c1b0897b07e61b2436386bd0d9a0f5c1c585be87e7) (ReplayFast.packedGroup 6 0x55e000889a81230004048405b8002016a0a8c00109450526000815c81e700041f4869a81470b442cd40098c8a165c16a865c800303cc00482ed00021a0c15186888003126c0518223091a054421a8157029203ac19b833b013a05440518017044603cc004872506ce062427a82ef09c60ce435880011225054607982ed0011028e0a880f30012028c34182bb00f60bb4392836712ea067c36642bb8d060aec348807f01e60024176872506ce25d42d042bb81e60024356850b0df606e436d40a381460aec151c0f300120bbc33a801b05450aee079800905da1a22051c0a301e600240ab833706760524307838905de0392151c687093e108433540a3891a126c218837b01ae028a0adc0170cd505460a481570ada19f40ad815105760a8c37742bb802e0aec26a84e109be24d437644df81e60b9c00442bb89be0aea2b6c56d0d49028e34380a30ab7156c46b456d81e60bbc004433981ba0ce22adc55b09bf005c49f41b5801e06d224ac56f0ada0c042b843c189be16c219cc15b02ae05240a88338867b005c1e043398dde1a0c06a86b08547035c06c867c81e70cdc30586f90dfe03cc11185db0b7a0a8c19ac3350bf90a8e0798223091a126c47e40f381e61bcc37f899b0c1d03ce37981e50bb61bcc37f83390c12077c18a8495091a05242cc82a30b7203cc2db88df04fa17bc486847e85470cf40f3858f054618c416a85888b330cf42f482d503ce15e22c8c599062e16422edc6f902ae154218dc5db0cbe194c18d85dc8bb719642f183170bb5196618c831d0cb11bfe19b83390d9f1b3c30846f9866e0ce438a46f3866e0cf4374c60b0c1a0b4c30246e786b20eaa370c98b0fe606ec3bb46dd87a226e236cc7b7037620a2368c07100ea02b2082c10508aa25bc12f810f08a304ec22846cf914a182a365c223086d1b2613482408d8f0a940f446bb83ca0a02336c02b0cd91ace40481bd105d117603a80108707016405e432185ba241c190870c83c3010c48681e112b90296022805f07221172000c001000a02921c0c04111710d3e1c1834f07011abe00a894e86e30dc44cb440b837a070c3ba42fd8fea06ec3be418d805a063211ac37505f905f611a817c87770d842df4035881600d2161c3bb05851a4e036887c8d1f1fcc0de88028d0b0ffc21b46818de20a02252c2e505e511760f383aa874712941d1845c8a1f143c32e44c587fe1244262463d84be096c317c39b0c29162e0a2814d1205059e0b3816502c6162a30cc849037a203a301c4bb086517fe399896689cb124c23e411580ca139408a45fb892211f22fbc6c7006117ce0b484ae896f12dc1a545e5847e03a2089c1131321174e40981bb0f35172e0e187948b9303e412d42db88220b6a2dec17704fe22ea2a7c14b028604d22a5c1b90382209229ec7d70fba0c243ec44fb9306152404d888289ef05cc333446588da1194251438d871a0e3c251445b92521b8222cc2130d7510e609588f2813f027c44343ed8be616cc11285fe87b312642458438858701c41614237897e08da1ebc375081e0ae21cec48904410d8e036806905910b0e161887c852f0ee449e426988361b220bec17d01cd06ce1b78936831b0de40cf88890339043e027839d0365042e0858721021e1a3c36581bd0db1043e08581c30e41042e08586f911f2043c08584fb0df1043e391836702161be4087853d0d5e0bcc05383ed01161b9a087c10b0df20a4c148894a8217051c0a7826504d21abc0858245031a043c1768718848b0bb409a418d85260a442e482670b95042e13486af05260a5414b872300360d9c1eb818909de13cc27b853b02161c8422c83630bf617dc2f2870f07da1b9c04583d9048a0632085c3d7021623640dc86d887af09a4357872304ca125c247845708fa0f5c173870e821709a435782650526051c0a7829102161a3a134c2ef05260a5448086e705e21c8c1328497091e051c0a782910e3211f422d85fb0c06091413486d90ba61b2c09b418d831a1b621ebc3d706ce006c368453d8d7e1b6433b81bb0d1e04a4031807b12ea1a0227dc4771249104e19d841289f3236c10142fd85fa0ae2266c1750269131e2e0897f0b790fde0a3815501c90e2e22588ae870b06bc0238910846f08dc1a3c41108710cd6307822b0b590cce0dc878a84e709cc133862e85b712ec11d8438812713ec0c940098126002439483650d0a0bc435983330e36035c48e4009812600243498019037606fc36e86ff130e0e4c30c8709078e1a1c05182db00760d8424f837d066614f427c84c68013024c178833500121a1219ac14902a21bfc09a81b900c2010c36e400981260bc4359801b06660ce4493870908e60ebc4af83c70dba00f434380a306c2127c1be80230011024e04986dd037a06ec39486930dba0ce4493870907161cac19a83670d0a005c26640938e56261c3848093068e0e1434981c300761ca41c9801b06660cd41b3871d0a12131c1fb88c10d9e13e6011868487ef090c12681f50dd10e1639583470666024c19a836700860e1437484f907ee152a27cc01b06ce1c721c2c04300360cd41b3824d036a0e14266c3f709da1c721fbc49f0d0d0d1e1a3809287830d9c2a783f6868f1acc16d8693008624ca049c72b06ce12540a886ff037e07043498729008624341c9895b036a071c367825f0d0e))) (q (q (ReplayFast.packedGroup 6 0x55c24886648e671ccc0e087988e931d241be485f87fa0d6a40ac2ed13311ea6261854c8a5f217c0e187a883b3051429741ab835607623c9c12900c50f0e4ae84eb03b101de1e180768b7716ec0e081bd102901de03b81d88c4f05441b8841c8c4b189431387928d871b0c31c48fd8c2e080a2cec59d0f3523ee09480b280b7020c02d48f983a6246a479c3bf0d250d4e02a835290c3185c10047938f26070c421456f8ade043c4b748358b1e04ec04a82f2811b022c04688348f6706fc3d947ab8f56070c43042cb92d6215a080c10103860b2a318c8510796213a17ac36106de0bd216bc58905ae18c2369c6d30af11e0e32d830309ba1932199c7830665119623284a48c230a5c1e942758bfa173413a861091b708341278148915f11a423086ec914f0f0c49e489d8296229a3f9c0ff06251cb624e848f08611b06092811d0291190e24c86c08c370804396843a8c2f025c44e45c3915a0eba25ec2b311410d1e25e8346872f0e5c19843a9871a11841d445b38c3616cc18186168b2b21cc1f183998136025c3f981fc872b0e541cc458d915e16342ca82d50c8515ae24c869307ad0e5e1cd83970d110b662b585c305b2170246cc60d0afe0b6430548c9875e12cc4568430917312cc23e46ed852a1bb2457c5930c820b5c32d48698922121c21846638932124c1f783be8bbf12cc43442078bbe18e432d82070cc522b6234838d0755229e0a181308313005c0c4453f86ea14fa164c4b9059108d601582348547062c151411582c60452089c1630225116614a8458914b16243588636843b21dc10e457186260b9c2b8489d8136052212fc3e304bd226e06282fe8e270444389416b82d616e2209c4b5118622842094723896a062c33b8722882f105c0a8487f934202a2434c9a1086611840a8472180b2004227cc28709f20a0a064c0c90e11103601a83ff0152124420688c30e4121662258720908b124c23f46818d020a1a151c677054520be4648110905301a403580ac904304742df481f86aa166c15c43b787a60ed61db83b486bf0d7c2f4430d81fe0c3240dc1bf03721e1a40cc83f037e1e5240bc14b00a221da2eac26704e2175233ac3a507a2268433a846109451e1640b81bb0f3d129e4c481bf03721e121a1c4a7068520460ff8678901b265431b48098aaa242c00582b88feb207c0dd87a88fe70a4c0a447d9838206f440c47d7891e12841e940c18056030415c448386de120c4a947ad837a07043f9477586c217a23a6c7750e991e6640681bd10851e5e24489608f170d5415c4781837a070c3c4474b837a07043a54333903606fc19942cb85961e723bac1b90ec116ee2dd88208eb30ad40084737810a16fc00082348e6720440dc88428e571fd40dc88028e530e6c0d847258c161a7c2fe410182022142313c1bf0f3118960e081c30f25172e30785ad060f0c1c30544df852a032c26f888884e7264c0e181bd0f0109b62e5884884d709b4135426f84e61894137863a84db09c413b826d0c4d1c8e0cd871c8e4312d423d471d874a2284376471b88ce0e3c1d6452d8a5a00ca38cc15310f91c4e1cf835a8d57098c22786aa8d9b093409d82c7073d027e04f888882af0a4c0a881570d991c3e22782628e1b26c403046c189221b02338c671070910ce4d0843086ef0ddc219841103391c2602c88a68dff0e6c37f46c1873e105222ac4550d811a4609286908e0f247c1d4469b886a01821dac3b50d351a0e00586828dff09540d846fb82ea04ca37cc2a307d11bce06b87588ddf0e9425a84670ddb10540a846dd89660e22059c88b01651b6e1c786cd889e0d6a20bc413082e0d6a358c2d50c611aae229835a8b3b1e5421087968133026409782f2882b106420a835a892b167424a46a5889a0c4607f83108d370cc429846919292017c066843487330e640a84689885a10bc0a8468787260d6a341c00f019919c612981488cd3119c2378150884b037433444238ce2108c42c8425109d108e211842910a519f60b98130888b11141d64675934210ca338c8451082108441f466d871a11941d6463d808618f40d7466981aa1f6a333c7510e6e20fa19dc18b0cee0cec10a838d06b5010602087068cb3062c33b814910ee0fa2322c4b308f5182647184cc8bdf05340a28134891b049c08f814882bb26840ae40bd817a12321f0c46907c117a6011836f1271178e21a805e8bbb26844b645db812a00422dfc085010605222dbc36106ca1eca2d8c1f7035a00422d0c0ff061d0c2e226830a8b330d9c2df459787261b5a2c7c33b03fd15c622683108adf15242b188aa85970704080c1bf0f5903f608080fd0021013602682ca8adb23bc0434529852a02fc0a4425d8ce2097227cc175066d13de126854889c701cc0ec44e1839e043a014c35f1125009601480250291137e12b814889ab238406182e48593112c13d847c858f0b241638399061d0006000866c86e300041b844a380021b7224fc0011349126e00086aa88b7000422d438d80020e32246c00109ed1196000846488b3000422c438580020e12223c00109f10cbe000832e887700042944435800224a21f0c00107c10fa60008868871300044d3437b800219a21b9c00108750cee00088da8673000443f43378002199a168c0011139026600080988577000422342a380020dca0aec0011159) (ReplayFast.packedGroup 6 0x15b204cc5b70f6e1ed43bf86450e7900a602381e7006a00a40f1819f013203d412081fb023e12042fd88c883f70cac26640f5810601640ba81e710ee16fc246833701ea12042fd86e7115102660f1803500b2208412d823b104204bc08e808302ea011c04c4029806a078c0cf81dd073a09a411d8175010600a407dc1fb073203e422783f704c100a6014863d01f22482014c26911a2079c1d7847b023e238c07d86cf056a152c014447b8b9209a446880590b7e0314137802983ce0ebc023807b05ee16cc397874d0d1e215c014885a84d3020c02c8175008e090443b848d066e2484134854905e509a60f383af008e09a41108489069602742dd439d83ba078c01a839d04760e7408e808309f201640ba80470c5e11ec30b80cd818a0332317c0c500021bf223dc28310d209721cec08309f2016412dc04702f721dc120403582f600d411d8047010a12cc030869b133a1a0a01ac03502f6078c0cf81dd010a1e04023824100f609a4475809d05ee096c31e862f121a052c1ce847a86b3011c30585fd0b5a12c4303403582f61bc40f1823b010602141ac803507311bc60bd804703c6020c04282810482236c1acc2810d6e0d622cdc0430b350d6603080430de105ee0f1871d02f61cc4042808303ba079c3c0823b0a620e640fd8359020a227c3c5c6930dd11e060238241041a1a6a398c04711a223c4120820d008216fa38ec1e302f6067c03d827505ee011c38e873104761d8e134809c8e63011c0f382410a621ba42af86928e3b01ec13a82f7008e2344120826912351bf640f86148d57011c04e413182ea04c2294c2e705fd04c62b38130874f0e9c38f86aa819b00ac06640998002026429482f28c8b0f2c2f4452985f60332248c64100ce17aa04cc09911150d8e035806d0f160d8a1f2c2f906ea0f9420e44658916124c23d4029804600a2226c26911c20ae21fbc6150c7a0d641cc425b84b609d21f4c02d0021096e39888bc81cf1a0412d40e3831619dc07380e307d10f160c58677071a11bc233866903aa0f121d4c8a111710c36025825712ca2182171c90b0d0108f6388871e82f7078c143413b898a1912075c1af0362002c3c540e58922121c1d4404782f6011c07580bf03ba175a023c04701ca0164058817b1131039602380b105c5011e072804705de05fc17580df105204ec38a855f07e60c3209dc17b047a1a6c14988bd0df90396152804701be05ec14082930d3620a2046c3af125a24a2023c2e302f604ec44c80430abe039405d8863116614a448a83f7011a033c0f3807b0bca08f4023825b117a1c741d786e709d624b420e844d08c91c763a6803309a213c446b87d910ad011e023892487830404165842110b6070c3d243498f022602171c863131d04ee152817b10c604ec17188988277218c0bd85e5122a22cc294828706920234111868102760e0e17983150b9d0b8e0218086811b0bc407482ed011a05fc305408d811a08fc307408d847a023419f82f111660bb420f840105c605ec44c871d0636245411185ce811b107c19f82f110c605ec459852901ca02ec439891505da0ba4441858f067e05ec45980e5019e01ec046871507061592046c7e70ec602341e080328e3b01642b245d181620a1a2e7c58f0e49164e08783328b2306f43c6456f915615bc2a4458f927e183a170c00f05c2226a093c063024e178a2b8c2910ae115ce3cc858e87370e6c0314447871a111a14bc49904d2088406382968833173c2e882d50ae50cbe20c832e86030c0430742a3854606722c2c86d129d160e2c885928603161418085828d9b1efc0dd876a8ae30fdc12040a786c2029a147c4d7000a00c20d5c2950e3906261b3818880df01bc0d5424f849e1b3208ac28f0229113622685708e3b12d438e4737893a1cda40ec81d0f4906d647c81b485932354164871e903b06ec40e497b8db619924b7c8f902a1253e4a7896b815e0042463c393118d117622e887c8e230e4c38888d492cf252403188df040506d60da815092ab25542c44961875e233c46c409b83fe07f404d85f492b3062c0d0481b83ae07a23c2c23901cd15d640d878488b7122422d416f82de15d24a9c6db04c1066e0cd81a08baf1bdc0d041fb8c2e07ea16bc2d70c7115ee2bd85d6929f03dc028494b852a083c1c6493f8c160c0430349398b1a24de22e83bf10f924d609e813285ef214c3fe898d0eb50b361828405016e0b3417b491b8c1e181c18285ac84a3083c12881508f330a4c0fd40ff81fe246a1f3c37507cd1146090879887d711440fe404783f60fac1304027808e009c03c44bd90fa163220bc4bd082d13561ab88ab09a924ce1c983790dee1b6c3764049809225621e2c3c502a11176038845c89bb193426e864a9053169c0bd808710520392272c48b09c917ee24485fa878b0a8c1e24929914211f2480c90110ea0fac332492590ea07fc05d80e488b7124424c849d082d01361c8804c87330e640ff444786e20d6a1cdc1210bc50966093811f08b506d61cd8259036a111a48dc44d062522f62ea88bd0bad1d26011836f0e91246621487b4918b2314338443b886a017204ac0950875244e00680790c2d19d633a83ff12311a4602f800b0d211d363a5874c902f054c40b491185661b6c20b490787c211841b888c29207077c0874799815e046c000801082af)) (q (ReplayFast.packedGroup 6 0xe46b84ef09ea135c00b84f30a2614240818003015600e402b801f06d20d441b5836d000a00bc018807b00fe020403e81e9004a067c34c82990f361bdc0698205045e07c40f984270486023c46a853904921e32002c005003a07cc0fa82050486067446a87f703761dfa00fc0ab0072015c46b84ef09ea135c1b084f10996142408183a10006056c1be805b079a0f2405a88930066001400f802101c60a2c12188d5026207cc1ea83db07ba14dc242852b0a2e1b1406d81bb0fee23341258379031a17b4077888f133e1d0a06dc4ff05161dfc0e2819f048e174c06d84c882630a2c0f68209080e13b428884410909038e0f781f5051a082420383dd11fd02ae13281bf037208f43c6405b8072015c02d83610006235c0ad84f509e2135c265837d079202d401980ab034a1fdc0cf881301ba208a05ac07b00fe00940cf83048157235c27a84d709de14241b088930066001400f81ef039a141c104405b80720d8400181a311aa090c46b815b09de13d4278850909ae132c1be83c903921414281850d09fa071403f89a90066001410481ee807300e402bc23d103900e60c58361004a01ec4ba402583d20a940d0400380061fe441d8361004a1d3c00b802300721e4403f89a90bd2133c0dd81bf03860f1c43c880b106220f44ab888f038e0b240f4403980ae033c01c87c508f220c401281b90a16202a02bc83b00061fe42ad874e807320ec00187f90e9e008c1b0892b06de235c29a815b09de13c406b8879099606541be80b5080e0f342154025906e01ec00187f910760dbc1b086eb0e9e005c011802f09b215141bf81b3083e04c44164003907600940e7880b000606ec3c84003804a07740ef819f105a1d3c0e7880b03aa000c3e281b910621ab423c85c5106e10dc0bf89b10a29000e06a8945000500963a780250f8a20ec0cf864f105900960128791007200640cf882d038606fc0dd805b107a20c4405825312b611540718717020e242402b84db099602ac1e383a681c71bac012879100b606fc41881bb1016070c41e839312b6038c0cf845504aa20b402381e9086e128c2aa822708361d0a071c25504a609e415382a90e2e231405f86f8815720ec1b089ab106d016e0e181bb107a23544054025804a1d3c41d86eb01c605f446b84f30a2620c402d87c50156067c37b882d040a0354138822c80b7016c350417d820e038c41880ab023618f40dc880a81571d3c41d87c5000603540cf882c804b20ec06780250f8a02ac083874f0007000c46b40ab808e018a012c04700c602ac41d86eb02e6046c0128011086a037c41b8437105a10a430740ab808e02ac4a140e38462011c3c98231008e067c1bc86f701c605f4274812503d2122424c828703560f4a118c19f105a20ec3a7826506c211e43e283bb01aa13d427984d70a261bdc0c682050b5e08b41188405095a10a449580330042168c4c844798dd604a402d86a2807300ec01c883309c2202a22ac07f0e9d000e4428002836f0ef40db444f896a0f4a1fbc2e10eb10f06008819904050ece4a48200875324d409c4381877a07a207bc13701ee25aa064c0c910e1024624c84a109ca22b4048437b8e8606821acc047006a039e14a872d04810136073845500990c3e247849708f90c162ce89190f5d0bde13a842285c7252427142dd82d20c14202822b0a3109a6451803484b724144b7423b8ece06f43b8416b82d618dc0b485c082d705c40b5417b844a17c2048c48b108901260a8820f093d00d6098802903ce00d402488e9125a0242066c4c51171012611d81e3008e079c47d85a70ace077447486e710ea03340ba88f706f6021c27580490ad619a2066c71705c5024617783a8806b00a401a81750122021c03485670b4e0dec4b54091805204c401a804702ea08ec02c811b010616fc04880cc806b04c401488d103c60bbc4348479006a067c0ee828704d1016e023805a82bb0b7418d413b903a10844654131826200a402381e70b4e159c0f1819f03ba090409d83af0dce05740ba88f706f6021c034890b11be1ad4226415d8262079c09d86e7075e011c0f18241005207740cf85670b4e1c5c485815d0bea1ad411082ef0bf505762b3804703ba1c5c48581e30cae1a0209dc1310276159c2d3837b005205d4043806912d504ee01482ef005204c40f1819f03ba011c120813b02ba1204134415d808e169c2ae84890cae088209dc2ef008e078c2ac82810896067c2d3865705ed04c6014804701660e0402c804703c605ec2df40f583ce26da014c35901ea00a4475804703ce1ba4157825b027614c40ae83910d2500a6014835901ea07740cf81e311d604c42b385a704460c3c18a8724861f011c111830f0e2a1c92187c5fb08920c3c16e88b90ade0eca1cec3ab072223ca1acc0f50052078c47585670446011c0f386e911ee0a04225835908ee1b9c496860b0b5a0e74392899f0e290d660f386e90446011c30585ad06b20e761818399855a181a1acc725062a11e4156833786b2183a17bc8bf08f20eca04cc865013207ee0e187f081eb00a40f180f5026207740cf81fb04d3079c1d782750dd2011c03d82f704b614c42c9869284b70ab404e41fb83ce0ebc098827511a20f0430740f58052067c0f180f50b4e13e403681e711a21ba207ac2830b4e011c12084f900da01ac0a2844d03ee) (ReplayFast.packedGroup 6 0x67c2f581dd05c5012e05380130ed6029402081e10f7e079c1e883cf00c6251c02f89b1112e238c01081df125e0eb436986a512a60e3415c81a50c560be429e4041814e01040a7806312920cac4a083af125e24dc1e8801f046a111a009c0530d9a012c001808912ba231c0098053078e0f441e789bf02e21d0c0e78379033e07b437b408992060202025c07f0fbe0d8400980530d9a029c3ef804b0f7217a41e380e50e3e022423483710d0d012e1c9895b06f22304025835b0db6097a04fc09f07d103361b3814681530bbc09b40a7814e064c08586770316055414981590522065403d8673034202a427c826f0e061c0433f83cb0ee902a614a8195008e0a44120849d0151029e0c9810b014e24ec1d7803507fe03ca053c19302160a4c14a81e7019a018c4a48941020e080c149829104de0a0c35386e50e02022c05341938cee064c45181a712760f1c34a801705e9069e451893b0326228c0ca83c7034d06ae0108556834f1afc03f80130cee1dd40dd86de8327228c0ca866f0d7e06ec33d4127838206e43e04041808216fc09341718ed61f7c0af87b882df016408d88770b7d053e0f3807d075d051e00d8599123a0a3c27a408988e6022205ac14d016901f6238807c826b042c1cd411382160b4202dc49900b503be13d838a81cf079c4ae40a182e20cfc2be804702dd0266229824e812b05d43844093821610ea044c6bf07c20f8c0e98710807b12ec308402589821842001c7450fde009404987f1007a1dcc04481bb037e1f0c3f18393039e1b5c00140938fde024c04a87d481271fbc11183cb012500f63f7809901120f2c01e87f081331fbc0498095833e0092049c7e90fde02243ea80e9086e10a406e85c68113024c3b9808903f5024e04987c303ce142a049c089037a1fc2044c7450fde0094044877303be24343e181e5079e067c1bc802d0dee069c04981b90fc5024e3ea81ab050e04943c2833481131fbc3a2802506f2014c0dd81bf0f861f8c0e787ef0b2e1d140c68809000500f605283af0dce00d44678039929224e2012c0170f760dbc1b08023004a1dcc03f85e9037600bc1e387c3013206fc26783930fc621e40c981c70dae00e2012c7bb06de00943f8835d005326ec2a240258f76005c1b78361004602940f087e50f8600f40dc8025038e1af404983c7011213ac27140258342029435c87e30e3600a402f8063004a00fc36089bf046a128a026c565016222ca010c02103be0f3c0a381a080430f3c1d2813510fe0bbc47682eb05e2028406684b503ca077c0cf802105260dcc225890f122210541ba83e70bf6189c404890904ca1c3c02680ef029a21f40f388a5012a1c543fa4095801212b438a841902260c02010c3a503ce21fc47684b511aa0254058828100420abc00488a50baa053a04ac3a5096a039c1208095035610543768221055e1124162881682bf01fc1af4135826a077c1e781478e461bda09ac3a510fe04d406684b50342077c1e781e50446105c0a3414f8276129a0a3c3cf096a241c0a388cf029e0f941c1414f86e619a446a858f094d051e1d284b503561054376866d089213541794135874a21fc079c67703160a542b881a0819b079c4a48063065603cc0a78147019a04d423980a50646057c1ab82b30949057e07980cd03ce018c195814f028e04d405284a102b212d443e8295129215cc2398497093a251c46183ef05be0ae2079c3cf03ce018c19584b500be029401f832302be07d407981f3016205fc23982f283eb0acc20941f383ce057c2f1805f007e010c03188df014a0c8c1d2887f0652079425a845703ea03cc34188af0bfa17e404e82670eb6214c19e884a82bf079c03180a506460e9443f832903ca0cac4a484b502be0484092817300420d5c15982e505e60fc4457846102a216a4201809d03e507d60f380630dde1a420f9c60f0a3217f20f8c43f062e0d0a0f7c14d028a04ca010c85f004107b6444833b031d07360dc882683671d0c10d40c7818e08620d3c4bb06ed042e0a3848f1102042c0d981a702aa127417581cd05fe1aac03141cd82aa0a5414881c98aa209020d9c2f10e59069e4ac8676819b069c0f382f1019a1bd20d3c1e705e205542478295093a0a4421882410aa2018a0cac7d712750606459867c82ff05cc459813482fb02c42f240e381f2038a0adc1a703d104c60e781a081c7165413140cd893a180c49d40b58296053c338408d897202d2028c0350ace033403e808d0bf600d40f382ad064225c44ae82e111de01443ac408d806a079c233846f011a228c0ee86e7088e033420d85d6819b02340f386e701a60dea046c269006b02ac0f380350dce034c35b846f03ce068439b83c4806b01f40468085006a22ec03e830f119e020c06681e7090e077448681310dce0cdc0c6855301c504c60d0803580fa0c3c01a408d83ce0232071c61711fa0f04109843481b7011c0f384c7126208ac28740d383ce0e7203ec0db005a0cac192847708da02ac05a868503ce1b9c040895d11e601f445e80d281b702ac0d040d38846143a05ac181055502ae01a829106b1023e04781c303821dda047c803037e1df2040c391075501f607e85f480df0d6c1de806e80b71224107857280af10d4021820d120100c64a3825900c5008600f847d0759007e1c78444800b1b5438586890e0d)))) (q (q (q (ReplayFast.packedGroup 6 0x1f243e681a1005a0de400f800305da0ba43e785a10f960d04184865311da05fe46783ae80071cfc3e887cd002e0d840018421112904c60e187d3034206ec09887bd03be0f3c1e8893311a904c60e187d3037625743de40c38fa6070c3b481a1005a06f43de81c10a1604c447387c701861bda0b2c1db0545056e4a08400828f06142c64095808a00b41bc855f00be0254471808506c6077432c413d84261bdc0ee81df0dce259c1d7411f91120ae41ba81b281ef03dc1ff86ca8217047c02c887702c903de11185bd0669031e0cc80c681870654061872081df05d446e872101ee04e206dc055050e1e8a06cc31f11d9032632889770c91029e010882f0137008422740998842006c2cc866b09e60d4429d83f4812f1cec0e0873480f30364379407784ea1994137406f910e13dc444404983c60122030c7ad0e55012602483e300de12cc216806103fe026c00781b480df011c02483e304820ba4176820d00c2221c25b848708d2011c04e806f02020214041822702c901be25380850106154c0fa406187fe1574106820f03ce012417482ed03ba221c0e3809108fe112c394854102ca1aac253404987c611cc2358475027a0ffc03082a50092011c1a58241041e0834129807705d2221c355806e809311cc024406185d201e444383e3027a11d4239804903c60bc41ff846b0336217c03082010502025c0ca86fa80c3078c1a5804704fa093404c80610586036c04e861880f30f8c09e84730092078c02383ff0d1a1a742d48165049a09ca03bc3e3049a1a5c00781b680df05940c1404980ee0f8c0378201001e07f42a4898500f211ac006888700920ef41df810b08d611d41a283ff10ce029c0c3404987c601bc0fe820108c611ac007898500f200341c4804901d2233c2a488870502029e0ed81af013302740c1407780de003435d406f87c6032403b825308ea01bc0fb800f07fe0f9c22d82ad013101de1f1827b070101be1f181ff00de09ec12683e3027a11d42358463014e03bc0f4832f00ee0ef41ad839f05d20b1a053c27b014d01be13d806f014f082c10a821302b501be1f1846308d601bc13d81e9022208640d0406f865e01ba03cc063001b029c13e800d07c6080400781fd08ea13ec23584630d16094c02482150341003605383e304fa08040fe800d001e11ac231827f00f2083c024822f028e08f40bbc3e30221051e0eb8147103501e61f180a704fa07f410080c3001a003c235827f02ee07b40bf8253043e075440d854d00f105fe053827d07c6080400781fd018605dc0f6864303a206ba0bbc0a704fa26141f184750752051410081fd0186003c13f832902b6126432181af03be12f20adc3e304a6087c0888230828f0ee403c40a7814e03be1f180c98222113a053c32b07c603240538139130a04e446f80ef11be07a40d482b706b503be0ad85da81930f8c0bb80ef11ba0802053c32907c6029c46f80ef03d206a41ad82af0b19029e1f183b2807311a42308039028e058c275403988e611c401c82f1027100e601083df08e611c41ff817f0242046c01c808302ca029c064892d083900e60e9892700420f7c194803882ff05fc0e9849900420ca4493878a82ff00844ae847308e2153c2f7817f07be0ffc12a81e9047a0f0c0cb888d0b5220fc0dc880e84ab05dc10141d387be0c8c1ba89bc82ff00841ef847308e20ffc194895d06ea26f40bf81d304aa0ad404e42558b0a04e204ac0830129074e24c847307be0dd44de847107fe05fc194802105e217bc43e809d056a02542c6417f88e611c40bf411583a62242081c103022904fe081813e84a711ac2318146843b176c10e4251890e12d433c4249849e19d4124824f12da079c2ee89490722018c4a3839308220f6425d857303ca22dc1ec825d07ae26c443e82090b1509261768248849f092412781a7897610b40ab83f90222069a127c249097610b4125c1570759092625d81e700be14944ce8947076a26c415c41ab83560202123c72f0c1905fe058817e847b07a41de8726846307540f4416f838608ea053c0a702dd015e05380568063029c018422f814e096a064c0a7019101260538048845b029c46d40fb814e03ea113c0a70619086e05383968433029c12841b5814e06d2104c0a708a1080e05385e283f7029c31341f5814e21820f9c0a710690256053809483db029c36041e1814e0e520e3c0a70b85069e05385de832b029c4104193814e1a6a0bdc0a70d1105c6053866c82cb029c2df4001814e00020b1c0a709450566053849a82af029c1c64155814e0e120a8c0a70869053e05383388293029c15d4147814e054209bc0a70291042e053861b001e244a079c07112d5039614f85230cb5028e0b181650b72011c2c4408d82f617f2002c0a700090226471824480971bdc44387428027004c3f08041038606f43b5850b0f7d01060208083010a1d0400b807b00261f843ef83cb0eea1ee40de87bf008613840e7819f014606bc37b84df0e85010600987e103861daa009c74100261dac05281e10f7e01043ee804b0f8e02240f383d1079e018c4a3805f112e26c401081df125e1b4c0ab86a5034a18a42c14089814a1b9c27583af119e1a1401c88cf014a1a4c04680da8097004c3b580a500821f740f087bf009624b427583af003e233c2a9808906821f6a044c62d034a) (ReplayFast.packedGroup 6 0x342006c90904fa0034240407b8f3a070c428401d803a007c42b87d90a1604d200ec03901ea1e843af807b10ae021404180d500261f64089801d12e503561b2875f002e169427a84d70ebe01ec019897501aa20040cf884081eb014c00f813481e7187430982d50b0d03c63c781c31071039e07381b081df1dbc0e187ec81cf052414240e1803e153206fc6e30659034e188860111c9034606b8748819b01d443e40c9831a1d0a061c27501f209ba05fc287018502ce48b817712c502be02385ac8117022c2fb40918b7624840804081824e004a03ac07501e607ba035c00100ae02ca034c175029a01a4035896b026501460b489a3129901260e185908073012401c81e70dce071c06980f48093079c02883ae807302ac0f3808111d211c425b847301221a4c23981e303ce071c11a847101220774098846102f6039c0248039008e0ba41208887089a0fcc04e84a6812b02542e6409381e2040a02bc04701c2037c049404b86c21d22002c0b103010006090811b025604a421c80bf00022374058820905e20bac02b8045008602bc2c681df014e0324025800504821d8c2dd40c9897609241db4001800203ba05fc23303ca0484058820900b2054434182ad028d02d60ca81bd03861e1a03ec27d00f9003601c800c814705840514099828202d202bc12100ad025602a857e811b11941fe811080fb24240f3800d10b101e625d806d803e0f4a018c27100aa0712010c03103ce0082018c01f03be06844d688ed005b0b9c025402191b206840f281df003e1024001802d06f21bdc0108335006a02743828191031a04441ad85b1073e0254139402191b2077c0d086f7005a079400f879701d221bc05f821d05d6018c17f804b0c22016c25a804f050e0cca001c01f07b2245c21b82f101d200c4001881505b1000e018843705e203a400f83d9122e0ba445b81a1005a000c010808d068e2362001c01f07b2245c21b82f1116e00d4001807901ae1d5c1e5868505da26642d086550ea900c601881e3086e0bc417483d9116e06840ee804b0dee1a4c03686dd012a169c47b84f904ea0bb43338425019900c6468843705e203a400f83d9122e22dc263869300da078c0d081dd012a1bdc27085a70dba13e41994021846e12fc0b281a0803f00840188437004201f40188675125e0264178895f0aae092400f82ed05d205c2018c02100fa0f44018842d034e092a018c07d0042092400f83c707a210cc206819710ca067c1c9817f05ea1b82010c0c900fa077c0f2801f03ce0f441e780210356065c0ad83ad02ae0e3c04c892f1282257c06881fb07ca14fc15682b505e600243f98031065a129c4bd826f027503460ab8239083616b4303860f0bfa12c430540c980fa077c0f2801f03ce0f4401081ab075a02640ab81a102620b0c4df805f03b20cd42e58818803f01f4068871b02c606ac13283d1079e0e840f2810912be250404c801f05b6103c33c828703d60fac0be816b011a06840bd81f3062a032431b86350c7620340f840c98536032428f850d0886188c22f861e803f026403e8109125e25041d6895f03ca034438d816307a203fc20e813f003e027419a8034803f252c00f413f8472068207fc07d01a20684084809900fa07944a081ab0e36058c20d892f032e22c41f282b50a7e03fc17981c906590426010807c81a31c6c0b181e503be00844af871b0dee085433c407d92c20eac1c7808109d61a4c47481dd03c6011c4ae88eb02d6066403e819b1262131c1448193006a000c2d580d101ae1d4c3aa83410c82196c2f582cf095e0694290862d027e237c08485cc8327064c11286dd0be1066e1788050833323a4475808109d61a4c0f18047044602ac0e3842d08060fc40b58931098e143c1838518812f025c0e181bf0ec1003e007804309c5065e1778004811b02342d641958f6206ec412418f81be038409b409f813e063a0c9c04703ce131c287822b03c624c20bfc8cb037206fc3c44171861605c209ec5bb0a16040209ac2cb021b07043d940cd827204342e640af8cc6117202dc6d1137d007e1528678800b155c49782eb06160ebc476801f063607941e38005033e156413a80cc803f0bac00280af033e0ebc0f28557125e0c2c47683c7003e257c0b1805b0cf2097413786cf019900160028063075e24bc00f81350162093c0f282410422058a002c1e7000a02aa08fc0a102ce176201ac847023e212401a826d037a142c407411f92b21fec09e8795023e06ec407411f86f21a1c1c9802d039e230437b886b023e15541d5413d92b21fec1b085e1101e00d40318107037220fc0a28129027a000c2a1882a806b06840ee802d0dee00d442481c30f2a021404181bd101e010c2cd81af08b2047a01ac1a101ce203c01a81bb0f2900d60f3808511d200d401c86850326071c37382170a7d05e60b980b1122905be0b7823b03761f020b8c139063615d20afc05910ee07b20a2c195024a080a07ac1a103ba04c2061c2f70c1d02660bf802101ea06140bf88ed069a05141e784c102e2077c2ab89bf0262257c1ba817900c60504143895304d60bbc0098865078e0bb40af881d0132030c3af415f90a61ff4427879d02be1d6a098c74305f2012a066c7ff10aa1e7c3ae88f500321dd201ac1e7006a0eba061c0d70199029620582fc800704c43b480c3014a)) (q (ReplayFast.packedGroup 6 0x6840c58031119e0cd4041853300f500c6029827312f20322011c00706c2026c068819f0482081400e8979052d007600f83c7014a120c2ff40078042001c001801d003e01a43ec81cc800f0084018801f00de04d40ef86ff00761ce40118007006e23e44b481af048609f412680f100721ed40bd891e807304640c44023803e00ec03781df03ca04d4018804f00aa03c4010801f0e72067c3bd802300721eaa02ac6d7029225f201cc8d3002e00e43b782f10162017c2e5403b8386008400f819f002201bc43d8031020e21744038765002e00ec011807f09a500e606b808a806307942e680a3005600840cf804f003e077c0088223069204d408681a3021e039c14d85210a361474273850109fa00e402a80310e721e9c3bd8387004601d424886e30b5a1eac47682ef00e501d602a82d506a618fc15e85630a4e0c5426c869f0d5e045a01cc03900ce00d2039c1c301de035c39c406f803e0d22015c02b119e01ba015c07d00ea01bc0ef85e700e618cc37185ad016e03642e6863b005618d42bd809280fb01bc469807580fa01d42e6407d803e041c31d802b008e1b0c13b80da80eb0c9c037407380e618e4037804f069a23b40a1852880e70f1c156808880df18dc037802a80e30bac074406f8d620044047406b8162000c0744063803e1c4a02fc01f12c5015e058805680bb007c0464059803e01f2028c01f0811013e00f8796804b007c012403d803e00f2025c145008d00fe1ab8810801f018c050800f0155004e1378283002500461568010805b007c1e385ff0692012c0524011803e00fc008802d10c626fc04f81df021e060a01fc011003e26d4371858e8023008400f89ad055a26d404e801f077200fc08083b90562007c22787970f52067c4da824103be0abc1e98283009e07dc0fc801105860d6a027c3b904a208840878718807f26c402f402d809e014401f802d01c2130c25a84c1090e007c4da82b1055a09d417582ef0b420c6c42688f500dd013e028805900e226fc027802d00b7007c1994059856225aa028c3b9056226c44b58050807f0ee4058870d0562038426084b5007e02c401684c3090e02b402d82c112a20c6c135802e807f02c406f80ad0582016a016c0e1098612d42e883b905620384261802d0912007c4da81df03421bdc10e8071136226fc087833504e500b607084c3003e26d4158802d048212d42618287024604b40358283077225ac03a80cd009e08b4128402d81c2130c25a85d0801f05b40164003801a067c023801f025e003c00182a500b20ca4374400f801a02e40cf805d010a0a94023812f0002049402f8069028a01cc0078493114e0bec06580c505e5003600f8409008e04bc09280d1054a0004006805f00d2051401f80bf018b038c14140bf813e02fc17982fb115619e2006c00d007e017a006c2a501a20a0c00f8409008e049411680690cf1000e001800c8187000c07940bf8006034a05cc0030d8d02be001813c8157000c08f409f800626ca04ac0030129009e0018026811f000c4aa408980060b5a043c00311b1021600189468107000c36940098006002203dc003114901be001849480bf000c02f40698006142a031c00302cd0176001894880b3000c2da4053800615a2028c00300b9011e00180628083000c0c34039800615e201ac0030b0100b6001857680571624001c06f064e01bc0ba80030056021c01c80688057078c016806f0106016402385ad0006088c0f3816b126200d413281ed02be00ac07280c50f06193405c8620806b01bc0ba802d03ce24c40018001008e16b400f8223006a022412282b5056e01ec028850f07fe086c061874d0b76035c020402b805a01bc02c8175010607b4062807b023a04bc13280470b5a000c11185f30a3a151c00081e70e6e00ac0a78051127a0bcc287817b07e2094c21e83a30c8e0b4c32f402d80de05d4001800105620abc01a8089054a000c0378001008e014c016824080df021403780af000602ac1f8808f013e078c32e863705ba0ab4325409f811e000c05582af005b00b40014085808e16b40478399060602140f1809f0c1e000c055801f07fe09d41438630813f000c055806f0446079c33083ff040d00b6198842d085e0fec01640858b9a021420f808f000601bc11182ad03c6173a042c08f000602ac1f88223063a0c6415782ad010a194432483fd06b60afc479408f80de079c374408589560b3200dc275003501be478800300730bb405540358156000a016c1e111e5000e0018047005a078c19a402d800600e404281dd005a011c01a809d05660ad40d0819d031a084c0a8809e807306840ee803904e6000c047802d008e00d404e806f0ded023e001801f03ba00b402381a10c4a02140418035013a1bdc39980cb09be055203dc1e709b900b60d081dd03c600b437b88d111e223ac08582ed017d014e041810b02be1822016c8f1034203b40ee802c80671fac0e1876c805f007400c879e8037006c00f8096803700bc285802f003a007c3b083cb012e020c019819f0e8e01ac009801b05e900ce0428043008e079c3a881dd03c6068430a892106aa196407e8257018e0fb2017c74b003e1d8200cc1c3003e1d8400c84d109e2235a00cc053003e1d8403f8019006600bc011808f033e210c06e807a8093012436c40d1814e079c3544015802a) (ReplayFast.packedGroup 4 0xc007804f000e007c1e38009110e0bfc0a5814300360074011800d000202bc030808106c20052011c00f003a067c001801f0306016c011812d10ca05bc06b802c804704cc178805f04810076143804700b5006e027800905fe054c0a1814b0006003c028801f03be043c189806900360c6c196852f0b5a035c0ac80328037013c00482ff0286052c00d80a91139006e02781df00aa001c00183c70036107c014834e8013004400f801d0566003c028804f000e0b9c17582e905be0fdc02f835b001200ac0318045004500ae02181ad050604e200ec2fb056a0044007804f003e077c02080470ac2057405a802702aa03f409b401b8022077c06486c90341000e001801f012e000c00d8011001e007c141807b0bfe093400f81df002217fc0d1808304ca030c25480c90342088c14e851b0a02019c302400380d2007c3a68051001e077c33c82830096000c11481a08037003c46982870035003e04d83b501360ec425a80e1003e077c00e86e3010601ec00484ad014e00ac0d1889100b2003c176846504ca0a8428d850100ce072c032803480570344003801f066611d4011c0490842060a00ec09b01a2001c00f802301ee016408a8273033e09041b082050039008e01185cd04e200aa011c09b00ba008c04d83b1096a0384068801f03be))) (q (q (ReplayFast.packedGroup 3 0x684027859f001e014400f81df000e015c0238863020e05cc03580fb0cca01dc1b086b30a86004a004c0110e8600040ef80eb004e0024473804301790026000804f0b3e003c0ef8009000a041418d8275065a00ba004c01103be009c00081a1047e033c001800f000e0f1c04c8287031e01342a8886505da03041b083690a5a1d2403f877f12461de2000c003003e001c1e38021033e00040048069001a02741208361040a120c3bc81c31009003603c803d001623e2004c00d0012011a006c001001e007c0c1805b013a014400f80b30cf10026000802103be014400f8085001a00f44718261013a0242000c021033e) (ReplayFast.packedGroup 2 0x16c00084c100da22040a188ed009e23e4005852900490006001800f009e00040028179116a0a1c00488e704ea033c00383c706c2005c00c87490eee067c0384009801e00040028179003900160008011001e014402787430b3e002400680130aa2001406080bb007d004e143805a801b002400080110e86)) (q (ReplayFast.packedGroup 1 0x1c14c8000800f0c9c00140018006233c13a82870002025402387a2800b06142fe40018002091a001c08700030794007800111a60a1c00088d3008e) (ReplayFast.packedGroup 0 0x18005003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15439 : (runProg 6 (evenMask 217) (s15439,get4 s15439 0) p15439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u22 := (R (R (R (R (R Z5331 u26 26) u38 38) u86 86) u90 90) u102 102)
  have u100 := (R (R (R (R (R Z5542 u26 26) u36 36) u38 38) u90 90) u102 102)
  have u99 := (R (R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108) u116 116)
  have u98 := (R (R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108) u116 116)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s15439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7350 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1286 u81 81) u90 90),(R (R Z3013 u90 90) u114 114),(R (R Z5540 u26 26) u90 90)⟩,⟨(R u40 Z371 40),(R (R Z1547 u86 86) u90 90),Z3228,(R (R Z6010 u68 68) u108 108)⟩,⟨(R u79 Z658 79),Z2248,Z3536,(R Z6522 u116 116)⟩,⟨(R u79 Z792 79),(R (R Z2672 u20 20) u36 36),(R (R Z4818 u26 26) u90 90),Z6934⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7481 u108 108),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1393,Z3085,(R (R Z5622 u38 38) u102 102)⟩,⟨Z459,(R Z1630 u24 24),(R u127 Z3261 127),Z6112⟩,⟨Z708,(R u106 Z2380 106),Z3618,(R Z6682 u108 108)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z2753,Z4899,(R Z6989 u116 116)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7640 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1443 u90 90),(R u63 Z3139 63),(R (R Z5792 u38 38) u102 102)⟩,⟨(R u79 Z545 79),Z1912,(R u127 Z3298 127),Z6244⟩,⟨(R u79 Z742 79),(R u40 Z2465 40),Z3797,(R Z6737 u68 68)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R u127 Z2850 127),(R (R Z5025 u38 38) u102 102),Z7080⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R (R Z7846 u108 108) u116 116),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,Z1497,Z3208,(R (R Z5814 u38 38) u102 102)⟩,⟨Z603,(R u106 Z2113 106),Z3417,Z6344⟩,⟨(R u15 Z759 15),(R u49 (R u18 Z2545 18) 49),Z3881,(R Z6837 u68 68)⟩,⟨(R u88 Z1218 88),(R u113 Z2943 113),(R (R Z5163 u38 38) u102 102),Z7126⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z7412,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1366,(R u63 Z3037 63),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102)⟩,⟨Z406,(R u63 (R u15 Z1563 15) 63),(R u127 Z3249 127),(R Z6028 u68 68)⟩,⟨Z678,Z2300,Z3553,Z6616⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R u49 Z2707 49),(R (R Z4850 u38 38) u102 102),(R Z6943 u116 116)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7488,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1404,Z3091,(R (R Z5672 u38 38) u102 102)⟩,⟨(R (R Z485 u26 26) u42 42),(R u88 Z1647 88),(R u63 Z3268 63),Z6128⟩,⟨Z714,Z2390,Z3716,Z6696⟩,⟨Z1064,(R (R Z2801 u86 86) u114 114),(R (R Z4966 u26 26) u90 90),(R Z7027 u108 108)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7680 u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1465,(R u127 Z3153 127),(R (R Z5802 u38 38) u102 102)⟩,⟨(R u79 Z556 79),(R (R Z1920 u97 97) u102 102),Z3319,Z6272⟩,⟨(R u79 Z746 79),(R Z2503 u108 108),Z3830,(R Z6781 u68 68)⟩,⟨(R Z1151 u24 24),(R u40 Z2865 40),(R (R Z5103 u26 26) u90 90),Z7110⟩⟩,⟨⟨(R u79 Z328 79),Z1503,Z3214,Z5863⟩,⟨(R (R Z615 u68 68) u108 108),(R u106 (R u98 Z2170 98) 106),Z3462,Z6436⟩,⟨(R u15 Z764 15),Z2594,(R (R Z4737 u26 26) u90 90),Z6889⟩,⟨(R u88 (R Z1232 u86 86) 88),(R u113 Z2955 113),(R (R Z5473 u38 38) u102 102),(R Z7166 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z7432,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1377,(R u127 Z3051 127),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R u65 Z434 65),(R u127 (R u79 Z1589 79) 127),(R u127 Z3253 127),(R Z6084 u108 108)⟩,⟨Z691,Z2345,Z3579,(R Z6656 u108 108)⟩,⟨(R (R Z939 u17 17) u20 20),(R u113 Z2732 113),(R (R Z4871 u38 38) u102 102),Z6970⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z7587,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R (R Z1418 u20 20) u26 26),(R (R Z3118 u108 108) u116 116),(R (R Z5717 u38 38) u102 102)⟩,⟨(R u106 Z498 106),(R u100 (R u99 Z1798 99) 100),(R u63 Z3274 63),(R Z6152 u108 108)⟩,⟨Z718,(R u63 (R u15 Z2417 15) 63),Z3762,(R Z6713 u68 68)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2806,(R (R Z4975 u26 26) u90 90),Z7032⟩⟩,⟨⟨⟨Z244,(R Z7725 u108 108),Z244,Z244⟩,Z1480,(R u127 Z3164 127),(R (R Z5806 u38 38) u102 102)⟩,⟨Z569,(R Z2027 u104 104),Z3352,(R Z6282 u116 116)⟩,⟨(R u79 Z750 79),(R u49 Z2515 49),Z3854,(R Z6818 u68 68)⟩,⟨(R u88 Z1158 88),(R u88 Z2900 88),(R (R Z5111 u26 26) u90 90),(R Z7115 u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R u22 Z1514 22),Z3220,(R Z5956 u68 68)⟩,⟨(R u15 Z622 15),(R u106 (R u98 Z2182 98) 106),Z3489,(R Z6476 u108 108)⟩,⟨(R u15 Z768 15),(R u113 (R u99 Z2632 99) 113),Z4749,Z6899⟩,⟨(R (R Z1257 u17 17) u26 26),Z2965,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z7172⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z7441 u116 116),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1388,(R u127 Z3062 127),(R (R Z5580 u26 26) u90 90)⟩,⟨(R u65 Z447 65),Z1606,(R u127 Z3257 127),Z6097⟩,⟨Z697,Z2352,Z3613,(R Z6674 u108 108)⟩,⟨(R u84 Z951 84),(R u113 Z2743 113),(R (R Z4875 u38 38) u102 102),Z6980⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7630 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u84 Z1428 84),(R (R Z3122 u108 108) u116 116),(R (R Z5722 u38 38) u102 102)⟩,⟨(R u15 Z531 15),(R u99 (R Z1817 u97 97) 99),(R u127 Z3294 127),Z6166⟩,⟨Z722,(R u127 (R u79 Z2443 79) 127),Z3771,(R (R Z6728 u68 68) u116 116)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R u127 Z2840 127),(R (R Z5003 u38 38) u102 102),Z7057⟩⟩,⟨⟨⟨Z275,(R Z7731 u116 116),Z275,Z275⟩,Z1491,Z3195,(R (R Z5810 u38 38) u102 102)⟩,⟨Z581,(R u40 Z2050 40),Z3359,(R Z6330 u108 108)⟩,⟨(R u79 Z754 79),(R u113 Z2534 113),Z3866,(R Z6827 u68 68)⟩,⟨Z1181,(R u49 Z2921 49),Z5144,Z7122⟩⟩,⟨⟨Z349,Z1529,Z3224,(R Z5968 u68 68)⟩,⟨(R u79 Z647 79),(R u99 Z2229 99),Z3498,(R Z6514 u108 108)⟩,⟨(R u79 Z788 79),(R u113 (R u99 Z2636 99) 113),(R (R Z4804 u38 38) u102 102),(R Z6927 u108 108)⟩,⟨Z1274,Z2992,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z7331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7351,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1287 u81 81),Z3018,(R (R Z5541 u26 26) u90 90)⟩,⟨(R u88 Z382 88),(R (R Z1548 u86 86) u90 90),Z3229,(R (R Z6012 u68 68) u108 108)⟩,⟨(R u79 Z659 79),Z2249,Z3538,Z6526⟩,⟨(R u79 Z793 79),(R (R Z2673 u20 20) u36 36),(R (R Z4820 u26 26) u90 90),Z6935⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7482 u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1394,Z3086,(R (R Z5624 u38 38) u102 102)⟩,⟨(R (R Z482 u26 26) u42 42),(R Z1631 u24 24),(R u127 Z3263 127),Z6120⟩,⟨Z709,Z2384,Z3619,(R Z6686 u108 108)⟩,⟨Z1023,(R u22 Z2768 22),Z4901,Z6990⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7641,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1447,(R u63 Z3140 63),(R (R Z5793 u38 38) u102 102)⟩,⟨(R u79 Z550 79),Z1913,(R u127 Z3299 127),Z6248⟩,⟨(R u79 Z743 79),Z2477,Z3799,(R Z6744 u68 68)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R u127 Z2852 127),(R (R Z5026 u38 38) u102 102),Z7081⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),Z1499,Z3210,(R (R Z5815 u38 38) u102 102)⟩,⟨(R Z612 u68 68),(R u106 Z2115 106),Z3418,Z6348⟩,⟨(R u15 Z760 15),(R u49 Z2546 49),Z3883,(R (R Z6874 u68 68) u108 108)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R u113 Z2947 113),(R (R Z5164 u38 38) u102 102),Z7127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7422,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1369,(R u127 Z3045 127),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R u1 Z414 1),(R u63 (R u15 Z1569 15) 63),(R u127 Z3250 127),Z6032⟩,⟨Z688,Z2342,Z3572,(R Z6620 u116 116)⟩,⟨Z917,(R u49 Z2719 49),Z4855,Z6944⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z7573 u108 108),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1413,Z3094,(R (R Z5675 u38 38) u102 102)⟩,⟨Z486,Z1655,(R u63 Z3270 63),Z6140⟩,⟨Z715,(R u106 Z2393 106),Z3719,Z6700⟩,⟨Z1065,(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R Z4968 u26 26) u90 90),(R (R Z7028 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7718 u108 108),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1471,(R u127 Z3154 127),(R (R Z5803 u38 38) u102 102)⟩,⟨(R u79 Z557 79),(R (R Z1922 u97 97) u102 102),Z3320,(R Z6274 u108 108)⟩,⟨(R u79 Z747 79),(R Z2504 u104 104),Z3842,(R Z6782 u68 68)⟩,⟨(R Z1153 u24 24),(R u40 Z2871 40),(R (R Z5104 u26 26) u90 90),Z7112⟩⟩,⟨⟨(R u79 Z331 79),Z1504,Z3216,Z5864⟩,⟨(R (R Z616 u68 68) u108 108),(R u106 (R u98 Z2171 98) 106),Z3465,Z6446⟩,⟨(R u15 Z765 15),(R u49 Z2595 49),(R (R Z4742 u38 38) u102 102),Z6890⟩,⟨Z1235,(R u113 Z2956 113),(R (R Z5477 u38 38) u102 102),Z7168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7433,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1381,(R u127 Z3056 127),(R (R Z5565 u26 26) u90 90)⟩,⟨(R u65 Z437 65),(R u127 (R u79 Z1595 79) 127),(R u127 Z3254 127),Z6088⟩,⟨Z694,Z2347,Z3585,Z6660⟩,⟨(R (R Z940 u17 17) u20 20),(R u113 Z2733 113),(R (R Z4872 u38 38) u102 102),Z6971⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z7611,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u84 Z1425 84),(R Z3119 u116 116),(R (R Z5719 u38 38) u102 102)⟩,⟨(R (R Z506 u66 66) u90 90),(R u100 (R u99 Z1799 99) 100),(R u127 Z3291 127),Z6156⟩,⟨Z719,(R u63 (R u15 Z2420 15) 63),Z3763,(R Z6716 u68 68)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u63 Z2826 63),(R (R Z4976 u26 26) u90 90),(R Z7034 u116 116)⟩⟩,⟨⟨⟨Z247,(R Z7726 u108 108),Z247,Z247⟩,Z1481,(R u127 Z3165 127),(R (R Z5807 u38 38) u102 102)⟩,⟨Z573,(R u40 Z2038 40),Z3353,Z6288⟩,⟨(R u79 Z751 79),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3858,(R Z6821 u68 68)⟩,⟨(R u88 Z1159 88),(R (R Z2906 u104 104) u116 116),(R (R Z5114 u26 26) u90 90),Z7116⟩⟩,⟨⟨(R u79 Z343 79),(R u22 Z1515 22),Z3221,(R Z5958 u68 68)⟩,⟨(R u15 Z634 15),(R (R u106 Z2185 106) u108 108),Z3493,Z6480⟩,⟨(R u79 Z785 79),(R u113 Z2633 113),(R (R Z4754 u26 26) u90 90),Z6900⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z2986 u42 42),(R (R Z5518 u26 26) u90 90),Z7296⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z7442,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,Z1389,(R u127 Z3063 127),(R (R Z5581 u26 26) u90 90)⟩,⟨(R u65 Z449 65),(R Z1627 u24 24),(R u127 Z3258 127),Z6100⟩,⟨Z702,Z2358,Z3614,(R Z6676 u108 108)⟩,⟨(R u84 Z952 84),(R u113 Z2744 113),Z4881,Z6981⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7631 u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u84 Z1429 84),(R (R Z3123 u108 108) u116 116),(R (R Z5724 u38 38) u102 102)⟩,⟨(R u79 Z539 79),Z1885,(R u127 Z3295 127),Z6168⟩,⟨Z723,(R u127 (R u79 Z2446 79) 127),Z3774,(R Z6729 u68 68)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R u127 Z2846 127),Z5008,Z7067⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z7732,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,Z1494,Z3196,(R (R Z5811 u38 38) u102 102)⟩,⟨Z582,Z2096,Z3373,(R Z6332 u108 108)⟩,⟨(R u79 Z755 79),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3868,(R (R Z6834 u68 68) u108 108)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u49 Z2927 49),(R (R Z5160 u38 38) u102 102),(R Z7123 u108 108)⟩⟩,⟨⟨Z353,Z1530,Z3225,(R Z5970 u68 68)⟩,⟨(R u79 Z648 79),(R u99 Z2230 99),Z3500,(R Z6516 u108 108)⟩,⟨(R u79 Z789 79),(R Z2668 u36 36),(R (R Z4813 u26 26) u90 90),(R Z6929 u116 116)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u106 Z2994 106),(R (R Z5531 u26 26) u90 90),(R Z7338 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7390 u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1341,(R u63 Z3024 63),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R u88 Z393 88),(R Z1550 u86 86),(R u63 Z3247 63),(R Z6016 u68 68)⟩,⟨(R u79 Z660 79),Z2252,Z3539,Z6532⟩,⟨(R u79 Z794 79),Z2700,(R (R Z4822 u26 26) u90 90),(R Z6941 u108 108)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7484,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1400,Z3087,(R (R Z5654 u38 38) u102 102)⟩,⟨(R (R Z483 u26 26) u42 42),(R u88 Z1643 88),(R u63 Z3266 63),Z6124⟩,⟨Z711,(R u106 Z2386 106),Z3620,(R Z6688 u108 108)⟩,⟨(R u22 Z1025 22),Z2781,Z4910,Z6991⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7642,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1452,(R u127 Z3151 127),(R (R Z5794 u38 38) u102 102)⟩,⟨(R u79 Z551 79),(R (R Z1918 u97 97) u102 102),(R u127 Z3300 127),Z6252⟩,⟨(R u79 Z744 79),(R (R Z2501 u104 104) u108 108),Z3800,(R Z6747 u68 68)⟩,⟨(R (R u22 Z1100 22) u24 24),Z2855,(R (R Z5027 u38 38) u102 102),Z7106⟩⟩,⟨⟨(R u15 Z308 15),Z1500,Z3211,Z5833⟩,⟨(R (R Z613 u68 68) u108 108),(R Z2135 u97 97),Z3452,Z6406⟩,⟨(R u15 Z761 15),(R u49 (R u18 Z2548 18) 49),Z3885,(R (R Z6881 u68 68) u116 116)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R u113 Z2952 113),(R (R Z5430 u26 26) u90 90),Z7151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7423,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1370,(R u127 Z3049 127),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R u1 Z415 1),(R u63 (R u15 Z1572 15) 63),(R u127 Z3251 127),Z6040⟩,⟨Z689,Z2343,Z3575,Z6628⟩,⟨Z934,(R u113 Z2727 113),(R (R Z4868 u38 38) u102 102),Z6945⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z7577,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R (R Z1415 u20 20) u26 26),Z3101,(R (R Z5676 u38 38) u102 102)⟩,⟨(R u106 Z489 106),(R u100 (R u99 Z1796 99) 100),(R u63 Z3271 63),Z6148⟩,⟨Z716,(R Z2398 u102 102),Z3756,(R Z6704 u116 116)⟩,⟨Z1069,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),(R Z7029 u108 108)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7723 u108 108),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1478,(R u127 Z3162 127),(R (R Z5804 u38 38) u102 102)⟩,⟨Z562,(R Z1923 u97 97),Z3324,(R Z6276 u108 108)⟩,⟨(R u79 Z748 79),(R (R Z2505 u104 104) u108 108),Z3847,(R Z6791 u68 68)⟩,⟨(R Z1154 u24 24),(R u40 Z2876 40),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R Z7113 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R u22 Z1508 22),Z3217,Z5869⟩,⟨(R (R Z617 u68 68) u108 108),(R u106 (R u98 Z2179 98) 106),Z3467,Z6472⟩,⟨(R u15 Z766 15),(R u49 Z2596 49),Z4745,Z6897⟩,⟨Z1248,(R u113 Z2958 113),Z5494,(R Z7170 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7439 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1382,(R u127 Z3057 127),(R (R Z5573 u26 26) u90 90)⟩,⟨(R u65 Z440 65),(R u127 (R u79 Z1598 79) 127),(R u127 Z3255 127),(R Z6090 u116 116)⟩,⟨Z695,Z2348,Z3591,(R Z6664 u116 116)⟩,⟨(R (R Z941 u17 17) u20 20),(R u113 Z2738 113),(R (R Z4873 u38 38) u102 102),(R Z6977 u108 108)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z7618 u108 108),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,Z1426,(R Z3120 u108 108),(R (R Z5720 u38 38) u102 102)⟩,⟨(R u15 Z518 15),(R u100 (R u99 Z1800 99) 100),(R u127 Z3292 127),(R Z6160 u116 116)⟩,⟨Z720,(R u63 (R u15 Z2421 15) 63),Z3765,(R Z6720 u68 68)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u127 Z2834 127),(R (R Z4977 u26 26) u90 90),(R Z7035 u116 116)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z7727 u116 116),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1482,(R u127 Z3166 127),(R (R Z5808 u38 38) u102 102)⟩,⟨Z579,(R u40 Z2039 40),Z3355,Z6290⟩,⟨(R u79 Z752 79),(R u113 Z2530 113),Z3861,(R Z6825 u68 68)⟩,⟨(R u88 Z1162 88),Z2912,(R (R Z5129 u38 38) u102 102),Z7117⟩⟩,⟨⟨(R u79 Z344 79),Z1516,Z3222,(R Z5960 u68 68)⟩,⟨(R u79 Z645 79),Z2189,Z3495,(R Z6482 u116 116)⟩,⟨(R u79 Z786 79),(R u113 (R u99 Z2634 99) 113),Z4757,Z6917⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z2989 u26 26) u42 42),(R (R Z5519 u26 26) u90 90),Z7305⟩⟩⟩,⟨⟨⟨⟨Z88,Z7443,Z88,Z88⟩,Z1390,Z3068,(R (R Z5583 u26 26) u90 90)⟩,⟨(R u65 Z450 65),(R Z1628 u24 24),(R u127 Z3259 127),Z6106⟩,⟨Z705,Z2364,Z3615,(R (R Z6678 u108 108) u116 116)⟩,⟨(R Z969 u81 81),(R u113 Z2745 113),Z4890,(R Z6987 u108 108)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7632,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u84 Z1437 84),Z3124,(R (R Z5790 u38 38) u102 102)⟩,⟨(R u79 Z543 79),(R (R Z1892 u33 33) u38 38),(R u127 Z3296 127),Z6236⟩,⟨(R u15 Z726 15),(R u127 (R u79 Z2447 79) 127),Z3793,(R Z6730 u68 68)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R u127 Z2847 127),(R (R Z5021 u38 38) u102 102),Z7070⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R Z7815 u116 116),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,Z1495,Z3199,(R (R Z5812 u38 38) u102 102)⟩,⟨Z585,(R u106 Z2110 106),Z3375,Z6336⟩,⟨(R u79 Z757 79),(R u49 Z2542 49),Z3874,(R Z6835 u68 68)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R u49 Z2930 49),(R (R Z5161 u38 38) u102 102),Z7124⟩⟩,⟨⟨(R u40 Z360 40),Z1536,Z3226,(R Z5984 u68 68)⟩,⟨(R u79 Z656 79),(R u99 Z2235 99),Z3528,Z6518⟩,⟨(R u79 Z790 79),(R (R Z2670 u20 20) u36 36),(R (R Z4815 u26 26) u90 90),Z6930⟩,⟨(R (R Z1283 u81 81) u90 90),(R u106 Z2997 106),(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),(R Z7348 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7395 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1364,(R u63 Z3025 63),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R (R Z401 u68 68) u104 104),(R (R Z1552 u86 86) u90 90),(R u127 Z3248 127),(R (R Z6020 u68 68) u116 116)⟩,⟨Z671,Z2261,Z3540,(R Z6612 u108 108)⟩,⟨Z810,(R u49 Z2706 49),(R (R Z4825 u26 26) u90 90),Z6942⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z7486 u116 116),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,Z1401,Z3089,Z5662⟩,⟨(R (R Z484 u26 26) u42 42),(R u88 Z1646 88),(R u63 Z3267 63),Z6126⟩,⟨Z712,(R u106 Z2387 106),Z3670,(R Z6692 u116 116)⟩,⟨Z1063,(R (R Z2800 u102 102) u114 114),Z4917,(R Z7013 u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7679 u108 108) u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1464,(R u127 Z3152 127),(R (R Z5795 u38 38) u102 102)⟩,⟨(R u79 Z555 79),(R (R Z1919 u97 97) u102 102),Z3317,Z6264⟩,⟨(R u79 Z745 79),(R (R Z2502 u104 104) u108 108),Z3823,(R Z6768 u68 68)⟩,⟨Z1129,Z2859,Z5054,Z7107⟩⟩,⟨⟨(R u15 Z320 15),(R u22 Z1502 22),Z3212,Z5835⟩,⟨(R Z614 u108 108),(R u106 (R u98 Z2167 98) 106),Z3456,(R Z6430 u108 108)⟩,⟨(R u15 Z762 15),(R u49 (R u18 Z2550 18) 49),Z3886,Z6886⟩,⟨(R u88 (R u84 Z1227 84) 88),(R u113 Z2953 113),(R (R Z5455 u38 38) u102 102),(R Z7163 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7429 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1371,(R u127 Z3050 127),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R u1 Z423 1),(R u63 (R u15 Z1573 15) 63),(R u127 Z3252 127),(R Z6082 u108 108)⟩,⟨Z690,Z2344,Z3577,(R Z6654 u108 108)⟩,⟨Z935,(R u113 Z2731 113),(R (R Z4870 u38 38) u102 102),(R Z6968 u116 116)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z7586,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1416 u20 20) u26 26),Z3110,(R (R Z5679 u38 38) u102 102)⟩,⟨(R u106 Z492 106),(R u100 (R u99 Z1797 99) 100),(R u63 Z3273 63),(R Z6150 u108 108)⟩,⟨Z717,(R u63 (R u15 Z2411 15) 63),Z3759,(R Z6706 u116 116)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R Z4973 u26 26) u90 90),(R Z7030 u108 108)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7724 u108 108) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1479,(R u127 Z3163 127),(R (R Z5805 u38 38) u102 102)⟩,⟨Z565,(R u40 Z1981 40),Z3351,Z6280⟩,⟨(R u79 Z749 79),(R u49 Z2509 49),Z3849,(R Z6817 u68 68)⟩,⟨(R u88 Z1156 88),(R u88 Z2889 88),(R (R Z5107 u26 26) u90 90),Z7114⟩⟩,⟨⟨(R u79 Z340 79),(R u22 Z1509 22),Z3218,(R Z5954 u68 68)⟩,⟨Z618,(R u106 (R u98 Z2180 98) 106),Z3488,(R Z6474 u108 108)⟩,⟨(R u15 Z767 15),(R u49 Z2598 49),Z4747,(R Z6898 u116 116)⟩,⟨(R (R Z1256 u17 17) u26 26),Z2961,(R (R Z5510 u26 26) u90 90),(R Z7171 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z7440,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1387,(R u127 Z3061 127),(R (R Z5574 u26 26) u90 90)⟩,⟨(R u65 Z446 65),(R u127 (R u79 Z1599 79) 127),(R u127 Z3256 127),(R Z6092 u116 116)⟩,⟨Z696,Z2351,Z3596,Z6672⟩,⟨(R u84 Z948 84),(R u113 Z2739 113),(R (R Z4874 u38 38) u102 102),(R Z6979 u116 116)⟩⟩,⟨⟨⟨Z194,(R Z7626 u108 108),Z194,Z194⟩,Z1427,(R (R Z3121 u108 108) u116 116),(R (R Z5721 u38 38) u102 102)⟩,⟨(R u15 Z519 15),(R u100 (R u99 Z1801 99) 100),(R u127 Z3293 127),Z6164⟩,⟨Z721,(R u127 (R u79 Z2437 79) 127),Z3767,(R Z6727 u68 68)⟩,⟨(R Z1075 u81 81),(R u127 Z2837 127),(R (R Z4993 u38 38) u102 102),Z7036⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z7730 u116 116),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1490,Z3177,(R (R Z5809 u38 38) u102 102)⟩,⟨Z580,(R u40 Z2040 40),Z3357,Z6292⟩,⟨(R u79 Z753 79),(R u113 Z2531 113),Z3864,(R (R Z6826 u68 68) u116 116)⟩,⟨(R u88 Z1165 88),(R u49 Z2920 49),(R (R Z5139 u38 38) u102 102),Z7120⟩⟩,⟨⟨(R u79 Z346 79),(R u22 Z1520 22),Z3223,(R Z5966 u68 68)⟩,⟨(R u79 Z646 79),(R Z2214 u35 35),Z3496,Z6490⟩,⟨(R u79 Z787 79),(R u113 Z2635 113),Z4764,Z6921⟩,⟨Z1273,(R (R Z2990 u26 26) u42 42),(R (R Z5520 u26 26) u90 90),Z7306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7479 u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1392,Z3071,(R (R Z5620 u38 38) u102 102)⟩,⟨(R u65 Z452 65),Z1629,(R u127 Z3260 127),Z6108⟩,⟨Z706,(R u106 Z2375 106),Z3616,(R (R Z6680 u108 108) u116 116)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z2750,Z4892,Z6988⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7638 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 Z1440 84),(R u63 Z3127 63),(R (R Z5791 u38 38) u102 102)⟩,⟨(R u79 Z544 79),Z1911,(R u127 Z3297 127),Z6242⟩,⟨(R u15 Z741 15),Z2454,Z3794,(R Z6736 u68 68)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R u127 Z2849 127),(R (R Z5023 u38 38) u102 102),Z7071⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R Z7844 u108 108),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,Z1496,Z3201,(R (R Z5813 u38 38) u102 102)⟩,⟨Z594,(R u106 Z2112 106),Z3413,(R Z6338 u116 116)⟩,⟨Z758,(R u49 Z2543 49),Z3875,(R (R Z6836 u68 68) u116 116)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R u113 Z2940 113),(R (R Z5162 u38 38) u102 102),(R Z7125 u116 116)⟩⟩,⟨⟨(R u40 Z366 40),Z1542,Z3227,(R Z5986 u68 68)⟩,⟨(R u79 Z657 79),(R Z2238 u108 108),Z3534,Z6520⟩,⟨(R u79 Z791 79),(R (R Z2671 u20 20) u36 36),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),Z6931⟩,⟨(R (R Z1285 u81 81) u90 90),(R u106 Z3003 106),(R (R Z5539 u26 26) u90 90),Z7349⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15439 ok15439)
