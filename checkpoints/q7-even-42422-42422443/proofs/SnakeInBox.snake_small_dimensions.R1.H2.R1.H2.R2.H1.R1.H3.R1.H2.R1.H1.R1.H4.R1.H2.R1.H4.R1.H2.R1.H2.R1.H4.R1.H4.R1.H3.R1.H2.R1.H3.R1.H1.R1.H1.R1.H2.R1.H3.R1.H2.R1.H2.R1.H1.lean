import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s36903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 909817292467552292) (lf 57349)) (node (lf 1335331) (lf 112162266054680) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 136352864600136) (lf 5436416071) (lf 5436416071)) (node (lf 16846266603) (lf 108859436556358) (lf 16846266603) (lf 16846266603))) (node (node (lf 80396297311661228071944203) (lf 3309933) (lf 828755795293700138) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 9150422815860589019164) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716465226540187664) (lf 1004384090159480844) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846315731) (lf 7748299120674179547148) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 11678277678) (lf 945857084602859576) (lf 3422740499)) (node (lf 12148056213) (lf 1080981565829988396) (lf 12148056213) (lf 12148056213)) (node (lf 48934106505241) (lf 860280998322323492) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846119099) (lf 76973599227916) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 702640708586242064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 13691699254) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 93464864358442) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 81371645739028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3260741) (lf 990882085760368676) (lf 1204363)) (node (lf 1026919682161262724) (lf 112162668757016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1486246157188947978) (lf 14631403610) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 13429788193594314358828) (lf 122609640030288) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 93466273644586) (lf 80999653353768227677749252)) (node (lf 16174817455) (lf 131951865233436) (lf 16174817455) (lf 16174817455)) (node (lf 1089988771729391762) (lf 909804096918732812) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 738667312487628812) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 112163273785402) (lf 972886378143219782) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 9150449847353957941294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 122606553006116) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 7305649324896429572116) (lf 16980599005) (lf 16980599005))) (node (node (lf 88521223348365) (lf 918844284810625040) (lf 88521223348365) (lf 88521223348365)) (node (lf 138550948823196) (lf 9150449853951027707962) (lf 138550948823196) (lf 138550948823196)) (node (lf 1892547) (lf 1004413779524010034) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 7305658340891777351716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 7453313359374526644262) (lf 10000375941)) (node (lf 7046750245) (lf 1135017065582231576) (lf 7046750245) (lf 7046750245)) (node (lf 130306960629963) (lf 9150666037728258162766) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449731119) (lf 115455701016658) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3539327) (lf 8707691962986127622194) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 1080963973643681836) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327403610133) (lf 76973599350796) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 8117333081340843999244) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 119860459233370) (lf 1062968266563715152) (lf 1677910023)) (node (lf 4362543157) (lf 7379562419573154644020) (lf 4362543157) (lf 4362543157)) (node (lf 120410684874907) (lf 1062972118612672548) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 747678909788897300) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 85764859985944) (lf 221199) (lf 221199)) (node (lf 1581241) (lf 927853686309896256) (lf 1581241) (lf 1581241)) (node (lf 958565) (lf 1004413779926663224) (lf 958565) (lf 958565)) (node (lf 3440927) (lf 8117333094534983532580) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3178845) (lf 8117540261217354580006) (lf 13356032135)) (node (lf 102816082649227) (lf 16107044888) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 131956025983066) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084153425) (lf 122610311299164) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1224996691971784716) (lf 117658683621400) (lf 8707755016679445807160) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 1080973869248479276) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 122605479264276) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708208312) (lf 8707691942095406694412) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573028832560988180) (lf 136352529055828) (lf 118755041280088) (lf 10330573028832560988180)) (node (lf 1116998273120780468) (lf 117659824472116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1567320846287667228) (lf 1004418176765280294) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8658067569) (lf 7748461254658811691028) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 5637505048) (lf 1564823) (lf 1564823)) (node (lf 12027664488512367419398) (lf 138551351017536) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66528037642343) (lf 101162855161912) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506477) (lf 828752496758816804) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 1062939679261327396) (lf 155655)) (node (lf 417827) (lf 1080962874132037656) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 13826097230) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 1004418179181199434) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3408241) (lf 8707691958588081111082) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 109961632350236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 860278797688422412) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867123) (lf 6125057699778824273932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 963877534721294388) (lf 972878682367131704) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 16912449580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426865689) (lf 1004400584444756004) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727732019293) (lf 972854492306014220) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237020685) (lf 6641530507245635469328) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123835) (lf 113261912113206) (lf 16980123835) (lf 16980123835)) (node (lf 942181) (lf 972870984376451114) (lf 942181) (lf 942181)) (node (lf 3457291) (lf 945837293393559572) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597587) (lf 3211591) (lf 6567806593440074252326) (lf 1597587)) (node (lf 3691307015) (lf 1116994970222805016) (lf 3691307015) (lf 3691307015)) (node (lf 113813212455051) (lf 16913105020) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091621) (lf 120959097602128) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 8707836073776157229098) (lf 9887652997285959254020)) (node (lf 16107700398) (lf 9298275991627431346204) (lf 16107700398) (lf 16107700398)) (node (lf 64327403610195) (lf 945832893937762316) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896951) (lf 7453232280287582666764) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840616371454885892) (lf 1135014320964337722) (lf 990902974870585418) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 13691633710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 972882533879054372) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980484317) (lf 7969732111551181389844) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506840682637) (lf 13691387920) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 113262180548666) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1004421476105519154) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 7969741127546529169444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 828753597881057318) (lf 2617368583)) (node (lf 162734700544036) (lf 1671192) (lf 162734700544036) (lf 162734700544036)) (node (lf 129757137707210) (lf 1117010363385823316) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194287) (lf 122609640308818) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 89620666875928) (lf 990889780731052082) (lf 5301985295)) (node (lf 102816619585683) (lf 12482723884) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433429) (lf 1004392886789505044) (lf 7852433429) (lf 7852433429)) (node (lf 70926621122649) (lf 7305712370893166362636) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12282159251) (lf 131955086458915) (lf 129749620686928) (lf 12282159251)) (node (lf 8120639541) (lf 918844287226544180) (lf 8120639541) (lf 8120639541)) (node (lf 8191345281055680184474) (lf 860280998456541222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 8707628896098669903892) (lf 2056431) (lf 2056431))) (node (node (lf 778255) (lf 112160655245336) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 13691781184) (lf 1630403) (lf 1630403)) (node (lf 15839568036) (lf 122607895183416) (lf 15839568036) (lf 15839568036)) (node (lf 3178789) (lf 6789203550022498926628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109960827551876) (lf 3514795) (lf 990883184466690086) (lf 109960827551876)) (node (lf 1053944579064422562) (lf 1135043453861691416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 136355548954736) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 129749620686943) (lf 16175194349) (lf 16175194349))) (node (node (lf 1225023081257508876) (lf 1597464) (lf 909828286778523704) (lf 1225023081257508876)) (node (lf 64325255864357) (lf 13690896428) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1004421474092253204) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 891789699013197836) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 14362894422) (lf 6107144219) (lf 6107144219)) (node (lf 11584834533905444192282) (lf 138550545711156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103053652125) (lf 105014501376038) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969217) (lf 8707691946493453205524) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 136347495268376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486189767) (lf 13691846728) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 108858027147334) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 828752498369429540) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 945846088681275428) (lf 1138821)) (node (lf 1466531) (lf 900819985864507416) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 1671252) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 1004423676739420234) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3178869) (lf 8707755008982864412714) (lf 13624369291)) (node (lf 11745419407) (lf 13691486236) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469814947858) (lf 765688908842614796) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727597867061) (lf 7305649320498383061004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 101162855235640) (lf 14161207443)) (node (lf 135802102669491) (lf 819750795330633774) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900403601361141784) (lf 891817740586237988) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 114852675792889672658419804) (lf 8707854071681992327180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164980977407000588) (lf 9664036880) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953493661) (lf 119858981978166) (lf 12953493661) (lf 12953493661)) (node (lf 13060808272824844976162) (lf 1004423674591936554) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3293453) (lf 972858891157831700) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 7969759143044550311974) (lf 2483134469)) (node (lf 100617059360903) (lf 1080969471201902616) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 13825114190) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 129749620613200) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112709673787525) (lf 3506557) (lf 93466273841194) (lf 112709673787525)) (node (lf 16107700368) (lf 112162266054700) (lf 16107700368) (lf 16107700368)) (node (lf 51132995624981) (lf 990868890211549196) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 747674510937079820) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 963875884313002048) (lf 945866980207509578) (lf 810733704834072708)) (node (lf 31339772813337) (lf 1116988373153251374) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825607806998102042) (lf 990882084351082532) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056863) (lf 738671710534139924) (lf 1056863) (lf 1056863))) (node (node (lf 14832345237) (lf 113259361976336) (lf 14832345237) (lf 14832345237)) (node (lf 1564859) (lf 9150566947541339553850) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1062972119552196658) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 747687705881919524) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171591) (lf 3490135) (lf 8707755006783841157158) (lf 1171591)) (node (lf 32438747504683) (lf 1080977167783411736) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097464460) (lf 16643981396) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 118754235899992) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 107214597963800) (lf 945853786067976242) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 963875879145439276) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426781003847) (lf 1004396185324437524) (lf 65426781003847) (lf 65426781003847)) (node (lf 66527500640313) (lf 801717707270930444) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 13825761358) (lf 972892976018292818) (lf 14429905047)) (node (lf 66524816023577) (lf 112162266316852) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 860288695038050342) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 801722102901522452) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 1134992876326060056) (lf 1319055) (lf 1319055)) (node (lf 178126521434116) (lf 113262583201856) (lf 178126521434116) (lf 178126521434116)) (node (lf 7047274535) (lf 972882535221231672) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 7748434241857140441124) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13422952580) (lf 3342691) (lf 1062940779310055462) (lf 13422952580)) (node (lf 24741897609229) (lf 10469343260) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 122605479125012) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986913395) (lf 14966227048) (lf 7986913395) (lf 7986913395))) (node (node (lf 10805715085) (lf 864780749122306076) (lf 972878680488017976) (lf 10805715085)) (node (lf 101716973740197) (lf 136353133035564) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 122605479460884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 7969903243938975268876) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 14631329882) (lf 10537361547) (lf 10537361547)) (node (lf 12550824091) (lf 918839889314185270) (lf 12550824091) (lf 12550824091)) (node (lf 1135028616763637916) (lf 105014501474342) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249018097) (lf 8117459186528457113620) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346525) (lf 112161863352344) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 113263120072776) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 972886377539240006) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309875) (lf 7969885242734605287460) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8707836070477622345764) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1080963973643681816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979639883) (lf 981902380201885782) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 1062972121162809418) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3252619) (lf 972870983906623530) (lf 15944059559947)) (node (lf 131403384971407) (lf 1080949679992766492) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 860288693293219852) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582258228) (lf 7969732107153134878732) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 108858631127110) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 918839888777314350) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221000) (lf 909817291058266148) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020088513050675347548) (lf 6125057704176870785044) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572230805) (lf 819734302656217104) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565599989916) (lf 9298276005921082507318) (lf 105565599989916) (lf 105565599989916)) (node (lf 1876163) (lf 1062972119015325738) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1062930883705405460) (lf 3457297) (lf 3457297)))) (node (node (node (lf 303109) (lf 3490127) (lf 765703203903062054) (lf 303109)) (node (lf 1035923583015338118) (lf 109956800512024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 119860592590926) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399366860) (lf 972892974609006674) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 918813498284261508) (lf 3408255) (lf 828760193340211250) (lf 918813498284261508)) (node (lf 92484965266054652776169490) (lf 864791188308672556) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241853525) (lf 122604942589964) (lf 6241853525) (lf 6241853525)) (node (lf 16577880247) (lf 7305676342096147333132) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 1116999922857476160) (lf 972892974139195472) (lf 810733704834072708)) (node (lf 66524816023607) (lf 7379517383576880857140) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 122606553202724) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 7748380189865518874644) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 119856431841296) (lf 270359) (lf 270359)) (node (lf 1441187619047669792) (lf 918844288031850560) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047258149) (lf 891813887665029176) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 7453250307880231714852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 91266445082662) (lf 11208351879)) (node (lf 32438747488267) (lf 136347495596056) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028331806795) (lf 131955757547606) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856946281) (lf 118755041206360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 13691543576) (lf 7453376419664914595896) (lf 13892706439)) (node (lf 1482805) (lf 1135012667535654956) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1004411578487455764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956054201) (lf 7748461250260765179916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48932092846101) (lf 688163) (lf 990910672257384536) (lf 48932092846101)) (node (lf 136902151184567) (lf 113261777895476) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 1004413778718703654) (lf 68725718556701) (lf 68725718556701)) (node (lf 1827007) (lf 801722105317441556) (lf 1827007) (lf 1827007))) (node (node (lf 1269903) (lf 102258474057752) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 1116998268757901376) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004423675531460664) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8707664933691781955620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885787659) (lf 3309929) (lf 8707664936990316838954) (lf 2885787659)) (node (lf 1351139264859291684) (lf 810733700471226396) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 62127843434513) (lf 14966128703) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 6272559594774731063308) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 13086916652) (lf 7969939296925250109496) (lf 1204243)) (node (lf 99517816152213) (lf 688172) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 81371645861908) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315739) (lf 972854491232206860) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 16845856923) (lf 918844287360761910) (lf 16845856923) (lf 16845856923)) (node (lf 778331) (lf 891806191083634730) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 945837291111841812) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 819754091852234776) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 1135017065582329928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 108858631249990) (lf 7315742763) (lf 7315742763)) (node (lf 3473719) (lf 909817290051633188) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 972867685371740196) (lf 90117)) (node (lf 303139) (lf 927840484519739416) (lf 303139) (lf 303139)) (node (lf 5973286983) (lf 138551887888456) (lf 5973286983) (lf 5973286983)) (node (lf 15906726091) (lf 122608835002438) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3342701) (lf 7969822195638356869162) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 918839887569354780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271052884049936) (lf 860277698176778252) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16846315699) (lf 666609717644263436) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 13087653934) (lf 8117540271112959230008) (lf 3422773267)) (node (lf 828761849185206420) (lf 14630469676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426882073) (lf 765702102982148132) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 7969939272735994298380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 810727101253746704) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1080976072969682998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 122606955659306) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 7969939277134040809492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1062939679261524004) (lf 1335435)) (node (lf 1368103) (lf 102260219002904) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694858) (lf 1080983771027472474) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 139104396091627) (lf 118753162035263) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 7969939289228668715050) (lf 9887580933094851559428)) (node (lf 16174669969) (lf 136349911810076) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970752647314) (lf 1004413776973873164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147507) (lf 6272640659568023879692) (lf 8121147507) (lf 8121147507))) (node (node (lf 46732801187861) (lf 12483584058) (lf 8707836089169320017990) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 918844286823890990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978131) (lf 945860936114782244) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224653533) (lf 7453223277486374420500) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805813397) (lf 109960827043856) (lf 10805813397) (lf 10805813397)) (node (lf 138551351476380) (lf 918844287629197370) (lf 138551351476380) (lf 138551351476380)) (node (lf 1892515) (lf 97862910869554) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 7453232293481722200100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3162451) (lf 828753596270444582) (lf 11074117765)) (node (lf 7046897703) (lf 113263388508184) (lf 7046897703) (lf 7046897703)) (node (lf 121509793849485) (lf 981902372551442516) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194347) (lf 122609640210514) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 107212048072720) (lf 828760195756130354) (lf 5301739535)) (node (lf 102816619602099) (lf 1116992771199516716) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852499029) (lf 122604942688268) (lf 7852499029) (lf 7852499029)) (node (lf 66528440393833) (lf 765688909446594572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 1671203) (lf 118755041149008) (lf 3691192343)) (node (lf 35737953542169) (lf 918839889179967540) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855771) (lf 105014367256612) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105567) (lf 6789167512429386874900) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 810733698323546136) (lf 778267) (lf 778267)) (node (lf 1581217) (lf 112163071623232) (lf 1581217) (lf 1581217)) (node (lf 7852564517) (lf 101160438980664) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 765702103586127908) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13490069639) (lf 3244381) (lf 972868785957175334) (lf 13490069639)) (node (lf 129205167055019) (lf 16643981336) (lf 129205167055019) (lf 129205167055019)) (node (lf 43435743043599) (lf 136354072559706) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242088) (lf 1062970465587028060) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1225023080250851340) (lf 117660831105048) (lf 891813889074315320) (lf 1225023080250851340)) (node (lf 64324987412517) (lf 1117002666804314156) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 945837291984273428) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315055288) (lf 828739305035202572) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10330573028833030774806) (lf 138551552344148) (lf 1062968267100749912) (lf 10330573028833030774806)) (node (lf 136352328261814) (lf 119858847760436) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053766861) (lf 972868785353195558) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 7969822183543728963604) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 117653515894808) (lf 1826967) (lf 1826967)) (node (lf 12027736546106405347334) (lf 9150666030031676768320) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7584161895) (lf 122607895478328) (lf 7584161895) (lf 7584161895)) (node (lf 3522861) (lf 7748461263454904713252) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 90167738761252) (lf 155659)) (node (lf 1351843) (lf 1116991671687872536) (lf 1351843) (lf 1351843)) (node (lf 5973352521) (lf 1080977173957705806) (lf 5973352521) (lf 5973352521)) (node (lf 16846250187) (lf 972888576562495562) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3482023) (lf 828755797709619242) (lf 11476787339)) (node (lf 11745452199) (lf 927853683893977116) (lf 11745452199) (lf 11745452199)) (node (lf 50033618214931) (lf 747674510333100044) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329415253) (lf 6272631652368769122316) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 12080930868) (lf 990893080071340088) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1117024657037197356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426767385) (lf 828752495617966116) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889558125) (lf 8707836057283482812428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10477894764999764770828) (lf 702640712344371216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550840477) (lf 12214501430) (lf 12550840477) (lf 12550840477)) (node (lf 876647) (lf 1004421475568648234) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 8117540251321749930004) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 6789167522324991524902) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 900825483422728216) (lf 6912663591) (lf 6912663591)) (node (lf 129207314784459) (lf 1117024662674407536) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057823949) (lf 120952655151184) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887652997286160605188) (lf 3391869) (lf 990885383489945642) (lf 9887652997286160605188)) (node (lf 16107552912) (lf 864786790262095916) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369429) (lf 1004418175020449804) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 747674509326467084) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840616371656237060) (lf 112163273834560) (lf 111057654382666) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1117004869451841582) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 972867685841567780) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 8117306064141126238228) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14832378013) (lf 1080976070419546128) (lf 14832378013) (lf 14832378013)) (node (lf 516151) (lf 981886979388637242) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1004423675128807474) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8117315080136474017828) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 8707691956389057855526) (lf 4764852231)) (node (lf 162734700691494) (lf 131955086458904) (lf 162734700691494) (lf 162734700691494)) (node (lf 120960038027404) (lf 14630469716) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943823) (lf 990910671653404760) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 98966985670680) (lf 97863514849330) (lf 9731956875)) (node (lf 133603213631667) (lf 900825483422728236) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 860278798225293332) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 801717704855011340) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 136353133650040) (lf 7785480272) (lf 14429642899)) (node (lf 66524279119897) (lf 900818887158333492) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 1004396186532397094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 765693308298412052) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 10469212184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1080976073640771648) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 945860937456959544) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7305712384087305895972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109960827551876) (lf 3162467) (lf 990883185271996454) (lf 109960827551876)) (node (lf 1053937981793255562) (lf 810733698323677212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 138554572243056) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952557) (lf 129757338239080) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956877) (lf 136350381572120) (lf 8707773031077955321912) (lf 9731956877)) (node (lf 64325255864341) (lf 117661435084844) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 990873288258060308) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 8707754992490189996044) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644171) (lf 1117010366271782998) (lf 3959644171) (lf 3959644171)) (node (lf 11585104751532957909018) (lf 837769591886659638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297944780) (lf 122606687420454) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050873) (lf 828743703081713684) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 810743593928343576) (lf 1318945) (lf 1318945)) (node (lf 113812943986823) (lf 1080976074177642568) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121098345) (lf 122608834707526) (lf 8121098345) (lf 8121098345)) (node (lf 3457327) (lf 8707691955289546227748) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 945846089486581796) (lf 1204357)) (node (lf 1351717) (lf 112162400288792) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 131955086458964) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 111057654505546) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3277173) (lf 909820588586516522) (lf 13624500363)) (node (lf 16040452263) (lf 1117004868243882012) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668838203410) (lf 1004396184787566604) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 66528305913909) (lf 7453223273088327909388) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 100066497560630) (lf 1062950674914705464) (lf 12013756563)) (node (lf 101717107859607) (lf 100067235512366) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 891802892548751396) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020102025499227619436) (lf 1062926485121990668) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875768844) (lf 918833289694183440) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16980123829) (lf 131953610063926) (lf 16980123829) (lf 16980123829)) (node (lf 1892581) (lf 105014769811498) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 990873288862040084) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3244363) (lf 8117333095634495160358) (lf 106501)) (node (lf 127005875364007) (lf 1116998268757737496) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 1117005965339295822) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080994218402152652) (lf 129757338239056) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112710479126669) (lf 3539325) (lf 1062942978333311018) (lf 112710479126669)) (node (lf 1466419) (lf 98961684070444) (lf 1466419) (lf 1466419)) (node (lf 7852433491) (lf 1004423672578670604) (lf 7852433491) (lf 7852433491)) (node (lf 16712130775) (lf 8707610877302113878028) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 981890282822516800) (lf 972888577971781706) (lf 85771907383428)) (node (lf 66524279136309) (lf 119858445107246) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 1004423674189283364) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 6272640663966070390804) (lf 1007735) (lf 1007735))) (node (node (lf 14832345229) (lf 9664364560) (lf 14832345229) (lf 14832345229)) (node (lf 1564855) (lf 131953878499386) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 105015306780722) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 6567806592340562624548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3211609) (lf 909818391173873702) (lf 1237127)) (node (lf 58827026571307) (lf 1117005965339246616) (lf 58827026571307) (lf 58827026571307)) (node (lf 129757137707148) (lf 16912449620) (lf 129757137707148) (lf 129757137707148)) (node (lf 16040714415) (lf 122610042863704) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 102265520603160) (lf 972875383832248370) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 12885426220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 1004400583371014164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 7305739392490930634764) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 963870385950048390) (lf 13826023502) (lf 990907373722501202) (lf 963870385950048390)) (node (lf 8120639513) (lf 13691682868) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 1004403883113906214) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 7748434233061047418900) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 95660598984728) (lf 1564833) (lf 1564833)) (node (lf 178127595175940) (lf 981890277923520576) (lf 178127595175940) (lf 178127595175940)) (node (lf 6912794663) (lf 972878680957845560) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 7969795170742057713700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3178857) (lf 6789203553321033809962) (lf 1138699)) (node (lf 59926403964965) (lf 7084333436405832597532) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 122606552866852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 129750157590623) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187981) (lf 10940022812) (lf 101162049732664) (lf 1187981)) (node (lf 101716973740181) (lf 13825065004) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 1062930883168428052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 909804097522712588) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 16845856947) (lf 864791189650931766) (lf 16845856947) (lf 16845856947)) (node (lf 1135028616763637916) (lf 122606687518758) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249018049) (lf 891794097865015316) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 963880277192114248) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 1004421477447696454) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 891802893152731172) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 972867687250853924) (lf 1204359)) (node (lf 98967120789636) (lf 1116992771199516696) (lf 98967120789636) (lf 98967120789636)) (node (lf 1486246157188972619) (lf 14362968150) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429734148749317144620) (lf 111058459639871) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740152582155) (lf 3375481) (lf 990885382684540970) (lf 24740152582155)) (node (lf 131403384938639) (lf 1116978477548601372) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 1004403881369075724) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434528969722038816768052) (lf 8117306059743079727116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 13087719478) (lf 1062958370958999622) (lf 1220629)) (node (lf 135801968418983) (lf 7896071250339426730030) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221000) (lf 1004413778584485924) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025498824900700) (lf 6272631656766815633428) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537361549) (lf 837748701165731856) (lf 10537361549) (lf 10537361549)) (node (lf 138551351525556) (lf 918839889582620730) (lf 138551351525556) (lf 138551351525556)) (node (lf 1876131) (lf 122606955954218) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 6272640672762163413028) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155205) (lf 3178833) (lf 6789203551122010554406) (lf 1155205)) (node (lf 1035927981061849222) (lf 13422362648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 131955220676686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1004421478253002834) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379338) (lf 3441023) (lf 7969822200036403380274) (lf 918820095555379338)) (node (lf 92487031319406406334308386) (lf 100061195714604) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133264076821) (lf 1062926485121916940) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703364) (lf 1135012670153392192) (lf 990907372917112912) (lf 98966516703364)) (node (lf 3825655833) (lf 918834391621746740) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 1062939679261188132) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 7969741118750436147220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 131951059927056) (lf 270351) (lf 270351)) (node (lf 1441222253865320504) (lf 900825484228100160) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852630117) (lf 1004411580903374904) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 765702101975515172) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 1062940778772955174) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 14362001432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523139599) (lf 136353804124246) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856913489) (lf 122610042962008) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892968591) (lf 13691805720) (lf 891813886658396216) (lf 13892968591)) (node (lf 31339638579237) (lf 112163608395820) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 909808494965243924) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200477912) (lf 7969822179145682452492) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10330428900450345598996) (lf 1335380) (lf 8707854113463434182744) (lf 10330428900450345598996)) (node (lf 136902151184565) (lf 981883680853753908) (lf 136902151184565) (lf 136902151184565)) (node (lf 1567320846287716436) (lf 91265841102886) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445859000902036996286) (lf 7305739396888977145876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 105557411594264) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 119859653066816) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 105015709335608) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 801730901410463780) (lf 3375405) (lf 3375405)))) (node (node (node (lf 5033271307) (lf 3178861) (lf 801734199945347114) (lf 5033271307)) (node (lf 1351139264859291660) (lf 98966515908636) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 62127843385361) (lf 12818645087) (lf 62127843385361) (lf 62127843385361)) (node (lf 7718199347) (lf 6789068428839538032652) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 1335340) (lf 8117513249515194957880) (lf 1543675923)) (node (lf 12416622757) (lf 136347495596076) (lf 12416622757) (lf 12416622757)) (node (lf 66526426882133) (lf 122605479559188) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 990868890010124300) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 1004411579963850794) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 972858889278717972) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 837768490630152216) (lf 12953329821) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 117661166649416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 122608834904134) (lf 7449960523) (lf 7449960523)) (node (lf 3506487) (lf 7969903257133114802212) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 990882084149657636) (lf 155653)) (node (lf 319523) (lf 98961684070424) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 9150666034429723279432) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 111057050402890) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3285391) (lf 8117396148228301717546) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 105563585773596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 738667311078342668) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8707529812508821061644) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 819754099167117364) (lf 972878681561825336) (lf 5570453523)) (node (lf 1499191) (lf 16107044908) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1004396186398179364) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072701) (lf 945832895347048460) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 79170474541072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542837) (lf 1117004869988712502) (lf 12953542837) (lf 12953542837)) (node (lf 843877) (lf 945849386612178986) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3342661) (lf 90167738957860) (lf 1597579)) (node (lf 3691372583) (lf 12482723864) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 16107798640) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 118753631862864) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 8117540263416377835562) (lf 9887652990688889487364)) (node (lf 16174817425) (lf 138548935098396) (lf 16174817425) (lf 16174817425)) (node (lf 8929206034056095482002) (lf 76972189941772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 6789149493632830849036) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371656237074) (lf 13087752250) (lf 1062958370959196230) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 945846088077295652) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050861) (lf 738671708118220820) (lf 17249050861) (lf 17249050861))) (node (node (lf 121506840682645) (lf 927853683088670736) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 13691732026) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 122607492530226) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 747687703466000420) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3227987) (lf 7969822193439333613606) (lf 11074183301)) (node (lf 7046897701) (lf 13690896408) (lf 7046897701) (lf 7046897701)) (node (lf 130305886871693) (lf 14362001492) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 1062964968028889170) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 10939924496) (lf 891810590539431986) (lf 5301723147)) (node (lf 100617462112403) (lf 112162668757036) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241820693) (lf 860277698713649172) (lf 6241820693) (lf 6241820693)) (node (lf 66528440295481) (lf 765688910251900940) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838675991) (lf 1671331) (lf 1062970465587003472) (lf 5838675991)) (node (lf 66524816023605) (lf 105565196386356) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407790235) (lf 90167738884132) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 765693305882492948) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 837755296490422296) (lf 188431) (lf 188431)) (node (lf 2105537) (lf 963882483328925760) (lf 2105537) (lf 2105537)) (node (lf 827429) (lf 105015709139000) (lf 827429) (lf 827429)) (node (lf 3490079) (lf 8707628904894762926116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490069637) (lf 3277149) (lf 8707836071577133973542) (lf 13490069637)) (node (lf 129204361715851) (lf 16912449560) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929465358) (lf 138553095848026) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 1062972122370768988) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728588) (lf 119857706909720) (lf 909828285167910968) (lf 10035389081661512728588)) (node (lf 64324987412501) (lf 1135017065582231596) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 1004418175557320724) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754200232120) (lf 891789697402585100) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10330573028833030774804) (lf 981902377450422358) (lf 120954064535644) (lf 10330573028833030774804)) (node (lf 136352328261812) (lf 131953475846196) (lf 136352328261812) (lf 136352328261812)) (node (lf 121510733389981) (lf 1004421475300212774) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034801) (lf 8117396136133673811988) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 360472) (lf 1564815) (lf 1564815)) (node (lf 12027736550504451858438) (lf 112163608494152) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8121032807) (lf 909835982755938374) (lf 8121032807) (lf 8121032807)) (node (lf 3359023) (lf 7969822192339821985828) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 9518673074317735018500) (lf 3375425) (lf 7969939285930133831716) (lf 9518673074317735018500)) (node (lf 1368227) (lf 1135006070465789976) (lf 1368227) (lf 1368227)) (node (lf 7047094345) (lf 117661435084884) (lf 7047094345) (lf 7047094345)) (node (lf 16846250155) (lf 1004421477716131914) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3506545) (lf 891806190077001770) (lf 13624270987)) (node (lf 11745452175) (lf 112160655704092) (lf 11745452175) (lf 11745452175)) (node (lf 63227757748243) (lf 1004393985764278284) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867109) (lf 6567779557548658819084) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161191059) (lf 13087703092) (lf 990893080876646456) (lf 14161191059)) (node (lf 101717107957927) (lf 1135039055815114796) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601495457864) (lf 860288694903832612) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 70926889492573) (lf 972854493111320588) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164982626875818004) (lf 85771570872336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16980074677) (lf 1116992771199762486) (lf 16980074677) (lf 16980074677)) (node (lf 942183) (lf 990896932791222314) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 972858890352525332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7305676356389798494246) (lf 1089541)) (node (lf 56628540137479) (lf 112163071459352) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410282221707) (lf 1135043459230433400) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091597) (lf 122610311200848) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787531) (lf 3416479) (lf 8707854088174666743850) (lf 112709673787531)) (node (lf 131954281660560) (lf 112161863352364) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241820755) (lf 972854491702034444) (lf 6241820755) (lf 6241820755)) (node (lf 7986667575) (lf 7969741114352389636108) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 927847087293972544) (lf 111058459689034) (lf 99516339626131)) (node (lf 35737953558581) (lf 981880382318870574) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 1004421475165995044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 738671709728833556) (lf 1056891) (lf 1056891))) (node (node (lf 10537312397) (lf 1117004867438575632) (lf 10537312397) (lf 10537312397)) (node (lf 516143) (lf 12482936890) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 97863514972210) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 747687705076613156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 828753598686363686) (lf 4764917767)) (node (lf 162734700691492) (lf 136353133035544) (lf 162734700691492) (lf 162734700691492)) (node (lf 129756131049612) (lf 1117012562409111636) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040943791) (lf 1004423677678944344) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 107214463729688) (lf 97864320155698) (lf 9731956871)) (node (lf 133602945163411) (lf 112163071459372) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587207) (lf 1004393986301149204) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 801717706465624076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 113262784577614) (lf 8117540285406610391122) (lf 12282159239)) (node (lf 4362543129) (lf 109963242962996) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029609626) (lf 860285396503117862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 6789203541226405904404) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 1080949679992307736) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 1117004870659801152) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 945857083193573432) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 7453286336677250744356) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13422870660) (lf 3228003) (lf 1062940778773151782) (lf 13422870660)) (node (lf 1053944578863022218) (lf 900805692213264412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 138555109113976) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 12818743400) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956877) (lf 136352529055768) (lf 909828287583830072) (lf 9731956877)) (node (lf 64324987297813) (lf 1671212) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 1004423673115541524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266875) (lf 891789699818504204) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107389979) (lf 1135024764781297750) (lf 6107389979) (lf 6107389979)) (node (lf 11585104751532957843482) (lf 102266795671606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510666272924) (lf 1062954526560845862) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 891794095449096212) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830105) (lf 837765192095219736) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 1117004871196672072) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161865) (lf 945864779774967878) (lf 7584161865) (lf 7584161865)) (node (lf 3522863) (lf 828752499174735908) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 8117540260117842952228) (lf 1335429)) (node (lf 3557138469) (lf 100061195714584) (lf 3557138469) (lf 3557138469)) (node (lf 14497161414) (lf 136353133035604) (lf 14497161414) (lf 14497161414)) (node (lf 68726792478765) (lf 122609103339594) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 909820590197129258) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 113260167282716) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 860285394758287372) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 738667310071709708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 107214598209590) (lf 909835984165224518) (lf 14161240211)) (node (lf 135802102669479) (lf 7084387489496965791790) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564376776) (lf 1004411579561197604) (lf 14564376776) (lf 14564376776)) (node (lf 14020102025499227619420) (lf 76973599424524) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86322065875085) (lf 810727103401459728) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123805) (lf 138550679928886) (lf 16980123805) (lf 16980123805)) (node (lf 1925349) (lf 93465468461098) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 990873289667346452) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 765703203097755686) (lf 2483200005)) (node (lf 819750800901554310) (lf 112163608395800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461643) (lf 8043744299713359953998) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416012) (lf 7785406544) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112710479093893) (lf 3359103) (lf 7305739413381651562546) (lf 112710479093893)) (node (lf 32439284441139) (lf 12080021548) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933397) (lf 105012756545548) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 747674511742386188) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966516703378) (lf 12886237248) (lf 990902976481296458) (lf 98966516703378)) (node (lf 4362543159) (lf 9150666020136072118318) (lf 4362543159) (lf 4362543159)) (node (lf 138003542139091) (lf 105014367158308) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 6789149498030877360148) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 1116971880478834704) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 136351925076026) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 122607492825138) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 6789167521225479897124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3277145) (lf 8707773021182350671910) (lf 1368199)) (node (lf 32438613270539) (lf 688152) (lf 32438613270539) (lf 32438613270539)) (node (lf 1695823) (lf 1117024657037197396) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1062968266563772504) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 105564055535640) (lf 97864320352306) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 1080969471201902636) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215151126) (lf 1004403881905946644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 7453313345080875483148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301653) (lf 1080977167783411747) (lf 990907374527807570) (lf 31337759301653)) (node (lf 106115288719541) (lf 1135019268364009524) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398294557) (lf 891803992060379174) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 7969795161945964691476) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 98959536521240) (lf 1826977) (lf 1826977)) (node (lf 1459221260487163908) (lf 12885590080) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040911047) (lf 1004421476508172344) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 8117369123332002562084) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006739467) (lf 3211625) (lf 801734197529428010) (lf 1006739467)) (node (lf 59926403964941) (lf 95667980976156) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 105014367084580) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679251) (lf 129757338304620) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 13087506460) (lf 1062950674377605176) (lf 10805715085)) (node (lf 12148170917) (lf 117653516222508) (lf 12148170917) (lf 12148170917)) (node (lf 9076798001593970114710) (lf 1062972117538930708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8707773006888699510796) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 12550758555) (lf 105565330604086) (lf 12550758555) (lf 12550758555)) (node (lf 138553297830044) (lf 860288695306485802) (lf 138553297830044) (lf 138553297830044)) (node (lf 17248952513) (lf 7748542319452104507412) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346521) (lf 1080959575597105176) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 981894675970031688) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 990900776048754758) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 8707755005684329529380) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 990882084955062308) (lf 1335431)) (node (lf 125356406513826) (lf 1135007169977434136) (lf 125356406513826) (lf 125356406513826)) (node (lf 1486237360290619402) (lf 1080981572004216918) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13429788193594314407980) (lf 122609103437898) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 24740957888523) (lf 3424633) (lf 93465468338218) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 891789698409218060) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676543674628493180980) (lf 738667311682322444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004497941) (lf 1116992774085738550) (lf 108859436433478) (lf 29139004497941)) (node (lf 135801968418967) (lf 8043645202929371578414) (lf 135801968418967) (lf 135801968418967)) (node (lf 16644776136) (lf 105014366961700) (lf 16644776136) (lf 16644776136)) (node (lf 139105067180253) (lf 6567779561946705330196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 102264245534736) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671697354908) (lf 864793388674187322) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1925351) (lf 860288695843356722) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 6567788577942053109796) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1220741) (lf 3211601) (lf 801732000922091558) (lf 1220741)) (node (lf 8486322024707295297670) (lf 1080973869248479256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 136353267253326) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 990907373118521426) (lf 7584211023) (lf 7584211023))) (node (node (lf 918820095354028164) (lf 3473791) (lf 8117396152626348228658) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 963870381587218476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852466261) (lf 1062972117002059788) (lf 7852466261) (lf 7852466261)) (node (lf 16577781943) (lf 765688907835981836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 13423108168) (lf 115456506216528) (lf 1237015)) (node (lf 8120639543) (lf 100067638165556) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139035) (lf 1062954526426628132) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105595) (lf 8117315071340380995604) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 136349106503696) (lf 778273) (lf 778273)) (node (lf 11806492703664705568800) (lf 109964048269376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 893029) (lf 909832140437930040) (lf 893029) (lf 893029)) (node (lf 3359007) (lf 7748398213060121411620) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 91267250389030) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 14630469656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 138552827412566) (lf 61028331806791) (lf 61028331806791)) (node (lf 70926084186217) (lf 120959097700444) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7600842263877932630150) (lf 10939432984) (lf 7969885253729721565240) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 109956800512044) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415315) (lf 1004413777510744084) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200477880) (lf 8117396131735627300876) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10330573015638421454868) (lf 1597524) (lf 990910673062690904) (lf 10330573015638421454868)) (node (lf 105565532897460) (lf 12080283700) (lf 105565532897460) (lf 105565532897460)) (node (lf 1567303803656110108) (lf 122606687223846) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105473) (lf 7453313349478921994260) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 109955994976280) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 131954281152576) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 122607895380024) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 7305739405685070168100) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2885804043) (lf 3244397) (lf 7305739408983605051434) (lf 2885804043)) (node (lf 1351139264859242508) (lf 8855247889082935050268) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1513271052884099144) (lf 860268902083624972) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16577880275) (lf 7305577262904345001996) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 1597484) (lf 945857083797553208) (lf 3422724115)) (node (lf 12416622741) (lf 138546787287084) (lf 12416622741) (lf 12416622741)) (node (lf 48934106603545) (lf 860278799299035172) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250203) (lf 76972793921548) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 16913031292) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 8855337975369133785142) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1004413778987139114) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 990873288056635412) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 864790088797028376) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 119860189937736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1062958370959122502) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 909817291662245924) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 90166933454884) (lf 90119)) (node (lf 352291) (lf 12080021528) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 113263388557390) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3375473) (lf 828755796904312874) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 918844285615931420) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 1004392886252634124) (lf 50033618231379) (lf 50033618231379)) (node (lf 1126035163082014898) (lf 666609718449569804) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10134659219) (lf 107214463991860) (lf 8707836081472738623544) (lf 10134659219)) (node (lf 31339772796967) (lf 16643981356) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972287513) (lf 860285396368900132) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727732084845) (lf 8117540246923703418892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143888187405) (lf 9663873040) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953542813) (lf 927841584434233398) (lf 12953542813) (lf 12953542813)) (node (lf 876645) (lf 1004418177033715754) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 945837292588253204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1062939679798427684) (lf 1335443)) (node (lf 6912598055) (lf 1080966172666970136) (lf 6912598055) (lf 6912598055)) (node (lf 129206509478091) (lf 16644669560) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127639757) (lf 122610042732624) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887652997286160605194) (lf 3219847) (lf 972870984980430890) (lf 9887652997286160605194)) (node (lf 12886327440) (lf 9150666010240467468316) (lf 12886327440) (lf 12886327440)) (node (lf 5973385299) (lf 122604942393356) (lf 5973385299) (lf 5973385299)) (node (lf 8121147447) (lf 7305658327697637818380) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 1116994973108994106) (lf 108859436630086) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 8855337970971087274030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 1004418176631062564) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050845) (lf 7748371182666264117268) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805813389) (lf 112159850397712) (lf 10805813389) (lf 10805813389)) (node (lf 532543) (lf 1117004870257147962) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1004418177570586674) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 7748380198661611896868) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3277139) (lf 8117396146029278461990) (lf 1105927)) (node (lf 162731479318564) (lf 117661435084824) (lf 162731479318564) (lf 162731479318564)) (node (lf 130306960629901) (lf 1080981565829988436) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 1062972121699680338) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 13087408144) (lf 972875381953134642) (lf 5301723143)) (node (lf 133602945179827) (lf 102260219002924) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 738671709124853780) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 6789203536828359393292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 1671363) (lf 120954064437328) (lf 5838921751)) (node (lf 3825639449) (lf 9150449850652492824628) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675210) (lf 122606553301028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 765693307493105684) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 900805692213133336) (lf 778263) (lf 778263)) (node (lf 12953526433) (lf 981896881838440512) (lf 12953526433) (lf 12953526433)) (node (lf 15906676901) (lf 101161445752888) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 765702104391434276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9664774276) (lf 3318163) (lf 972868786762481702) (lf 9664774276)) (node (lf 837765199679471754) (lf 1117024657037197336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 9150666044325327929434) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 122610311397468) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1225023081257508878) (lf 1335320) (lf 7969903268128231079992) (lf 1225023081257508878)) (node (lf 31339638464533) (lf 113263388508204) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 972858889748545556) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 7969885229540465754124) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 981902379597906006) (lf 129750157590632) (lf 3959660571)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 1004423674323501094) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 828743702276407316) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 131948911886360) (lf 1826959) (lf 1826959)) (node (lf 118211393167559) (lf 963882483865796680) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274569) (lf 1004413780866187334) (lf 7047274569) (lf 7047274569)) (node (lf 3408175) (lf 8117396144929766834212) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 8117513238520078680100) (lf 1106053)) (node (lf 1400995) (lf 864791188308672536) (lf 1400995) (lf 1400995)) (node (lf 7047159881) (lf 119860458373204) (lf 7047159881) (lf 7047159881)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3539313) (lf 891806191687614506) (lf 11476885643)) (node (lf 16040452267) (lf 963882480913006620) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668972429395) (lf 860280996711710732) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867093) (lf 6789140486433576091660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 1135014320561684532) (lf 1062950674377801784) (lf 12013723795)) (node (lf 101717107957911) (lf 1135043453861691436) (lf 101717107957911) (lf 101717107957911)) (node (lf 103972048106303450790821912) (lf 1004403882979688484) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 68727329366109) (lf 990868890815528972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875817996) (lf 79170474704912) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980074653) (lf 117659958689846) (lf 16980074653) (lf 16980074653)) (node (lf 942187) (lf 990885382885965866) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 8707836061681529323540) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 765703201487142950) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 12885426200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243915) (lf 963883575726997582) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104127590605) (lf 6980100176) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093899) (lf 3441021) (lf 1062942977796407338) (lf 112710479093899)) (node (lf 131954281660560) (lf 864790088797028396) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045651) (lf 1004421473555382284) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 8117315066942334484492) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626117) (lf 105564055699520) (lf 8117513259410799607882) (lf 99516339626117)) (node (lf 3825655861) (lf 11677630510) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357895706) (lf 990896932388569124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 8707601874500905631764) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 1135019265948090384) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 119859250413626) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 122607492726834) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 8707610890496253411364) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 891803992664358950) (lf 4765048839)) (node (lf 1400875) (lf 13825064984) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 16107044948) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911055) (lf 118760074444888) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 100066497314840) (lf 8707809056576439468082) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 105558753935404) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254355) (lf 765693306889125908) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305946681) (lf 8707664920497642422284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 963883580894396494) (lf 8707836095766389784658) (lf 14429642887)) (node (lf 8120705081) (lf 927853685504589876) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956382669815962) (lf 1004400584578973734) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 7305712375291212873748) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 1116978477548142616) (lf 1319063) (lf 1319063)) (node (lf 178127595274312) (lf 8043708263219759530048) (lf 178127595274312) (lf 178127595274312)) (node (lf 7047274567) (lf 1004418177973239864) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 801730898994544676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13422952582) (lf 3309923) (lf 91267250585638) (lf 13422952582)) (node (lf 8633913991695749628042) (lf 85767544471580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 9298276037806919712880) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 7785480287) (lf 1990771) (lf 1990771))) (node (node (lf 1187983) (lf 138549404860440) (lf 945857082321141816) (lf 1187983)) (node (lf 12416622771) (lf 131955086458924) (lf 12416622771) (lf 12416622771)) (node (lf 8191327264458147414166) (lf 81370840555540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 909804095912099852) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 14631067738) (lf 10537361555) (lf 10537361555)) (node (lf 12550824107) (lf 7379562420672666271798) (lf 12550824107) (lf 12550824107)) (node (lf 138553297944732) (lf 1062972118746890278) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 7748524305053594992660) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830097) (lf 900815587817930776) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 1135019269706186824) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032777) (lf 1004418178912763974) (lf 8121032777) (lf 8121032777)) (node (lf 3162419) (lf 891802891542118436) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 972867686445547556) (lf 1597573)) (node (lf 3020201989) (lf 12214255640) (lf 3020201989) (lf 3020201989)) (node (lf 1663051) (lf 138552156323924) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1062960569982378058) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3342709) (lf 8707773023381373927466) (lf 1155085)) (node (lf 131403384971431) (lf 10469670940) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 1004400582834143244) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 7748371178268217606156) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 963870386754863158) (lf 972886377069412422) (lf 14161436819)) (node (lf 135802102669463) (lf 837765193840148526) (lf 135802102669463) (lf 135802102669463)) (node (lf 16644776150) (lf 909832139095752740) (lf 16644776150) (lf 16644776150)) (node (lf 14020102025499227553884) (lf 1062926485658894348) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361557) (lf 98965710602256) (lf 10537361557) (lf 10537361557)) (node (lf 16980025501) (lf 9150666024534118629430) (lf 16980025501) (lf 16980025501)) (node (lf 1990885) (lf 122606955855914) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 81371645935636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 172037) (lf 3342667) (lf 8707628905994274553894) (lf 172037)) (node (lf 1035927981531652258) (lf 927851479636181016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478226456770) (lf 117661569302606) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135037413930598604) (lf 14966227024) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 702640716170477700) (lf 3383707) (lf 7453313365971596410930) (lf 702640716170477700)) (node (lf 63225878470707) (lf 1135006070465789996) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 76972794044428) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 6789167508031340363788) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966046916740) (lf 13087801408) (lf 1062960569982451786) (lf 98966046916740)) (node (lf 35737953558553) (lf 7084369478396991160372) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 90166933577764) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 747678907372978196) (lf 974943) (lf 974943))) (node (node (lf 270363) (lf 1134986279256752144) (lf 270363) (lf 270363)) (node (lf 1581121) (lf 138550948364346) (lf 1581121) (lf 1581121)) (node (lf 860261) (lf 891817741928415288) (lf 860261) (lf 860261)) (node (lf 3473693) (lf 7305676355290286866468) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1630343) (lf 3359067) (lf 972868784883367974) (lf 1630343)) (node (lf 58827831877675) (lf 131948912214040) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535523139655) (lf 119861129461846) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 1062972122102333528) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 107215269134360) (lf 1062947376379822130) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 1116998268757737516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 891794096455729172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775325369) (lf 828739302619283468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31338296188949) (lf 117660831105108) (lf 115456506396754) (lf 31338296188949)) (node (lf 136901614297269) (lf 927840484922605620) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 801722104512135188) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 100059182366744) (lf 1269911) (lf 1269911)) (node (lf 178127595274244) (lf 1080969471202066496) (lf 178127595274244) (lf 178127595274244)) (node (lf 16040911015) (lf 990896933730746424) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 801730900605157412) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1812045835) (lf 3228009) (lf 801734199140040746) (lf 1812045835)) (node (lf 59926403915789) (lf 9150368772665060474908) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523123217) (lf 122609103093823) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 6051198665889813790732) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319057) (lf 13690568739) (lf 101162855039032) (lf 1319057)) (node (lf 12148170901) (lf 119852807913516) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 105013293514772) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 909804098328018956) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 16644333688) (lf 12550627475) (lf 12550627475)) (node (lf 16845856939) (lf 9150449851752004452406) (lf 16845856939) (lf 16845856939)) (node (lf 1826911) (lf 1004403883382341674) (lf 1826911) (lf 1826911)) (node (lf 1157563659344281792) (lf 909808496374530068) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 4362346513) (lf 1116988373152940056) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 13422461000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1004423676470984774) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 891802893958037540) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 8707854084876131860516) (lf 1597575)) (node (lf 125355399856260) (lf 900822184887795736) (lf 125355399856260) (lf 125355399856260)) (node (lf 1486246156383641610) (lf 1117010369023246422) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 13429788191944845590572) (lf 115455096930384) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3449251) (lf 1062942977796210730) (lf 24740957921293)) (node (lf 12953444497) (lf 119857237147676) (lf 12953444497) (lf 12953444497)) (node (lf 981902380672499858) (lf 1004411577950584844) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187076642734132) (lf 8707601870102859120652) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 945864781184254022) (lf 46731190542357)) (node (lf 135801968320663) (lf 105564793733166) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 90166329475108) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 6789140490831622602772) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832345243) (lf 105562780467216) (lf 14832345243) (lf 14832345243)) (node (lf 138551351525532) (lf 105565599039546) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990887) (lf 1004411580500721714) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 6789149506826970382372) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3244369) (lf 7305739406784581795878) (lf 1351813)) (node (lf 3825524773) (lf 1117002666804314136) (lf 3825524773) (lf 3825524773)) (node (lf 8634058124478159274122) (lf 138552290541646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1004423677276291154) (lf 7584210991) (lf 7584210991))) (node (node (lf 918820095555379332) (lf 3506559) (lf 828760194950823986) (lf 918820095555379332)) (node (lf 92487031319405306755432466) (lf 12214255660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973385237) (lf 105012756643852) (lf 5973385237) (lf 5973385237)) (node (lf 16577650871) (lf 7969759128750899150860) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910035) (lf 13423370312) (lf 118754235842640) (lf 1677910035)) (node (lf 66524279136281) (lf 9150404814656219037748) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 1062939679261450276) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 747678908983590932) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 138548129792016) (lf 221207) (lf 221207)) (node (lf 1441222253865320480) (lf 9150485886046581620800) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693605) (lf 909828286174543928) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 7969759141945038684196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 945847188998209574) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 1117012562409111576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523106831) (lf 9150666042126304673878) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 120953259155548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 13086916632) (lf 891813888269008952) (lf 1187857)) (node (lf 64325255864371) (lf 13422362668) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748119) (lf 81370236452884) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 828739304229896204) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107210772) (lf 131954482479188) (lf 1062968266563846232) (lf 84628054252200188107210772)) (node (lf 1116998273120780468) (lf 1080962874132299828) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12839492372788973043740) (lf 945847187588923430) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 828743700665794580) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 13690568728) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854519879) (lf 136352327729216) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1108016365720617126) (lf 1062972119954849848) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457325) (lf 7453313358275015016484) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033517067) (lf 3260781) (lf 7453313361573549899818) (lf 5033517067)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 1513254010252492816) (lf 666609717040283660) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577880243) (lf 666609716033650700) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 107214061338670) (lf 8707809059874974351416) (lf 5570207763)) (node (lf 101716973625493) (lf 14362001452) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 1004393987374891044) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 1062926485121794060) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 1135043458626453624) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109979) (lf 112162400534582) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 105014769614890) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 81370840432660) (lf 3252619) (lf 3252619))) (node (node (lf 105563922071696) (lf 900818886352863256) (lf 105563922071696) (lf 105563922071696)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1062972120894373958) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 8707773020082839044132) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p36903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa8ffc20d047147f6044843aa30308348c0446f8b06036c23751f1811210f28f7c043043d4796377816d06d5478e1d886ff23b3190c3ad51d58afe0ec4380875aa3a71a1408b82d2a3a316448ea861ea38f0b9426480fd0251467e1a6833b16e1465e2e9804f07c921f604785a30b4216741378177005503ae0759104905f03cc03347d982161f62413c7050ae51f660208785835a04c2372c6f70eb51b86372873f0dc11dfe8fb87ca8ef7212c45b87a683431c3c30f40eba2121e1433a90f90b1e03ac03980210b6216642cb877f2206130c8f083cf10361dec41781a11db602248cb90e683430684413477fa2121e142c780eb004216c48cf90e7012602243ec90831db64794878840d03420f3c883881f0cbe1dfc43e861aa34f468c40d519f81d644243c2867521f2163c03980210b6216642cb91e123a2206c3bd882f232f108428f84a2904f44243c28677217603ac008859b0b920bd410d47d98b32165c25991e28f0b465c88385c71fca080c07580730042006488485b10b32164c6ea91e123a2206c3bd882f10d6068476d8089010e439c84185fd0b22108420f85d10a3e115482285cf21ba0ff42cd85990b2e164c11d84a3239106862d8910901d647848e888230f0a1f3c40f877f0f1e171c7f281a10032467c87391c710361dec3ec85c71fca080c03980190b36164c13885fd048209744139044a33f080c03980210022024c84182710152472c10c8183233e3d8a8cbc0eb221216c48f091d1103e1dfc8cb887d21ce024c04490831db617e413a91d8a32f17dc07591ef1fca01cc2c990f1232e1dec41791a7083e10548e9519781d60044884859b1036473c8cb51a7a21217dc07591ef1fca01cc01080190b32165c2c9882f1086108420f851f08aa0ff425184cb0b36165c6ea90f9239212cc248810501fe42ec8d38f62a3df184c10985c8a3af16448eac87b114a21aa413c27f04711e86101803104ee08623c0c03b01e602e2075d1d51fca00e41018827221203ac01d803d1db63d8c8e788230f0a1f3c8e58271238d03ae8ea8fe50072209c88485b10b36166401591f11042208c3c087850f421f3c07591c7a38e420a075c03923ae03e46e88dd504e23b6c07580f31ec602dc17684c9030604a28ebc2030432472c1718f63021642ea8eac8270b36166401f802b221216c48ea8edb0066475c8f891ef043547c68e783d71ec612cc08690f8a3df0b642e391070b36166401f802b01f244242d885951036207c3bd877f0fde21f417a90bb041219dc15f836704da420c8f3c5f904ea186a8ebc5c723ae441a8eac82701e600fc03340eba3e606b48d980eb016d209e2cd800f104e475401b9197a32e3d8a8eac8271fca00c48f78eda8343171c01c8fe4832b02dc0ca81a103d1211e1ba81e8904f47c48418055208a47547f2805721ba10142e780470036003c2d883d310361dec41383e308aa16c42e3910707a6081488485990b2a479c2c785f721ce10fc41087810b8e441c2d8859b04360b641808846a3cf16c41e9881b0ef621ac2c8867723ce42ea8fdc3d30c3e47e640f91f7913221f28f8c055208a47547f285c7220e17e402b90dd080a08142d891f123de3b6c03c83d31036207c3bd877f0fb21e3c43e825d014a186c13f80df23eb195c15551ef80a601440078dd11baa47ba8f9c1a701e202da8f8c05300a2003c6e88dd504ea3b6c8f7c0f3016e069c0cd81e8a3ab01548ea51ed8b3616541354847908e3d8a8edd1db0fb147561209044a38f166c2c9824123a9211e42384c7096e440c29990f8908f211c44991c70d3a1c3c88151eb8f02224c34e51e98d7e054419251e78b36165c17a836f05a9479613a8271220e171c7f251e3a1f214cc25151e1a1e2477e2069104a3bb20bc8edc8a51035476630d91d78cbe43c28ead045051608e28e9c0250032115422b83f921b947468e78f63004200441e783d3098600cc8818edb035e04ca8e7c5c1006e13241eb51cd896e03fc09451cb8b860bb410c51c98d7e054427851c78a3e14cc87c8675238b03fc24951c3910a1e828e0c82f114a1e2a8dfc1450d4a46f60b186d523731eb443488a082771bd42a541358276004c09a4071810e02da037c071001e01ba310c3cb2371187631085870c3946ee8d98130a373183c049843aa36f0bec7b551b5810e0a2c13551b38212041c0f451b18fde2294448446f8ca611ba8d7c5830ca611ca8d6c05f005546ae0019194a353160c237482d90ce20b28d3c2f905a5463e8c787d8a34b229441751a38ef6209a8d0c8a50fb1467e16c8138a33b20a4418519b8416465a8ccc781108d000600088758b9e0f8a3bec77d10e9465e180821a90531df441451958bee107a8c9c20b05fe086a422c833113221128c8c61f105e463e452887aa31b082c10d518b821604e241ac7851069087e105821e8fa722943e95189841608828c3c10d02711e6644587988c73052c0a7802a8c6b18e42ca8634a30b05340a4802aa3071bd40ba854aa303018411d517f8afe1094237517d8ffe22dc45443bf874e0efa8bdc09f01c10cce8bd917d06960ccc507517da2f62ddc1988a32a2f70d141968343143545e6106829504cd45de25c84ad21f145d60b88175087945ce26184ad220145c61868360a2df11d4604516d80b201740f4516b808204e28b4c4bf07a1) (ReplayFast.packedGroup 6 0xeb4142421984060862160c20905810afe10482be8577082415d43bd874e0ef21ddc3a707750ee61d383b8903300dc8b4452f8af214ba232c57d08c91ef640c87bc902f206440b4809903220223fec8190ff91fb640c87ec8fc720643f147af90321eba3cec8190f39072e43481ca8f7321a43dc483990d220e2405c86910b91e6e434879a8f5b21a43d6400d901600323e8c80b0fa11e4e40587928fe7202c3f9478390ce1e0a420c86710811e4643387909093219c4244081911602023f5c88b0fd51f7e44587de8faf222c3eb484f913e213a449c8ad115521664568858900322b440047dd915a1f72435c8b710d51e1e45b878690af22dc42b484b916e212a3ffc8b70ffd1fd645b87f4910b22144494865910a219242ac88510a9218e44c8862907f226441f4833913220ca3c7c8990f1d214e4538852907b229c41e47c7914a1f1a3bcc8a50ef1210e45288428e7722f439d48b591821cea438c8b90e7521be45f873a90db22ec39d486b916a1cea2c8c86d0b211f1e43585908f8b21c42c847c390de16420e5c7c503951f063e181ca8f7b1f1c0e547898f82072a3c3c7bd039502063c48080801b1e1c00647838f0600323bcc77900194a8e229843c86d30ea41b4436b87520daa1b6c3a906d914c62bc85308a5b15e429644d38af6134a26ac57b09a913662bd84d889af15ec26b5289841e4a22940c57f250104ee2bf813aa4930834924525b841e496a92ac3cd24a9086e105821aa45b17f4916520587964812904c685241147c61e591f08f4316fc3d051e5875247928fec3cb23f9460e2b39182a32701148c9429d876a0a7210ec20b043911ce2c1847284cf083c133426b841e09aa134c20f04d1151e2bf8546887f0f2c21f4439879610e221bc3cb086d11b62c1846c88d7160c23544718b0611c2191c3b306450c9e1d9832686530ecc194449d879a12721c1c3b1070508ee106823a846f083411b423d841a08f2136c20f04d945e60459178859f084416742d384220b4a252c3cd0949127e1e6849e846b083411a43fb87920fea27ac58109e913ce2c084f289e31604278432187660c82192c3b306490b5e10882d685a3084416842d584220b52137c20f04dd0ff61e483fc87f30f241fc43f587920fd21fbc3c907ed10ee1e5843a887b0f2c21e44a3879a128a276c58109d913be2c084eea2ff191c8bf454f8afe153a2a5c57f0a9515262bf85488a9b15fc2a65175879645d293fc3c924fd4a862e391eea48f0f349235237841e48da8e4c5812391474e10891d2a3d30ecc8f4529f836204d23d5c89f0f554a7632f8fe08473177411c529b9d4a412c13a902a8f7f1efc0e552999e763d0425f9066a52f00dc1ea5295a4ae04a23eac89f0fa94a4e3fd885190d221423fbc89f0fed46c68d882bca5234a2c34d528f8d364a361ea928b9046225282fc0fd24c13ce679c905ea5130a34045826aa50f1e8c44a52858bb61b72941c6230c5216ba940c17d02750a6e3ad829b03d149fe03085dd07f9035e06b80d3005549f600b8599043d48f62d0801f23fd3e0e25e84b309923e0a5b7cb6f069a48f25b7ca2b06762dba250c3cd09413cee25e84c91e753ce625984c91e7149ee105803f249249e62c9821ea4ef07c40b3818ca4eb05f406581e88f63059c2bd9273090e215c42c88b7115a1ec4426818d037213523ddc8190f7549ce0b686ef090e14b2938c50909f6296a937cf8d098a4562936c6450c8616ba44ec89f1139283e1a9833d069e283a46bc353069e235a935c05524d300f40335267851609a2932cf95096a4552931c73f0e8e1caa930c037024e495e91383d489431a142504b7796ee495a82fcf41096a417a92fccfb096a3922250c117094149763b691d9248a16ba49cc939069a23b292dc3cb0c1e16ba92cc03f00aa019a5bbc34d06762dda92bca1b066a28ca92ac10d0945494e00b801f00cd49469229248a49f00f4099924d8036019a925c5810a2d492602a823aa48f15fc2c0849ca48b176c2eb875a857b082415e5243879a04342505241a4823c9c2568f2aa483131425a900ea3b31db48ec523f879a128291eca11066a28aa91dc5c7043d48e601e806c9def0c9c0a6806c9ddb3bb477b84571e0148de307809304d927e64fc825e84b7081c03c825aa46b194432685ae84bf081c03c825ea3b72684543809f15b52d1e13a91da967f142c5fd4a0b8a06140460049f9a3421e2a199c33313f2282c59b8351167d282e19b833f168d27e61998a0b13f20ce44fe5233808a04c2918c7470e7a1b8a917c033245548b6103807f04bd08861058220a45716f41eb51db8b7a17e410380790066097c8ed83d69047219c41147a390ce1e8a10dc043043508860218220a45306248e791c7244f20943d2c80b0f4948963a4873d0b8e19b2911c59d0b3e1c0a910c5950b2e1c0a8c0c5dd2301487e091818ca43b1d343a4874704660ca40ef829ca43718fc1d680c1050d48663b183bca42f16f41e95215a3421f22909d2010ed61d6a908c3c90b0616041fe520f853a023406d843aa41b01fc12e47ef914a1fba905caed0c2e30a2904c1170949481e1e4805b01b60ff211cc20d00c20a4c11c42cd805646141668324a40b022421c52038b0218e4015816f03d11f9645b87e48f6722b43d952018de61bc42d740bf8c0e195205dc0bb0022)) (q (ReplayFast.packedGroup 6 0x332c59b82fd1aa22c8467e82451ad135b61da83af1a992e865908cfd17424ef46b653c187620ecc9dfc1170d0a0b5a9d6d3b501492c869df8b209a9b03cc1534ba187620ed49d64b21a78235441d887450ea60ed41d78d71278a35346b486dd0d9a2e8459082511a924a1e13482670b2a004410f4d4d9ad2322459b8301199600bc6b882f51a9a4f046a882d90b6a132494353c59ae24f046a883b3278a4f246b486cd066a2b0a9e4d3c11aa20ecc1d793c795ae0cf455c53c5a7821d143a986dca7872b5c19b8ac2a7830bec59b53bf8eae1d141da83af05524a8433653bd87620ed497952878cee03f494382bd0fe21fbc3d18891024e0d4434d528786720cdc09392870d354eee0d683988443171c11053b780f202a29dac78f0f954a4e9499386a7630ec41d7839aa75b021c13353ab89b6490a9d4c67b020a12429d2c10d026d2cde59b8d4d274a4eb29d3c2190d3622143e64d6d9ada09dc6444b37a76a4eac1d983af1ae24ea466593b1006e13249db8b370cee0af43f887ef0f462244093869b06a24e9a9dcc3b107660b441678597002646229dbd3a505ca35329d4cd7107620ecc1d79343275a4ea46a653b58b6e35a29d5c3b3075e0d749d553b38cee1a6a9d8c3b1076603e407e82cf1a994eae9d583af1aa20cd419d89fca75f0ecc1d7835ca75b35c41d983af1ad24eb45b3835f0d9a35429d6c74507661d4c1d7835d0db94eae9d28d4d07660ebc6b893a985be4e9e1ae8d50a74b0ec41d982d1059e4d0c2cb8013199646246b882ed19f94e8e1d983b52743015411a539f87521bac43547f58fea20329cec76925bb07dc96e539b902e22d29cccbff17e211e44d152ff893213d2341c68325fd4e5e3758716a72b3d7c87b82ed1fc14e4e0eb854ea35b07a49b891aca72305fc380854aa71f032c066802aa71b4ac41de538b82ce1bac1b553898d7a0ca29c3c6ad028e0c2a9c2c25125e94e0e3fb8802a70317141ea537fa30a00ac1628324a6fb155c2aa8c52a6f70cfc0a186a70615482e9058c24a6f34de488786cf22cd4de636586d122252cfe28185091889282e5058a63147613fc52d4a0b94162cfc62d537782a213d29bac6a50da52af60a1814515794dce2ce826ca6e3045408881e8a6df00f4099536d876205cc0f4530f81b2191c987531984d6192c98c49bd98d226f423c8c3ca6d7194c06d8470a6d34a2c34b52bf81aa4afa9b3c25125ad4d9617c92faa6c7068c8d9536182a607a29afc36d26b60efa9aec36d26b720044075359810e4d5e302826aa6ab1bbc0b687ff06d9487e0b48555243d4c164359304a6a700ec05b53518f121eac0ad534f8b2e08829a6c60d04d94d2e0df836ca69304740f6818ca68f1ba438b534582920c829a1c10b059d4d060a884f2a67f0f341e58548a66b094490d933506d94cf6216817d0a9948360a386ad24194cee0bc81e8a67307648d44bb18dd61ba45d853379166063a99ac8010fcd4b660b386eb25b2063a999c8b30e294cc602080b6a65f05a4296532d83b21532995c03307a60294994c79310494c9e3be881ca64b46cc09b5323807a483c015532187ce11aa98fd20f00cd4c763d5931b90220ef298cc60f23514c5e2ec83faa5831bd496053158c5a19b2989c03d026d4c468c6821d002247b2987c3eb08e14c361df818f0f722052985d2e907a905be0b7817100554c260a18162a60f07a418c829ca60b221c33253038c3e1e4c44153018d6e1d6a232c64108c94bfe33f875aa5fb190414352fb808a462297cc74f05394bde127921aa5eb059c375836ca5e7181413452f18ec64bbe1df871725db224c4074839907221ba975c84f09ad4b6e3b492daa5d31f4441247958fca1e52973c3bd254a058a972d185064d4b8e380854ea5c3047c0af52df828e135a96ec3bf2562039296dd2b72556199296cc71711671eec4594ebd84ee3af296bc16d0dde0db275fcebf04ee42a296ad081048a4272969c05523fd4b460db836ca59f05140b152cd8ec60efa3d4c7a902b94b2e2e3821ca59305d42a652c78bba0fea962c1690aae14be374852ea587024c22552c1884a15323bfc5bf04ee1e843bf861ea57f10a404a52bd884a11ba93ac8870fca1ffc93a8286a57705fc380854ca573047c0c647af8f5e217a95bc1f1256b1da41df52b38c9219b2958c79b10294abe0b3818ea55b022405e52ab902e223a954c77910354a9e0c687a98f661ea2952c7ad102949d60e0836c8f3b1904144466781ce1e743335273a3322082933c89310e1497605981b4a4a3208c3e1522988a61134212856ea433022c04991a8a41f014402981e88f071e0c3e1520d839621ba8f9c0e50cca1e763ce888ea3b3191c23851cb807602dc8e3c01900cd46fe2e0928ea36b08947cf517b8c8e19b28b4c3e709e53bde01f918c96ef045c34282d4941f083492e429b876a0a6a3d8c5550f6106560208194859b0ecc166493987663bda46bc20d24a123061e5920e917f140c8df41a18b76068245ec1ef22f522ee2bf9274917315e493948b78de64762456c8d7127122ae1069266914f283c5bb48a5874e486244fc037245122662fe920c911700d48e54869807647ca433c037238d217610791b48573082415c4287875a0a1a12ec20704b90c2e1d5830a845f08141174289875a0a22141c3ad05050c261d58308850b) (q (ReplayFast.packedGroup 6 0x507c52a40c5818a031c3bc542fa5da1c4a97dc1d503ba4bec11081b4a85b0dbc1cd542b8b0215fc9dd54298b0215fc2c183f507ee167400c843ea84f492c72954258afe2972919cdaf246634e297ec0c925f9508e20993b8a84300e401b8d39232633c2429c8531039507e2648e70a83b1da41dd541b8b02296aa0cc10d094945c61e09170a82f140c5b04c97992e32e2a06c5810afe5032919c10b2465505636e924aa82712cc655540d821a127aa04c581251e4fa63608516a7770f349044c97a77616dc2bf93e92812326ca058c87048232341e0940d06ba0d9418686c1192e330c1718677251e130c2648cb319025046394940f836215baa06c2d905fa0bbc6408cc3192e132407e867707aa4a3c40d86c10fde0d8c18282bca817171c17d821ca813091464393fd807e48ea9f7c6c12495327e64f927f19194bee2e392faa7d300e401b8c8719024f7e2e3830125f54f262bf85832783180c21b53bb8b02160c1ff8405193e4ee602b83f6a75f05143b3835125cd4bbe3b186e925dd19e633c86eb057d4b1e03092c6a6ef1dc437146e58eda1b929a1d371247d35462da8d50a61b0d9c13651ab80f646aa8f8c2d5232b1694136519186de48da8c3d391087d212642487f09cdb1dc436d8d6d8e9e19b26b4c49100120f926a4c6f50a8d350e30286369a7b18143194d2385164d5a68bc603087534461358d078b3a47fa680c60f0879331603d80a4997f15ac0ba8574996b15ac2ba8c9582ea153a647c51d0d661452641c5f718fb197c30d4c7585c63d425d5c07b2329097e2fc827504bd2dae186823a824f1e940934b3788060f4a58bc6bf26ed2c4602b83fc95ef00e410c478380f617dc8c8841e8eb349cc1eb42558a66495203ec07d1ada31f457b8cbf0eb2325412a8c8f27b603f42e2803916420ec41d983b50cee099c13493bd00e617cc3c1844d16fd1e0e102822904561e0a12acaf704aa32fa3c3d2cd0f0e203257bc4c9197d228e0f88767261922562098068908b07c4986425581fa171401c8b21040a0ec41da8677112a222c42282290456089458b825504ae1e0a44acd690f9d21161d883b3076a2dac588825115751f16082867b09251f069e7886e8f47205c4514259888635220b5c2bf0fe61f120abc6d31146205c1de40818ece0ef203ec7590102343468393af1906055c1d883af05b20bf46628d4301fa00dc33b816b112a1e8c094818300fa0e7a0b5c5c1006e0ec41d7869d0e0a0e7c0c1815582aa04a203ecd430cee170401b82d90e0a1a746b488948093081403e80490019055e0b58d2302ae0bf466284c91a850206641808104b20ec41d787c1198a131457b47c187620ebc0d6839e84b305ac6918259072e0cac18183a580820c1e086813284b305ac691815787620ebc0ab8d2f03660e620abc4c5198a01040ab416b8966350a0abc1ad230d020604085c11a8502066838b21060e320c1d983af010233140ab8b7306a2341c0b58b21060e01046a186770d3606b444881330fde03e415e416b87620ebc16c93ba82af2c8418383b3142902066838c8301fa00dc16e80f30102049c0aad1c310420f5a040c2dd006e03f45908307190631d40ab815902aa34a401d816b00d234742098d11009e02020b5cc75008e015c6888d1d01032c842e98205074a10041ea881b23461f4c3f7877907c608bc15c816b08ae117c12c80810f811d6665a93b91a8632d49e093b91cda320c3ac82d9108a4fbc6628d23096619d459693e90d352cb69e48894908b4f0469184b30cea0b642d293df1a022cb469e8b37108a4d0c34e88911086124c28f91f11a2e17f45d55343a782348c33a84b30b4a4f7c6809343108b111c2228d2f1a2e01fc2fe85210926211421053438e0a501a5d5cb21040a1f1c2e88d34966f4ff459b4b2d965a2cde17b8cc4965b4f0469184b30cea0b649e488950d3a1c141d883af0e1e2bde59b8d2e8eb34f041d883b3076a0ebc167934305a200842d2826f1a020e6c6918cc5096a1d341d887590e8a0ed41d783990366460c697872b1996345c2908bab165a094457b53c99046473a9dcc2f5277139b62e085b71cd932d665a93c8a80317e430d4cb5a80203cc65a54078b2e169431b53df87620ed49ef540589661a6aa01c6cd0d351ebe3d78162a80309045904ccb888a332a0d0c5f9034146ae2908420a33b115c8d5919d00014ffe8ce841ea7d31b049f453fd81fa03fc68393c11a454fee265923e905b20b43e153f9867e0d4455c53f78b3a18da9e5c2692796099a9fac5b70b8a34d2590d3a316414fce1cb80bca7e3164c2ce8632a7df0ec41d9810b05ad4fb619a8b8ca7d7180c8fe53e987660ebc45383631a194f9e442869aa0bf132482f53e58d9a2d9a9f1c00f27c3006c09b53df810e09ba9eec07901494f6e1d883b527b3183c049826ea7af214443753d58bf21f1a9e8d3d118354f4e2fe841ea7a3309c2818a48a79b16d417293cca79f15f406481caa79b19dc6a853cb8b3a006411e4ccb8c0647c2590cb2119954f261da83af054d4f1602b806c9ae3173c1ef4b21964213246b84d498a6647c267ec4db1913015c1fd4ba180fe17f42104b3783660e7a590cb2119fa00d459b82d9076a0ebc2e293c50f9e08645d08d4904e20a9c0798c88a78b2c8467e85c5006a35a641183d69aa31b2c260869a9997) (ReplayFast.packedGroup 6 0x4f84a08c1b105fa04d29f0c0c5048a37029b4d19b05814d96412881f0f264bae8fb80a90c3e48ce0c19424895300cc70c803d09524f84062803d00f6019c06f80a50f2620948d5c5b71c2912a603d940d1c8e031416c84a905fe0bcc6a08db1040600c463c81050f921f3c3bc8791008e00f403380df01491f366ff927f1add12a66ef82d9281a391c06287430ea239d436e85b50cea1b341808d4118f21f34442869b0952492c72b44199cd60f7416091ab281a00cc0d88e471cea19d406285b7233635041388d99083212cc410888524660bf472152339cea48cc1e08e7107321c141b7869d05c636c2919cddf018a1d0c3a88e750dba1b341748b66a4230b648c651ab85820f7406280330b6609dc8d5919b808a466a54dca9b013e26d28d5d40d018a15fc69381b10ade1c146a38419235612cc33a9368a40b1134612519d880e4672735c2c11cd60f728d5c6c10d96492c6964e7187820bf41d14e6b8afe5042721c1e30ea209141208d771aa60bdc02a828b064a08d271dc60504d938561e98e0d880a103c2068deb1846389a20cc0c50e8616043a8841907a61b6c638c3ff0a291b0e2e885cf19fe49fc68a44198d860f4c4ac84188d87103c1e944199cb638ec25983d68583031466e8e4300f610642db8033080a0f4c40d91a30fde4694670845707c614b420f8009008e33342c785f30bfa334414588ab046a0d9c18282c106de334a355c3c1056117ee01f82b10722463220cccd9018a17ec20c8cf48bf7160c2c0927f199a09049fe8cc88833031404b87550e86184c3368ce1089a197c61243dd818a0f7466e8e0d0832308c66c441999f633b426185b500660f5c40d91a500f613dc20c841d08ae338220cce43098616d401983d71042221440d91a318e216042bb857f0a42149467283cd2412334c10486771c2a1b0c36387c70bf6106443788510d56134c26a8405009a0f8a721c5810b0617442e78ccd24fe336270ac6770d2e1a6c38782df05c633d466a940b1991383667d8ced098603143a1875119d21b6c6fdc6cb18a1378e6f186cd0d9637526f1ce5b0da2378a603c6cb249638321eecc07281a025c2c183dd1c12308c6f7844b1c4237ce22b8c0887bb0f74256809719e135a62c7858b1ad1308e2c085832845301e3a887430db60f740628c23180e1b343658dd51be6464c1208d2c9be716042c18d6524fe10547308d649bbb16042c18d6524fe37ca611c0c51846365e2e885cf1899308e0628e5b081e00cc2db8ddd07ae206c8d28e1d1846468c3a887430db616042bf8c071bf6365c2cf8e15079a48241ec8db504121f1c7218d73082a398601e8e5380aa01b2721c57f232e14b4281841914b938562c085831622380a6fdc57f1c9214846254ddd898612e472d4c4d8b02160c6b9927f1c05301e6038e1d1cb612e4a06857f1c9214846264d978b0215fca0c4c238b0215fc2c7866f235650647244c07898631424acc58107fe146a1eec0331cce503471f8675018a16d4708807b1b2e308c4ac84b30b0215fc2c18c0d181e301c1ee83d69847503471f80c50eaa1d0c2c0857f1cca38b4336865f184630742438c1292b3080c1048d331b56171c9b2448b8b02160c2e885cf1ace49fc6fb43dd8916106440d87790f8e011c1ee89589b5f15fc2aa8c209b2f025c2254d398c0a18c2678c44b182132e62bf8b0298f316e401882188f8b14843e24af78efa17c24acc5cb242237da42dc5c515ed202622093c88f7b4edc994922a8f1331442c08b3e8d5716042c18c368cf3110c902452d809e174c1f1452b8e561c3c62940c78b0215fc24f92470036167c90840c59ce250c406280c728423772063c0c71ca61d0c3a8832b2829031e06280391a7200dc6788033197239c42e087430ea213dc6fd86db079e208444294211bba1b3c06381ad0f79031e34d8b670cee0be46d740c59ce2170406387430ea20f5c4108885287a14b433a867901fe216c34b869b05b20bb408e8d390a56031427b86db18a114ae7388e610e1e2a5c97d8e6a818b1c1406383d71036210c2488145104a1e4c63c85770afe160c2b5856f0a5620240d98e15197201ec61889590146106406287790f8e07cc3c483dd0d564baa404d437101114ae295816d1c2a50dc22084431b2e39ac5a38cb890b7031c738852d0cea17041eb881b108619e407f94270921202622084431b2e39ac65c8275276d19e606385810cf21b049258b3f1ca519e66788e710a5a19d4a1e85c107ae208444288250f261a5c34d82d90cf24a7c73047bd85b20b7c17492328cf315fc2c185210aae1c3c70a8e6b286e4f242228603087e365c65c8073286602a2296d43d1ce217041eb8821110a206c3f78825018e31e42c085770afe390c1e692091b5e50e4024c6770f4a1704172886701fa1a7434d81ed02d219e415f82bd0aae14b40a1885b10be1fdc40487bd26f6012497a54278d82140ca1348bf86a622faa21c59504d9510602b9210a8631324259943119e150fe8f588209bf7507c2018dfaa7ef164c9fb543d8afe312aa1dc3d725d22bdaa1cd40d19e1068613a81a0824f049c41254378afe160ca1ac0930c1e10faa19c27127be34e2a12c7050add506e00c80b6818f506c06394251c85031ea0680c6a84b50942438a54a81f1c14a075431a81a390aa0fc5810b060ffc9dc40c799e2)))) (q (q (ReplayFast.packedGroup 6 0x173c2e885851899179e182830d1b3e03f415e45859b3200dc2c2858d0bcd36662e785d10b0a163420c87910d86503401c8cd5189a12cc2f3c5e70bca4a3a6cbcd571aef01545b54cf59b3e49fc6a74cd58b02160c6b0927f1bdd33463a185810ea21b7428b4ccd861a327e1e0835c993716042c18dbb24fe354a633d40d1ac1317e02081ad00e12ec62c08583193d1f663c880a9192e0bcc3ec46c38b02160c3614af7810e09aa4acc60510b920e60548c968f0b042c3c247cf835a04d23e5d417140d1eee079926a8f23106405480c5190233241208ccd0f1f0154386c03b105d19662bf8583011210fa20cc4190cb2010c12f45918b221f0c8fb88230c321a3c1e746598cb2031232ec0c52326196670687430ea21b7492587430ea21b7420c8043018a16042c18de31802105493c8b10883302a464091930831178664994371945122e8d191968833326c64b8cbd018a1d0c3a886dd0832197c6534419998603143668c970eaa1d0c336940d195616042bf8c6718be121c62a42ff840e16cc9ea421b8602086a160ce190a42391a12fc2fb23190686082867b02d502a62bf8583058202a40d08603087e004412f80330afe160c301843f003201cc00880c5235620943c993690146060c2bf85830c0610fc17cc021002204ca12fd23b1991068616080c505fe097c0d0943719a216cc01987cb08320f4a0d0c25f058250dc66882ff19da068467d425f85fe02a4160825f018a50dc68282f91a6606846a344658aae312a17cd4370e1a341212fc0c505820bfc23282f909165034a1b825f0bc2129c6c345e1a86e366c2d98033081e01143659211251d097e06282ff0b6600cc16084650916103c1e9881f23ee20943c9881b23420be427b85510e8615dc3a8857f040e01e413a85f90bc2097c05291fb276e186c3e386db07520d9c5d8816703de196432e85cd031a1eec45a42f9891650342d994370b1e19bc019840f07a6206c8d0878f0cea19ec6da8d9b02160be412f836705a91e3e2d9803307a6207c8fb94371b0e09d463e8e2089175034a1b848b0f1e1c346c3478fa86e19d43868d9a891750dc3868d8b27de122a386c0330b66385420cc5f904ea01e40198418891716cc6cd940d1b0e15fc259922f10422214a07869688cb03142d9943708ca122c6c8940d1b0e12b49178821110a1e3433a870c8f1b50dc6cd470d8e1e1a5a384d32707a5122e062940d09161c342d98e670e1219bc72484ad0cf62d1c6da836702160be416a470d9b2e0312384c0330bf209d410385910f8e47443c7881b276e1564917448b8bf2081c2d981a1091638fc259867524a248ba232c0c50f1a1b04a1b841712b211946cd86cd232635da232c7911cce17e413a8079006616cc2bb857f0b0647ec2f083d30e1a1c24351881b104a207c8d0879323ee097c12e93b727ba31f430d83a90aae030432c8c39107211923c8c2750066503436081a11c7e256433a85e08f1b50dc062878d0d96362c72681a1898606848fc922e8f1b396c73380c5286e1e322f0c5f9040e16cc1e9881b103e1f1c8fb85e10c351e362d98d9b0066103c1e982750bf220948fd87930f1a4eda17fc0c505fe16d473a42ff8066031416080a919ea3504a068e470f9e39d433a84b30f220b6417f928f0d9a377a3e6c6750d351e46022918c81530b040628cd501521e4467a87cd15ee503472347cd8b02160c2e885cf0f992bde2bf8583040616e4a1b8e431b322bdc2f9843f0042004401882411ade49ac06f936527b93666a1b8e4300621e2c1208d6f24d6037c9ee4af78f8e19d473a47cf87fe50a46ff84071c651f2ea0f840519b11e4605482c119aa50dc72180c50eaa1d0c33680310b7238542fc8079006216e440d8825103e46843c991f704ba4f7463e827f01be09146e483c1055d1e362bf8557160502a6160943719aa3344a1b8e431b32031457b878d1b2202a43aa87430cda360c32f87910c3a220c3e887a105b204d23c8c57f0aae31823c6c0c5286e0914a088d76815300c42dc94370afe160c3c687cf0f961e448fb80a900e610fc2f993c88f1b1e8412282d90f1a35da9e4d43727912bdea1b8af7048a35da9e4cc7d1b052bde0c1943705fa1e361e080310b7216042c182411a9600f493f80551cc2019c1b28d7b07fe037c36085cf0156360c3c6865f15ed390e13b82711b31335601880c50b720b04a1b857f0b06180c21f801100e6006466a827119a2385441287931c86060c051936981be019a721c0c50afe160c301843f004200449b48e4302714da62bf85830c0610fc010801105fa04e266ac031018a16e466a88251c2933562bf82c10b06180c21f802100e600449e48031018a1e4c3e880a9014a31e40c180df048a0b6466a83c1056218b41d14cd5827233529b2c7910f9e31e416c8136a5d711e45794e6b820a0afa6e7c4570a5921ee1eb84a9a65202a220cc57f26c90f7657b881c85830f741608e6b083212a49b493e10bee01ec01980c50b66503497594190f42091412082d9284621eca1094111b9d21ee2d98e37189a320c22b887b234a2eaaa10c2030cea5082a11c5f70b66178c30d88810f22331406f9414a84316cc2bf940f23a150661ee82c11cd610649b493e1006612a406285b31a42320c44088231c294bae2bf87cf0f961e449755415807a493409b53e19a36) (ReplayFast.packedGroup 6 0x3c841728fcaa8770214a1d546180a613d2a2fc2fb1ded4e6e374939aa8bb185c5f7488f8ac61caa3f1c7e3111d5156a2a8c68a8b705fc1c1545980c247fa3fac76703ea1fd2a2bc1f5077a1e8c36a545594c21424627545382fe05d41d0545180be138c1fd544f86e20b52a26cdef1f2d512e135944980220064036544780aa014c194541b801e506aa22d00b05be3f3aa1ec50315fd50ee0cd80b6a873100c7f747f5a6f61fd41de54338672275aa18c37504d90f6e1ed84d6a85306cc05d54278d9a458aa12cab315fa1a4457d4a6fa6e21292055c12114dd029e0558003014d508e92891cea84301cc0524297852e1952a0fc6950d262c3aa0cc05707f1505e33b80fd057d500e07e8cfea75f006413542cd8b560b321f7c6b707dd22462da94028b7f16fc4484b3780662cda27fc4ff275d31f62d98c7c91af4e8c46b48c1876a23026b4d2711ad135762e28d5ca81f03cc9a94c8d8b6e323267ac2e519e91b961d886e4a81300cc1eb53cf875a4f3a9eac5c527a94cee13a933aa5ff1adc97f53e983e24b32960c5632581226610388989117080c445465d823619729f0c0d123b1460e2bf91829ad710246b553d580720f4a9e4c211041e4e661cd936987464d960b98382a683082c1068fb109923c6299dc0790bf20972986c53308794a5e02281b1060204e21f7c5ad0b5618e401583ef09e54a4e21480d508d94a3e02b8413247149e635f934088ef11dc9cc525f8e9e1d24343926c93631be44d8521580be0fda908c1d7039e06d24d8c175092a15942a54477936211dc23d8c3a936326c423a89baa413181c21f51fb8aca128a8d8c5d507f13d5e02d81e89e9f26a423b8c089c9b300c629850714c938ce09b81b49bdf130c2648f929bcf10142068fee9bbf377c20284012295377e893840d223931d663a82e105da433263acc751f0137766ee82e305c23dca6eecf4f05da43126cccd9921aa0bb47ab4d9985c60b847cb4d7b9642090411f8dda9ae71a0c16a48e383ea057a470c8e111c616ba62dc57b18b535be24385551f0935a653184fd18b5359632585ae9ac3024429d843c9abb00e4a1d4d59810e09b26abc7410e921caa6a9c76b0db5353e2bf933a9a970ce419b8a628f1b1e3470e4cff8cee0af2668c2ed05ca3422646c405252d319e07f80fd1b4d2ec664381891a652e1e145836f0f0b4b4c2ce826888132e1c3c8940d1ac210242598d72881310246b28b870f2202a4646841919fe1e14a068d610b72179c6b98675080a3664a04478580820b646b982e30f0a353a5c3cd7318e2179c2028d990b6e0f544108885170e35842048d650b0219d45d88c670e0a4fa434b4c678b0a2e1c6b085b70cea31c42f384051b320f5440d88431bba124c40e877d104a1e4c2048d650afe0b6417682eb19fe354c6338d590a42359c2b781830366323403d80a32496037c36085f10cae1aaa633cc710bce10146cc85b707aa206c2c2857f0b0650dc6a5820705fe1f1c6b785f30b8e10fc0089188970f31c42048d650bce078c2c087510afe160c1e6848524120ca46ae9247093e33442d28021065610fc6ac8457185e2e1c356814725261352204c5e7081216142db8d991aae10643c88cff0406319c26684a707aa206c8d188431ad21f1c33a8d729aaf36642db8d570bce10242c08c7107aa20844428d7b1ac213345f94d7b8b0215fc6bd4ddd8b0215fc07f80fd1ac24eec6a74d99806e00e420c8cfe9af70f349048d4f279a35ca6abc5e707b213dc20a4cf581fa19dc8d893cc99ab080c4459215113131c663880350b72046c2f385810afe1324202925f1ae60f34904849f248e36d407c801b0b3e19bc1708c9b057a0c1411d4c9b8fe2320e41183d298e331c42648d4698e3046c2c0857f18e2132425f925f1ae6396c24f92470026006c2cf85971b324622638c4c9097e334472d4c4d8b0231c25d8d3ef0d35224613b8c828f93021c07986c3835a4cc22f3c7c90b421d0c3a88c4d0d86179c6118ddd0db61b2c25e87898f122962361c5810afe19d433b8cd5241233d22f3cc9b1a2a080c6ab8c4d0b6a1f242ce85850d86179c0548bb10cb2379c3e385fd10ba35ea2f3cc9b1a2a377c6ab8055189a326c68a86c30fde0bb42f382350b6a1f242ce8585051635ec01a820309921f1c2fe8de70cb22ec413883d725d2222a361c5b510362244361803505da13241ea85ef0d35326e3e4859316d700fc10f47c9a882355c02a87c919ea50ac5b58cd5193637bc68a8419007e313417586cd1c2b19d42db8037096a4a3c1ff806c9bdf1f2467a8b6b1bbf091464d4d9b896e1a6a3e4d4411aae01540f1875105661f24192823a9b2f1fbc10487c7057e17cc98647c9a882355c92492d30d861f2468a8c4d05ca355c62685b5007e015403683ff1aae19dc2f387f1104600dc26483d49aef00ec079806a8f931b0c01a82e10b7209fc6ab8d7717620a2c6bd827100f208643e491a10fde09742c785e69aef00ec6ab8055105d1b0e6ab80a90f221eec5d845858b9617442e7858505b251043618d9a96d751046cb46c38ba2173c2c282d90b96355c6bb86c3043a165c62682eb05ca326c5b58cf49aef0b841738cf51aee326a5b5cd57061a0b4c00d8b6a99eb16042c18cf49b3702a43c887cf1761366611d83570a2d16162e785d11b3216142648c4c8b0b)) (q (ReplayFast.packedGroup 6 0x354c1b153d380fe4f4a9a1c7570eaa4d0aacdc3632b33054428b559785de0ca2985c85b0b8a00e49855595894e404aac9c5c1204956467e384c91e35563e7b584b31ec1563607f84b524c14ba642d92e927a9562e2de85b7204556262eb91feab0f194c15455858bae0a4c8ff558389921a72ac0c4c9096a4402a82c3632a0955fe25a9012aa5f1d3cab6830328e254baabec6770d3955ee19388a6aaf319d434e5577a3ba107aaa7c0ff2551352e5de87692a9e352aabacbfb09fa28eaab9c6532ad155c65dc834d146955be17782fb29e2172491a556d86c60bbc26a556b852655a61c982a8aacf17bc2f68c2aaacb2de45f294a31645558e6b4895aaac33a7432f8e94a15f09c485754eb8c1253aa75fc2731d7d2cfe59f8c50aabf1d043a786de817f119c05f552584225492aaec033260554ce01b84c9237d548e3429522a60717e413a807926060292512c3b9102220343d587ff02c62892a7ac51529ea15b2a82d52f060550cea9995049a97352c33253c3a78650cc4f4555ba21e556613b8fe897072e0c5255557881a436aaa9d553184d54de5488a491822047ca9b5555900a1fac97e54e997be53a45175553949214246084ba78eae1d54595d371093d2a4e60a8a4d15262e145d38af11656047c19b82511e8555460fa88e6aa6b54cca9a8767077d4cde3ab8755266d553e0fa81f1138d54365428bd5145e5434932811f2a9b12cc7c2554b977a51f6a3e8bdca9e31d243a786868a0b53c451d8a550a0a298a59fcb3f14a955262798a0aaa87550c28b55478ed21992aa2cb93066e2982aa1d4990ad955061288284aa7f1f94144553d8ed2198aa9dc7410e9e1b72a9cc42508d94d9e3b486631a974aac95a41578ece1b043538d4b02ad49c659f927114a928964f989e514ba4d9c51255378ece49dc1a881beaa6b54cc95a8c68a4ef1ee451292771395134e35284d2aa6707d40f889ca91671bac0b388b2aa631d240bb951b070522ce4598716aa5f546c16b4c3d98d230f423a8c00aa5b2ddc58b52b98ab24ae2a71d4e325e954ae01e81090265547e3b3951ea6eb1e8c9ba5529a1e61b2c87b5527a1e2450c366913eaa4b546c0155523822e128aa90c03b00d153c6a78850b0a122fda735c6771cd552663a4874f2931547e3af8be0aa3b28ec23a8a4e97072f2c5c1814328c5546e3ab8755021e51daa8cc7690779545e28e80eaaa2b31a4530850318b1544e2ea83fcaa230344236550f8ece2f72a2bc76728ad54365ea855517b5542e93c8a0aaa13008416a55078baa0fd2a4dd49b149152a69fc94a8aa0b28bc0f68a84a2d7042c8b554f78eae1d243aa874129ed540e303843aaa03021404181e8908f1d5c3aa94df2942211aa7fc00f00220372a7ec11306e20b3aa7dc60904d553e604781e8a9ef491411e54f5892a13d2a79c9cb0246281aa78cc510a0e3002a77c15129620ca2a76c64329d70e3413454e98a122f52a73c6cd22b9539610782111266516c48f54dd8ece0d44a6e54e186a25382a71d17d272d538628494d0a9bf182413454dd823e15540df54db80a6054a970c1ed25c1499e3749266a9b31934328874f079a52c491a820d0651535e5888414a9ab0b1ca6554c38ebe1a3ca6154d38b3e169432a41bf83da06fc1de54d1823e07d42ac88a5037f204440a87ab0f7206faa67c34316cd53362b4862d1aad283e3ab87490eaa1d3c9368a0f041e0844a6454cb864a0c8c0a691fea993532419454a7960e529c57c41a184120682a64c1d70705531e2ff8630a98b08341088322837f06fc0af54c3a73e1baca60c8a90e2952fe2ff86329acb193c6b254bd8ebe1a3c36954bb8eae1d54a5cd1b3026552de0bf839ea96b52d457189e90a0e2beaa5ad4b50a16142456e54b593ba14144f054b3808204ca9fcc3cd079213b29e1d3f9278552c610883cd0d0a16ba47ec8fb11fa16baa57c2c7064952b61728fd2a95702ac4ea89c193c2048c4e054a98c7213caa53c50913c952963478714a947089479c548389e6520c27654a1811609aaa4fd23f0a9d2d56616869316a9527689f8405222d526e5f4850b184d52662a781d709e928163478691140922ce459818ca92f05147fb54958d2a2d9aa49d267268d52460a888baa1b743cc20290daa91f523c1a8834513a9523e4ed834b155d4b262b392c8a91b0dbc1344a998042006c06e4a7d858647a226ac1510651051e0a384d494d72a645358a7c9533047408f8b5e94d7048454c47b1823e1ec2055d48d015629aaa46c11d023e2acaa44c7410e9e0d6c36e4f2186b21b726cccd991e4252248124c7598ea402c79282e51f9d522e1c282d70605522617282ed1fad521e1c4839305a952166f390068ef71dec0b154838296128a846c405211915362a6854702f248fa471d2a511c5135e35284d69e4336647964ddd9bba3c82a40c03907ad51fe8d98152a8fb11d45e8547b8d4e0cfc36a54798ec63fdaa3bc11303d151d623a8af2a8e705fc0bb84a2a373058c8dc86d2a8e30544193546fa15e1014848546d9e261014775543da87a2c1aa27c113289d51ae0f888a4a66f4dc4251419382d24cdc9a3419186de0c0a0b2c191036e064a0b0c165037205820dfc1bf031951a617684c91ab9519e2a7856ea8cb0dbc1cf54638ece3fda518c35314614b9e02e823a9fef07d49734f219fee) (q (ReplayFast.packedGroup 6 0xb1c576894b170524ae3a7892b170654142d5802b012a075c27a894b15e2277c5668abd28c5252e75e95a70cbe51f2495d4c506460c9c163813d0b5e236c4a5946312552e0e5c18c2a9e4f19a400f953b1e4e03cc9fe861300c6007c1c9838d0e520e5c937862f2ad603bc07b82a90ca64d849f9928d286618ec20a951309d256d4a2a94e92b76411a9f9c74f114e22b4a628323058e48d29b0c65300c61d3c22584152afe13c4a89528d9fca41141209104a4df007c1c98397071a3c9c9fe806500c61d5c3aa874f297e165cab580ef01ee0aa420a86532a2651c4a5c9504a13f3b5c84082711fc1411eadc93669e4f007c1c9956b01ee03bc9fe86130e523c9a7d5c243048a3eaa7c9d04d04823fb2793c39728660e3420984f70c761d3c28b95b528e20c0ca9788a70d0a13d409e8d69289a2f54a9a88110f56058c52b95c114b135a6823910b04823f9a5bfc34d1499007e3a78b7f1e4e354c1cb801e974f004c00d806c803f2e9ca248d691aae007c32385151f26158c904844c9f272e9ca24801f0c8e540c8d88d6905f6355c32294190ada52641e684950b9249b2793cba7289235a41c683971aae1d5c3aa803b01e23e4c036856329e92dfe079801f0c9235a4a7582fb174e3dc4152832b0e9e2dfcacb956d027a282c7934f93807651249f94ba7803e2e9c6b4864929d60bec7b882a506561d3c0798d532b2e55b409e8b3f1e4f3afc5838ad328c627925d3c01f1ad203dc07780f305f617246ab864929d60bf403183ff1ee2191c1778f930d82144c1ab8ba7213e158c22683cb1e4e482284fc7490e9e1a1c322864311fa195c77f4f278046497a77fcc111e723bfc793881d267a1df42e885b70be13e4e00f86491ee20a947c94eff9e723c9c94693d52b22409a6b4c669003f55cc00f4b7f872635a200fc39305522dfc1c993611a9656a4ab580f30ca2193417d874f003e49ba75ecebd213e3bfc1389008a4df0e4c2e48d5324de3afca3a949d15bd53d600d8181241d007e9b0944901ee2dfc00f94f500d9007e1c683971aae1d5c3aa801f003a006c907956f0a6e0602a7ad3610a2a2dfc17d85c901e61944326838d072e355c3a78015002e55bc2d784df29ea55fc2265361aae64d82956c443255941968af9019048241929b0c74f26c2354cab58b7f1aae0bec1958397072655b407995a92b39568e8a4905b04824022acec74f1aa6154459f8ebf037d55a612587d5102155863038436a8fb51f413a82771f8551f6ab082731d8542be81190af1e254d865bf947d05de0d5c289835b05f617246ab82a901e6033c03180f72ad22e9e3ab875526e22e9c29b9360aad31d243a786872ad2561e2b1844d079648240119234aad3251c4a29234a8fb51f4ab454ef8ada145ca81802b092e550aa3ec74f053e0bbcab595aa837f27945828a7115a606fc57c526f86c6282ca7791c8a233103c201911896ff0e4c5bf51b1802a00740364b7fab0e0e5c1c98b7e9a97015c8d84b7fa8661d3c5bf959d1aa60d8c309832b0e520bec17782fd288e46c493c8a0b1a9655ac31d874f2b7a0ca4a3e8c3d027a17bca31926f2b46295a6a5d4330c762ffc6a58bbd187a57062f595a2ab7f100c207840b223156761c9959cab7b400c82b8241227d56ee7c184bf094e3e22acecb7f0e9e56745bf956b00c61d3c1ab956d0552194ca898414ab7317ac6284b7fa7fa2dfaadbcf271e7145be8b78c24ab6b00f4a5d4b7f87262dfc15455b382c64a941dc55ad8baa119ca0c4f7180aa56225bfc38d16fe51241cb872901e6194432994191ee2112c90485152b5a137cabf55ad8e921d3c27a81d70a954d0e2ad886390c6207a7b8cc1126862dfc328865328320bf41cb8729071a03cc28a84df1ee2112cabfc0cf0eae1d5407b937103d253c6048854103013dc65f48ddf098613246f78f71080e3df29a1c2fd07261ca45bf92410ca2194ca0c87490eaa1d04ad6835711ae3ce4a2682411bde49925bfc39316fd3cae793933d04823caa99ed157096a3e5a5bfd3fd01ee03bc032806301e60aa4ab5872916fd3c9e25984c91e4e09047c34f3d9e4e3caeabf8f309e4f12cc2648f2696ff0ffc27b832b05b20bbc17e8f930d82144c1ab8f2b16fe18bc22583cb1e7a53c4a26895b24693cf63ab87490eaa2e9c9a19371267a16b40154b7fa97e165c9a1944d16fe2f0c6128a4502863cf2a26cf3924820904262944c9e571c14795906a9f270bbc3a795aa9e7b1da47fb4f2ba1523cf47c982411e5556c60c481290016028a946ceb51d42090478a506ba2ca4084120906aa153170401b84c9251a1a7a66ac27119a902f6044844501793afe75f90a8ab2f565c1b1553f869e298a542cbd515a628bc58f8b9f023e094478d8f4904ee39e253aca751509427e75e909e94eb0ee454a8a75101a0324a9f55978e9e565a0abcc6902ae2e4aad1d5a32a3156be5ba833b145d06fe3b481beab5b0d8c58b8516ab570d8c26a8516852f175c14b547595be51d45824ebdab5609cc75e55ab9d2a09d47dd41bf823e06faad4c28f0551569e7f58ee104e2422275fcebf1f7e09d474c559184ea09dcac850a9a1523c2c1389018ab4b04cc18155a3a55654f2aa3d54725695686a9d851cab3f130c1eb4d698e9e55b428c44ff83ea13fa6a5c63b1a962ffa59fcd69167d551e9559546ab3b) (ReplayFast.packedGroup 6 0x25fe34182d092c7170c9d3496192c2258c4bf8693121d2586a4a89610d22241aa4ac68f292919f6340867d0eb552e635b875b0d0213d2a57c4c3201f12cc8074c17982e2d443488c14a8fb4f549ba847ca8eb45f41b6448389064dd641f881e9bab07dc3b393750779063e0f7809f031d1e7637b83828e231ba42a98710819303243ce4dd19baa37440f454718f66203c1dc54618d621abc2d746658c7a11e433250f9a1f212cc88454598d4a140c36a51c187ce45a40ef8470998b33148e08baa89af051428184d6a89b194c981846ea54b4a94a8c472f8e5e0ef2a1ec7470a26354a9cec3c10db9460e3b5872aa2eb0f9c9b543338eda191c98a83329a5339dc1728e8c8667034407993e100ae0ccc32391a90eda19b4311917524720d860fc872903690cce323876d0cda4f841f483e7261e0f2432380d12352160c0fc862d0c4618a419984f706c216bc6948d5327a1393e1d98363114e4fca694d1750ea619f435c81e92306054c010843c86674f841e483e90c520d8490086230b5e1db432381f90c5a03448d4917507ce4c3c2c18333230610f400880212476104c69481e90eb61ae40a94d29964234a41208e4e86674f841e483e90c520d8490086230b5e1db432385830cfa0ccc3ad43618c8e4f8431680d12352188c1f38023087a460c2d68027247d09f610a827c86674f849ce83b30ea60ebc9fe8413072e354c1b0833327e735ec686539d8c8e4d863b6866c90c71acc279455f898e473c431855ea6bf180c21f53378bb21d6a8abc4ad0986455a6f7cdef26794c1e106829ca60748dc14e52f9a5f20ca202dc05b07ed4bfe0fb83bea593154c24391549edb3db47bf52b58b261674318527780d6014402b8470a4df11e49ce523584da0a728d6c05700d5064e0f7809f03250a1e3a4812b8e7a19b2092c2510ed218fc0928287037607049af41258fce1f94400880d06da06dc95a4005825600140924f6d880a3db287fc34d066a285a86dc4c9261542a620790f2a0c7436caab840121bd2cde2de8b36852f182414b50478b8a562a1d2c1af07493c9e3b2950e9dff1ae4a574e158dea4b226abc6bf28e12f362ee9458970b052c97f4b83879246b20b5c20902d52af61da9306950b015ca30401f82ae03cc5428393003e5124229844d0ac622b65bf9208803f055c079801f115a557c542839301be28942828abc96ff194c32382a8957b1c1487891051db6441c2d9865f00664c0c206908317d60a3ca764a93957a2a4c5e64abd866a0d3c5c24a93867a2dc2542c8ad003e055c1c986692ad654ec9fe874f150a229ca388a0b11012a169fe953b0a0a4a32456c157003e5682440c881048a090c7d44881a02e08fc8314819869a0d3c52c4591869a29522c5d43d13c9055e00f953b0726162c45380630e9e055c17a95850645055e00f953b0726162c45388ad02ae3c9c031874f0b921644a3891e923920544ac482c729b116463a794c5082a17242ea8b110ca653546b2458b82ae3c9c00f806507fe037c07988810e0a0b64180821f0b621654075838d150a162c14782688b17164455e865f1032207440f877d23ee18642c585f90be21b2c8454819a42e20640198e7a950b3da49bc90a922252206793801f01e6018c1ff870501be561453a8881051e53aa440c5910b662af432f88810c3217e47da892b848240aa440c881104624aa53acfeb2096090488741579e4e007ca9d806307261d3cac28157114e22b4a628323058e0bd42e493f324da0aa2512ca2516fe2f32512c34f06a628b22c8c5bd1525122e879904304823f820abcf2701e6007c03180f72b0a03bc20984f72a7601941ff83930e0a0b6406f874f02ae082c6ab8301043e49f42a885b10b2e0e5c1c68a25089a158c28b9237266e132c27a813d0c7201cc53a8657150a2a4c2458eb71dc63b4c76c8e7b040e17e42e786750b223852245c033242e4c0c40d907d091640aa542d08921c23da488990ff221e412c103804f006e1324aa78c8c94eb29d45ee8c6928c6298253ac70514ea2a14549865f157b3b5caae908095273b7caae9086950b3da488984c917a929d63b495351fee205452a958124ed2896793806502ae0e341cb801f00c603dcac2874f05ea0c8c93e83011aae082c209953b07262894324864714e929fe13a908094eb537c27b87570ada53bc45d813d17922a4ca318a48944b007c1c982a90ca656a4793806502ae087c1cb85951aae018c07980f72b0a1d3c17a832324fa082c07784132a7613dc3ab8b83144a540c21b88bb179204f43b48a739fee2922512c56d29de550c29b8094929709dc7da492b87a64f540198e8e82af3c9c2e4806301e603dcac280ef082613dc00f953b00ca0e4c3a487410c761d3c1cb872b071a52ec18181570c861914323864929da52c449585632866145ca3884f5027a28945428a7514e6089453f492b82ae190c00f87410e923c9c395806501de03dc1cb94bb0606172432294b10c9253b432b8551071a018c079958509ee0ffc1c9943315da3bfc5e49537102a02020dfc61923f20f3a0abc01f0e821d24793872b00ca03bc07b839729760c0c2a885c900c603ccac2841309ee54ec1c982a92b5219343288653296224acac39433058e06fc5ee8c4f2b6e055a0dfc94b037d24ae32686510b920c0ca58951b04220e3449583cb246a))))) (q (q (q (ReplayFast.packedGroup 6 0x333e00d8132998f0e94679478388262fa2355c01100cd09663c186950f41095604487808137111404480b880d3000403485970b62026c12a82590d5600dc66384c31cd20f3c40d8c2f1086123a663c5970b62398c6758c351cd220ec41e8e4b2346207467c83cf1bea12cc9d58e3c8d57096403485970b6234dc35583d3185f206c40e91a3107a33e461a8e631c8a37f42618e5509b612742be857b1b7e11242128c2e986b15f432f847c8d5715ec25e86cb19de0f5212cc5c700d216542d8857d0af2222c40d881d2346469441e8cf908fa1aac20b8d95083a106c001807300fe163c12c8c35193a35e442e82411aa930d62d88d371cd216546638c351952361442e82411abd331e6568d8910ba09046b14c358b2e16549d584db093a4aec1368d8f199e130c17685eb237d09662be85b10b8e222c40d91a319f239a42ca85790af634ac68982591a06136c136826b257611bc61a488ba7aa0f3c2618d308d57171c034888b1a263804022824501be195c3558db8911716c40348e690b8e331c68c8dd31116096401c8d37195211146e64259a95e09646924dcd8af200e49ea8e011a6e208406f8e3d10ca130c6e64dd38af234ac7258cad27aa380426184451042037c4328dcd8aba060c05d4dbf8af6303268ccd191c02011412280df0cae1aac6df4cc78b6201a473485c7006634dc1e9882110ca321444585791a4a38f426182450ab615746e68705030606247388ce2990b15e46958e4b098609142ad855d1ba61c140c181891ce2339a445c4db0b2e164c91f801b08260fea12ac09b000201a42cb85b10afa222c12a80331cd234dc1e9881b103a468c8d2883d19f2365423e865f198e171c6928d131a3232146954cc79c8a37f470b8e55190b14cc26d849c84ab000403485b104aa12cc12cc48f233220841e74255800201a404d888b190a165c2ca85b10afa15e412a85c7088e349412c8d191cd234ac6638d1319f2378641591a31066206c20e800307a5331e2bd93ab09b6331c2648c0c84ab0004034809b111632142a885b10afa15ec6f08cf91cd2095426491cf103a20f423e865f1c8a39546fe933189b63112734c57b097a1b2c1e78cef90a6143212ac5970b6215f412a83cf103a20f46774de18b2a16c42be85791056468c41f8833103611f41e9865f0006107465b42558b2e15f412a8cef88fa197c7228cf31caa4eac6fe42558b2e16542d8857d0af220ec41e91a5103a0f4c001841d19de09546f08e07275637926f0c59504b24a3c6f64c858b2e16c42be8c850b8e32ec32f847d107620f48d1881d19f2473c1e784bd191712cc63d488b8136000403482130b92222c6454c91874a336a645c5b100720f4c022881b0cae469470985950afa15e4223844119421074039807f192209ac14582411915222e2d88069007234dc2cb83d31c02011440d88250cae46943e88d951bc2381c39486351cd215944458cdb1ce700f4183488b8992222c04f8a969cd349540788cda9c271ca431a4de18e5236b622086349b2b15f42bc951a99df336c12c8ce2998306bc9984c7b995231fc64e93ab195903c626488bc8137000403485970b6215dc078809b0c2631ec2e4803f1982130c26484b31cbe33bc7209255060e14dc0d2931e99830f3c40d8821234a210c4328d45091e0f847098e411cbe14cc45ec5791895095625e84c31c9638e412a8e0a87c315e4739409b998238040228cc127aa206c8d188250fa21e948d2857d0af6026c67788bd008e015c1f08df8917b16c401c8d371c8200f49ea882110ca206c8d285791bc2397c261855d03060c1a04dc7390afa15e40de81c90e62222c331888d0f36038445e82710136219c6ca841d1b5a0dbc91b8e129bc3166c2cc85970afa15e401e810d24aa00ac2998073083a384a69bc4b31bc1330673485c71a6d03c606f85b10afa03c466083d29bc30f54939848e996f398c65d8e1704b23912247c5790af619d424740f1806603cc65b40698b3616642d885930af215dc2bd83ff081a102c2008c7b1ca237e4a0c945100ae322426d8e41096619d42479199104201a406883d7239e00b40198cef196e03c46f0406980d200b41eb550f974e04caa82c0571aed03c6a8080f12a4135c62bc857b096619d46b8922a9ce71c3c2ad4e6f898613246fa83a519ad378601580f1236535c6939848e8107020c04491a89a8b15f42bc85f7083533e62be857b1ae100060008cf9006e5414a878d451bc254142be881d107a11f423f865701be1aaa6a2c00119f200dca82857d1cde16dc1e9881d107a091423e8d450cbe4ff4739552f89b62fcaa8dc07b0839543e1e985b71cdd54162068e6eaa0700fc0364861a34a218272cc10d005538062be947c8003396401e80011a8a15f49ea881b103a468c41e847f01be019c2be857b008e015c1f08e00a8fb4f54660d37508fd01162be947c800339bc72c9503198201142be93fd01e639cc32f847d107620f48d1881d242e0004700805700cd540ea818e598816100472c928f1c01540e019857d27fa39cc90b881d107a11f432f8e6ea9eb19ec15e54ef8bee108290cc64724324d5aa76c47916b14f66a6f93d9235153ae1d986b50eb5536610a86171fd522fe0f988be9a03024c68054bb80c252eaa6ac6b30db945b68b6823ca97717741fc53a78d7613ca9a6c3772699) (ReplayFast.packedGroup 6 0x2a5c0e6817d02fe0acca928bad271602c43ff88a90e2e184c226483b8afa15e4618895b189625741f3882b293220ce24a8d64906315ec622482b88d646a426d83f103b21bf42a747ada93211aa37ec6f90dfa16ba0e9c647235102360e9808d008a000472f8783898630420e9c1d3084a023402280010e6f397c2be84c318611386068847083a7023402280010af2312c0e8c4c31cbd02362bc857b011a074462b857d0af632120e8c08d02af15ec60d40bd899212cca958ce2811b15e43c18a5d017a02340eb84f7008a00040de81c70e6220ac26d81151896128c264815d0f5a22840ab851318c61a4c39b947b16c60cac77f8b9082af15e40228156817b1e0c1e58069000215f42bc8577039e07440e9896f187202f40af847109c235e41f88c4b099212cc67181a510611cde39b81bd038e1cc48de48318ade484c28e415f8e9e119c27a40bd8f0615e461080450f0615f42bc8c3903a2136c2388001017a144c0abcbfd080237e205ec5791896318c28e868f0d2631945b1856902ae0e4c0ff408d8f0615f42bc8c391056136c04681e50eae11c2046c7831056548c26f84db017a15441e584f7000215e42bb81bd038e07a4046930d12de312c264883117fa144c52e8c630d1e31942b48a9f1066057c195833f23d22e42419c1c3037a4a9a418c5770802335c086932290571e0c0228001082222f23c1c001008a14cc2088001008a3044299857d084a1044618441d802a009c09940bd817a10ac218841b8afa302205ec0bd0afa15e42138c38882312cc72040bd8af23082022c001008a02f2078c28b1799011632f85b5081a30d40228d311cd220ec41e91a3103a32b48e783cf242e130c259802d0066374c64883cb011203c46958df119ce106c71c40f1879e12cc26180f1082238f42218782882302241e583cf0986473c26d8411111633ac20dc20b021a015c01544118af215ec2218533183103c62598e6f1bd902f600085b5017a10442068e691caa106c26184c90966398c6798e45083a136c6fe8cf9234620ac40d8e1707a600cc078441d821a127c29983a50899106e2da840d1cd239542bd83cf1036468c4218cad091e37f49988e44882302f4208841d088a111c00085b50afa15e42068831079e206c410881d2346210c432883d195a123c23e86570836383c6f28e070ab61c1495a8cfc883710342be80010b6a20c41e7881d107a11f432b882110ca206c8d280690af2106c21185f315ee18c46c787050ab520c620685b5098613242598e0f19d638f44158cad191637d2415c57d0af2378220ec411017a00042da857d0af222542258c9d081a20c46218cf91056468c419881b07a6000c019841d194120c600085b5081a12cc65484c909ee15f41ec84db1062195c23e883d103a0f4c0198dd2906300042da840d096632a4264806910622a3c63f8c7b021a169424f85630c6120c600084c900d220c466d8631196304342b1849e995332a45478e06995b101c67c4c9d912a104400085b50af610341e7881b2346210c67c848f188632749988ca8993b10342bd8a8f1c0e104ca974c43993a2a3c6f24895882202f400085b500d215f42bc86030882225420683cf1036208440e91a310ca20f467c847d0cae310c6568df49887000420685b5079e206c421848f088232c46218e3c996310342be80010b6a0f3c40e883d08fa195c41088650c0601a42bc8cad996e156a621c4130af215ec26d93b9084a310a645d3ab0b3e33f244ac441112932162128c36912b16d42be840d098613246588ceb00660f4c40d881d234620f467c847f1bea00f402b80df1129104605e8001195a10442208c851976130c72544118b6a10446454cad8b6a111c22284110b6a15f42bc8e0b1c96103426188bd079e4aec40d91a5083a108c0398e3b1b11321605e80010b6a11046638cad081a0f3c410886527fa3212663c001197716d4208c4111cd132de3828630991732b4705840d151d2bde2be85791ab22bdc95d846f187130be1f38c44907f20fc41540bd881a00042da85790af602f464580331cd22a3c69b83d31caa385c722881b185e468c7318cf90a6637f426d8c189917103405e80010b6a01a465d8c8b1a6e00e48f78d3e991732ec7228c2f1cc630442648cc6985f16d473485790aa2130c1e78dbf185e125460740f1882e39147318cb70a66169492a80f119e52a3e0198d9523ba0f4a418c4bd099212cc6e648298cd21d6a05ec069000215f42bd8aed1b7202f423f847d01be195c31994bf0be616943018831017620a404f91db15164c8454748318af2385461048298b6a39a42be85791942106c41891a51052206c67c91cf19160f3a05ec5b51cd215f42bc883b107a468c8d2881d19f20f4c8e783cf005a000c01984c3096610746e68633192202f46e9cdd3195102f605e808923fa0ccc05c4dd398f632742cf8cad19fb104c67e4c919942383c6488e069b9b16943018e071bca382c9d58cda9b7300042da8e6900d215f42bc86370c6a17cc2d286030cae11f441d883d2346469440e8cf90836473c1e78de51c16336c25993ab1c0d108e2be857900fe17f42114d8581e602ea6bcc57d0af215ec62b83e71871358e26d85149abf00fc9e24d5585d62242698c57d1a8a11f4692c83d106134663238d138ee219b2681c7710d661b6a677c58d0be1)) (q (ReplayFast.packedGroup 6 0xc2a5f1c267011653e23cac2510dd60a0c3f487e70fee20049a5830a81cf1e5407347d78fae1fe21aac3551aad2e461ac86b50dc52d5625a8e7a96675604ac74b25868e0d4c5b34af7982e52545aa4a31aa462c5a46dc2f306c9236646d88d90055268e0b081f5263925de08294f492c71d3c7b88326927b180c21e48e7a8fe07a2462c5a90b3618da45ec03307a6228699480a2912b112c9af84528f771eec9e342198b6e564a050c03104324ed4050488b869e28c242cca67069a2f8a426c20f260d20ee13b8ada906747248c044ff982a2f0c27f8a44906349e45e68d5690570ecc0a494770f931ad419242c5858a0c823ddc3b727851ea68d993128ca307d40fb898688130f3c945889080d701ac69980c508323bdc16c80372356102473388210ca22214448945f1bb11a5610380790ef110263d48e6680d701ac0628409048200d434a8d668d57006435547ad8f2650823d4c4c909661ea467645479c1a0312035c5471b2209cc1388e65196636442bf8ccb1c2217f403f8e2d0b02160c3d68d6724fe37dc22b803b01e6015403583ff0e6b55dc9ea45479cce19442e187350a8e0bb43dd8cb304ee399430284c92812206c3f787c911561eb46b347c986ce0dbc15f8daa8f771eec3d6885d1acd1eee2ce87ad1ace0a2c96947ad848203123d4d40d1c7d1cde2599409251655e239acced01521f24659454781fe03f42a34409818a09042048e670ca21a5463882ed12c617bc985469599da02a43dd8cb28ca319dc33a85479b5650ac71f448f8cea124a23dc47b1eb212cc7a9447b899212d486844678aa622e220dc555265d104635984ec87e7216442641e5876a19443ad417982fa05e20f0c7730dc50746530847b130d071e8f495232391063608e8b5c817b0f9c20d40b18ab24ccc95c408d8c9e0fc42384069833204ca022c7410e7e4702000c08d008a00040c681c7017a15ec6178069038e02342bd81e080d3071c058808d00d215ec1e681d1038e02f42bd8c2e83a3311424a895b03a1078620d8c4482f305e401541c780020114046857d1862063625e8e50817b15f40c680bd17e10636058808d008a01a400087390aee06f4398818d079a071c24a80bd127a2fdc6b281d109ce0fc437e85af086211bc8d48b2503b20794068875b134607845ff8be92582300c3478c010ee62ef49b392ff0c26203430887e525ed07862bb88b70ee2300c3478c0083a3359423584710862077c9d385ae838f15ec05e8bfa831b15ec0c6804500021044622418d8162023420d818d0e9e1d24233939309e10636058818d03be46a4219814b011a106c1f983c9008a00047208411091e46644108001017a24f42e083d5005a00aa0c6c08d08360fc41e480b100d213c43a386b7031a46a421885af017a24f20c6c1d908d2153a058c08d008a01a42be85790af602c44b88c57187225bc0c6841b1af20fc45fe81d1038e078427880d10e7e1adc4dc85af08f6308463086270cd907462bc808d016215ec62b857d1872106c6bc80450e9e1d0436d81d083c315e404680b10af6315c2be8c3908360fc40c6896f12e2011403491a9038e13c435b85af084e30820e3c57912e225bc2bd8c570afa30e41f88d7917fa15dc0f084eb242629740e38c62883713bc27681df0e9e11c20c6c57901620234000818d18c907462bc8c6317fa29740e3c50b1ca106362bc857b18ae312c3478c630d6613b452e8d7917fa141c2598e38817b0234022840b1ca102c62bc80b117fa02340228a5d1896141c72840b18af2312c2bc808d00d2000461085790afa30e46bc936b166615ec62b9279172225bc1e692930162077c31c814f08e253dc01e82251e7502c69d391690e9e1adc23584270b5d02362be85790af6023405e8c57187211bc05884db08d6544432382aa816302c402284110001055e235846d0e9e077c27a40bd811a071c05e8157082611ac236874903b2153a0abc1c7011a0744235808d038e07442a383cd00d2055c2b187370319074620980bc831b15ec39a854682af02f40e380b1011a01a4000857b02ae3174347869518b62d84209864708de5444a4482ae82af0f3424a85131aca25dc347897a817b071c04680690af6063405e83cd0836055c62e897b1065055e0e3808d031a02f420d83cd00d207442a3856302ae1cde4a2883283a302f40588045000215ec26d8c1b0ac6074220dc57b235211ac0ec84db18ba4b0460d40bd831a071c046806908361eb41e480bd235220ac0ec897b0dea153a05ec08d0e92153c64a80b1017a000220dc41b0af6317439ac5631835063628a808d0e6e01a405881c70e6a13dc3d683c90f5220ac4738945031a159447947a98162000404687370e92325405e854e8e6f01a404681c7079a145426d849508d654443238d65127a231423d89728e6b106c6b1854788d611b43a4932c8837151c2a487492671071e0228001038e1cda0c6c5590319071e2a8857d0162293c27b841b0aca2a540c6c11f0319070e0bf92e2831b070c0de81c70f520632058c57d186215ec62288bd01620234034895b12ba314c41586f51aca12542a38563182102c62bc8c4b0afa30c4034808d106202c423583c912b620aa058c6470e921d3c034808d106220ec39a873112b62fdc4ae8c4f1aca11ec24a8c11136652642a38c950a9e1a1c06883f30aa2) (q (ReplayFast.packedGroup 6 0xf2488a8e1b127e44cc2b5844d0c2600044bc83c907960f3428b815712fa1d7c72f897112a6117493387108e7725e4332c68f12f916ae014801707960f342d584b3099204cc7ba45ab8052005c1e583cd226212d40998f768a5f0f2c1e6912f096644d219cc6a706721b4a233c38b12c106de099926481630d9c1cf4025804a02c447a418f836e51d2012c02508ce38f44ae89710aa6063a233c94712ba15442b2818f804a25e4347818f0dd60ea41e48e5f12e2246c2bc816d08ce14bc2d58975120e254ca61846108b244722d5ce5f0ebe24fc720886d113a52f419f88e888cf1a3c3af86eb10ad063e4ae83c9079a2c5c4b38979004a1d7c37583a907961a3c4b48e5f12e2119c243880b2262447c43784611c82254c4838974816302c4012c02512f902c60c18e450162063c46f441b8afa1f020c7c0b1083625e43af86eb02ce0ea447c818f11fe11cc734894d257621142be880d118621ac0678e390546257a0c7ce1703da059c9c288070f724f3c0c7894d1cde230a058c9790ebe1bac0c1802506ce00a400b868f0e2a22a43ff938b056604cc058839f078216aa058c9790d1e00943af86eb0e2a22c43dc88af113a059c49f80b1269223b446886d2816302c446645aba4fa0c0a012c0251a92251a2d0c1f52a31106e4bc83c9079a2452012c971128e106c4bc862d02da0f2c224844d0aa2470404b88a3079618b42248569089a009400b8937054a02da20dc975128e25c472a83a912f20f241e685790dde397c4ae8e4110d621bc39d888710161fac2d085ab12362c5c4b48487083516ae2bc8e551c8225e472f886b110e1e9c4ae893f0b5623a419f814325c1106e20d85aba38223d44a983cb1e76112446386130cc9051e24381468b4316ac2cc85a70b4211cc7378903118e486c12888fc922b1a943538914a5c712cc7c052df879212cc7b94f6f87920f2c1e68f751ef2115c7b752c18b6e32342e79250a37b09c476d48e187960f34435939f0dd246f2468c5ab0b32169c2d083c9079a1a9435388e1162e2342476cb2511da0d244664e5f87920f3435286a71cbd259e2bd857912cd4aee1a8946a801b01ec00652b9818203823e0c6410f814ac615288c6990b18f4642526f8ec625f292bc4bd094e44028fec51123f7214c1e851e5874e0eb47348902a37b25c47aac1c31249390631e863f12a611cc481493fa37a25a427b8e411eaa24fa720c4f71c8223a42858978a38323d42b48946a37b257427e88e8a1173fb484582711dc546be3b183ba908b027c422519983ba1d6a3acc0390b8a1d623e2c2771db51d663ac87c4912f170433b89770fe6225ca0251698d6a0c8a8a6c40108ae34cc8ee8baaa24350fc1e75109a93a10042069120a1a342ec17191089eab0f2420a4ba18a422e827a9cf91096a454279dcd49004a15a405988949a93158c6a44e6f87920f2ca88490f89ee56ea483c3c9079638b2058c1ed121e258405889069cd3494c14f89369ccf145464784f48ccf1d9406184790c7a17ac3334e65879611344a34e63862a08ea72fc91b162e25a272cc617272d39564bc876512e939463b285eb117d392e8108fd505be3f9a6a4c3cb079a3522722c8f50ab22572720c6b327f111ce32983c90796036c2394e3fa29a12cc8ae4e3d82ea4cfa71cc3c9079618ec31e8473129938b6323846a9c2f0f241e68143028a24524abc0db235d1cde2e08736922b245458b89569c234d6c8f2485790ae5302707c5131a0538362ac8a9093a32aa41a989d09c1747ec0da4e07802600440cf81809c031d6c29f8cba8e471c8c38e875a9bfb11048d44df9a6ea12026fbcf67096a43f26facded064d37c616183649bdb176435f8c889bcb1c7c95a4de1a28613247bd4dd9812210fa6e9c5d90d6632226e6c5350e0536fe3238d4a8bff17fc300875a9b733e4479482e31ea936ae53589cd024628226c8c73d0d0d316e62d8f289b1f14cc2b74d8988de20ca3bdc6ad028a1dec96f4d79822e472230ec81f23ee187221ac0d50869359e80b86cd2035358ea13915e97231dcc5c840d3876a034c04881e89a7f024c2264d378bb21acc1fe4d3380660f4a698d0390d9640c2695c44527d5341e01b83d289330f241f6814b093133e688284bd222133ce2e085b7222133b633b82be893313c424c85ae8b0f3fa43658fec886b10d48d4425d806601e4052878b0f264684412825d0b0e0f4a26bc503028a1dec26b4ceb8ee2340c8bd83fc99cf191ca894ce38d661b8a66dc0d103a5001692b800489ab1afc26a4cd78a66548a665c3e709c11e5688987951dc520ce419927e998f024c307826a997719f42514cb78a66128a36ac0c30afa204440a87ab0f36072c0ad818501c113ee27d86d481c74ac40714cb3aa5a47a2656c26701aa4f62654c337261132862619408845b1fbc102867701fa1f1c3bc822d19fd32762d284a2992b10047734c918b024c02645c68305ad321623c954698ff0a448ff4c7b89d60ff242ec37105ad06ee01e8e5881d30a2c683885c81c7038c0dd80e898b7316c26384bb2035316e81084c12029310e3b181690aae211261ac0c324dd30be35c832706520b1c1b24c19a56e059c9ae4c178fba1f9a5f8ccc919a2351a3f1c2790fc6198a0e0c225038108de11b82350b3a4eba3cac2752115070637582510f2a07040e2836d2706) (ReplayFast.packedGroup 6 0x4db40cb84a51a1e240c8da89109a1f2114105820f04a2256c7de8f1b09623f0266fcb211a6a090c6864ca5841608346878d6b0486031248fc6b30a264dda481c903123d31ee106820f18f632861228c85847e3ac4138903498f708341078c0392ea2ff6138897da05625e6120908692eb3a941208ede92e7076c8cc4759895a1d624b8c5bd229925be0688dfc92d33d3c5f442cd8b5a0b32164c1770591259e2ec8c7a90bb044c42e49618b82328210cc5c504310b160a482c492bf111ca14464b8d5e354a21ac64b086925760008cde92a700047174951800238aa4a6c0011ab5251e0008dc69283000468f493f8002329249bc0011c6124be0008e049253000470f4925800238d2490c0011bd1246e0008e2481af005c13f884501ad01262bc8048922b00bcad8490fa2de2fa2423c609108d24361a8945692170d44a3142cd8d720b32484c1f1243d1fd619b87f48e5b114c2b2843e86672114199872d04a223ea396c38f12450efe2de861886670e54422827f054e0e3c1cb83950666242c4228923126a25441a092fd0fce1f94400880d077e0ee439692d0920f03448d4490384220834195833522d2244209cc015027124060008d8091ff00046d1418f8dd61d8c9cb818f25e123f637386e90dd6539247cc57b0af2259242fd55112690efeaa883be8fdb1fb442f48f580664eda479c27f23e923b6440928c91d3135428b48e18422083426a88df06ae558a46fc211041a13548b4956291a3090c1228fae90db1e741cc4845908a2404151886c919b1db498a4845928a211443648b19f9e3f8416e8f24908b166c2d48845116218c4480829f02c20e7c059856508a5230e1208fea917354f4955941c916321142b18901019e213400f8161053e0e6405981f902ea2332422c901053e24d448080cf109a1d2414f88b11172231c0598023108a230c2a88894919b009c00a8e32918f0844107936491872404458829f117225bc49186ef118625ecaa892f09187240442280b3004615a444a48b9926a228c479897303e22404067884d256e20543dc896f25de25ec00f890b243e256a458c0f31161228e4b788a311e522c630980230b522404422843f089922be00f8398914715544ad47c181e6113220ec41d0b5a009c91f88f1125e235449887c1126521b600e801500cd215e0fb8c84908b036c329884c87e70fcc45c47c1823e35ba38dc7611cb105860bf81608c9b193414e46898d121b8435a835c8e331c6c39687188f0f094431f92750cc50b26164838286db05b4377836d0e7709ec3ef88048e2b136c96344d3874e1d9c35293d709a51c4614582a88d1b282430b8a0c8b33469c1e9447398062a242ab8bfc88c31d3c3a086da879b1ac42ef43c99f06243c7a9435b8aaa156463241618422083c3808382808b01148bd40298a3a49e2012c2a506c5005e47483c902c21184012890d002e0d6c1ab8937123607d49528714802f25741e4890d11d20584230893f0052005c1e68b332b0204cc1c889370ed2268a1e5c5c107a90f2647483c905b200a400b81370e2225721e4c3c902c2195c474868d12a611cc15543c987921a3447443c987920f2c2cc468d85b200a400b813712ba04843468f6f08ae4b7a388c121079a4b8c7bc468d87960f347ba84b31eed0586346816112ea1c4495889368e230f2492993e10546246c48182250e211c56230893f26111c462308025127e0f241e6895301921fa43d587f7270e25a435984f511d204f40fa81628d1b037c92946898ee21b6a0b0c0250d120d6449b835707920f3458b88e903ea118449f868d10221eac0b08163028a385c09089088d1b11841dc468992ea494c3448461004a24fc1e582a3247a055c09e80f311d2251c0fa8163089a18b43d5926f26351a2601289370ccb1dcc35a86dc8b4f1ad49bb41478d5a051a230c46111d11666a88895288c3494c0798599054a11822ccc5a70796166473286330c621ca422545ab88ae3ff2294c76b0db911861a6893683870e9c0b4878682af1ad4193402582ae251c6a4897111d20094492895d12f224fc1c788f529ba055c0128925071224da0dbc693068a37520abc97d0a5225744bc868f0ebe055c2be81b7004a0f241e583cd124a479472f81c312e21c4488e88a911c211848964529879616ac2a8861312ba154c22485288b5725744bc868f0ebe055c2be8025127e0f2c1e6892523ca397c0e189710dd21c5445788a9113a2384a5e864112060d3c734452f84864172294c02507960f3449081c31281055e0db893f0a52450c4a983c907960f340ab85168a531cec4ae44678d1a1a24a1141b792ba06dc23385aa836f119c0148017079a14a429784ad036d14be0148017079a455426281331f1114a60148017079a130c25984c902663e12233c66512fa119c71e852f12f20f241e583cd128e47944b884490aa64b24309915512d214a44224467804a25e43478467125119964bc86650a5e24fc1e483cb079a1f048a8911f08ae145c422c15712a51f06422852f096a1f041e4845703623dca294c4590a5225f4000875f0e2222a472f886a908b00941e583cd10891f064b8848712a60f241e583cd02ae25a22d5c02507960f347aa856e8a5f00941e583cd0b561cec89884ad0a5e1f04422c565038624823e0c3cb0e7616ac1e69131095a14bc25a8f77035e)))) (q (q (ReplayFast.packedGroup 6 0x4841a184fd028a238c1dc43f38baa4cda0ddc3f3028d005e00b81ba8dfb005c37e4179802e05e20b7c01702dd23c600b946091df005c97248eb802e5492472c0171ac9238600b925e91bf005c9c748dd802e4dfa46cc0172645235600b928291a7005c93648cf802e484a465c0172405232600b92009147005c8c24639802e18e2015c017005516be00b85ae90bf51ac97687188f971f2c5b3469388824f022d4cd291d41168e34085350949166e01988a107a9157e13880a0883b005447d441baabe344a199c5eb121908062068d32834334cc01992a882d73d9c1208f1e82c33a247d782751f35009e1288fb4803b03f400e4015908a06841288333002a0e3449140158342009c138801502d6211413f83c1054e0aa44a2839f02c20834451856f1e1e0904757416b908a09fc1e08d4c804f00541e080270666068442f82fd06562114128825302d6238449a89190772089440887d5048d05ae16c88450422082c10690171f523f4c794901b044e03f42da801d8cee05aa00ac333108a06841288027003a005403380f318f608041c28922840308042d18935066a2462100c845041608347f282011f3d0cce00e80150666106c03380f318f50cce422827f07820ccc153441b908a0684128841b0b46107446783471209107619d832f1195106e10580271fca1b8446f88ea83430074105820f002a019c07981a1066631ec4898fb48667211413f83c10b360aa419983648343009c42282110416083410781a11f363f0c7d98fbf122608947da82fd1e3633d47e341a1804e005400e806705b201b41ff80f3108a083c10b8c7b05fa106c11282410342429a20dc211041a083c81a9031207234c47999029098219dc8df4201844a06864708918804f1a4c422827f0416083c0d083c105520a9c4a2859b05fa106c0798201073e1c143b6801f0cda1ca4013851f083a16a446482411e363a2c7e381890abd2326108820d041e40e47518f33113e40a22d4c211041e3d1c83b8ec3113e42c220ec20b041a083c855903304823f02013c5ad004e1294652895a8403211413f83c1054e0aa400a801d00da104c9f080f3128a166c01380230b520d9c1c6816111f2080420e8613087e113446c459b802e211413f83c1055216b4108859b041a327c1b2839907461ad4507832903c61b92320c01f1199106e0d083c10836211413f8d4c88372114128827f03420f0415382a9128a1a4c20d827304e2107449f8923071a0584100441b83421a4c20d441d91a6232446a838d02c207c447788e50aae4bba20dc84504a209fc1e082a705522514105894112460e340b08201119223bc47288d503e2155c621827525dd0806422827f07820a9c1548015003a01b420993e1128a0cac27b83ad0422083410086c106c6106c09e81450652253c4b6893112ca1a843208763273646ba20dc845075a237448886a5127624cc478892d11fa1d7c0b481ed0835080619584f7040224442b7841c922307d4ad948dd92da51e44984201828605144b58357122d06863498845042200741058201041a083c00a806701e601b463d83ff0826237442285ad004e244c12885a31222058425281a112312446488833b11a5168e422827f042208342d1820f22d20c84a6581d70e8e0e0c493835311a5244e105820d041e356a46ecfc91f6a3e7c7478fe904a6089c2db908b1a6619dc92841a1908a0844105820d041e08947cf8fad1f363e747d08fa7065e094c12885b70b9e0682349c8450422009c00e820b041a083c00a84d51a06327c671806701e601b463d85132626237411288cf120a24744898b250d26422a46ec20b041a3e7c9a08b2511b9338e681820d0422135400e801500ce03cc63d8d6f078a338c475c8450416083448c82251f3e2c944754d6f802a0074106820b00ce03cc63d806d1a06084426a884504fe009c10782a9128a247c09888a71e3e3f947e48f9f1fd2089467a908a9a07083410884d5108a09fc00e820b002a35bc681806701e601b463d8da30552247c6c04da39ade340c6d148eb867a23aa6d1c3910422009c10580152b4935be106821109aa009c00e820b002a35bc03380f300da31ec2898da3072256926d1c845041608346c0c8a71f3e089448c4d6f841a084426a884504fe0f0415483631c1e46c26adcf9b04863f0a681c20d04221354422827f0782340c1544d49907a1202681cd0306c525161998211041a352426a8517004e16b410682111a92135491f8333128a558c05988fb108a082c10782a51102356c80d90171f523efc7e9900d1fca16d4113825304a20d9416c81a09ab72114106820f18f60d941c5892304a240c412090a69a932514059833311f62114105820d054a0d8c453891918f646d2396c72d0899347e74f82411d653296105820d12f73cac79c433381e60a9419949038a962252199cca511f6005448181f9004e0ccc0da82fd026d231e01983d08667154442f83330ee2347c46386e70e9219b4309893525e225ea68fc33311f6007400a806d120607e44228027041a0e6c1ab8e0f02a6246411280ef1a1f2c846b581e8994b23ec00e801500da16b4013820d032e05cc0cf81751c1e1294652895b1bde090479c4ca59a1e248a481c015003a01b40fc88450b5a0844013820b041a0a948b480f301de31ec48f8153194a337c0f4819f02ea) (q (ReplayFast.packedGroup 6 0x4d7c010849f006a130c2568e48806b15fc62580350e861d2c2a880c70e56175431680b5286e160c6958a970afe4d7c2c08169186231146278af90c7a03944b589b327fa295417c836b03da0514092821516ba0e4c5ea92b70ed20d3422f8ff6824b2ec466440e59b06329c13893fd1a41031e01a80c701ca314a063c57f06b6031c2a98aa4818f15fc1ad8a9e816b02d4092857f0b0605b42aa8c39036e115c25680c6836f130c70e416d816a049401a85810afe06dc54e8a9f090e031c22b8e1d1c1250340b640c7898639240638e02836f160c54a4125824a3884a068e3702db131c3c84125895e38da05ac035016a2a5c2bf85831862312c292812508ae097a092c0c50c26039462985d50c5a313c57c857f189614940928b5d0a4e14842c18c3104be11e44d9836b036e2f540f8816c836f19842f382230b0630c431e8581188a15dc11081b710de06e41dfc85109b10dae1d383ad05832f5414f8b2e84bf160c61885d501ca314c3168c4f0c7a184c96d8bd50712097c1d48bac84bf08842c18c310c7a184c3a185770ea24c143b2939d18a108862c08c450e861d4435286ad18a23c845c541b78b0630c431e8581188a078c2bb87510afe116c330920d17160ca4193940b277633443ec416d8b0630c431e8581188a15dc1d392b72a8e205422d81cb028a2952092c583186218f43aa81e707260e345ea8bad03e2049496d8c1926ce2cbc22b824f19a502d601a80e518a6175431686130eaa079c2c085770afe160c63b80b515f20e4c1c68a971862312c6228c4f17aa2eb40b4863d256e07c43b486ef18324d9c40a880d024a093c405886b165e14c42688cd281cb00d454b857f08c902d601a8e1d16ba02d46518a97031204d466e40b58442346c17682e319ba45ac6d04035806a319c5ae80e502da387467485d50aa207740ea85e1036a02d417682eb1a36097c6e0416d98ce0394674855103ba07542f081b51972060c2c194371a5619642d2924702da06dc07f8d8704e6391a0b6c0350baa15440ee81d50bc206d405a86590b2a46242c18d2b18ce35046a3870f02d906de01b85c5290220943d2812905da1e341398e7482db039467480350baa15440ee81d50bc206d40598097030615fc2c189b31862312c6298561071e0e544328bad17aa21fc377816d186a0dac68d8d410cb217cc1df40e581ca319c20b8ce9006a15440ee81d50bc206d43a587430afe2d746258521036e334472492fb0a560b020dbc5810afe12749a78bf081cb00d465c857f1a0603942a9821516c503966748d03006a17542a881dd03aa17840da80b3012e32e407281b7042a2da20dbc395042a2d12072c5d5036e34a43aa81f708b2030c61a92dd01ca1d9c3cc881307720b9c5b48d3116c911662bf858308b106de2bf85831a5207dc0db8459987230fc5ac838f05ce0b845d48e11077106de25d85d50eaa16042bf8c3508b2315c6328b6318c206dc3168d1318c5116622c8457097612c42ea87550b0215dc292821516d22d8449984d31a6318b46898b669a5308544cb436b93662d7462982e705c20e3c1ca8bad17aa0dac0fb935b0771340e01a8cb9042a2d7267fc0c30c7a185c8f94ce98bc21e423cfc5c12522520201ac5e10f2200dc674803518ce060c16c87430b021d448e788250f4a04a428b879f05de1b72674c0350b0233a48e18821006e145463383ff07a133a66748c6705b2060c01b812899d316042bf80f901fe127c7244c678bc213143c84035806a1d0c3a886da8f3f16042bf80f9093e319a36fc66f0cea19dc9238da6806b1b7c17782fb07220b642f081830b022cfc72d8ce91a5a36a4263803501fa04a43cf87ef06c60c1467f46df8bc21d0c2c087510dbe2cfc72d8ce9098e03146f18c508bc319742f04cdf8022008409b45e19a0615fc62581ad197250342f0855119bd340ea0681ad023602a465584af198532e66818af91972154c2ea85510eaa07540ee8583036a025c059899115e62c241ca8ad3186a23345824d03823606b4a068d03015232aa681c5810afe2bfc581848715f1338e23c8c308bc3178467194371c86350413a8d0499c70b0413b8ce28bc332f46438cab04e614842f04ce39a3614846934bf1a81a50ac5f84cdf83aa07740da8c97023602a22eac5d50afe22e666f8c208bab22e46718bc90baa0e5c5a945d5949207d42c08c1b0baa3042671c57f18420e5466fcc290aa63042669c29d0446179a668ce4905da349a652cc7b19f633241718cd298f733446da82e11a8d310e2d285970c652cb634385ae941f16d42dc8d4691732a446d78c10909f0d3c2f588b8905335ec66f47338cd620a2291cf1704e242ca267c6250c5616ba22fc57b10222054406884f1016072c22d845f099e1ccc29184d8899f15ec43584cf0a6125b6313862f11e125ae23c8c4e92cb0e44154495b80764c7a4a7c2a5114d25165e6927880e3069c038493b81fe12d424849358b82130c387943f245524ce23c8b6492633a3c77182e31d8d24b61768f4c911f1bd444749279f6609d47ec492384ea409a48ec503292d24661289555270923f62b2817511f9245e57c89e509fa2bfa057c565015e10b4225491380be3d5a0c9c5570325243646c81b4920b05bc0da48fd83f2497247dc0d9005523e65e6846f297520b641683e291c71704596869a8bab) (ReplayFast.packedGroup 6 0x160600387a88aff001c4154577800e2caa2a3c007297114c60038d728a57001ca804527800e19f2292c00722d9148600394ea89b3001c37244cd800e1a0a243c0071705119e003936288bf001c9b6445b800e4dc220fc00711b110660038abc87c7001c907429b800e0a6a0cac007032907a600388b683cf001c92241e3800e235a0eec007119d06de00391e282db001c8dd4127800e46ca07fc0070eb5031600381e881531d7ca52406b83e251c44844035800e19f4537402f88de4c62004c031005e3c7a003c0070152001c004803519025034a098cc2806b116c00381e3006a01ac2c0857f018a1e4420c85b7035e15b422394b30216049c68d81e71a82342407f867b184614542438d14824f0314120852081ff001c0f384a71a59002600480ff007600d403580f303ba20ba07fc0070f2100260038c81001219746434009800e002441c8cbc801300e42e2803500d6001c640940d195606dc2bf8613245635744108273110a324c0d89437198611344139578800f00dc01a806b018a16dc8d588251042207c3d2888523ee001c20b94371012116c093824302da132400484cd01fd05b62db816d03c5049e003845b006a01ac404841703c600dc06291ab103e47dc2db812702db39d4661878d02d3197c8f34127818a31c42f3800708b600d40358809286e00dc8d5881f23ee16dc093800909b203fe07f85eb0d96395c6c591e7195d049e01b80c52356208444286cd1aaa19d407f400989ee00249f780ff806a01ac003880903c600dc06291ab103a1df42db85850a8e06dc2f888e30cbe19dc0b44009800e105c01b80c52356208444288250f4a206c42185b70a8e06dc07f8675239a123cabc958d127607b496281450f5d001e2a380c50b6e16140f18037235620743be8009000e386432f85f10d82301c70e4007801200dc06291ab103e47dc40e877d0b6e16142a3841f000e17c409385e7040a09046a0816d0c32119c6a341278012107c00387550e86049c0f1400783c600dc06291ab1036468c2c28547036e197c2f58d410482179c63884571cea0f8c47180070b1e1cd220fc00903c600dc06291ab103646948d185850a8e06dc22f865f0bd614946e7845718e20f8c73a800711c6163c20f45258e861d446ff8c232882164c8f786db089a309a22fc0090eaa1d0c336845f0a4a47bc9024525818a179c10285470b6e161401b91ab103a1df42f8881f23ee164ca208dff1c0617dc233861888bf1d543a181e30012049e3368037018a46ac40d91a30a8e160c6e784571ad6302c3c7844c8013117c9fe800903c600dc06291ab1036468c2a385251b9e34546118d2d1a8e00dc06291ab104222140db81271aa114960f18037018a46ac40e883d0a8e06dc2f384571a8e049ca9985eb08f900260f18037018a46ac40e883d104a1f4440d91a30b0a151c0db824110b6179c6b58c7108ae0f8c00481290f1e325c04f847e88bf03149fe8d1b0482184c22f80c518e235ac01b91ab10361fbc0db8d5d0a42325c1388d7d0c0a2e1c4558da106ce505a290c78f1ad5117e01a806b0afe160c73a86931c39078e0f18c4d08bd078e0f18e2688bf078c22f8e2689b312cc2db8c8d104a20843d288850999117e0db924b0d821364710940d285638dc22f8ce089b338dc92586c1036e12cc33a9533237e106401c8d20899b132401b81b7006a01ac2bf91cd246655e20f1c1e309b2133471081e309b2100c0db940d285638dc6d28ce10cee0754281953283c737ac0f180c50bce51042c98ca7048247bc69041e3818a179c2db840f006602a40f183d51042221412182410a4251042c98dc91a4208741788e37279a3692290c0c50bce090468a80c50bce103c2db803303c60f541218dbb1042221405484f7036e1d0c3a886db1c061b2c9e68b6705e2367a26cc58103c63112269cc5908ea30da268d3ad18f112ee01d80f30923471c05c44878bee115c3aa87430b060ffc062866d0b0a197c4aa87c3105a20d4003841e890b1e8401893ac88bf1b7ca99445b806a01ac2bf85830cf1079e693940d1991078e25f84bd19f6129ca068e4883bb006466041d58b82116a0dbc1b728be07520dbc2d9006a01ac94f81b703c6079c6a38cc903ba1b040628a0f1a42161407f84b718e6049c2038c8d1036208440e8843110a1df48e284910d2e17c426887610dd200d42bb865b0cbe524a0eed24b03b9079e65281d505b203141208ccd1ad5078e0ee81e71846078a0f3c1dd184634520f1ccd905da380a0eec2d9006a01ac94f87910e861d4436d8c7b03aa0b640ee91711ad507763a187510db603141208d471a5a1b2c0ee8cd11a8e12dc3c48d2c83bb1214a0681b683ab1d443a186dd08be16040f381e303aa077459f85171ba1117e22f82d91ded117e16c803500d64a7c22f446584ea1ef222fc45f1a8e0bac664445f85ce0ba467d445b85ca417a22cd1cf10361fbc07e8677280617048e780e510420cfc9f3436b82b24982198c33116e9097e1a38341145508861ca82b0800b00dc00241b981fe04a601b8129244e0f420dbc57f0b0232949dd8cd119c9049e33a8677024e349a0b6c5f70bf2346ca1b8d0482d316042bf8db12776391a093d42b1a1104962db803707ad03968e78037024d031e1a793ec816b25ac6184035818e15443a587430b0215fc2c1872b016a))) (q (ReplayFast.packedGroup 6 0x1b4a2483e306ea099a711c6bf02a20c9c17884d49b43420c88382751db5367e6cf83b31b160dd46d043818766054435f80c5070203fa710ca0b1a5a52ec26a4d9f876609a42c2860d1b3d252ead38e2104ea252a710ce8f04e63ada3e2d1070f8a3f9270fc2f529953876118802a9c371c7c30086369c331dc438f862918ae372270bc6b302a5283e0a8845e921b283c48682e91f0138460f9898c9c13382416f82eb1ea138267c082dd2199381617c86c29c07328c1924dff8076471c6ff4e01811e50c26ffc8691b51371e1b782d10b4a3562072c4c901c9345627380fe8dff0e8c6e3839e87df0fbc24c8b84862334546848311070513661d8838d09b11bee1c186fb0dfd37f61e48a549bd712fc7ca4de985860e7a467c8cf01fd35e66bc91e89a130ec407f81b7836e3422424ce6b10924ea26dac7471b69378e2008ff098cf319c2c240cba6ae31c49de80cb01893756361807c9b9323c436d43fb80ae1db41fd80fe8a7b0de429e8e069b8f0bbc1c1404b9236431c40591171df2388c8a1804b1ef5370630180949b773d7c87790f7239e49cc3c64847a77a211c62b4db9a50a1b7435a823c9b1718346c54db58c22328a6d8c70128b517fe2ff87029b5f379ca4284011fe510ae2268453085615ba6d5c0210a2602bc24f88e09b5300eca1d86829b4f259c27284149b4b18bc3138ca2908f4d5c4238c878032321a6d1cc712942362c6d0c0c51b3f0c5c07f43fb87e60fec35b88d49b1f47a49634d8b86ee09a26c3c527247d360e1c1839e9b0310a48d44ca5968a1a445ef44d987460e64652862319461362415c82b08d203126becf090d9a3c326bdc8fd0e051bbe3b986ee9ae7164ca654d6f83f206d2661c721198515362a6849c9ad7188c3b68d658c521c7c6b1cca301fd356e3a38373064935561cd82cb26d135461ab86dc915f22bc1cf4d4d9fda3f241728f1e9a930c9c19482ef06c9324e1c58c929a8f1ad41ab85289a831dac2904d318c9209fc42283b50ee223c407f4d2d89ee542a695c1e7047534a607f81e7194608ea693c1ff06c60c4c0624743898a1d0a690c74309924992198cb45066228ba68dc7470db534563008d098df616ba648cc910d7616ba682ca07067e2cf2435cdb910d652b480d4d039b32103463a4cfb967e03aa647cc8f0c7a0f22674c55317b51bfe37f85ae99cb0ed41f9920699c34de46b14cdd88b23b3266cc5332869334e2b184528233046431c8b3e99a312d42648f04999b116c91f4cc99d0e12cc7404cc38e4e03fa660cedb0d963b7a65ec1ab03fd32ee1ba819b073d32e62ba8d8f089932ae6558caf898a13248864caba36e329e2618f64994b0e641d1872511ce1e72651c6bd0d7216ba64bc1970bc1182e30580fe992716546ac4c8b818a32440a94c2398463b7a643c02102a5320600b891298f7139428d4c7789ca03fa639c27f108a0ed4136863918cd31c61ba808f1c75319e1ba80c494d729ac6d58a5498c71c7c39280fe98af1b5c36c80fe989b24cc0624c39803e531a415c05f105530de04580dc986b21f40624c23881a3b5a60cd08d2139302e843840d2101301e3b88bf191e21b725f1c7470a512d562648677258104a673d8ec71db203f45aa8128837339ec76c8b3303712ec62e38d38970f0c14a014b838bb6398a5b0c1dd0c612d661118b21099a0c6c2ff85ae965705dc0624abd8e8e1cf436e4a6f89b247542b54a0f921a3c9241fd2431d2d11fe41f848087a312e423f937507a1262e0a980c49313207422b8d4883bb23c40ee459989c60fda295c5991b9d02e629580b8930b05bc062498381ea03b40624981930a26244c181231301262608f8121131126164c28995023a262a4fcc9f927b925fe0fc8173036925ae37e88d892b70e8ca32830292ab18e427a493b82f2152a499c10f02a5244e9df8302921b0b9c175900a8927163c2f984930a3e10fa484c6052919121613b848491cf133416948e388ea2a5246fcb4d16b211d45b248399072237c77582712121237e13982771d712366305843e8a87150c4b948d78a8a10fa467c6fd006922de03d8484815b237c01584a5015a22ae0bc842d012921fe0bd802a90d736e417682e121a5219e43382e705b63d42433cf5f05c242e242dce8f1fce062478f48399d223fd413a8fb6906b3f0474d8275203d20be0bd8177005520b6181837305ad20ae2759316904f024421e480ba2325272404c63f2a811f660fc845e8f7f138493b47bda4b6181422640a98ab202a238cc68f0ab21c623d7c5c529011ea606b829c8f230a2c663471780ba016406241d58802012e2e080330cee03f426491cf03aa0b943a8881b104207b48df81850fde2214a0182bf0d3a050c375875f0e2e538c449869500961efa3c6c67512750656029806300a206523c4c0f701891d6e1bd80c48eab0b94a0147518992219c91383ca8e9700f40b647438e8612b42618f888e8755347ca473381b64762391c08f01891bbe35a8f208dcb1b9456d46e985da436a372d45d17d51b8e21d84390c16152a36fc6b30a261b8a003c00712251a4e003931e8d07001c4ad43f3800e0fca33ec007121919e600387328cbb001c4bf40d3800e034a2ffc0070bfd19660038e008c7b001c65d45e7800e1c8a2f0c00711cd175600393248b0b001c5f14583800e322a0f2c00703c9) (q (ReplayFast.packedGroup 6 0x3bdc73a80ef01ee4f84152865701be38c43608ef70e0a3dc43ab90471cfe36646c985cf0be221e443b882323ee34cc30c85f91d15366677b90470d821d5c663844d0b0252345a985a98b52366469985cf07b939fe13982771d2e39fc6638ec304823a8a73fceb91cfe09047544e318eae007c77b8e751ee20d947184e5f967e3afa718c217170f38bc663894b114e355c59f8b869c5f11345128e311c5d0bc672f8e9d05e209d46638fc29ceb0ffc6d7827304ee512c73a41c381e6070a764c31306c5360e17a8d82803b0d9c00e4eb385ee04da67ac2fd05de3acc76482711e2e3a1467a8ece9d9341e48598cf51e913ace797902719ea3f6272dc7710e7e0a9400a8e431ca7394c72d4e39905e0e7a49cce531271070e15182a527c21cfc3a2876d0ee2195c0e18cdd901633745b585930b624b4c7498cc71d5e38e434acef728be1a520eac89f03a91a56770904b211200cc699804f05ea0c0440d8695218203f47b44e9381be11345128e351c73517c8704e35a8be378e87a90eb08fe412a66ec937186a037c82390231d3e402469d8ff5006634cc2e78825103a1e4c3be883d0be2120422b8fff198e3f1403c80a303060e8c1cf8cdd1fd60bf41778f2f204e3f640c481d499bb0cac45386d114fa2e1a0e1c65705460a949f087450ee21cfc4058c3501be070c2318b6b0b264b4c345c68b198e378c66e8eaf28be3b4a66ec275205a517c121907c8d173bdc2268a250d160bec769468b96d6164c96985b11dee0b64a2f82f50602438c81f90d9216a3d6c0198d330bee01ec71c4463a08e38d46f98e908387195c15182a527c21d143b687710e7e202c61a81c308c6331c749868b1dee2dac2c98cdd1d5e2d56a2f82f506023adc7718ec71cf6081c2fc8b549d5f3bdc1958e839c3e229a66ec2d91e2a517c17a83011dbe3a0c2648cdc8d173a4c1518cc70ee20a9474e8e8b040e17e43458e8f06ca3a6e75082fd05de39dc5aa8e8c8d173a4c1518cc71d1617e474e85cf208e195c74d85f110e621e443b82ff104647dc1e786190d163a8274dc6cd1d413a4e1518657054a1cfc3a2876d0ee2070c06f8e9316d616c46f94e938cae0a8c152873f0e8a1db43b881c301be411c6f94b878a2e3afa231c73f01be113423185b30ae23bdc5b5859325a62e1c73f8a2505f63b5273fd19d08fe3b325c3c0df1be515c606f85711d26467474d45718066485c4b8881b0fde2894718836505fa0bbc1b182d920023c8c5c38fcc88c70bc45b5859325a6118c758847f1de5118e4b88ef728be0bd4a658a9321d10bc674e89711ff9070e72f81c3198e3af477b8b6b28be0bd42c994cb114e39220e1c5b301de03dc06f844d08423bdc5b585930b2a4b4c0e18eef1e023aac2fb820504863b5c8c982f11cfe2d5476541c3889a09d40e1902f28be090c72441c381be09ac039808f018a04f45128463006616cc1e98a8f1036209440f91a50f2647dc05181832866070a231d45f21c9070e2fb8bab29de186423181c31791108674a8ff900660f4c2fb807b1036209440f91a50f2647dc21080a30c32147c0c185570ae2401272fcefd200e09d477b8b6b213a164c663945f05ea1134a658a9321e530d610b85c501be03dc0778e25186a3bac6f9c4831a6530d671285c50426037c4c48c351be609141208ee11d5e3aca6f9c213198e09c4122824112963abc81b4c3581be084c2e28e251312113461a8e5f1de930d61388be900c6019451282411be6425c82a90eb25a608d41898c34931342bc7898cc71a66262489b4e2584263af48a48245048238bc712905a842f09dc139821301ee03bc10b8cc71d860914120894b1d463abe9698055046a0c4c2ce80c5012210ec73ec43f0a76114a10bc0f701de3a5c13b827301be113473e82171d5e3aea73ec27701be00e49ea8df910361fbc5128ed306c60d9410a83051dda0bf41778e7d28063b2210bc27701be3ae45f4806300ca289410b82411d9a4b4c11a887d018a0c4c74d8ed49d9b3a6c7544eb99de63abe01c8e9b88ae37e274bc27704263af477e8245048238bc7558e25a5a6015411a859d06263804062480b90163892740d11b080a4522712cdaf192b2dac2c992d31929378e7748275211d325601f83ff28be24e445390629017084c4058ebd1072101c857827304ee39d2405ccc7089a03dc64a946d04e251bc7128de3101532561098c9504e609dc7128e759d7a20e42038ec29c4b0ffca248e250a362894135800f20c616748ff8e6faada0d926fccdf9242d349622b84811a4a4f4a734c8a306c5399617788e8977f398c2b7447f9b9e115c23f45fd86a60d345df407f8bfa01fa731c3a3073e0bbc6d841bf8b7a130c38781be80ff01fc22b93ff1b9d397e22b8df927a9396ea2488a31a9139662b792a29caf08945bc4e359fde09dc7724de3881610048914c959c6a378c13b840b1929378e2058de29c6b38d4a1c827708063b9272ac0fd0ea202740d04e49a1023b5c13a90f49c8f49e459f4e45876616bc65184cd2995390e1528e41929e0d8c4a54e3d8d7e145a71cc22d10351cd622b807b0e6938de22b8bab1a4a120271ad003228209dc77c4e33aa7e28ba718ce8f1fba3f7c4b88fea9c5f3f8476b827721e938ae5de89111475389e13b90169b273a7413a8fc29a6b34d41388d928b33001c2cc80c49c4b) (ReplayFast.packedGroup 6 0x1d5a1fdc3b30cd619a43118d64804b0074151944926ae2e9c07b866b0cd20a941b183fb004a00749fb941919b6180c21e86370b2e202c16b885d076220ac8ea480b860636c41cd43fb929e0a941b1801d054651249ab91b101e619a438f8be920c6302c1fd8c9904e234323fac01d23622e9c07b866b0cd20a94036805700a64f8401283b31ca630bc1f186bd0d7e235427f87579c42146c8848be717da28d45dc8145121513fe35f83b3289e0dc417b839f02ea323c60684ff17c9009615282a306c6253c8318b2316f22fb451a802517711d163248f708d2b23ac015845b11c11a2e2b7889482570ec406240078386001c37f8ce70255070e3a287570cd9007607981c3003a1dc48bd866d05ff015c6df8e0f2a25007615282ff003a16a617d8364803b0bfc00e81290546070c5e682a50cae16a445383230bef0bd477b45a9a0963b8487a910f081a16dc2e88d33103a1df402b85f12a064de4209910685ff00740e182a50b520d8c1b283050bee0bfc8578cf51d7e104c28d42ff8546331c2fb801d03862f3417f8413089a4f4483245f7854a16a41b281290546070c5e6956c8b53007415181c3179a16a485788d1129516a6151801d054a331c2268a251fd6443c15181c3179a090482541298e7e35b208cc00f003247b410f4025844a1fd200ec01d0416070c07b80ef00ae2dac01f85930b2a04a467383fd0cda336c3a2876d004a03140b781790b5100960e180570252339c336873f003a2dac2c9803f278a104c675802501de03dc151811928be387c77b411983ae070c673866d0e8a082c1528363129e321c49981530bc236842438118825300745b585930386015c105803f278a104c67583ff004a48942d88ef701de03dc1518bcd054a037c7118363129e1e546d084bd079e20943c985f70cda1d3c3ab801f02520314278816f08b621fc45745f784161cfc3a2876d02520314278816f08b621fc1cf41298416075c274863900e60b6417a83011b06060c0948033014516a60488e58804b2dac2ca85931dee070c02b80ef01ee0a8c5e682a5198e4a1c1358cdb089a0ec4047941907fa03142098e231c1e13a401288a701d6495c608401d803a191c3a0874f0546070c5e682a50cae037c07b80ef1b7e015c1ff84132a2616a436d8e4302a217da2d4c757198e53ec226808f018a05442308a9306c616a22fbc2a303862f341528d491c810bc62ce83fc803b007433687710e7e0a8c0e18bcd054a0bc42098e431d7e35240a88b3e8ae30e7c1d182c307050bc600e8ebd05e219b40e1865701be15c49dc84551bf200b472d45718ee20a8c0e18bcd054a15c44a58d57114d15c63b8873f0546070c5e682a51cdd00760e180f705e219b43b887450e7e0a8c5e682a50cae037c66382ff19b6104c823844d144a15c42d4868b06ca0b646638057179a55b417782fd07fa4f447e9859d0b96406c7948ffb04d217dc00e468b86ca09dc1208ead2ada4f422d4d047091621dc6f98e8e8ae315c41b185a927a2054423185848b53389c7844571aab23b7a231c3271be20ca2178c3ff05e20bfe0e182a3198e336ca0c859d28950bc675e840d0ae1070e07981c2842f4524120905a8387085c15181c30cda3dc43ab874f27c20a9432b82f1224a3bac88d90510066174420685b707a62074120877d1fea17c477b86c108c50bc610b82a3038619b47b886450c861d3c152865705fe2dac2d882f10b521a5419586dd1d5d16a62008e8085e33dc406f8cc705e23a4c71a832b2a750bfe10b82a3038619b47b88657208e0bfc75e90af0b9e101c2d486c10be221e44118d331a3d16a617f8217215e0a8c0e1866d0eae1d3c9f082a50cae33747b8801f06ca16a44a54619848a3a7a2d4c245170d0bfe823821701de03dc0e1866d0c861d5c151865701be331c17882ff1312173c2d486c10be221e441188410902115c9ea8ffe8b53037c32b82a3038619b43ab8643042e0bc4663844d1ee21d3c9f082a5144a378c1b28463803e337217fce2520110bc61ff944a842f0bc415181c30cda3dc432286430e9e0a9410b861905fe1a2a10bc2f10546070c3368f710c86195c73a9047042e1b042318e911fe63e84244c5d116a9118e13b8ee904823a9a10bc2a3038619b417886431cea4f8415286570eae037c10b846285ff325473a42f185e21b0415181c30cda3dc43218657101616a430c90470ae2173c2f8887310f2468c4118d3327aa485c1e78e891d1600dc8cb82ff1cee132c244866f107d16a615181c30cda190c178880b0d8203bc07b87570e9e195c66394fb089a0044010808f17d2031420a8513190e354477b8137208e52345a982150b512d562f893271a65202e73a8619a8be54ea2b8cd93084309cc13b8ec285e30a8c15281c30cda1864322865705e2517c5b585b10eae1d3c40580df084215c477b8e49186a09d45aa8ede986b37cc75b45719d063bda210cef7198e4a1c2268a2506020e2c2ba8cab18210bc632b82a3054a4f840e1866d0eae18643a7880b186a3dc482382f11b320d942108cc705de0bf42b8820704ea17e474d45719d163e6c7e38f1b1f6600cc102804f1ca9108606f844d0ae210826ccc2a3038619b432287490e9e0a947178cc71296229c20e94cb1c6235546cc4e31858e36662e488d290ef09dc4ba46198546070c3368643003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7417e82d90cf22c849fa807d0046166c2d1c5a3098a130c67b45a380660f5c41288210f4a1e4c44289150d3e33da2cdce29081a39722b9cc2118221554548449b9af60e7a24cc2f711f90fde35f815123d253142d78eff05960e6a1f7c42919b50f76adf91088047395c591401781de03dc00e866b0cd20a941518017041a01549d18bcd25a608d49f085930b3a176c0f383fb1c36008c0148065082a120c048959901890e062db83dd079d0b0e01b8e7681972c9424d8341069228ca014d449174e236446b841f11fa00968ea839e80470a8c00b92d30b2600749d1866b03ce386c1068055046a2f3407780f301ee19a4152802309060194014851905460a9400b93a301ee03bc00e866b25a6079c02a8235041a19a407985931c36008c241844b0a7a03147648013179a019401485a3007a362c32b80df1a5a4424012908321ce437469290f0804b0f242fe8a38802f03bc07980f7003a19ac33482a50546005c31686250c560fdc2208cc7004a0ecc20e8ca31a9219e40eb814d02a2032c2cf85df058601942098483085a488c1b9832306ca0bf459f838107de3f4c80d8e99202a227c79443ef848240c41388eac858735240a8814903ae04f41d99449242a146c505841f0cfa45fc1d1839f094a0b0c19183c906560e0462885ef2a3e2ef47fb8a388703429c7848271202d032e6518e451a120d941cf82fd1add009620e80f3003a005c1fb82a506c60a8c663894f088219ac33480df004a032c032841307022cfc946438187fe18ac312862d07da133c35b83ef1a120864039839f0306393c29384988197253c152836307ee0a8c66380f30a3a1aea012c94f002e00741fb84410546331c0798669054a4f84012806300ca10541c0802b0a2e2e1406584ce8703007400b83f7054a03cc22082a3198e253c9f08025082a145c1fb802100e6007415280f3002e11041518cc7129e0d8c831862d0cd619a406f80cb0702133c1cf86b70306393c10c86590933300c7478fe722e6166a012c3630c5a19ac3349449112a009428d80cb0702133c4d8839e804b51240128a0b18063f921fbc41d002e03cc225801d05460a94334866b01ee03bc0118cdb0c56189424c83b31946352433c81d7029a228c0a481510b46107c03283f70a3a34b41e4910917ed126600b80f3003a0a8c15286690cd603dc07780230c5a195c06f8363129e1d641ff806300ca00ac26c849908261e7431c851689330a943ac806300ca007400b862d054619a433580f701e603bc011802b09b2253c1b193570c56189420a8499167e15ca24cc14b09321d4c0624759854a0d8c4a7851d003a0a8c15286690cd603dc07980ef002e008c9ab86bb8a0a15ce84191bd1fc910ce20591de870318ac33586690196133c35b8d08804b18ac3168025001e032c26786b71a1213b4640839a81971aec2ef40258c7252a49d386b7099d008e00e862b0c4a18b400880190042008c21e93bd1c02362c06580ff1946322c64386bb099d005e012806500c603bc07b801d054a005c1d9841d07f6120c1c08091018a05443ac8517003a180c31b859700424fdc03182a5082a0ff49e8843301d612941b282fd1055120e1d983fb0056228c26c80c48703005c1d9802500ca018c07780f301ee00743358669054a0a8c32b802100460fec21e86051c02350c6c592f30702368c2d88597293e12943ac848b07fe037c2b98d6922e6120a2b9c3ff01be15cc0d88b330907120c1e74759854a289227fc23f20dd126e5b38353069e27f200bc025003a19a41528363129e005c24d86030c6e13fc68b8ccb27c2104c67d44ff81e603dc01280630276253c1528363003a005c24d86030c6e422c27f841301d612f460844ff893603cc07b8025129e0a941b1801d002e180c31b85b101de19ac33493e1082a4f040488759190e13fa3acc07307fe037c72788bb0eb2137c29c8701073e060c6b491730b36202e4ba8e8e8eb331dc45d449b81ee0094031813b003a005c9fb88c5129e0a941b1806501de03cc06f8cdb087a00ac26c849b07fa052c27fce4f018913660b78177073d126e1ff86570f3a043c083908b06062bda21ec09502de05ec1cf413b8546362c27f4017929e0a941b1802500ca018c07780f301ee007433480df0c461ca438f84ff002e332c66d93e108260fa426c843d002a23540158179093604ea26cc02101221d6200bc3630e52136420980171a2e4f04048802100464a043ac83ed092a23523acc15327a2374200bc71f0e52005440580950056005c4828759022e20ae1e48c10901719ac33481db12e60fcc46a86b707f9136639483ff0cd619a432b84d91a2e00540158017120a1d6408781130f3b03146878db71b8a11fc6de475986060e640bb879c802f005c093810b1b96375c6868dbd0eb2367226cc7290c520084011880b27820244940882b120a1364489839890570c1c1cb93129017008c010809503b605bc0bd83990b060be418147f5843244823abc145122113fe00e866b0cd20a8c90c93bd01964d5c07f8da7190d009600e91b1054a1fd401e802507f64fdc27f836505de135464493e10ead13fe00e91b10fea00f401283fb07662e9c07780f70cd619a4152880b09fe19e470d85050a3a220407544ff8766133418e84ff0189202e00e91b10fea00f401283fb27ee355c64493e1054a) (ReplayFast.packedGroup 6 0xbf45d380ef01ee0bfc1e68e63006a166a1e6c2fd071623f431e9223079232241ee8adc86f31dc42fe8007289203cc15282a306f211342298cc70d2a1594731437989ae1b5c3b885fd000e2e9c07780f7083a0a9415186690c561adc1d1839f06ae0ec468493a118ae0f341bc859907e2168a35bc4d7054a13dc00380ef01ee005428a86b708be0e2c0a88c9e8d6f0cac1cd83570d5b2b4c4f2813b157d135e2fe84d71cd91a56336917b2411135e3b8841d090718943158dc88047008c062442d8a7215aa188cb0913ca2c1c57c94e114e10bfe4a284d4822300542c54023827a06ea003c2a5000e0d9401187710cda005420e8007193e45ec152839b074605cc1d881f90656517c077806505fe03144518415027a0c3c27b85c91b560c42014c9df15d605141884007854a107401182fb05de03dc077806300ca00a41b183b301e6001c088844d11d20c4c42380c487df02440154111854a0d8c1d980ef01e603dc20e82a31cca4b4c189859d018a319c26c8111087a00aa188c9df12222b320ddc1bb15a5001e0118129054a005420e82fb05de03dc077806300ca00a41b180f305fa0cac151841507b22f3426a8d490912162c09e81d70292070c22683ef198e0ff4003859f1c161ab20e1c9df159a2bac57881f509ad00a63b883571c1e070c33685c90d2a238464388bb0aed008e152802307360e8c0b981f90cd619a420e82a301e603bc031806506ca117c64f8149061e120c6cf85211b6210f40148441026e35ba0ddc91113c900a633593c11a36104c9f0402385fa19ac334841d054a0a8c07b80f301de018c03285fd0c4a18ac216841300460d8c1d984831b3e328c21e8441012235bc062839f0626177c188402388264f8427b862b00ca018c07982fd0cd619a41958015083a0a94151851306ae1b5c9d085df1a120e7c0b78d6f11fa1544011802913c9008e5688ab9159e2aac0dd8022885b17f4315862500ca018c07780f301ee0bbc17e866b0cd20cac00a841d054a0a8c20a8dc9179a0d8c2418d9f09aa328c01083ef087a162c6a48b11085a04f42cf84a50d5b0f2441f8ace8bfb0054576459b87922be200ec5fd14560d3c51f4015802a4ff400e454783ae0254451452580662284463449b89420f22244c3b3114600ac06281130651051e20a8d370db504460bc882680fb1ad46a84015854a0052014c13b0051008e9c387fb0ff221443f5814701922f3a00bc5b70e1217c200ac023002e005400e86250c561074603401581e60052014ca170eae2e3a00ac01700460a8c00e862d0d82195c088944926ae005459093b127ea0bf403e8d350f3a17442068b54802b005c011801d0c5a005407b80ef022219a462b8771054646c436b862509124f840148c570dae13dc28a849b07460e6c5078c9e8937112ca08832b06ae16041cf849b033e167c29385470a4a04f44158b7503823ce41128b1e8b030e2c8ea856e8913005c62b801d00460a8c3168057251e01b45e684f70656145427184db018a0de429e839b06ae070479c9241048237ba0e0cbd5171620fc0a18a548277050c488411181de03dc00a801d004618b400b86c10cae0ffc03180650826144c20e811116424ef49d893f505fa04ea088c2a3003a19a462b8d8b0c5a04441d18c9f0baa24140b7848308820252088cc570dae13dc195877105460074315862d05fa0d5c11a85df0dfa3424467839f120a05bc2a880c5027a20ac5ba84f702223ce40ddc225162a2c740dd8b1a802b007400b80230c5618943b880151b9104466228c53175a2e2c59786ad0381008e079802307fe03bc07b801d0b36005c36086570f4a16040888b21277a4fd409dc07d091234d2088c01d002e1dc42cd88c50cd203dc07780230f4a1604032806302220e8c1cd8c9f120a1ad453741118046005c707801d0ee2166c9fb80f701de1e942c0832b05464b4c1ab813b0e8e386c36d86b709ee03142d1813d022220ac5b88b1929462f0a415c911107e3ce44f98225142d04ee011806301ee1e9400b835702760bbc707801d0b36231433480ef0b0201941518c570cf2105469b8cdb1056211e04884d9005520ae30980c50b461bfc1c181111ade0f242a8882a90832f5441fc91114a920ae5ea8bad165e314c128818e8b030bf49d885808f4b008c032806301de03dc00b8771123e1e9400b891f003a166ca0387710dba2af43a986b5027620ac18193989057217462647a58dba1d4c35a8c970e9b049c099402381de03dc00e859b002e1dc401187470e9a386c36e86db0d6e031409e84f706561d66524891117911ade1bc839f02ea4882011c01d002e1dc4151944926ae19a42cd85210d6e19e459093b10eb20bf403e8d350f3a1034011479d9afe09c468e4759802e1dc436e46b7802e1dc400e86690a420a8ca249357174e03bc07b859b27ee4b4ca0387530d66374c2d1885d27321adc17e86d707ba48fcab246bb87ba2fa235bc59b003a005c3b882a328924d5ca0386690a4203dc0778ba70ea61acc2d1885d27320c0c01e81970265168e1f1898a8b37007400b871f0b360ecc35a86788b3700743948629002e1c7c3118d310e0a1dc436080df0b36383c33480f7002a37245f8835d05fa211c70c82d927ea01f42d18d8d04e234ba2cdc01d0c52005c38f86231a621ca438287710d82037c8d88bf111e2)) (q (ReplayFast.packedGroup 6 0x77c1c5829d246e00bc178826c98430d941b182ef1a920e2c9c48129240e307671d92f898270d8c35f8e6e83cf001c153805706ca0d8c195829117060c4c145839703cd070e75f81c283cf015c00380670076104c0f38c0395da554c75f419f8356067c06241e7800e0a9c32486130cd6501c33c81e70dce03140f58bc9185230443b184c325e1124632f847e83531aac9a9849103521122248c03b09212fc635a84888337069c0cd80c497cf36245e64be58e9e36d25ebcd0516cd2f3e16a94d30a612cae595802a95870d4c19d8ac2979700dc94a4bbd821e00aa413c63909e2104c27a410f821e209a5dcc4e909be10525d7d1c908262c5a26cc3b31cd2122401580c51b4a13624b9cc2b1796292c4b98c1c97330cec5cc47438e8634825a1c06b25a50e761b8819f0739100e201886a95c72b8c2f58ae095a33d9c7f482e1217d0d065688c4e82570d0409547ad8a861eb2095ca01069a2d0a089c113021e04ac168498baace262a50dc32f14350d061a383411459182e303860a9753327421f4b8f91b248242904b8daa3a29825c3cf7109c12e16299849e93f317e44fc4b79a44216ba5bbcb6529da265a467c8cf162d2d06524812110ff2f2452489a30ed2309212fc25f10fe2d02327d3b91912193c4834b7386a2533a5b8c5211a552d563a789071a6d2d1624f83c8963f0d1c4ef4b1d868e295258dcd530c692b965728cc696330ecc6b14b15a47e0f22588c35306762e3222cc4c908b12c3e35a88dc8f7b16742ca85a50f79222e28b91e919ae2c5a42cc88b10b12c06524834d17912bde2c6838095cb4dac3104ad79bd20c0a568ca6109fa3162565cf8d09924582161c03305852aae4d48c0908f23092549c7470e7a1b6a544ccb908a529be663844c94db2b5458589e712e62c0252bc44d19b2114a519c4ad22a11fe63fc8b7306762952471ca8911c62a82515c76b1b9128562cb863094274ba480a4a0f88f22ea24fed2e9200526c6472847093172fb42f58bea8a7f14fc29a844a916707b408f8559116526262f58c26930b488c035497f982a17ac609496794ae31544b38bd692eb2f0c60a8a45181a25ce3b3890c92e30e2c2b2922092cf2434623494f802649324a2c5eb1359247600f8c6291b749ac46d491597220d5c344491383be30bc26748db8d5600f4033883f11b6511a0cac019032905a62d9816888b30b9422c490d86a22472419c833297523be200807e8f3b1cfc3ce48eb800e30e23a8c0370ea10ce63b3833888cb00cc23248e980724e02267c41d099d1fce02f89668c530bd41b785970b2a542413646238c52188c20e85ae80d7088c03540498fe6012236ac1f30da9238600382a68813170420448dda98a237246bd4b70ae1235620e85dd24fe20cc24a84ce91a711bc5e641a98352067434148d191a6177a467d1e9046652c2463c03b00ce006404b8dd51bfd231625c88c4885732e42ba8687085616ba063c0c716e60cf45ec48c5897a37aa461c90d272922be7af84c921ed229673e844c914321741814335a33e0cd244fc89f145e0d1c5a2489f86820d34503487f869a27fa43cce03041a0c82419c413106521de719834d06a62f7a439cc2718362f2448e8a4890db1a14a398b7690a332945f0483fa98a23ba415cc2126aa2e92198c4f72a910cb6198882b140e0cb450b482b866e0d0c59e4827822603123fdd0dd1db6441c878897121cd0cd6516833514251fe61a6833514291f669a38bae8ec71d8ca1788a48f5b116c31e47a5a91e27a4a678ad68f47324407f4403880637723cec20d0e8e328c0f14439812210e22ffc71723fd17f61b982ef0a61079e0ba81e68b330e8c3ec839a89f70e8c1cd9399061e117a152caf913ca141c56f412f83f203bc0318065130904b6096812f00550a8e3b38763161d079e0ed897302e617fa0bec6a50ece0eec3d184fa822301e4242401590da0e8a003c015054a079c35b817d000e0a8c0798ef7105217f42cc8111119a3dc43ce411181de03cc07b817d002a0a941d1839b08be05440a4811100464c4c4bf479d8c5a1db48bd88cd0916202c00a80df089a114c2b180330f3a48243d688248f3b33cc69983ff0a3a10ca384c8c3209505f60f38015054a1adc0be8015000e079ca5a851d21e210cc56f46ad806213420bec2a3000e16640be93fd16d60bd40948d7282fb019403180ef01ee16640f38007083a1ab4209817c8d6f1adc56b834d13d11ade1a7835313b505f61d9851723d21afc0a88b1711ba03140be95228d5b0a8c418841502222f34476469596662be2320c16f1c7116662cc81e7054a229c00a84f70d5916660f3800705464e8400a82a5114e529c0758b6b2519135e01e950e879b145437041e7800e1dc420e953b0cda17f4312862b17e101ae59081e6800f0f34003876d0656005420e82a509ae327c1fd8ab515da223c03544d7800e00543208aec80d72b4c5388b0300d62be21f8c6690c4638621e6c007072e327c00a841d07f61db433694cd15d90de60cd898286232b944ee8acb14da534456e42ff86222b4a003c379000e147415180f30bfa0f342268cc708a60a941bc836307660d94177800701de03dc195801505fe282c5df8023833e008a1e6c379000e1474152837906c60ecc2fe8625002a10743158ca30cf2001ca2482a326ae19ac334836505de) (q (ReplayFast.packedGroup 6 0x1d0c60844d181e603bc031806506c203dc062844d05fa134420e81790056116c608856d0e85134607b88bb01e603bc1b0844d05fa03dc608856d0aee1d0a248c1d706520a2c43e92d2891f3c2c784848f1de1028624280a0891f3b9c2488eac814300c405084d10b86459a1bbc76713450db62ce92490c990d86032806301ee03bc0798007004a0db4154827f108a04bc1b0828f091e0d941ae841518ae0c541bb839a891f001c154828f04fe211417e8397120a18d469c8971082a315cacd436186da001c154827f108a04bc032806301ee03bc079836106c60d942a382fd072e36b4482436186da018c0328007055209fc422816f025e03dc07780f3091e0d742ea8547120a0d846d6448f804a0db400382a904fe211409784150a2613dc09e80f701de0cac17e839706ae4ad4a6d924908b6121e4bd884086db019407b80ef000e0094154836d051e121c20a8c570e3e0ddc1cf448798e2031413f884506c639a418a8261073d0db600382a904fe21149b5806500c603dc07780f3082a0db41b1836505de2334241c27f108a0e7c3208383018a10c63a4831305390db600385130dae10c448e836d0c6910c61ae83a30732318c38f958504c90db61ab891d0c82398c0628c870d150c2679b8f7f04823c9213dc123024227220a3c2a725660ac204ec147182100be00382a8804b00bc01284131cda0ac401284131526118404e835d1a82015c0778065279209ec09783130906228a13dc413004a2a4c230809d06ba35041d14265a9920c3c1b880c4813b104c012802f1cda0ac401283572302104c5498461005e17247368057065603cc07780f700ca0aa414e884d05fa0bbc13d8641018a027427486390d660fb41328b2c813b104c230884d00ae01942e4829d04f6190416c809d0b460e2c22d923707921134608427b9aa6192c358925b16a90276a19805708260194230829d109a2a4c2e48e6d208e1b041ec83ff0c820e7c13d85a3090e0d9c13180f9079223c404e8c4f0d0e16bc1f48c110d16147c18483cf06da10c4120916704ee3c52218d07104ee3ad21b6c821110a206c42187ef19da123c34f8617219d0c26823836d0612206c1e7436da04e402c32f90248613210c3f7848f19da3f4213dc021190e168c45d8091089a2d146084147983613f4524409d922e2aec4f0877b15e900be01780f3118d00be012841300ae0ffc195802f000e03bc07b8065055209fc42281470862327c8c082d905fa118414e8605013a18bc515409d81de03dc8c080070552118414e8c71018a04f406f861300ae4ad469c85b10b2e09ec1fe94db190e333422a92bd12de03e41e481b5152e313c5c58309013a245c5094309a6fa312a04ec3c9049e136404e82790fbe204c1b6409d879e206c1018039061209041148779013a3c3c77e83d11e111366408836da56e5432184c7d50fee092c18583090bc61aa46cb427b849e2a4c13f88450d6613a431c86db079201cc04982610eba112c2a7839f0aa2060c292827b15fa2b3c0c78ac684f709ec3ef881307762f4c1b68b9c8863001c154827f108a1ad41ab843117e2354c241c00705520e6c2cc826102a2300c14e4431800e0aa41898239062a16620a3c0070c6a2c6c3a78b5517061ad430188c1246e0e3464f402f804a104c20e82b10ee2120c02b82b10cd200943b8841d07e20a9c4a786ab0826501c9fb8915193e49245498e0f028e3394017846f08620a7491b8e01071648fc2ba854a8913098445140d380663312012c02506c6104c02b82a9056209fc07980ef01ee0194422875911aa136422680d3053a024c91b88a31655034e13f88450e9e300c244815101a513661b28363055209fc42282b109b20bbc26a8c03053a0c5404992b5120e535a46ac759004a0aa413f88450562019407b80ef01e60d8c02b829317060c4c06288d508a62efe661864091ab0c4c062827f108a0c543204759804a0ac403280ef05520d941b1805706560bbc46a84d518060a745df838d246e241c1fe93d1271204f43ac4bbf856203bc154836306ca0bbc26a827f108a03dc1958641018a04f45df4c0396fe544a5dfcb3f0eb1235646a802505520ac407984130516300a49ecb3f1d7e00a246ac02505520ac407b80ef06ca0d8c31a88cd803e0c566318317062a0314638829c90e73af4576459b9df640147be9129213633548a343fba69a0a720e1c007054e0e7c324859b0cd900960128007054e1924466805700ce00ec93486ab083a0d941b1841306560bbc0e18b3f07f60e7c2cd8129050e17242298cb908560f242ee93890dfb04f4420459b8c921074335862b0c4a328c58c8d09269a48721fdcb3f000e0a9c02b80670076253c355841307160fec2268453246e2e1475f859a87f72cfc324841d0cd618ac3128e3b1632487437e849f0792079e52a8c450eae2f520e1c007054e192446683e702a21354148828b0386067c5df41c388a6235444a402f927a4fdc23794d6804b001c153894f06c6104c195802f004a304c32481c30cda1d7443941c38c9210741fd839f0aea4fdca03920729ae48fc14e846f27223402012c02f000e0a9c324805700ce00ec355836308260f6419582911a4e2e0c14581e724fe2cfc23781c30cd6318c012893c83cf001c0ff91c90f5a19ac601402f800e0a9c32480570d560d940f38c131842) (ReplayFast.packedGroup 6 0x2bb4572843b17923af441c85f3074e19441de8001184e3524408881704461f5444e824b048e179410193d51036468c3e383df0d46117445a86730da501361b19279028e1d7415390470d7e13dc0a884cb065611345768bc90ca20ef440887d505de3524a2382230516019c41c802d184e0f4c125881b0bca468c1f2804d14e507060e183630046044435f894f0d5602743348679054e4d340e081eb80761e3c3d441c18222070c1b186bf013a19e45d78023129e19ac01286690c7a1bd48ea853511b61b9c2a18613065607041cf81b503d630445e48c2718521a3c3b141c38222008c70782b0838319ac33483630d56107431581c10c4a23846518b1926d64d34164829106260c3411981c312d6067c22542c9853a177c489411182220094132c51708290446011841d013a1dc408883f1028d044604e877102220d5c011894f028e4fdca039249247e0bf44bd8c108223008c088876b028e070631682b082230bbc1ab811105fa009401182b10ee2253c1958415054e37fc27b86d70c92112c32c87430381063e63589bf08f230fa097cc5d09fa2992088c023129e0d5ca6d86ab083a009419582fd013a1dc420a84f70dae04440cf8565054e0a4424f897b03810446a07856f02220a1c33685c90c8a10aa088c679269a398a04ec023056100a601e81a503321a4a011c025000e03bc07b806300ca0d84014802306ca0d7420e8111025e0aa49b5809d018a0c4c187829d0c9a063c3a4956107360e642b39182831f36c405084370e921382097c00701de03dc03180650052008c1b2835d083a044435a836101e6114c0978cc30e4215a4ac28265073104be1b080f308a6008c1b2800701de03dc031806500520d7420e8111025e0aa42cc8431273104be187839d01890446049871117e102861c182c907dd008e014806500c603dc077812f06c6008c0a88baf083a031422d83ee804704bc28b8361005204bc00382a9167e09fc422836305fa0b64032806301ee03bc07980df00460e3400f9237053a3afc5c1831314da330c062818f02f202842bb85eb02222bea011c007055209fc422836305fa0bbc07b80ef01e60cac241838b120a48dc75f80228913303452287571785113e6248a590eae2f62050d0a7202e3c247c6807903120282097c02906c200940978513082910e6359801f0ed650f407f412f800e0aa413f884526d60d5c17e806500c603dc07780f30912113c1c5812f120a159491b8c870871122613f88450c4202741b680c5190e10ea227c00705520d5c032806301ee03bc07984150db21b5c229844f003e330a227c27f108a211c1cf85810b460a3ca98443986da10fa088c18f18b6044425784b11f2104468518f030222453a0c7cf07202a4294088915a82fb314c6258557152d02760bc843880530d8403280ef01e6001c014836506ba1074154809d02fa063a0f3c51324f1063e003832b0f8230445a08b5282fb1ad427b8d52813b16641cd84890a8d00a6077836101ee001c19582ef031e0d8c0148965072e09fc2688845025e04f4079809c8053063c1b182ef06c203cc0038025065605f40f387c10052135457687111d7900a6079800712e600a44c48317a00e3bf413b914883cf13dc723417d831e0d8c17780ef06c2019403180f701e6001c1ff832b055209fc4228483071a007c0f384f7208e11342e483170e2213540be80c5027a0cce5e48a491216309a0bec97309ee12440bc86a102fa2f0c5418bc5145a2f1c3d88b9a82fb0ccc5268a45148e17ac0be43338eae0ccc60f4317855209fc422829d1b6a088c11988c90c2216bc34394331792292443f845b077224440158811028203ec01b8d0700e61f5440d824704061de20f3c01f031e0d8c177802506c2019403180f3000e0cac93c854f0e222cfc0f38551089e498c5e48a49065204f448841e781e60d8400380ef004a063c1b19279167e018c032801f0a9e1c14154827f108a0bf416c80f701be0cac0f380c5062e228c66180731e0e4054242915a83cf49e459f8711055209fc42283ff1c02023c2f9802b091e116c2b681e68a9f001c154827f108a0d8c07b80ef01e60cac2a3829d018a2e0c5df844f1279120e13f884509060e7c32082611cd20312268c063000e1afc0a88baf09aa1ddc06295850f59063e17e80ef00ca018c07b80f3000e0cac268896507160e5c13f884502de24142a785130d66232c04a824f0db61d742a885e31792482c5d2818f1851178e2a885650bc60eec5698bdb17ba2e7c5f092d722fa1c6a2f1c80d101e1ffc44985e30c961aa45d992d718c11aa630b871b0fb1192e5db92d718c9178e58192d71591153e26880f3000e259413f8845025e04f41b0832b013b11345e48a49013a2442268c065000e0094268820f0552153c28986b3295209846a9839e8a9f134400382a9051e1c44127835705fa03bc1b0806500c603dc079832b089a192c06285a3190e116c9a6854f18ae178c6088573013a316c830824122b1178ea198575071a178a325c24f041e50cc195837502f2178e5e483b9105620322b6c56d0efe458c7c784b7229d15b68068f29096e406a268c0ef00ca03cc26881d7012a15b42e1c41d0c7115b626881d706ae0bf4077836100c603dc07985a308b6113426c80070aea1c9c00f872105522dc414e44d1804a1344289886289b3)))) (q (q (ReplayFast.packedGroup 6 0x4262243c0db0539120e5888a5488c70a2c01783850f090e761a9839c846f0a2c11b4461801e333a22ecca30645113e8fd850e886f00bc15880cf053910c675089231f8d10ae9b582aa882316dc2de910e880706b41fdc08d01d90fc60ec829c87df0f141e18d8b2796537c8bc80ff063e319a07ac10f05ad03b60208e05026603b407a812687bf07cc333439d867a285a1b0cc6d0a0631721aec4f914a90cbe34f85890d310ca6469927e8327185c3b08192862b0a845e6431399823b8a188c71112950c3e32f9106861b021c184c28f29f50bf684090f504e63f82179d0f705c63f82177d18125ce218a164c7d70615070e0e1832f068e2842154cb25147e0d244ff42a7a392460427684ef0bb64b9a046c3af0119098e59289e9069227520e0c7730381092e1a3832f13ad080e06794a083872ce419d89fe83831dc415841a9821e0b520bfcb250692286a011d45f0045027645283e28047008c046c3b5005f00bc153404ba46e11ba011c04b06ca0d8c011806f000e0aa407b80ef01e62e9ca24808d003e1474282809d05fa06a435f815124f213c4062817f08de150425185a519864a8a0d4c0070352007c32792c7071a4c0a0d4d36b07ba2fdc1e48de10aee334c487409d804601bc1b2801f06c6001c15480f701de0c52046c04b06ca0d8c011806f000e03dc077832b011a37b404e81a90382054427880c50eee1eb20e0c05700da00f404e8ded05b201bc00382a901de03cc5d394491416322432792c70b3e4ad414e923f269a48dc1e481e507161d7422789670382070c2f48f091c4e457a0e1cbf31776243451c41c1862217bc0e141a98046012c28e417f813a37b40378007055203bca24941929761674231923482fb054458b80c50946044629b854108950236011806f000e0aa49b5804b06ca0d8c07b80ef01e62e9c28e850524f20f745fb808d05fa001c1e48de1247e15dc487868111fa295c46b408d86ca0d8c0378007055203bc5d394492362079c91f83c9007a0bcc73084d71cd20e2c60e404d88a6113429c88d88097008c5d3804b26260d740378007055203cca2491b1009a0234088809d1a821bc437986f705aa09b490e85c903b904469b5811102fa243c147887282fb1ad46a08cc30de21bd425184d882231dac4478b8f089902360268023174e012c989835d00de001c15480f701de03cca24808d013a04441d18599269a0544187921118ae193c5c283c917ee340c5ae411186ba0a741898598811b4c4c003936b011a04444878599061e0702088c453089a295ca1a8b170aca1454088408d8b3210c427d404d80960d7435a802300de001c15480f701de01340468c63013b2dfc6a5408d8ed61ad46a9851502a22c5c062886d0f5a0a4c194404d80462e9c025931306ba01bc07b80ef000e4ad431a83a30b3223f40a8830f0aee145464483c90351012e1ab802300de001c15480ef2892023400f876b0096374c8c083fb01fd012e046838d004601bc00f804b000e0aa407780f3174e51249b5804d269a48dc62b844d0d7501363b582fd06ae0a7402a8b8303c6330c37a88d90c7a0132046c04b05de0d5c011806f000e0aa407b80ef174e51248d8817d073e02746e99181040611bc0bf934d06ea098c2d180c50b9202342748b2c84070274025817d073e0bf41ab802300de001c15480f701de03cca24832b2772352c125934d06ea315c062813d09d20f2457c8bf71082102c2078316813b012c0be839f05fa0d5c011806f000e0aa407b80ef01e62e9ca24936b04961c449a68375051e315c2d1809d0405092e13f8e6306da1a2c2b784370ae6243c2cd417d86ae008c0378007055203bc1c5824b23025134a24941926e605f2125c02300de001c15480f328924dac0be8711269a0a3c91b8c57089a080e48783dd0dca568a0bec06f01de03cc003944906da1cb4576890f1d79012e1ab802300de001c15480ef2892012c00f876b071a1c7c71d81e30539012e30982fd05de0d5c16c802300de001c15480f701de03cc5d3944906564ad431a9249061a50cc1cf83670406132c025844b0c0605fc700934d051e031462b813d05924dac95e84e90e86092c420817d081643248a3884922750b26a0c83dd1c562fdc25c84bd20d505fe14e8e631159012e195802306ae0bbc17e830d073e01bc0038635256a492430982a901ee03bc0798551088215bc2378db10e0205fca0c828f018a315c09e83dd17ee012c72682c9097e0c22164d54b11c612f442f404b8592012a186c06f000e18d495a924903ce0aa407780f3174e51241c588fd1c76128c14e8b7f08c2225427b819f027a121a164d54b12222e32125cbf508e62fe49778bba8407168c644817f26d61a2a0f3c5a51429070e6ae9016838331d45a941a997ee100c5ae411188a62a242b791c9079214ec2128bf7018a4ee45ae830f080502765448410809b1d0c67840258e5a2a22011c023009a0d94012809d0ee2051a012c025009a0d941ae81e70046027434484f706ca0d74a0a86b50cf219a43b8894f0d56107419583f10bfa4d34153839b243a34246d8862b093e15ac3a18488809b008c4a786ab004a0ffc08881c306c62ebc0e082b1054e1924026803b0f1e06a49a980d707164c0a026c36324f2051c3ae82a726d6411c27b81510d7e132c4a786ab065601345d4853308a6) (ReplayFast.packedGroup 6 0x71e27b81c7167d28c678f84b51fc5286e1b28a1a8ca319441de4a2d819628ae28295169437032c50bcb3f0a2e03aa50acd591c0206d2509c4df0189284655e872a941f0fd458b41af8ee206ba471cd691f56238a4ffc3850301275e13890868b0f161c36886cf2049275691f86f090af215c61849c99ec63e447c686e127c9270601f91ac937f23ec4ab427d813e09f2290c5211c2d26d6003806e8d630d341de41af8dba19b435786b1099d03b60d780ec936309dc7f049a7aaa603aa40cd34d10311a564a586949347252ca53499fa5d23f9a2f4c5e9019520e673c8e8504e639da161c03905850d0e1a189108157252c0558b331e863da45a38e7a88eb3af42008838866f001caa58007171a0cdcaa2847516f525563598954894f45dc87d84a72205262617294168f470a2c231931081bb014406e437d851e0df2393c73f1b2102ae05589c08b5716ac7f944b189623bf225bc7250e3e189c3d144b1a00e1c9c8a44153896212da02fc05f02a513568a28efb04ee4012047c4d502a2023c0624985985a185c61544df89be33321bec4cd06fa03fa406c395005d02fe05f80fe834b20340d2449b89360c0a4b9c56f115615d24b8d0170cbe40624b5c07b29dd1c9e393912a8c3f17e430f47538ea60c0a4b3c10f06052596831823f1b5d255e4a581618842090c12281608097012c369493d946247a2491d495283e2ada3a4c7250e3e318c149874886f73fa476f910f0e4e43a2047c08f06f646540d446d78dae13d248ac8810865187e2dd861f23f2473a458cdd90891219e43388b08bdf0bac9f2457795c617bc2bb42f184ce09a400c82f092274b1c14e84872a0d0dd62e0943e82ef0e641ba817702f60dc470e92f891c7238c6b4490d8da2539a47dc3c1005d23c65c9847588ea2e2246cc8f111b231a2478c5ef0bd62ffa210d0af1b26108485748e7a00e4524139909c91c7407411f906891b317b460041f38ca223640f9899e8be707b42f948e184e63b1246dc5d907f923663288a2e838b071407046e38896310a1e7c5b7079d0ec61d888e68a931b8c2a448d5811a1e8a469c08d129e160a466c3c10045129629f84a483cb1af40f248cb96be0f7c5ab48c790ce3c9416e8fce9183063c34780b4847b01ac11e48b78d6a203a456ca0f1765177e39f85de83ef07dc9c680e0911f0c640624107826e4e940834295852a30da254c4a91a651c068ab870090ff090c803487d8eca1d84554484da1fe56ba1f4c3e9136111e661989b508f231521e8c40b07a104263b0884c80d30424034486d800e18ca1abc357161d1c9e13b88b68c13180439342998c120a6221ec0190879012601b804883ab00040ea422d85ca08b2431cc7304d5217e1088b5886d712fc1b5484d88f233fa09dc337027521261958ce08aa7154c54b40b5816a26ca06ac65301aa1d8a1f5c885065d03561f580d4908f2ccc35d82431e712106582882ba5d62642391c1d703be1c8a40cc30901fd041e08384f4902f4ba47f04813a3d2145a407c5470649203625e959489d713ac06247df80224d5a3ecd523093a128c26a829108b51f5e04f8ab085330a64a5045898b122d7236bc73f0dad12a601984a88f83105402b92688f63549ca9486cf0da2452a3d6caab118516062c090e68f0b443488186cb22151dfe08782ce855f11bc157417182e20252258c4b1098e12bc7bc40d988de2f3406c44b7896244ec25b8f7c89633e0489e84b1228d1dee0d1819707c5035606a84708ef31a9c0a191b887630ec41674763805603546c0475b98a22a8c2ac8c6c8de7149c379426f88be09ba0ccc19908c10366236846b01b256223acc987149e11e45304757831e1a444de47498e9203fa06ac0d511f51d4e08785828bbf1d042ef41a5a01a12cc80d4199834a0664062474980d61952393c71d0d023732379d2550a6a34543794723812a18e211cd18104722c62390c0c506fe06a238dc98523fd12b6256871a8de7149c92146f18de61bc238dd00f20411c068b284b322a51bce26184b914651bc671f84bd094e4552373cce917c1154e5528553153d045608a94f0895b130c25690128db700cc74a46d99542263423c8a948daf1d1c3a787530f45044e08982d28da74dac8c084868d7f2e9c989461ba302105226cc1510d7e136458b46118c22186a35dd33d099212cc7c346a9952e027c4d946a380260084a21821e8d433344664469f9352027c54846998d9e1b4478a468b9c1a30a2045c08b0e45196626e86588d13463c8f3468794de252a327d23f1665159e0cf857486fb0df42b3464daa76344a325c38502fd18f66578ca71ed518468fc83d28a8f077c2a3460d964a28041a48a4c8bff177c68445fd92661d6a2f9c1ef130d05fe0bf8bd680ff3f747da8fe11f3e01fc7ef45e9a2d20cb22f2d25721f1178e40c8a5506a62f622cdd57517ed16265b38509140d160687486cb21d915de2f68b0a8ae72a3404f89a68adb4a1c1c293108acf1834381455780d617fa2a7d55b1dbd0fd6a5d83f48a87111c05d42f385e642e227ec77522f508c6118802e89f70f146c580fe89f3194c4ab80db260513be9748fe889db2bc41a989de89b31eb406244d1958627a419e89d6835b06b405d449199460c9a1facd5707ea48542ec8326890f194c243439d873a3002247c353180112268018ef904e2)) (q (ReplayFast.packedGroup 6 0x3bc00380df07fe08ec182857f08f600ac3208073087a031420c813d02a233340c385b10b9218d445584410dc22af427b85710306077484588bd1d8e225c76c41dd933e279457c89110dcd061e2d78603085e252c576407d80ca018c07980f72b0a4e8c106808f01de001c2cf85a50b2e4b4c11d81dd053e0a2c2bf82cd0c82079c5b583f7087a10644a586fb073601f43938b8508a62bb20bdcfeb1d1e3f747ef865f1c6d03260b8828b01ee0b6406480632b0a4e8c0778065157a2dc40bd876b0b3e355411d417b841a2dc43b58641273210640894171805e0326031829f0ee636e2047c063065605c414f808f0ee636e40b880c905b23bdc58e832b011e1dcc03283af01ee03bc36f86dd0baa1abc666897a81930cac04781710ee61b7c0328063053e0ebc07b80ef019229540bd83910e9a061c10f8db9108e165c666418781ee05c40478065065605ec1c280ef075e0e443a68773075e54ec377875282f7281c064c171011e0cec06486ef167903260b8808f053e001c1c983850dde02a65ca8abf17262c4c0bd8b6c811f03cc0b883af01ee03bc032876301520e4c1ca8ef704c605fc0b68389053e0ebc003808f069227ac50489fb0c7e1d942f58251019220243f487e50faa221c124866304ee3b0c1f78eb081930cac111823f1aae401c7e18cc7195a0bc42d58a02811f0ebc0038a6713ee2d9c4e78a29042a059c12880c90446090c8038fc3198e32b452985ab011e0bc2064c251042a0cac40487e90fce1f543ee8801049209e41b4865f0566231a054c76302e20a7c0318065000e02a453389f713d229a40bd8a290c9603dc07783af083a001c533829f13ee03cc4f48a6902f628a441780c5027a18fc1d687610c2e0e1477b8b67114608544a08387139e05b452680c90486198c3f18e9d1e5a22341408187030a072a064c0c9049e09e460b828481934afc04a88ab14a6105c52f80c90fda4b120bdc7610e2502a63b18a650ebe0d243b18171053e001c0548385070e098c4f58a090d1a270c31f85eb0cc62224449871914a902a63af841d0ec605c414f83af065603dc077806300ca001c362839102f6134453889d913a6279c16286eb0c7e17ac015895304c2278c352939f115202a452a426182e20a7c1d7832b01ee20c4209826082f70cf420e80f302e20a7c1d7832b01ee03bc0318065000e05ec4fa89cd144e286448c82c514a21cfc525417b8ebe05c414f86170bd605ec4f689c50c7e198c44488930e32288a0bdc95302e20a7c0bd89f28d8b0d24003826313d628244fd85eb12a605ee30b87650c7e1bac0bd86c50f0d1d8e1a98b2502e20e4c636800700ca018c07780f701e60cac0b883af053e1f643b18393083a0cec3f58b070ec2107419586171166120c6138367075e0b141b3873f1866246459847eb86ce2c2c59a8c6f172e4e1412882c5100a1fac97e8c2b0e7e31023b1cb250ff205c239fccad0ec50b1601082c50292353c46e873f0e351d8e01587630852151c4b147d982e21f64592838507222a023fcc38517691f660b88b250fb20e4453847d9964a0e4c14f8391000e2a9c53b89d110fa1c4e12886eb0c2e1e1c122824304f2305c40445fd858e22ec3ec44ad9176548a21cc39701950986a48893c82e305c443b417b8dd61d949cf88871152198c366871282e30cac07b80ef00c6001c20e808d02e21dac23d86df065a14a400f86af14e610e421b810f0bfa0b5a0b8c4ad00ca018c07780f7083a05c4017817b051e0984046832b043e1b842cb8513199a1fe453682f522d11fe6195802b06ae049c42387f8895b019403180ef01ee10740b8802f02f60a3c130808d065612b4032806301de03dc0b8802f02f60a3c130808d06561b842898a6d22d2128417b897b15050986017841d065a2fc4130839a82f705c419580072a7610da0b8c41d011a0194031832b01e603dc07780070e2205c493d832d047646042cf85db0c822c04062817b095b00ac093896682f7321c4558513290505c6195841d000e1c44017817b0736019403180f701de15fc01580f32b0a0ffc3708513095a2a244b9816f02e210645c28a8d03620c0a546c0ef01e625cc039821f0b622a0c0c180df117a06c43504a8988a62c02256c02b01e603bc00393fd0c6a079c056843d088212b4541ca55069a2f52256c4ad048a1c020bdc065083a018c07b80ef065615fc015802f000e1c44079958502f6106404a8abd014129ce195876b17c62dc221cc08d01ee03bc0318065000e007c21c843714da00ac0938303071a1a8a4b9c9731a7e15d2537c74f0e8e1cfc00780130a4129b6643808a916b19d46cd46b183ea1da42f695690d611ff6918955f16e10986010801104c21ea21f5d1cf05d60fac41046ed8a8e2f9419343a987523ee40798ebb21264ff484b90950cbe16cc06f840d1be50ea61d488cd20fd0ea61229094856f0ea410482b726f61a9c3e387fd0dda22d2523c0551aed049686a81251fb6233412290c2947f23ec181447b8d6a14a2092cef7060243549fe90d70b6600fc23d8ed128be430c10f8593024a206c8d08243207a4b4c3d1827f267641ea23dc0f32396010ca1d8db3034e1a4a092cf59024a341c25f847b080a434c67e90c48f1303bc3c443658eea0d9251cc03700663a1a30eced521ca103432f861d1a6528ce6ab8bcd1965) (q (ReplayFast.packedGroup 6 0x3b6c88380d321cd01f603e8d5711b60c9a03ec0f5277e167c33f84f107f9007e00f80a1082600540318065011a084407780f7021e00ac079800700fa02fc04589090dc20a7c237828f0fe6318c31a839b020e12641cf40bf81de03cc10880f7021e00ac03e8007012a05dc14f80bf256a079c31a885d0e7e355c1fe40bfa90e1ca4371407d842220bc1b78094803f4ff405084130422005404780f301ee03bc0318065000e037c1ff860302f220a4087802b00e60244062816d1156110495f87f30dc205bc1b980bf086e18ec6018d571772129c03e801f071e04c457c8b5d042a202c42d852480fb184c00381e70c62044c07582d9071653a4a2a807d109e1d6a05fc007053e0e241e292b5017d05be003810f02ee05bc48e82f703ce18c4a4581c701d505de0878007086e300c6ab80f5059e165c475416d811e02842098603000e18cc37089a68143028400a808f00c601941ff816d02ee17dc245417781de03dc07980df0bee05da0bcc21127b6024c5de4177842220a4405810f005601cc0498a7502ee05ec7f44177806209dc052878b0f26468c44181772092437c6e790e882ef09042df904082db02841088015011e03cc07b80ef00c6019400380df07fe4ff4046810f005601cc049808b082a122c405803302e217149ea816d117a209422588e303061e4c621863503121d3405284df0e0a3dac7b082150e6d05c67f48fdd1f3e3f7c2db852a82db202c30280df0b8a22f40c1874d291a1ca414f895a820f00bc3bb837c815b0a7c13440a1802a023c031806507fe028407780f727fa03cc06f8829021e0844015880b00e6001c01980c900fe3fa47da8fdd1f3e02442db82070b9e013c69981a11036209441191a30fa61e4c8cb80a50996168c182822f04fe094c01787c30cde1234a438fe3015a18d2064c03327aa20943c98bfd014902862fb8015011e028424540ab8cbe1c22050c06500c603bc07b80f3011e005405082d904220234087802b019202ac08991d30b4619fc0838694815703dc077808f011a0194079801501420b640318211021e00ac06480c5027a252c4a380071aae02ac4ef8aef11ee2bac0b884f702da0d0c82382d5158a2b34337829f0dde2ab4578863f0bd61d94a2c86a5210e4124887889b273e17e411391d082e3001c577808f122e0c3c88240ab8b92028420a80650422018c07780f7011e0234087802b252603cc00a82d90192031409e894b09ee02ac16581bb02df001c14f83c5179d02ae16c80f308a64a7c00a8d57042203bc032806301ee023c046810f005622ac9dd80c9012a10bc0d485af06ce0dcc2ef81e5005e0e1c055416d86ce023416c894b01be277c4058343159a0e1c538816d023a00247a189f91ed1032610894fd0122513c2cb86ec8143037c079808f002a252c032821100c603bc07b93f3021e00ac03980c91d660282064d10f1dc21ab47f540a181423b7c2428fe88143202c00486ad014a3ed43c9888302d101f6842899f1fce09c476e401580fa03cc03180f72b0a4e8c106808f01de019400380a11dee17540648171002a0a7c1e292d300d6164c2cf85db07d207746c58ccd02de151c390880e82df362c4a5858b02de29c40bb8cc307422ccc1b380ab156505de28b91031db606247b1416f841a0e541c389050a721c6a00ac06501de03dc9d185d501e6018cac2820d000e00bc388823302de075c18c831f002a2414661839b14361bea0b7c0c502de05da0b8c0a12746083407b80ef00c6019411a829f02e203140b7882f073105c6047823701423bdc07980072746018c11a86d3047607744a580f701de167c0648ccd00fa0a7c03285d5027a162c0b840c980ca03bc07b93a30142175477b807d01e6018cac2808f000e332c06491e9046a08dc11d9181053e167c2ed81dd129605e422d93a3041a03dc03180650056128c5dc88ba82f313d4153813d09ee05c6599817081934e8c10680f701de018c032810f0056032411d859f0225032607b8151095a2eba050d3a3041a03dc077806300ca028401780c9071a0e5c3a68179030e0c0c087802b037205442fe8bae837308ec2cf80f4830f0bd48f4927a82f30194031807d014200bc13f8463011e0ffc0bc8a17043d05e6079851701be2cfc76d8fe5210609c412e40c981ee03bc9d1806500c601f4050820d0c8203140178463011e03cc06493fd043e0bd48cd927b0b26165c8f4854702923334327897501aa114c419888b29ad05c657d89e112162b3a064c0f701de4e8c032806300fa02841068641018a00bc23182d901e6561404780c9047610644518151060601cc3a6818301be2cfc28b8edb220a3f9484185b90abd032607b80ef27460194031807d0142083432080c5027a118c04780f3000e4ad44a58ad3294e0a8c7fb89e481434e8c10680f701de0a7c1e28393070a0e449d092d30e361d342c98179043e223c51f407d82e201f4064806500c603cc07b93a3041a023c07780df07fe0a7c1458187231a0bd48cd927b0dc22af46a3835723d21f2445b857f09be0284039864f073e060c29281b8830f0a2c07b80f3053e01f4064806500c64e8c106808f01de001c0c385930bb608cc1f481dd129614a43208ab5018a1b8428985e112660c0a0eec5db0b3a1d2495a4187851603dc079829f00fa032403280630d8256149d1820d011e) (ReplayFast.packedGroup 6 0x2863b88db8812b02545cc8a68812b0d4c19e8a1c811f0ac40178649053901f6a248077811a107a014c08d00510196019887a80c700dc0aa405f88d60a64236401f848609147d0400d83ae076c633400b89d603fa001c8cd0016000c9fe8613003e023c07980f701de019400380df07fe00346ed8edf217e3fa486f93d50b8a104c40d8825220a1fbc3c98015210e31c48888cf9018a19dc171879f0fea1b24382863500c61604225807b0aa222f4a7182bf057639ac07c830521fa13a402f40638c0a024c4319270802b00c413893dc801b000c9fe8015011e03cc405800b00064ff400f808f01ee03bc031806501be0ffc0068d0d1fba3f2420980330b6e0f4c7f28821110a01dc7da8079117a060c7f685870cee12f49e691bf1e3e0b643a54077a7fa03cc07b80ef041e16dc7e48d0d000e3fb42c38677097a4f348df86971e3e0b6438281270e9618d401581b125850036120800b00064ff400f8015011e41247cf903b207e104c822904d0cee0b8c36584bd0f3d002e00a808f00064ff40058f9f208603cc59083d901ee03bc031806501be0ffc03b800d2082115ca3e40779d4a037c039cf9f205609c403c90490b724caa005c00327fa005404780f31016000c9fe801f011e002c85f82411f91002e1ec800327fa005404780f701de018c03283ff0016023400683d9009e122c9ea881b2346373c12090e8809f3f840198170801b18141078093198e48dc572802b26d6110422d91868017013c102800327fa184c00a808f00ca037c1ff800b00f2122c00682411a163fb42da88bd034207540c181051e3e0c1c7f1400d80064ff400a808f01be0ffc0648fe88017023c00193fd12f23ed2001c0df00ca018c07780f701e6023c00a8003003e3b1c76b800b1dbe0ffc770865f1d4a0904747820b0ba208242db8c99012a3b8c20986771da611fc76a800d1d6e024c6638ae500564dac52b81270d422be2006c5f923ae5002005cedf07fe3b8432f8ea504823a3c1048ef705b2025477184130cee3b4c005919b1cf5002e2db8d0709924b04410861523d5000e079808f003e00541ff80030016252c77b919b082200cc16c879507a6206c41087ef110a003484490c120963da403c898904ae08b2006c275210e40ac8398f43040a174433b84c900ee1f1a005c003011e007c00a83ff049e002c208803307a6206c41087ef110a003413b861700e63bdc8cd82d900fa197c85f91111ece19dcac1407da17222bcabe90f680e74a747f4400d8822443c860904b04823fac13c8ef723361f6c16c91131ed21ffc33b89890ea2132497a869c8017023c06f83ff0822002c6f990f4801703cc047800307fe00cc06f827700160b6477b8fe11bf2115400680930c1e331c310843f053e114c39685630745003607980072409002e001827700ca018c07780f701e6023c00f808d07fe104401983d310361fbc10780df00161134049923700560d9c07c845b001a0afc676867b220100366f990b880170ffc01983d3103a1df400f8015011e037c00590c3217242fc81d8df90ba211542f886210d9642dc85d847f082642d2005c0071292292c06f800b1be643da005c03307a620743be88250f26206c3f78677126a002c15f82bd00e60d9c824923704520034874400b801603f40808103014607b4953815a80e719dc3f782bd028601cc11585cd0592091a039c7ef0cee0afc15e89470be21f1c6cb86c70bea01cc15b8229034101de30a869c8007023c00f801500c6019406f83ff00fa0284001807300f601dc03a841107a620943c980a7017e023c0698411002a007c032820f00c600ac9a280f3128e03dc07780f50e0a041c91b90eb0c3a43a2083c82f071a0e240628107026204f40e588150772276c557811d26a103d6032806301de03dc047801f041e00ac00a934501ea060c047801501e60ffc0b683a3053e331c2268aec82db0b6440b80ab09dd03d6069845b024e083c4a386a31dee20bc1c68b33018a0e1409e8107026203d43b4876115b104c60f681f113b5041e1d583a7157103d60e58815077a2b3a05fc0f701de01f410780a100e600ac03d80d308b6049c06f800308220f4c4128793014e4d1403a80770016251c00380bf0d46279c77b8ac1071a07b40a183ab161a072c1c2881527d22b5205fc41107a6207c8fb881b1086037c07a80bf1fd23f847f58a311fc631f46fc8455092502fe20880bf25d103d6874904104823f7a069d3db1b7902fe06f8df310cd028606f80be80fb037c05f80df00f2420484390890b6e197c6f9401f802a023c07980f701de018c03280df07fe08440508413003e01f40bc808b01a601cc015810f193201e46ba40d381a602fc76f8ed70cbe3b82069c095017f104499540959dbe3a9476d83131dc6174425e8380811717dc4a5407d81e60284047801f0826084400a80f701de018c032844d011a043c01580bf00fa11bc483808b086a557c9e880eb043e52344df407d842203bc07b808d021e00ac079844d00fa0ff409e81d70b3a02541b78269053e1b849e88332817f0194108806301de03dc047808d0142007c079844d082600546ab83e700fa1c8c5dc836f011a03cc07b80ef000e037c07a877f0b2e0b645b586e10bca25fc1bd407d84220314417807c8117028400f80f3089a023c20980df08aa0f9c483955f27a2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc03485b7081a072c40d91a3234a02ac056807304823ed403c88bd030607b426b885b0e5218d495a84412832013a0f6c0ad1f6a03cc0018455090e14b49e9802f1fba3f7c0138057088201b401e885a83ab037c2408455020502ae206803301be29d40558df908aa02a2034c0f3101620a40018ba7289246c407b80df040a02b42a781ed08a6075401e806883ab07547f442059fd217142458033210e05bc03c93dd26561e4c8318433104a4a3c3d7816b099244420f6cfe901e6202c0018a751076153c7f4848b20c610cc94781d582d651a488841cba7aa0f4c2db8fe882d705ac79a4185979a2e1a0a1c0551cc2000c93440e58ee24aca03acb7f120d018e26480370cee03f40ea922f01ca018c3858707103620840f681850fde22143aa89892766050c97a86a71006201c40087f7039621c418580750bea08b20edc0370992076a101c4c9118a13148ae41fd928a26aa0f8c41503cb00fc02b8d5f03bb000c03341db86ea0f2a0eac5bb0d3a4a2c91741c78b76130c387869c83770f8ca81406980d2107a0dcc9dd13de28dc52089c71232287a0ced4df019d06561258ab4831718fc144400d83b20032076c08d01d9061e046819480b3016463f417d80b20a520bdc605251102b600380ac809313240244179841a08e20b8c6591b0d04562de8610819f0ebc27d40cd919e355a059c11508a102b605680b31a721c9438f86051c02000c10193bd041e51245d380f7061212dc58c85a28167233430280b3015a18bc2e38003277a1b840669449174e1c4407b8e3b019e0dbc1c585e9145502b60568023019b1814001829f289502b631a8605019a0e2405640cd8c0a05c470080cc82e3000ca248e3a819b02cc3708d3d0b8e4ef4001820f01ee51245d3841f032228b2059c0b3019a0a3c1da86050006512407b8ba71c761bdc3928e0118c61e241f1852118f502ce066829f076a02cc3028bb10006008ca2480f7174e033e1078e01083e256a066c6050006512a059c0b3019a0e3c97940cd81664ef406680cf0e3a0a3c2f38d411c79033e05981f90c0a0e5c1c78e3b19be2852066c0b3019e4ef40fc86051c020e3c0628e3b14da13941478c62816707e43028bb1019a0ed406786351c0202cc0f392b5018a05c40d88441053e11bc26f800328922e9c01181032832145471d819102fa132c1968dba82e30ed40598d6f03f2000c1f19238819b000c3ef86050a2a045c0fc8019019a053c1374117800601b2013c171000e2b6c31a8117004d05c60bc8ba302e218d45f78adb1342184c1e082a116464bcc060825102f60e4454391db0e764e120bdcadb0c262d2496582151f8609e47da87db04861f94141417982e218d456d89a10c260e141c38b49150e476c0f7827d0fc20a843cd92b9164505c64d0839507120e4c54380bb23b62e8c0b381ef16922b6c30992cb04fa08543f08ea10f720f040c582eb1d1d009e31a839316920e2451a8215068e2e8c1e0829f16464bcc013411787264b2a081c8cd0153045c05481030d66000c046817102ee001c5c6954b066e1b8409e84f7122105de3b986dc82e303cc08180a9000e000c48787890d66000c0038ba7289246c40b884f5150a0fe42ce88a50a524ad20b8c11109462ea42cf85a50b2e54ec5b0844c822f02a408186b3000e000c48783b302a20c946ab83f5141e1a1408b80551aee03dc077817c820702a4001810307ea49e40b6c0030a39040e0018007187a02a44878b8d01be03cca24816d053e02749d081710a1623c419f90631846040c02b83f900da167401e944b1816005448a840d0f26136c6fb88250f5d05c64878adf06a6202c343935700e605bc2f58b7d044a2c9a0b7c9d71fd105b60038c3d171a552c4538f2703ea0ef440887ab02da050c282816282db23c45bd415b872227fa054c15b000602a40038b8d069a552a054c15b0006001c5c680a9068e237a054c003000e2e340ad80a906a630f2054c393053e001c5c6838502da0cec054416d8a2a2e420adc00700062e340b6815b2a9605bc0fa8501259e1eac40885a1000e000c5c6816d02b6552c0b781f50a024b3c3d588110f4e212c0a28c3b0e5e0f6a0b7c003000e056caa58b8d03ea05b40b792cf0f5620442d08bfe82db134c5fd415b81e6001c001829f2772243c0ad809d289205bc28a816c82df2e342cd850109a505b68828edb1fca43742038adf0f8a09c49ab9082813b07f41d7800316d64ff4a8194490b2a02720adc29f11f505562e285b7200d05363458c1081ab00ec079809a816f3e5c05b8f31048a23347b540b79f2e00fc91d8f99016e197c7c040b7807e3e5c05b83ff080a01b402b8f72816f3bdc01f8f97016e01b402a80d4826303cc03740b79dee3e5c01f923b1f3216cc05b81311e961e8c06acf41048646da05bc03f2476000c0a682ab05622dac2ca820b1f2e33dc3c78f4104863dac35583c70f0202dc4a7869301aa06740ba88b0829b3e5c5b58595029a3d2c3d18f4102aa090c7b54155800e1aac13582a10045053601f923b1f323e5c2d98657136a0ffc0988ef7236e3e5c121878f1e8104c62fc8e87147209d4308410794ae1882082c2db0249040e7f4840d1fc104061cc83a1075e318a07ad1e910be355a02dd2c7090e016c48940d38c56234426740c98eea0a8438d40bfa4fe0c8a051c14d0641) (ReplayFast.packedGroup 6 0x15e44b084c3268507266ca91dd281100060798000832b0e944ae400183f2065404b8613124a15e411081c90e0a00042a1890112a224bc261842310c2156a0e4c635088e24044a8892f0986108c8d2881b037b1ebc8e7894104362572000c0010e7215e40de81c90e62385463091f3137108860fc84450c6a088405d41f983f24a844a041f9800e24940fc895f12a2130c4d941f992a607e401783c1048a251a0fcc0970002072439882a125ba15f45e880d508dd06564ac8953129a4a84120894082af00cc90b40a9865628942d3833480eb0cac03a815701520a7c0ca80ef000603cc0fc822700da014c22f826f15da08ec4ab42278006512401f838704ce255c5764195800651240798055030a3444a81821110e502a60ab8075053e089c195807504760a7c001944901de0de40549319032908ee1c88ef6844f000ca2480f325a6061412f419582ae01d400180f30656255c15288810a2a0e446ab819482af01d41958395053e000c079800701be4ff495a863525a60de41ae80a908aa00cc013888107a2238c4b7955f0a0901d65808877109a000ca248ba701e6107419586b51272003c01e803f11fa01d4229844d113e0b6416085c902ae040c5d483f5286a3af450781f504760f744fe4157844e109c1198303058e16ba03ac32b0006213435a8939007a23f4007944901e601d4ac28157112a089c270827f258e1b8426d82e18e8605da0abc32b00061ad449c800f2b0a00f447e8ba7088225bc47c8103127a07d424f83dd0b3644e47bd84b517ed01d600186b5127200fc01e80f302ae013c90880a9088201d2160cd570799097e2ce872c80f701e403d83a8849b0c640cf41f58aca07d2109c8a7072205fa0fac93d0a29063652a818d152d05de0018176838700ac24b893a82ef001c62782c1038616440bb41c383ea29520bbca5517ee0b04a8c88110faa0edc2f686b1049a088c109802300d1028e41c827504ee3c6a03bc271113101ce6a68073016e0b84092407385c624b2013c8cd27fa013c001806901de02b45d38027081a10041bd928f00e600bc03b80070a32355c0bf948b0726079a03bc0031ba605da013d3fd119a01a400180270552070c332825e804f02b407780f727fa23340348003000e013c00f841d00ee009c06280a3000603bc00388cd27fa013c1c98391256a5144081953908da110423988e2804f000c05680ef000e4ff40eb802700e637d4017839303ce2282013c00328922e9c05680ef27fa01a4003804f004e028e21b953b003901de0019449174e4a3c91c807705ee028c5b7802782b654e4054401fa7fa233400f800300d203bc0568379004e1034200837b00e6000c003837527e200bc3068c8904a31acc0bb401fa7fa233403783ff0826013c00f83811036468c128904921be14b46e7845521d21aac68b4381919a4ff403783ff09760d7410c8d3286fb00f4927835700cd094646693fd009e007c037841307fe12ec1ae825126d61aac1be8d17047e414c8278457134a290c573834d068e027c5e08b4f07222a2a128c8cd27fa013c00f806f08260ffc25d86ab26ae0df46428b1f04a10df67d68ff30a5a115468b85aa84a33214974404f86f2122a00fc06f06fa0aac32b802f07fe4ff446684bb06ba00cc2db83d3103a20f43be881b234a104c3559357003e013c22a847c803f007c12282430b9e3e6c2f886c106a613b430689f104a20e14510437d80de0ffc9fe88cd09760d7401985b707a6206c8d2841326d61aac68b804f003e09141218fa308ae4f4c5218f9b069a0d1c71d8bc1070a2d3a027cd17009e090481f904108ae4f4c4d28ae72056027c10a8e3b15160e2c5a7437b92ca413a013c0272ae10d761ae880a86f30de411f824520b10de643f8fa486d30da411f824520d90d761ae823f048a3ac21bac007005e0e4c31a4369a046090c7d7435d9d3a090c744435b83ae0a120ddc0371e59023604681ba801702340054357811a1dea1a1c08d0f110cde04687fc8667023440c4325811a1d22187c08d09bd0c2e046877e860f02346b54199811a0662178c08d09b10b6e04686f2859b02342b34171811a05c205cc08d01710b2e0468d86835302340d4410f811a043a0cfc08d033d0b260468ccc833702340cd42c5811a182a15fc08d16e10aee0468c62856f02342d142b3811a0de2153c08d19850a8e0468da8853302346954295811a1c5a144c08d130500d60468034850b02343494283811a1a0a140c08d07e509f6046867c84f7023433c4279811a1972137c08d0b0909ae046858284d302342984261811a149a12ec08d0999095e046846684a702341f141e9811a07a2093c08d024d03fe04680fe818b0234062424f851a53fa124c2931ee108ee2cd823b0a0e1404622423b86ba296a11cc08d1a5108de0468a12845f154c9be835b1895071626281c4845b0ba405b422b96ce232c4ca422983ea32a2113cbcd2b1213820dbc747036d0846487800712d1082e0c1820b148a09ec500420b823a047c5a84209897a12fc05b4207a6d600ba02fd36b198e017a102c2732801071626180b682cb02341458d8b005e0f0c1e2800d0aad05760f781650f6a1edc3d58799038a0572020c04108a508062b98ae883db161c6b38fe4839716dc10040ab88e21b62039c29d090e352a034c0f30006001c06f848b1016)) (q (ReplayFast.packedGroup 6 0x348c2ff826c81d73bf42028dd31dc903a603184332151026ea558135001101e623d863480ef0cac0828e4a80c703ac8828063208a09040ea4063a1e2441403191070cbe16dc8f080eb00aa2dac7f293d5103e47dc074406381ea018c3c78eda80c747849fe8fe527aa20943c9881b2342026c03c82ab04fe03d403190830072092487880eb04e2096c03b93b725d22bb4420836721ce060c16c84270f3a040207ad3fd2519026e07581d501d6080c76d803b0136478488293d50482206c82291a50346291c20a85dd24fe1d1430d866b01e9080e03c806f23c203ac5b58fe5220a09048228063210609c4974866b0cd2186c20a85dd10be4342074c205210603c43c880e90ff507565b58fe480f3441407580df16d603cc7f28edb03aa16e4056908304e201e48f0932a83ab03ac5b580f30006001c88290f1220e197c3e291e115c1068e873845508de4f4c9ac9082832f065c0d180c48147028c41c8f2f04e23d220e3c0f30505071609681b4836703fc1b9826881730acc0d380b8820b0ba408241a996ce1b2c0b7831282270c6c089416ba4f20bba0b4c44d152101968f388f3267500267af80091ed205a473d80651ecd05a67b380091ed2072c40f91f702d23d0c0b2865f081a16dc79a82411e3e00fc0328e7b1a66208440e881f110a20f48fb81d502d2087c8c68f43016e165416c86291c023d3433b8285038e0f0c65e8f6480cf00fc08c806680cb197c309840d00ca3d0c2fc80b7037e3d9407980b18366472a032cf6900ca021c07991ef26a6324c77b4065881a197c2d98f1f04824f5479a881f23ee08140b28f4280134ff40b580091ece06a47af93fd1e3e018c7a1878f1cf609c47b385b900aa072c974881b104a01cc8d0879300e202c40328f6480e31c9438f829904360c6c14982ba8013018c7a180090f1e39ea031c0ad0d56348a004d3fd001202dc78f8f670b7201c47b281c51036018a0e2cf6527fa3c7c02a820d2342019431786270e4a1c7c11c8293043501961388079038a357403282d900e6060c1d083a306ce0dcc1e2825b04fe086a038d3fd1e3e09c403c85b908823d7c7ae81cb081a4ba440d84a905b246840c1872900e248b2058d3fd1e3e05943948f430c6a4fdc13888f525a6060c13f82a1016106a62068f5e81634f5440d91a104e202c412d414986de01ca038c3670741004e1b78d59010e371c2d2820305aa513c0d4801302920a2403842c1899e188c0d540bfa3d20ff42ec80be800b056400242b7856e0cac23d8395072e0cb215bc395087108c60078019046220fa152cf9322210a3e81d8241217d08de2508d5723a505ee1218fb0815712bc3e6400b8156279432b80df05621b049fe82ab0bd6002c1a48a0707260e4431a8a65139617cc0c9866714ba4af452740ab854a17ac3b286c10cae037c45f83df06a60aac9fe800b15e645d457f400b81be0ac415583c107860f1487986ab05463b7c04f816f02f638ec147934d18e20e1c055800b046d0a9606f806e833345d415540a580a2014c0cc407b81be01ec052429b8c461caa137cf290992406a12fc41d073606dc9cc422d85ce08b212cc31f0189018e2e0959e8043018c13480210406043a11dc08726a508de551898d153a2a8472889ca844f13e4155422186360a6a10dc06b23fd080e146826680c70a3ca6f40018002018a0fcc00110dd07268868fe705c642f20dec8c5040607147c541ab8c06001ca038637119a06ac0de86e1082a07241f3894f13aa2cfc0758c1506a629120e4c603000e07220dec603000e06f40e4c6ab087506f620993f7261e07220d5c575037a104c0d586031ac24fdc12980070d56345c0e4d36b23fe007a0dec42d0c06358400388cd0c6e171c37084150aea06c40d5856b0a660f24355894f04f6345c23483e7033e0adc59f831d10d60c0c5a84195957a0afa04dc603013611144364043881e16dc1ea40018392249449f81bd000212cc49484c9032900060de8925000224dc2dd81c9127e15e40218941007207e449483d7103646946a2892f088608da0fcc0391ae1010e0e4893f037a2494000893703f225740d98043239e206c8d28d45255a24ba0fcc1c9043624fa0dec925000224dc0e4893f12a207e41f08865104206f20fcc925039224fc263840312b907264928001126e07244a8870f03f107264928001126e08ec494825f123609644a082770442257408681c9125e335c5c288ff09b60b8c49082c725d107262dd857d044e072212cc925000224dc12c8221847624a404b8579099208842998c4a84b324940008937047624a412c895c84bf12f412f895284b3043494b423b806635c211bc533181d089e5d588370fa216ec13b8258831314dc11b4001831224942e080010392130c4a8822712ba062400089250b8207242598a8f047624a416082a504de4eac26d8cb103cd0b1e2028952858324942e08189000207242598929151e384c152c66b0cd20b6c137c953080a2482000c001127d08ee0c480010476249212fc57b0d96103c2868853079d08ee49f891b0b8212f40e44189831224ba113c18900022494110c93f125e170426481c883130004492893f12a6062438281f90e5225420c4c6030312254422086370b8e250412288cd128d06262bc896109862084432855d030606244ae93df12820914738894683f3) (q (ReplayFast.packedGroup 6 0x41c4a2f8243222508ce8b388cd048a444a113c5130dc1088e59f806284370cfc3bc421986962a42109c2f305b651120fac00b082907361e182ac80e701cc11a82dc835f06bc26280a2836f229c1b18062836b0414173843105be249a0d7c83504e209cc13b8ec0834f0d9495941a3a6f221240314195846223720c8c0dd034e007a0b8c1bf0b1e24d20a9c10521a1044e0e7835a81eb1cf40db40dd81e6472a006c1cd0019034e00382b2819b0c0405b40c586d229d203fc4c907d501e63b58a10803f03cc151400b80f2044c0d193fd001601e433586690006107410c841307fe008c355894f018a05ec00f823f0c4a18ac0d7803709920f542f1881b0fde01fc13680f506ce064465189890762054a03fd3fd00f2002c011817b09920ffc0d18669003e06bc2f18003129e1aac209802f0e6619ac20e81eb011e0d740ec80cd00fe11040b8935f12061be406940cd85da06d437440c580f2000c4a784130346002c9fe802f0cd619a401180550f1e065406280cd0a2d009e1d18027073d03362f180550446000c4a7841d27fa07cc57c8c1117aa314404086250c56204406682390faa4924123859f042a20b45ae40c58cd619a4062817101ba18f42258a24834701e4001800b0561054e1478fc881bb19ac334826109460e3c1654079936a002c15880ad005e008c9fe8079009e121c081407980160ac401193fd00aa050cac2807901ba1ca44b792b5297649240fa8ad70745037603c800b0562037407980552b0a050ca24802f04fe2114011844b0a3a2af40a981a3058e4ad492441a38016008c55e8143015a08cc23d8cfd09c24d7c47e88d682a7054c0bb40798016008c9f8924900f2147206ec0552b0a050c005802f04fe008c9fe81c90e2a03140bb407191b243ca013c3730605002e466800b00de001c14f80270dde14646ab818525a6040495a4027801601bc14f93a1004d002e0058071078a4e840f1924905423792038c0710dde204a062cb330d76091479e40718016092402a83c300060a8c1e28113129e104c9fe807104ba0284a4586ef0632145c12483c3078a000c20e82f107560a4415540a187620c6c0d9400b8226000c4a784130142002c06e81a3018a0b3a0d1c0030d5638ec4a781a307860a8c9fe839303ce522c377821281bb02840058003129e0f14334826b018b1bbc6ab8516801702841e18003078a044c4a786ab08264ff41c2837106e6002c1508669058209ec1d8846b063a0374062400b870a08dc1c481a30556079c9b582d30dde08fc0278847130229ac00584788427089c027835d0db221043ac89bd013e0d4c4dd85eb02dd068e1e2839507220e1c13482d50cd2165ca6340a180060f140d1811327fa0c0c1e180a1129e084c10d8b5d046b041416f82eb1e3908aea9d81ae84374ff4181807316b9084e10984c90011084e10986df2a760b2c4bd421384260c8419186b903be0c3c42341a382264ff418183c300060a8c1e280a10d56104c10d8e3b26ae181494483331c02017c1c482a1050a03140f38a6f061e096c4bd830314aa0d7411581a31535086e9fe83030006086c11a817f0dba54ec55e801f083a06bc4b682ab07520e8211ac3030012026c0398981099229e404f835c84371074190832303ae077c3a3874f07060a741d08307055506d614c839881a7152c2a4874701a50286050811380060df2064c35708c10286001894f0d564ff410c841307fe05ec02a878f0492348c0ea80a105564dac148810103ce18d495a9249078a0f0c1d682f101920c0c1c88385063610640c080ff0a7a0eba064c0c9024a044c0d940c9860a00b405b80fd0192031418f80ff094a06d464187f112ee0af489e911f2262404c782858f0e6903260169453112a0ae470340a1a7fa05ec02a80030d5609244a7841d08261dd415080a1046a4b4c10d85930b3a032406e83c30eea0bc428b43af8a8a112a15cc36719360ae20dad35f08824e440da83a081931dd4716847103be356c43c80c904d10b0612e82d303661af416040c98c064c3c334877506060e4c1c281ab04d618ac21280c909210eb61e182d905ba0974a2782d303660c74062437b9e4a09147bf42a5845e238a0bdc2a506f609140bd423f801208fc12282431e3108fe796823f1e7d0eae15083c500aa086c11a92d3062a18046ad859327ee488c29f86d687530fc41c142dd816e049416e8072874b36bc6ef94691ed90296052923887333b7c0b792e8871f14d426e827a871b0f044a5438187820b9e498810505ce3a821bdc4ff20490dd604f89ab0c2e26ba1a5c7d713250d164c28af084a7094c0ea420b952204d41058008865b2dcc534834514190c9603184bf00110ba617582e91e5d09c6788827121590bbe6c7916885cf0b7c74642e39116113216dc10505e500e601c86da858f1dac4b680fe83931384081407780ee072215dc6b5107d0ace32486471531003e00c800f10d203cca1d8252853309c4495428985420e1c51942838a3a018a12dc923284908360818476840b02d4101c6d9023e1d620eec0a503ab07740364117807e496402a811682031dbc080829f0e3e2d0a080c20d0ede0aac149805503aa189c3178239020223220eac2ab27fa0a2c9f8924907820e5403c839301762aac0a187ad156a183484f41a3869601ca080c5db0b3a0c9207ac66b0cd2) (ReplayFast.packedGroup 6 0x166015804727ee01644668057040a0ff46ab88cd0dc2554c0db40598cd619a446680570056001c2ee924900de01845f380d90652016405f84e71af206ca030c047035501662ee88cd2492015c47c8be701b20ca402380bf09ce29f417b827b0c1206f4608402b8eda1c7c1408729053618b433482610de23042013c02b00b204cc0134059871602bc38140478cd619a4316862b03ea016402380f1062a17748c0885f04bd011e02c866b0cd207d4023825d099e1764003894f0365011e0fa88cd082618943158007083a01643358669043a011c1f688d50b5e1a043e0807307922d72023c1f5119a104c312862b083a0164023821d00c201cc3e588ec80c3001c0fa84130f8101660fa866b0cd218ac00388cd08262dac02c825d0f820c0a02cc0070c5619a43358059119a07d420986e100c22dac26782810f820c0c1b988d280c307d42098b6b119a355c59f88ec80b307d433586690c4a18b4315841d119a0c542ee806102f246042d7805901ea217c05f8eff03a6075c0e78441088a10a40e2839e815302d44de85090eb101fe28b822280d7000c1554047919a301a00bcfd7008e233400b87051f920494366807f1e3a0adc1fd40478b6e233405480170e523f5431786270e0a3f2474687250e3e049436684c300fe258478e8821056e2214197869705b219bc33a8fd1021a011c09c85ae808f01ac1218f9c802f3f3c0558017119a3f24054840d017611042238fcd1d1a072c40d91a304863e7447c8fcb08ae21d402392388177005c20681251faa130c5fb40ab802e3f3c0928f1d099223341818073081a2d2a00bc0bb1faa0a8c00b81e701563a3400188cd1f92049436682270362083c2598e731fa1089e0548fcf054611040928003119a005c11392431fa212cc02582af01690a8e09288cd1e3a0c0c03984c916b902ee09284c3119a3f2400b86cd000602ec6284235919a06663708c508157000c1ff8125119a02a422284471f9a3f5426183cf103620848d28885015606647e88ba118be3eca0cccfcf119a3f2409286cd002e000c46692430332089c23c40ab9faa04942da8fc90d9a3c7418180730bde02ac1138abd0a9a3f420d2c15923f902a600b8635024a1ca43c18fd4802f3f3c2068017119a3f24335800b1fa61b441218f9d00aa0cdc5f68415062a02a200bc2a31d1a3f3c33586690cae23347e48033081a090c7ce800b1fa61b4400b85cb0b1a133c1308125034a050c11a8408854723347e482430f1e3e7214ec7bd0e59067e153819f0add08261048aca84df082413742118b7a16dc8a4418d979a013a09dcbe9004604ec03e8d5f11f2013a09dcbc9042203448d4953b1492526c6138351051e092409d8d571701059e0b3818c851f282c28d8062850b0d84532412f825e314a0c4c189094509e6466804e834f03940d3427586f60022138c16511f6013a08cc775023109ae02b81d480030b94000425b80c644fc121905684a3000c07b808c848f0c0c1c293be8473018c00484ab09824402109c6e10f62084c5b3420f95362bea106c03d08c2075200cc019002207520c9c2d904c5059ea79811f024229ea084ca49068e0cec59d40d38eb20d4c4de40bb8562012e0258b2f01762be2025c04b152e034c627819318a604240b386eb048d064e1c980d282130e145d640bb80961aa454b80d3136629541078c4f0726314c0c98617189602ec08492bd186102ee05d814d0aea18d478840d3809604d452a8a9716ba04741e082388097012c4c78391132a313c58e8215070e0e541e089b701a6079c96586ef133626544cc82d1056a3f22069c3c104a1012e1c88b5d15f2085458e80d300960832128c5fb29b1012e6278ce30ee60e1c155804b0ca61ad455e80fe848f26cc99a8af88097012c05a4239963a0022110c2211aad05de0de8176846f281c19d8b3c841f17cc708420d9dee3f820d0d175005d026604c81a0840b11bc0174119861219b2083c55516c503ae00781d481a70d6464f40a581a609e2048c35300c501f61ff806f07ba0ffc07988cd046e08e410280eb089a114c048807d041e50d404981070aca158c28a8955007a09444ad407d81e60ffc46682370472001c10680eb089a114c04880a501ee11d420e8ba700fa0e92052c3ff0a7650d423a80a507490246079823901d6114c22683ff000e233411b80f7022e023404e80910a7650d4904843681d708e41ff8007119a08dc1068e8101e60814831824704b6045c01f950305760cd414f877315da046436e8c1904ea03aa12dc3ff000e233411b820d01e608e412d862108ea0e940a1804e84b729246d783ff000e233411b820d0472418c07980df048a0d1c258424787fe512211cc00b07b908de270953b040b0ffc28e83dc81a70b3c069830a80db00f49f181d480a310c413b88e0803708cc028806d003504c624394d680db000c1ff8b6b1dee517c370803f022e07940ea804700da458483791270ba62cfc893916109960f948d183911036472c59b8f14819b529c031406d8dc201b482690e32336018c05b8209191a206c8d191970996285a036c24320ce1b440668159097e2962028c01b0006045c20982ab26d6517c2fd924f016e08148a5852f21ed006e119803f00da014402980570036006477b806f02620e4c1a18ddf0dca0274a9c815a8467459c1199027022e)))) (q (q (ReplayFast.packedGroup 6 0x10c0948005001e07c401680070eea07ec355826302fe0ccc00f82891cbd010e4da800f03e200b4015800700c6010c15081fb070e1aac00f8267071a529a021c007001e018c00289b503e200b401594a70b1200bc324894f282a02249b0942d00e500b6015841a801f00ac09480051dee00b40078775054207ec1c3866d003e06741248956801f26d42098207000a010c065800f0116075c0e7802d000a3bdc01580070d56071c14e894a8117003c003802d000a3bdc015894f0d5600c4017874101120a74146819a811307ac4a5400f800e07cc0168089001e4b3440887ab0086001477b802b025213dc0658a490452058c09e808b17020c9c145802e8117252c01d80b8801f003c0478c28801f02240218005001e0cb45b48043001e00b40028ef70056001c057894f005e5054039942d03d6022a057c7410061003e0158129050e003a044c043005604a41438bc90112003c5f04089800e2f2402184f7000a1c145ef951f10a2022405740438ee200c2016c02b0c9a00ac0038aed005a1dd40fd84fd0cda1aac00f86430e5900b6576802b02520a1c021802d001f07a42b4800f0a2d00b600380050f4a07cc57684f7005a02264da802b0252104c11881d500760b8c2294043936a104c10340298b16018a002c02901760e4406384f7072e0e4400381f3005202ec00285171aae1eec016cad3160e2be45848081102222743478339157d00a60148391000a03346ab80bb114d00a60168005019a355c4da8391000e00ac014819116d6165401786ab006245d43ae872d1792292432888110f5608a45c04029805a02ec1c880430236022401e89b50056001c0ea8029030e114a044cc2717920ddc5244043936a03340168063000a00ac09484131aae010a007c41d0056112422980890076003c0e1843e815f07cc5178bdf04362dd2021c39106060e2c9df84f516661bf2016c007083a033427b802b0d5600b401e804324d100b6003841d136a033427b86ab129e00146ab83910176229c01583ff005a0754021c63900ae02ba016c00909ee0b640c1802d007600fc823854f12960c94021838b1796209413680fd0fa2169416b90c11d8e1e847e440e38822341a066c02b0176145c59f812900c600141c888a7064603345ea85f705ee126a066c0bb0a2e2cfc03180cd069a298a066c0bb0a2e2cfc1a78062817700ac326400581760012063c6b7019902ee08b800707221e3c4da86ab005e0a4423182490056104c326847110ee252c5768453089a1cb4445836c800b26d41ff80070f1e045c1c8802f0522118c02a926905b2060c01580bb208e0c0c06388a7049a0012063c0bb0f1e045c231802b1346018a002c6b71d7e028c0d78004817701543b88336815f04a42794093805604a2010c36f0041021e0de80c680e300ac689401380e2000600980af012602ec000802b11ce021c08c8022817702bc049801300560c5c0578093002600ac09488e721e60c340438d130232001c01d80ba8163059402740af81620a84011802b0162039415080130d6e43ca047c76d0063001c01581468027023c01580b125661d740498031012e0a840098007048a2b4c4c880e30775023e04980b1006202bc043828d0516023c0cd802b0162039404980310542004c20e8241048a410c01d8e68815f023c057801304e600ac05880e5012600c41508241205e0a44122819b1d920bf2047c02b016219249b0809300620a8400380ed03b232ec3c7808e81db00ac058864926c2024c01882a100260a1c003824504761bfc17e40b1812600ac01787750cda092413c40138002024c0098f250056001c36181ad011203b422440138026001c05840bb8196229c35581948027024c80280bb015e024c32b900b023600dc0df81710bf20b6463a80131f7502ee05d83ff2a0902ee0498de6815f024c01580af2011024e0c88092815f00ac10b878f000302ec00083ff13690006049800104e2024c015865700b200cc82383d3103e47dc05791e72292402412290f4815f4b547dd4093800200ac003865700b202ec0498211015e055c40f91f723ce019c84085f72336428483a84591e8902be00383ff015d024e05d8001005643d48a4802f0eea19b41248092817723ec000c02b0062000417d81a68003000408b8030800300ac05d800121ea024e121905a800300c40158ef70422016401980bb136a0ffc1e9881b2342039409482a104fe4cec0008a25089a024c121902e81273bdc01f8093032a229a000cdc321ee0bd418090b90002002207ac689267502ee015803101ca0a8413f800700b2452405d80f521e602bc00e40f585f6464c10e835f1efe452c18291cf103646843f7933b0eaa427431490ca817700ac8a492b301ca0a8413f83ff02ae206c8d0933b213a1e8c05d802b0252001c879803f022655ea05dc2fb06c900c61508023005626d41ff865700b202ec87a8fe1017e00c408a804f0bf20a2c84040bb81ea0a8435b802b054202ea07ac02b01c902fe4d890f481773af40b28023009d02be4e0807c815700f40ee4059919a3bf476b82451d2a045c02c406187fe357c03e405984863aaa023c635005726d40fa800b0056001c023806100dd011e003806f119a4ff40158007008e501c02c82a10f82253c057883101560b4c0398b52815f001c4a78b15182102ae3e0894f2915) (q (ReplayFast.packedGroup 6 0x4c609688cd0dc2018c84581a9119a422c25e82e71bf605ba05cd3fd008e2334370812d0056084c237808b014a01d403981ed0f9e0414225908b0e5202e2096c12d01360b4c167802b03ce0e2403740398056233430980630472313ca748857007104b6015801f023601a446681331aae04c42cf812d0ca6535a098c09b05aa0e2401592b5119a04cc6ab83c3078a00840984133813609241e280a0825b00ac0f3876f04b90496023844128cd011e0058125008d04ae18986991af904a63c2890d22ca1b3c8ac4125a7fa00ac466806f0dc22bb461381ed042a0e4c5a9405195222bc404f8050823700ac0374119806201ba08ac41326d502ce0c0853701650226002802b123e045c124866d0eea026c12482ff005e0a2c04440b1833602c2089c97d1f69011608a8113005613f43238d19082a00140f2804500c6020c35b806300563afc0b288808107020ca074045805634640898045167d045601584fd0045044e01584fd1a32068428b410d919a0012001c003040502a600180a8804f107401340678006019a069c00301a5012e001804a8207000c0e841018006073207fc00306e903f6001821880cb000c03240f7800610aa079c003022503be001824e81db000c0e040e980060802072c41d0259037e00181fc81a3000c46040cd800605f2065c0031055031e00187588173000c3ab40b580061a7a058c003283502be001818e815b000c55540a7883a209a052c00316ed027600186d88137000c4a7408f800602d2046c41d04f9022e001884080fb1074a54407b800617ea03ac003137901be00182b080d3000c1554061800607fa02dc003132d015e001899c80a7000c4d44051800626b201cc003136500ce00189868053355c16484a10b4a165c2d6845c803f000c037401d84c600a2009c43100a2148a003c3930542007447d80070a2e00ac0948528800f0a8447d8ef7072a00ac1c480130eda001ca6a8a3302fe1aac08c801e803b0a8400e802b0712004c3b68007078623ec1ca8ef700de253c3558267007201cc0194039805645ec13480a50c8a09246ab94d680671b842c489c91d7e52aa00fc94b013500761c982a1101a04d2009c76d00564acc40680dc800723340098003174e46c4077801d1ba6015c0f281d5007a007c019953b0dc2172436e85290ee6014c01c859f28a21662029c02f04fe001c181813b232210dc38a918106320b341704039805e00e42cc839b09c62d4c0a4805a807304ac08483c505de0fd447281b2806700cc00e8003003e03cc22695ad08a6004c6e980ef00724b1ca5d84e3084a067a01cc01d0006007c07981e50026374c027806900ea14a4914810280671b84009401f811e004a00ec01d01ee03bc0018ba70026007c5b595030b2e1b8402981891ccd007e00f807d0072072410880f300b200cc1e988250f26000c06f804f015e050c4ee8add014e047c13a4039aa76004a00fc01d00fa03cc0098003000e02b4005872927fa557c31a92b50392110402c81550072013c1e9816b104a1e4c03d859b09110076009807d01e6000c370800b08a62fa2009c01d0006004c5158b6a8027007c01780f3003a004c030808b02064dac02b81d5007a01a4017827f01e6001c388894b00161ca40bb406180062b7c00e80030a3a03a200fc003003a0a3c009829f07260e2477b8a33274201a200ec0130006007403e801f179a0a7c43b401d803a0e4c154401f800601f40f28379081602c2009c0030026040c06880f300322e9c8d8801f053e061498c80611aae023404e80b909a232844ab840d0816002c80b40b9802600640018ba72362007c030808d02060a7c0c28068813b004c00c8003174e46c400f8061011a040c14f81851aae0e74034408d81ee040c0018ef7007e07940468639039254440af854102b5018600f801300060a3c505851b00c2123c51d406182060a7c0c2807d03ca220200fc01f02da21dc074401f8026040c00f802f26d60794001801d050603cc0018007296a0c44034401f805e4dac02b81d5007a09fc5bf8007001618d44b781768027007c0098003000e46c4030809d1bda063414f846f0ca61ddc16280ff009e1774963815123d20d0c12e837f0a8a2de204ed36b030a013a030c003007e079449c874f09c1007e009800301ee007c14f93a1009e079404684e103ae1d3c198851d04b5007e017936b03ca460402740138172001c00180f300b2004c45390f30aee022c00f8b6a8027000c0798013000e0a7c9d0809d00fa01842f6941921e64ad418b84d0813b000c0798007009e4ff404e86e51316452205cc00300260fd403e8c010bd643cc00e807506a60aa414f8385037102c628e88ec8117016405f80ad213d004e466808b000e2c1400980af81e602c475e40138026023e00586e081174ff40798007011603dc5b5801903ca000c04680610b2a4dac4528bea811723ec0798007005e004ca9d803f03ca000c03087bf013a2faa009c013000e2c1414f88fb0116023c2b68007160a4ff4079800300c2016451e8c0506a6010a047c007009e09c407992d3256a3af2045c393053e23ec0038ef7009e09c4079818502023af2009c8cd0006004a00fc01f0b2a16a40218e0104a1010e53f90f4803f233405685c701e6427a009c00710b2004a007c03b04d500160078005005a010c06589b50056) (ReplayFast.packedGroup 6 0x45c10681e50032026c06e8385078609b412987a9016601f40488dfc8017002c001945f00ce045c10683250412090c94c400b8006517c0cc40038006002c46680290826008c9b58047006a2dac2cb803b089a114c08b809b196e145c4458847099601ec2418dba807700d401f80ea806b008c01a803b01e6026c38680d7016100d64668035001600a4023841300464dac0018019009e01d403d8957053a015a023c00b080602ac22940358f1e008c209936b000e000c1e280290032002c0268453089a2334209888b03c5000e00588cd0052104c28980190046001c076936b009600d40238003009e01543c78249009a0afa001c00700ea000c11f878f02ca028a023c0cb00d9000e045800302420e440404035800e012c076809b1dee045ca9d83910596083442340298052021c08a802280532334023800b097601640148395006a01e41c9820b072601441a480fc806b0164055839507263bdc05780fc8053026c00c800b0976104c011936b0052014c025806b03f602341c8817500da019c45c84d5006901ae524820d029a2a4408f8f7c80a7016403b8a49013243cc87a8093014e01ac029409987221832014c413097600a203bc05114922a445768353013243d2014c0ab00464dac00c800b00b215d465f81fb0722094c03380351d7a02fc0778ae502ca4d340848029196900d6011809b009e00d403b40bb85d622443668cee815f2334461407f80fe01ea037c12f0c2e01ba03fc07f0ab2022202bc0af00060022000c00100ad000e0008002815f0004069404b8002012a056c001189d029e0008344814b0004081409d8002040200dc0010035026600080fe8127000406f408f80020342045c001018d022600080ae810f000405640818002029203fc001013901ee000808e80eb0004045407180020a5a037c001068101a6000951480cf000403d4061800201d2029c0011849011600086548073000461d40318002299a016c00114c100ae0008b64804f000450c402580022e5a011c00100d1001e037800180021db400380308003008c1e080230542000400f802b017a1134663877500721d140138643008a0064012802d0826014c115851680a7006400f8093017a00ac48f8b17014e134401f8956805b0a84000801f005602f42268cc70eea00e43a28645008a1054a6b802d03ca47240b084d0804f000400f80230eea00e43a286430126043402283ff017a00ac00c809b004a4dbc00480e3104a1f44013803f03ca08ac0538264804f00241508001005602f42268cc7021a1a1c57c8a7106ba37dc5188123004d008e011810d000200ac05e801f08a611342b7853b00a6195c05d807f01120834030802f007e09fc20880c506ba03d44ad811280a70004195822b10ed001611682e9204d000646680010176309c1a98a48800302f4038800501020004029801f008a0a843ba80390c8a1d1457694d7082602d476a80871d4a3b4c03388ef1d6d0206029801f05422ca43ba80bd0056247c61380390e8a2bb46ab8b81067a089494d904b1d4a019c13b8f9e80a7007c02283ff00e202f40158bc9074e00140b494331492030420880cd123e309c3b380811812014c4a180c30daa07dc0a0813f0131033602980c114920014a19802b017a01c40b4801f008a2f241d38c091836051436a80810176309a060c0bb144901c60388aec80c301841294071803201c4060843b0b2a2daa060c045003d01c600f80450c42233405e802b1296255c3a2807100721dd451240bd919a001406e40b9819a0a5412c823c801f003c20a407d8e9e557c03e8b3e810f00444a5816506b9005613b933b002a23d4060818b03de039a035c3df1811016e02d839300d5016e27b806b072a001c0258ab500b6021c53d809f02ce057450340a981ba0162043c0110ed6154439586f5020e29ea03bc867156101ae3b58118808f00040374039805619b2013c29918f1005e91480118016007c05c80dd00ee00ac0f3806b015205440a580170022170c01f802b119a00f4a45806e802301dc01581e700d602a40a8814f0296075c05c8017008e233400882f901aa16542e386e11772522c01380bd024a021c01c40d583be075c0158d391b8218c2054c0b9041a01ac03b802b03ce02e400b88cd01aa4724278874727fa22841e481250a9602a206ac06b00ee00ac0f380b9002e011c46693fd023601a406e809b0946044429f824706060f141e18220817300ac00b839100dd01ae00b80770056079c08d807700d600ac24e80b90a2e0e44025856f0e860fec00f8077017200ac035811b072215bc02382f9082603dc44a40cb81360e449b740b980d61274466811b00ee01ac1c8856f0de202a6370822f0252314203bc01700560e4c037406b805601bc0358393002d01ae023801f005601a495e92b50016535a02bc8ad00ad00d61e2801d8526028200bc00b003e005c015806a802f007c46686e1025a00ac9fe8213002e01d405281ed0152054a00bd3fd002e0a2c02392bd08de110491b802b119a01bc1c383890549005e9fe88cd0dc204b40158213002e2c1406591750039005e02380b927fa04b4466844101aa04c401a8077020a005c0f682df203612e411a4035a7fa00ac05c80d5008e1104098812d119a084c3708b67014a07b48ba80db257a194c03783c3078a091401a870116b9))) (q (ReplayFast.packedGroup 5 0x6c412b80e5008204da009c011000e005401d87910062114c75e801300620f041e28037001200fc08581b4802b181c2eb801480271e4401883c1078a0f0c0d88013072615bc047853b0a72018414a953b057d00ee0058255000e1e4401d8011078a0f0c009803708421b34195802305260a44093803f07220e4c02286ef250a4922022c01100a2029c30c403f806e0cac00480a1036900ee3c88011006e0cac002801e806f0e3400340358522008a018c7cf07220fea015c02b02e60214a07402b81ba07ec0e3402987260022010c05b0dc100260038021004a002419582370d6a0782012c003003d00860048b25140d00264668b5d001e008435f80088043003c5a6802b099217b48884019801e007a00ac2930089002e005801e800b003c0058003002200541378021004a00140188018804b000c010841507b20054005801103da003c1ff802504de00a405b8f2f0cbe2bdc2044029804a09bcac58029204e00c632f80ac805300dc1ea881d0efa208442a8885116a1a6c05d86710ce625c432f865b0cc20dac0ac8d3b03f203ec1df850e804b09bcac590171e5a40940dd836b2a660564ac6844f01f219bc9fd901080430054005800304de07b400783ff1e4a400c01b81a480333cb41759024802b003c005800300220ffc00a81a3045a006436786d104124c2c139817b02ca42c200cc245045a08249858273110205948534015801e000c00a8245041100560018198801f003c00a800b00221e3c062400f802a0ffc012800f0052002c008800900320bb41194019a616252c0b280c4802b0ffc00580150322003c01288e9104a1f44014881f23ee206c8d085c5000e3b7c3d08065078a0f0c16c8ad10042421a00ac025015a197c0078241001e0ffc01288e9104a1e4c40d91a10016000c027841500aa03c484080150e1a0162007c003001600640078e8e8033026c00c8029004a0ffc00180110016018c0188097001200dc7f585bd07aa208442a8fed006a3ed44a584650c3e04743488510806b01cc16c814923e100c600180110016025c0148009006e00941ff8feb0b7a0f5441088651fda00c47f3885b0e1e1582018c09b00c600242de803707aa206c4218821110a3fb401d8fe3234a209401a803f196e00c4251403f9fc63fb468580090cde1a1424a953303b60c0c7e48b5b0092281201ac0351fc500eeac688b50a061e3201ac49f170a00c628f896b1fbd00a601e80c903a900960018063064a12f425c80ab2219006e012833b0061002e005945f00060044003801b00ce00a46c2812b01d2083419286cd041100a6033945f0006002c0038023007e087c2ca8ef70022) (q (ReplayFast.packedGroup 4 0x273a001c01f00061b82006c00d003e00140168347001d0036004861700220034009400b8692003a004c007001600241e080050326003a005c01515bd002600383c1003e00140128b910496003a002c8cd0012001c00f8003001e002c006801111da031400c80170c2e00a4002401780d2355c00b4005800e025400282848033001c01087730dbe01ba004c025000e279400c833b06a62afc5c88b06800b0d5400440018036001c04f8023000a00740004005800a008c044809f03de060c01386170ec201fc96c4027800a008c04f81ef030600e406180e10f2e1ecc03f92ae8047001c005809f001a060c0138022803b00ac005800d0039009e3298083003b0f041ae401b813e060c0544005800e007c04f8183078200141c98009001600c401e918b0701005e00d8353067a009a00ac3ff003d004e00580c4801b1e3c008800d00261132006c00d01e2004c00a400d8026003400ac01501b2021a00ac0110f1e3af402c88cd2336010c0038023078a0f0c00a8e0900120e4405a400d8516017c6c5800d005e027403883c50172033a00ac29105ea043c00e4013801600443c78791006e004c0518ebd004a3afc0ac802d014a0b0c25f91fd0bd61082009c011002600ec2148035002e065c02e8014802f00ec0098403000e04d41c98016802b) (ReplayFast.packedGroup 1 0x8cd003e003c0008005068e00ca000c01f000a002c00380090002003400f8005001e0d1c0018a69072a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36903 : (runProg 6 (evenMask 217) (s36903,get4 s36903 0) p36903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h48 h68 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7271 u122 122),(R u1 Z3 1)⟩,⟨Z811,(R (R Z4970 u38 38) u76 76),Z811,Z811⟩,⟨(R u34 Z1819 34),(R (R Z5784 u48 48) u112 112),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2731 113),(R Z6599 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z218,Z3816,(R Z7427 u104 104),Z218⟩,⟨Z1141,Z5136,Z1141,Z1141⟩,⟨(R Z2053 u38 38),Z6032,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2955 113),Z6895,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4354 u48 48) u112 112),(R Z7677 u122 122),(R u1 Z420 1)⟩,⟨(R u94 Z1331 94),(R Z5405 u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2251,Z6174,Z2251,Z2251⟩,⟨(R u127 Z3166 127),(R (R Z7021 u104 104) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R Z4733 u76 76),Z669,Z669⟩,⟨Z1493,(R (R (R Z5621 u38 38) u48 48) u112 112),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6323 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R (R Z7157 u104 104) u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7289 u122 122),(R u65 Z28 65)⟩,⟨(R Z915 u86 86),(R (R Z4993 u38 38) u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R (R Z5807 u38 38) u48 48) u112 112),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2779 u38 38),(R Z6632 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z268,Z3863,(R (R Z7473 u104 104) u122 122),Z268⟩,⟨(R u88 Z1217 88),(R (R Z5187 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2133 u106 106),Z6071,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,(R Z6916 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z475,(R Z4480 u38 38),(R Z7788 u116 116),Z475⟩,⟨Z1388,Z5462,Z1388,Z1388⟩,⟨Z2300,(R Z6208 u104 104),Z2300,Z2300⟩,⟨(R u94 Z3213 94),Z7044,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z708,(R Z4859 u38 38),Z708,Z708⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5661,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2532 113),Z6420,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z7179,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,Z7335,(R u65 Z66 65)⟩,⟨(R u20 Z974 20),(R Z5020 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1958,Z5835,Z1958,Z1958⟩,⟨(R u63 Z2826 63),(R Z6663 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,Z7576,(R u15 Z308 15)⟩,⟨Z1261,(R Z5349 u86 86),Z1261,Z1261⟩,⟨Z2152,(R Z6099 u122 122),Z2152,Z2152⟩,⟨Z3071,Z6942,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z517 15),(R Z4604 u38 38),(R Z7825 u104 104),(R u15 Z517 15)⟩,⟨(R u20 Z1405 20),Z5532,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2339,Z6228,Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R Z7067 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4905 u76 76) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5717 u38 38),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6464,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3463,Z7198,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,Z7388,(R u65 Z130 65)⟩,⟨Z1063,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1063,Z1063⟩,⟨Z1989,(R (R Z5863 u48 48) u112 112),Z1989,Z1989⟩,⟨Z2876,(R Z6692 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4098 u76 76),Z7658,(R (R Z374 u4 4) u24 24)⟩,⟨Z1296,(R Z5379 u86 86),Z1296,Z1296⟩,⟨Z2223,(R Z6144 u104 104),Z2223,Z2223⟩,⟨(R (R Z3121 u116 116) u122 122),Z6980,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4668 u106 106),(R (R Z7847 u116 116) u122 122),(R Z589 u4 4)⟩,⟨(R Z1443 u76 76),(R (R Z5573 u48 48) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6272,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),Z7112,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1787 u33 33),(R (R Z5749 u48 48) u112 112),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2652,(R Z6491 u122 122),Z2652,Z2652⟩,⟨Z3533,(R Z7231 u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R Z7276 u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4976 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1826,(R (R (R Z5792 u38 38) u48 48) u112 112),Z1826,Z1826⟩,⟨(R u113 Z2739 113),Z6608,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,Z7432,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R Z5153 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,Z6038,Z2086,Z2086⟩,⟨Z2966,Z6901,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z437 65),Z4400,(R Z7681 u122 122),(R u65 Z437 65)⟩,⟨Z1362,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1362,Z1362⟩,⟨Z2258,Z6184,Z2258,Z2258⟩,⟨Z3185,(R Z7028 u116 116),Z3185,Z3185⟩⟩,⟨⟨Z689,Z4754,Z689,Z689⟩,⟨(R u94 Z1530 94),(R (R Z5628 u48 48) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2511 49),Z6331,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3366,(R Z7162 u122 122),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7294,(R u65 Z32 65)⟩,⟨(R u20 Z925 20),(R Z5000 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1901,(R (R (R Z5813 u38 38) u48 48) u112 112),Z1901,Z1901⟩,⟨Z2790,(R Z6638 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z272 u38 38),Z3873,Z7481,(R Z272 u38 38)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5192,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2139,Z6079,Z2139,Z2139⟩,⟨(R u63 Z3031 63),Z6924,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z484,Z4512,(R Z7799 u104 104),Z484⟩,⟨Z1393,(R (R (R Z5477 u38 38) u48 48) u112 112),Z1393,Z1393⟩,⟨Z2312,Z6214,Z2312,Z2312⟩,⟨(R u94 Z3223 94),Z7048,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z712,(R (R (R Z4872 u38 38) u48 48) u112 112),Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5683 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6432,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,Z7183,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R Z7340 u116 116),(R u1 Z100 1)⟩,⟨(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112),(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R u20 (R Z993 u4 4) 20) u24 24)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5841 u106 106),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6672 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4050 u76 76),(R Z7614 u104 104),(R u15 Z320 15)⟩,⟨Z1273,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1273,Z1273⟩,⟨(R u34 Z2156 34),Z6104,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3083,Z6962,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z550 79),(R Z4609 u38 38),(R (R Z7830 u104 104) u116 116),(R u79 Z550 79)⟩,⟨(R u20 Z1409 20),(R Z5542 u38 38),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2343,Z6234,Z2343,Z2343⟩,⟨(R u127 Z3254 127),Z7080,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4912 u38 38) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5721 u38 38) u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z6468 u104 104),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3488,Z7215,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3763,(R Z7392 u116 116),(R (R u68 Z189 68) u76 76)⟩,⟨(R Z1071 u86 86),(R Z5056 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R (R Z5869 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u88 Z2889 88),(R Z6703 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7664 u116 116),(R (R Z379 u4 4) u24 24)⟩,⟨Z1303,(R (R (R Z5383 u38 38) u86 86) u106 106),Z1303,Z1303⟩,⟨Z2230,Z6152,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z7006 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4680 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1468 u30 30),(R (R Z5583 u48 48) u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2394,(R Z6282 u116 116),Z2394,Z2394⟩,⟨(R u63 Z3273 63),Z7116,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4950 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1797,(R (R (R Z5757 u38 38) u48 48) u112 112),Z1797,Z1797⟩,⟨Z2664,(R Z6575 u104 104),Z2664,Z2664⟩,⟨Z3539,(R Z7235 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7280 u116 116),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4981 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1835,(R (R (R (R Z5798 u38 38) u48 48) u106 106) u112 112),Z1835,Z1835⟩,⟨Z2750,Z6616,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3842,Z7459,(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5161 u38 38) u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u33 33),Z6043,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2978,Z6908,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R (R Z7686 u116 116) u122 122),(R u65 Z447 65)⟩,⟨Z1371,(R Z5436 u106 106),Z1371,Z1371⟩,⟨(R Z2268 u48 48),Z6198,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3198,Z7032,Z3198,Z3198⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1538 94),(R (R Z5643 u48 48) u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6336,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3378,(R Z7166 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,Z7302,(R u1 Z41 1)⟩,⟨Z960,(R Z5009 u76 76),Z960,Z960⟩,⟨Z1911,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1911,Z1911⟩,⟨(R Z2801 u86 86),(R Z6647 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z286,Z3878,(R (R Z7487 u116 116) u122 122),Z286⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5331 u38 38) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2143,Z6087,Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z6929 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4530,(R Z7807 u122 122),(R Z506 u76 76)⟩,⟨Z1397,(R Z5492 u106 106),Z1397,Z1397⟩,⟨Z2321,Z6219,Z2321,Z2321⟩,⟨(R u63 Z3235 63),(R Z7052 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4879 u48 48) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5700,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6444,Z2541,Z2541⟩,⟨Z3451,(R Z7187 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,Z7368,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1025,(R Z5033 u76 76),Z1025,Z1025⟩,⟨(R Z1975 u98 98),(R (R (R Z5848 u48 48) u106 106) u112 112),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u127 Z2850 127),(R Z6679 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4072 u76 76),(R Z7622 u122 122),(R u79 Z335 79)⟩,⟨Z1283,(R Z5367 u86 86),Z1283,Z1283⟩,⟨Z2203,Z6112,Z2203,Z2203⟩,⟨Z3091,(R Z6970 u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4634 u48 48) u112 112),(R Z7836 u122 122),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z5552 u38 38) u106 106),Z1413,Z1413⟩,⟨Z2348,Z6246,Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R Z7100 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4920 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R Z5728 u48 48) u112 112),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u49 Z2598 49),Z6474,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7221,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3774,(R Z7397 u122 122),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1082,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z5882,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2914 49),(R (R Z6708 u116 116) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u68 Z390 68),Z4146,(R Z7668 u104 104),(R u68 Z390 68)⟩,⟨Z1316,(R (R Z5388 u38 38) u86 86),Z1316,Z1316⟩,⟨Z2238,(R Z6160 u116 116),Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z7011,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4696 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1479 94),(R Z5599 u38 38),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2398 u112 112),(R Z6290 u122 122),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3295 127),Z7141,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4957 u38 38) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R (R Z5764 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2668,Z6583,Z2668,Z2668⟩,⟨Z3560,Z7260,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7285,(R u65 Z24 65)⟩,⟨Z889,(R Z4988 u76 76),Z889,Z889⟩,⟨Z1885,(R Z5802 u38 38),Z1885,Z1885⟩,⟨(R Z2774 u38 38),Z6624,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z249,Z3854,(R Z7469 u104 104),Z249⟩,⟨Z1171,(R Z5175 u106 106),Z1171,Z1171⟩,⟨Z2125,Z6054,Z2125,Z2125⟩,⟨Z2988,Z6912,Z2988,Z2988⟩⟩,⟨⟨Z455,(R (R Z4454 u48 48) u112 112),(R (R Z7779 u104 104) u116 116),Z455⟩,⟨Z1381,(R Z5455 u38 38),Z1381,Z1381⟩,⟨(R (R Z2292 u76 76) u106 106),Z6203,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3202 u30 30),Z7037,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z704,(R Z4831 u106 106),Z704,Z704⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5652,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2528 113),Z6344,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7172 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3686,(R Z7306 u122 122),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z966 u84 84),(R (R Z5014 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R (R Z5828 u48 48) u112 112),Z1919,Z1919⟩,⟨(R Z2805 u86 86),Z6655,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z296 u86 86),Z3882,(R Z7571 u104 104),(R Z296 u86 86)⟩,⟨Z1256,(R Z5341 u86 86),Z1256,Z1256⟩,⟨(R u34 Z2147 34),(R Z6092 u116 116),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3057 127),Z6937,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4548,(R Z7818 u104 104),(R Z510 u106 106)⟩,⟨Z1401,Z5511,Z1401,Z1401⟩,⟨Z2329,(R Z6224 u116 116),Z2329,Z2329⟩,⟨(R u63 Z3244 63),Z7062,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4894 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5708 u38 38),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),Z6459,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7194,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z7380 u104 104) u116 116),(R u65 Z126 65)⟩,⟨Z1037,(R (R Z5040 u76 76) u106 106),Z1037,Z1037⟩,⟨Z1980,(R (R Z5857 u48 48) u112 112),Z1980,Z1980⟩,⟨Z2860,(R Z6687 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4086 u38 38) u76 76),Z7652,(R u79 Z344 79)⟩,⟨Z1288,(R Z5372 u86 86),Z1288,Z1288⟩,⟨Z2215,Z6136,Z2215,Z2215⟩,⟨Z3116,Z6976,Z3116,Z3116⟩⟩,⟨⟨Z581,(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7843 u116 116),Z581⟩,⟨Z1427,(R (R Z5562 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2367,Z6264,Z2367,Z2367⟩,⟨(R u127 Z3262 127),(R Z7106 u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4940 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z5736 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6480,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7225,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3799,Z7421,(R u1 Z200 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5108 u106 106),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2040,(R Z5942 u116 116),Z2040,Z2040⟩,⟨(R u49 Z2930 49),Z6886,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,(R (R Z4288 u86 86) u106 106),Z7673,Z406⟩,⟨Z1322,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1322,Z1322⟩,⟨Z2244,(R Z6167 u122 122),Z2244,Z2244⟩,⟨(R u127 Z3162 127),(R Z7017 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4716 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1483 94),(R Z5608 u38 38),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6315,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z7152 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),(R Z4966 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,(R Z5773 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6591 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3577,(R Z7265 u104 104),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7273 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4971 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1820 34),(R (R Z5785 u48 48) u112 112),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2732 113),(R Z6600 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z7429,(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R Z5139 u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6034,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u113 Z2956 113),(R Z6898 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4356 u48 48) u112 112),Z7678,(R u1 Z423 1)⟩,⟨(R Z1338 u122 122),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2252,Z6175,Z2252,Z2252⟩,⟨Z3175,Z7022,Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4737 u76 76),Z671,Z671⟩,⟨Z1499,(R Z5622 u38 38),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6324 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7290 u116 116),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4995 u76 76) u106 106),Z917,Z917⟩,⟨(R Z1897 u33 33),(R Z5808 u38 38),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2781,(R Z6633 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z269 u38 38),Z3864,Z7474,(R Z269 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z5188 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2134 u106 106),Z6072,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3019 63),Z6917,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z478,(R (R Z4498 u48 48) u112 112),Z7789,Z478⟩,⟨Z1389,(R Z5464 u38 38),Z1389,Z1389⟩,⟨Z2301,Z6210,Z2301,Z2301⟩,⟨Z3217,Z7045,Z3217,Z3217⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4864 u48 48) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5663 u38 38),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2533 113),(R Z6423 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z7180,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3697,(R Z7336 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z979 20),(R (R Z5021 u38 38) u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1959,(R Z5838 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2834 127),(R Z6664 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4024 u106 106),(R Z7577 u122 122),(R u15 Z309 15)⟩,⟨Z1262,(R Z5350 u86 86),Z1262,Z1262⟩,⟨(R u34 Z2153 34),(R Z6100 u122 122),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3073,(R Z6943 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4605 u38 38) u48 48) u112 112),(R (R Z7826 u104 104) u122 122),(R u15 Z518 15)⟩,⟨Z1406,(R Z5533 u38 38),Z1406,Z1406⟩,⟨Z2340,(R Z6230 u122 122),Z2340,Z2340⟩,⟨(R u127 Z3251 127),Z7070,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4907 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5718 u38 38) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2550 49),(R Z6465 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R Z7199 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3745,(R Z7389 u116 116),(R u68 Z174 68)⟩,⟨Z1064,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1064,Z1064⟩,⟨Z1990,(R (R Z5864 u48 48) u112 112),Z1990,Z1990⟩,⟨(R Z2881 u24 24),Z6695,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4100 u76 76),(R Z7659 u122 122),(R (R Z376 u4 4) u24 24)⟩,⟨Z1297,(R Z5380 u86 86),Z1297,Z1297⟩,⟨Z2224,Z6147,Z2224,Z2224⟩,⟨(R Z3122 u116 116),(R Z6981 u122 122),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4672 u106 106),(R Z7848 u122 122),(R Z590 u4 4)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5577 u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2382,Z6275,Z2382,Z2382⟩,⟨(R u63 Z3268 63),Z7113,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4946 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1788 u33 33),Z5750,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u20 Z2654 20),(R Z6492 u122 122),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3534,Z7232,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R (R Z7277 u104 104) u122 122),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4977 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1829 34),(R Z5793 u38 38),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2743 113),Z6611,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7433 u122 122),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R Z5157 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2096,Z6039,Z2096,Z2096⟩,⟨Z2971,Z6902,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4406 u48 48) u112 112),(R Z7682 u116 116),(R u65 Z440 65)⟩,⟨Z1366,(R Z5415 u86 86),Z1366,Z1366⟩,⟨Z2262,Z6185,Z2262,Z2262⟩,⟨Z3188,Z7029,Z3188,Z3188⟩⟩,⟨⟨(R Z692 u30 30),(R Z4761 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1532 94),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2514 49),Z6332,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,Z7163,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7295,(R u65 Z34 65)⟩,⟨(R u20 Z926 20),(R Z5002 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1905,(R Z5814 u38 38),Z1905,Z1905⟩,⟨Z2791,(R Z6639 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z273 u38 38),Z3874,(R Z7483 u116 116),(R Z273 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5316 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2140,Z6080,Z2140,Z2140⟩,⟨(R u63 Z3035 63),(R Z6925 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z485,(R Z4520 u38 38),(R (R Z7800 u104 104) u116 116),Z485⟩,⟨Z1394,(R Z5479 u38 38),Z1394,Z1394⟩,⟨Z2313,Z6215,Z2313,Z2313⟩,⟨(R Z3224 u122 122),Z7049,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4873 u38 38),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5688 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6436,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,Z7184,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7341,(R u1 Z101 1)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R Z5026 u38 38) u76 76),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5843 u48 48) u106 106) u112 112),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z2846 127),Z6675,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4066 u76 76),(R (R Z7615 u104 104) u116 116),(R u79 Z328 79)⟩,⟨Z1274,(R Z5363 u86 86),Z1274,Z1274⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨Z3085,(R Z6964 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R Z4616 u38 38),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u79 Z551 79)⟩,⟨Z1410,(R Z5544 u106 106),Z1410,Z1410⟩,⟨Z2344,Z6236,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R Z7081 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5722 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6470,Z2594,Z2594⟩,⟨Z3491,Z7218,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3765,(R Z7394 u122 122),(R (R u68 Z190 68) u84 84)⟩,⟨(R Z1072 u86 86),(R Z5074 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z5870 u48 48) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2900 88),(R Z6704 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4114 u76 76),Z7665,(R u68 Z380 68)⟩,⟨Z1304,(R (R Z5384 u38 38) u86 86),Z1304,Z1304⟩,⟨Z2235,Z6155,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z7007,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4686,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1470 u30 30),(R Z5591 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6284 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R Z7117 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,(R Z4952 u76 76),Z758,Z758⟩,⟨Z1798,(R Z5758 u38 38),Z1798,Z1798⟩,⟨(R u20 Z2665 20),(R Z6576 u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3540,Z7236,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7282 u122 122),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4982 u38 38) u76 76),Z864,Z864⟩,⟨(R u68 Z1853 68),(R (R Z5799 u38 38) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z6619 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7461 u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R Z5163 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u33 33),Z6044,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2981,Z6909,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z449 65),(R Z4442 u106 106),(R Z7687 u122 122),(R u65 Z449 65)⟩,⟨Z1375,(R (R Z5439 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2276,Z6199,Z2276,Z2276⟩,⟨(R Z3199 u30 30),(R Z7034 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4817 u38 38),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1539 94),(R (R Z5647 u48 48) u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2525 113),(R Z6338 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7167 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3665,Z7303,(R u34 (R u1 Z42 1) 34)⟩,⟨Z961,(R Z5010 u76 76),Z961,Z961⟩,⟨Z1912,(R Z5821 u106 106),Z1912,Z1912⟩,⟨(R Z2802 u86 86),(R Z6648 u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z288,Z3879,(R Z7488 u122 122),Z288⟩,⟨Z1235,(R (R Z5333 u86 86) u106 106),Z1235,Z1235⟩,⟨(R u34 Z2144 34),Z6088,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3050 127),Z6930,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4534,(R Z7811 u122 122),(R (R Z507 u76 76) u106 106)⟩,⟨Z1398,(R (R Z5499 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2326,Z6220,Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z7053,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5702 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6446 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7189,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R Z7374 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1027,(R Z5034 u76 76),Z1027,Z1027⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z5849 u48 48) u106 106) u112 112),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u127 Z2852 127),(R Z6680 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4074 u76 76),(R Z7626 u122 122),(R u79 Z340 79)⟩,⟨Z1285,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1285,Z1285⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z3094,Z6973,Z3094,Z3094⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4636 u48 48) u112 112),(R Z7837 u116 116),(R Z562 u76 76)⟩,⟨(R u20 Z1414 20),(R (R (R Z5555 u38 38) u48 48) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2354,Z6248,Z2354,Z2354⟩,⟨(R u127 Z3259 127),Z7101,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4937 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R Z5733 u106 106),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u49 Z2610 49),Z6475,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7222,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3793,Z7411,Z194⟩,⟨Z1083,Z5091,Z1083,Z1083⟩,⟨Z2029,Z5886,Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R Z6711 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R (R Z4174 u48 48) u112 112),(R (R Z7670 u104 104) u116 116),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1317,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1317,Z1317⟩,⟨Z2240,Z6163,Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R Z7013 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4710 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1480 94),(R Z5601 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2399 u106 106),(R Z6292 u122 122),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3297 127),(R Z7144 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z5768 u106 106),Z1809,Z1809⟩,⟨Z2700,Z6584,Z2700,Z2700⟩,⟨Z3561,(R Z7262 u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7286 u122 122),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4989 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z5803 u38 38) u48 48) u112 112),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2776 u38 38),(R Z6625 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z250,Z3858,(R Z7470 u104 104),Z250⟩,⟨Z1174,(R Z5176 u106 106),Z1174,Z1174⟩,⟨Z2128,Z6056,Z2128,Z2128⟩,⟨Z2989,Z6913,Z2989,Z2989⟩⟩,⟨⟨Z459,(R (R Z4456 u48 48) u112 112),(R Z7780 u104 104),Z459⟩,⟨Z1382,Z5458,Z1382,Z1382⟩,⟨(R (R Z2293 u76 76) u112 112),Z6204,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3203 u30 30),Z7038,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4842 u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5654 u38 38),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2529 113),(R Z6348 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,Z7173,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3689,Z7320,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u84 84),(R (R (R Z5017 u48 48) u76 76) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R (R Z5832 u48 48) u112 112),Z1920,Z1920⟩,⟨Z2806,Z6656,Z2806,Z2806⟩⟩,⟨⟨(R Z297 u86 86),Z3883,Z7573,(R Z297 u86 86)⟩,⟨Z1257,(R (R Z5345 u86 86) u106 106),Z1257,Z1257⟩,⟨Z2149,Z6095,Z2149,Z2149⟩,⟨(R u127 Z3061 127),Z6938,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4550,(R Z7819 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1402 20),(R Z5512 u38 38),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2330,Z6225,Z2330,Z2330⟩,⟨(R u63 Z3247 63),Z7063,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4898 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5710 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),Z6460,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7195 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R Z7381 u104 104),(R u65 Z127 65)⟩,⟨Z1044,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1044,Z1044⟩,⟨Z1981,(R (R Z5858 u48 48) u112 112),Z1981,Z1981⟩,⟨Z2865,(R Z6688 u122 122),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4088 u38 38) u76 76),(R Z7653 u104 104),(R u79 Z346 79)⟩,⟨Z1290,(R (R Z5373 u38 38) u86 86),Z1290,Z1290⟩,⟨Z2217,Z6139,Z2217,Z2217⟩,⟨(R (R Z3118 u116 116) u122 122),Z6977,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z586 u4 4),(R (R (R Z4658 u48 48) u106 106) u112 112),Z7844,(R Z586 u4 4)⟩,⟨Z1433,(R Z5567 u106 106),Z1433,Z1433⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6267 u104 104),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3263 127),Z7109,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4941 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,(R (R Z5743 u48 48) u112 112),Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R Z6482 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3527,(R Z7226 u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3810,(R Z7422 u122 122),(R u1 Z201 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5111 u48 48) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2049,(R Z5943 u116 116),Z2049,Z2049⟩,⟨(R u49 Z2932 49),Z6889,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4298 u48 48) u86 86) u112 112),Z7674,(R u1 Z408 1)⟩,⟨(R u94 Z1325 94),(R (R Z5401 u86 86) u106 106),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2245,(R Z6168 u122 122),Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z7018 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4718 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,(R (R Z5613 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6316,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7153 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R Z4967 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1815,(R (R Z5775 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u49 Z2712 49),(R Z6592 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3578,Z7267,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7274 u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4972 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1821 34),Z5786,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2733 113),(R Z6603 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z7430,(R u65 Z225 65)⟩,⟨(R Z1151 u24 24),(R (R Z5144 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,Z6035,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6899,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4370,(R Z7679 u116 116),(R u1 Z426 1)⟩,⟨Z1341,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2256,Z6176,Z2256,Z2256⟩,⟨Z3177,(R Z7026 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z676,(R (R Z4744 u76 76) u106 106),Z676,Z676⟩,⟨(R u94 Z1527 94),(R Z5623 u38 38),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2509 49),Z6327,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R (R Z7291 u116 116) u122 122),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1899,(R (R (R Z5811 u38 38) u48 48) u112 112),Z1899,Z1899⟩,⟨Z2782,(R Z6635 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z270 u38 38),Z3866,Z7479,(R Z270 u38 38)⟩,⟨(R u88 Z1228 88),(R (R Z5189 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2135,(R Z6075 u104 104),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6920,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z482,(R (R Z4500 u48 48) u112 112),(R Z7794 u116 116),Z482⟩,⟨Z1390,(R (R Z5469 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2303,Z6211,Z2303,Z2303⟩,⟨(R u94 Z3218 94),(R Z7046 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z710,(R Z4868 u38 38),Z710,Z710⟩,⟨Z1553,(R (R (R Z5676 u38 38) u48 48) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R Z6424 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7181 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3701,Z7338,(R u65 Z69 65)⟩,⟨(R u20 Z985 20),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1960,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1960,Z1960⟩,⟨(R u127 Z2837 127),Z6667,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4034 u48 48) u112 112),(R Z7604 u122 122),(R u15 Z315 15)⟩,⟨Z1264,(R (R Z5354 u38 38) u86 86),Z1264,Z1264⟩,⟨(R u34 Z2154 34),Z6102,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3080,(R Z6945 u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4606 u38 38) u48 48) u112 112),(R Z7828 u104 104),(R u15 Z519 15)⟩,⟨Z1407,(R (R Z5538 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2341,(R Z6231 u122 122),Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R Z7075 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4909 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5719 u38 38),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6466 u104 104),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3465,Z7200,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3746,Z7390,(R u68 Z180 68)⟩,⟨Z1065,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1065,Z1065⟩,⟨Z2001,(R (R Z5865 u48 48) u112 112),Z2001,Z2001⟩,⟨(R Z2883 u24 24),Z6696,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4102 u76 76),(R Z7660 u104 104),(R Z377 u24 24)⟩,⟨Z1298,(R Z5381 u86 86),Z1298,Z1298⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7002 u104 104),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z591 u4 4),Z4674,(R (R Z7850 u116 116) u122 122),(R Z591 u4 4)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5581 u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2383,Z6276,Z2383,Z2383⟩,⟨(R u63 Z3269 63),Z7114,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u33 33),(R (R Z5754 u38 38) u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u20 Z2656 20),Z6571,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3536,Z7233,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3614,Z7278,(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4978 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1830 34),(R (R Z5796 u38 38) u106 106),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2744 113),Z6612,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R Z7454 u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R (R Z5158 u38 38) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2099,Z6040,Z2099,Z2099⟩,⟨Z2976,Z6904,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4408 u48 48) u112 112),(R Z7684 u122 122),(R u65 Z441 65)⟩,⟨Z1369,(R Z5416 u86 86),Z1369,Z1369⟩,⟨(R Z2263 u48 48),Z6186,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3191,(R Z7030 u122 122),Z3191,Z3191⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4764 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1533 94),(R Z5636 u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2515 49),Z6334,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R Z7164 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7298,Z35⟩,⟨Z937,(R (R Z5003 u38 38) u76 76),Z937,Z937⟩,⟨Z1906,(R Z5816 u38 38),Z1906,Z1906⟩,⟨Z2793,(R Z6640 u104 104),Z2793,Z2793⟩⟩,⟨⟨Z277,Z3875,Z7484,Z277⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5318 u38 38) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u34 Z2141 34),Z6083,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3037 63),Z6927,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z491,Z4522,(R (R Z7802 u104 104) u122 122),Z491⟩,⟨Z1395,(R Z5489 u106 106),Z1395,Z1395⟩,⟨Z2318,Z6216,Z2318,Z2318⟩,⟨(R u63 Z3232 63),(R Z7050 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4874 u38 38),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6439 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z7185 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R Z7342 u122 122),(R u1 Z103 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R Z5027 u38 38) u76 76),(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5845 u106 106),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u127 Z2847 127),Z6676,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4068 u76 76),(R (R Z7617 u104 104) u122 122),(R u79 Z331 79)⟩,⟨Z1277,(R (R Z5364 u38 38) u86 86),Z1277,Z1277⟩,⟨Z2191,Z6108,Z2191,Z2191⟩,⟨Z3086,(R Z6968 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4624 u106 106),Z7833,(R u79 Z555 79)⟩,⟨(R u20 Z1411 20),(R (R Z5547 u48 48) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2345,Z6242,Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z7095,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4918 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5723 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6471,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,Z7219,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z3769,(R Z7395 u116 116),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨(R Z1074 u86 86),(R Z5078 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z5871 u48 48) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6706 u116 116) u122 122),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4116 u76 76),(R Z7666 u122 122),(R u88 Z382 88)⟩,⟨Z1308,(R (R (R (R Z5386 u38 38) u48 48) u86 86) u112 112),Z1308,Z1308⟩,⟨Z2236,Z6156,Z2236,Z2236⟩,⟨(R u63 Z3139 63),(R Z7008 u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4690,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1471 u30 30),(R (R Z5594 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6286,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7138 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4954 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1799,(R Z5759 u38 38),Z1799,Z1799⟩,⟨(R u20 Z2666 20),Z6579,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3543,(R Z7237 u122 122),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7283,(R u65 Z22 65)⟩,⟨(R u20 Z875 20),(R (R Z4984 u76 76) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5800 u38 38) u106 106),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2762,(R Z6620 u116 116),Z2762,Z2762⟩⟩,⟨⟨Z244,Z3848,(R Z7465 u116 116),Z244⟩,⟨Z1167,(R (R Z5168 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2121,Z6050,Z2121,Z2121⟩,⟨Z2984,(R Z6910 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),(R Z4444 u106 106),(R Z7775 u122 122),(R u65 Z450 65)⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6200,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3200 u30 30),(R (R Z7035 u116 116) u122 122),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z702,(R Z4819 u106 106),Z702,Z702⟩,⟨(R u94 Z1542 94),(R (R Z5649 u48 48) u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2526 113),(R Z6339 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7169 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7304 u116 116),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R (R Z5012 u38 38) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1913,Z5823,Z1913,Z1913⟩,⟨(R Z2803 u86 86),(R (R Z6651 u104 104) u122 122),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z291,Z3880,Z7569,Z291⟩,⟨Z1236,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1236,Z1236⟩,⟨(R u34 Z2145 34),(R Z6090 u116 116),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3051 127),(R Z6931 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4538 u48 48) u112 112),(R Z7814 u122 122),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1399 20),Z5506,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2327,(R Z6222 u116 116),Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z7056,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R Z4887 u106 106),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5703 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6448 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,Z7190,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,Z7375,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1031,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1031,Z1031⟩,⟨Z1977,(R Z5850 u106 106),Z1977,Z1977⟩,⟨Z2855,Z6683,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),(R Z4078 u76 76),(R (R Z7631 u116 116) u122 122),(R u79 Z341 79)⟩,⟨Z1286,(R Z5370 u86 86),Z1286,Z1286⟩,⟨Z2212,Z6124,Z2212,Z2212⟩,⟨Z3096,Z6974,Z3096,Z3096⟩⟩,⟨⟨Z568,Z4637,(R Z7839 u122 122),Z568⟩,⟨Z1421,(R Z5558 u38 38),Z1421,Z1421⟩,⟨Z2355,Z6259,Z2355,Z2355⟩,⟨(R u127 Z3260 127),Z7102,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4938 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2632 113),Z6476,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z7223,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3794,(R Z7416 u104 104),(R u1 Z195 1)⟩,⟨Z1086,(R (R Z5098 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2036,Z5887,Z2036,Z2036⟩,⟨(R u49 Z2920 49),(R Z6712 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4176 u48 48) u112 112),(R Z7671 u104 104),(R u88 Z393 88)⟩,⟨(R u94 Z1319 94),(R (R Z5397 u86 86) u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2241,Z6164,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7014,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4712 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1481 94),(R (R Z5604 u48 48) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6302,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3299 127),Z7146,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4963 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1812,(R Z5769 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2701 49),Z6587,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,Z7263,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7287 u116 116),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4990 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z5804 u38 38),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2777 u38 38),(R Z6628 u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z255,Z3860,(R (R Z7471 u104 104) u116 116),Z255⟩,⟨Z1181,(R (R Z5179 u48 48) u112 112),Z1181,Z1181⟩,⟨(R Z2130 u106 106),Z6067,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2990,(R Z6914 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z471,Z4462,(R (R Z7781 u104 104) u122 122),Z471⟩,⟨Z1383,Z5459,Z1383,Z1383⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6206 u104 104),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3211,Z7040,Z3211,Z3211⟩⟩,⟨⟨Z706,(R (R Z4845 u48 48) u112 112),Z706,Z706⟩,⟨(R u94 Z1549 94),(R Z5656 u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2530 113),Z6402,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,Z7175,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R Z7331 u122 122),(R u68 (R u65 Z63 65) 68)⟩,⟨Z969,(R Z5018 u76 76),Z969,Z969⟩,⟨Z1922,(R (R Z5833 u48 48) u112 112),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6659,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z298 u86 86),Z3884,Z7574,(R Z298 u86 86)⟩,⟨Z1259,(R Z5346 u86 86),Z1259,Z1259⟩,⟨(R u34 Z2150 34),Z6096,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3062 127),(R Z6939 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R (R Z4574 u48 48) u112 112),(R (R Z7822 u104 104) u122 122),Z512⟩,⟨(R u20 Z1403 20),(R (R Z5517 u48 48) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2331,Z6226,Z2331,Z2331⟩,⟨(R u127 Z3248 127),Z7064,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4899 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1629 u30 30),(R (R Z5713 u48 48) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6462,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3460,Z7196,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R (R Z7382 u104 104) u122 122),(R u65 Z128 65)⟩,⟨Z1046,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1046,Z1046⟩,⟨Z1983,(R (R Z5859 u48 48) u112 112),Z1983,Z1983⟩,⟨Z2870,(R Z6690 u116 116),Z2870,Z2870⟩⟩,⟨⟨Z349,(R (R Z4094 u76 76) u106 106),Z7655,Z349⟩,⟨Z1291,(R (R Z5375 u86 86) u106 106),Z1291,Z1291⟩,⟨Z2218,Z6140,Z2218,Z2218⟩,⟨(R (R Z3119 u116 116) u122 122),Z6978,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z587 u4 4),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z7845 u122 122),(R Z587 u4 4)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5568 u48 48) u106 106) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6268 u104 104),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3264,Z7110,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4942 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R (R Z5747 u48 48) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R Z6484 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,Z7229,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3813,Z7425,(R u1 Z206 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5112,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R Z2051 u38 38) u48 48),Z6030,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u113 Z2952 113),Z6892,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7675 u116 116),(R u1 Z414 1)⟩,⟨(R u94 Z1326 94),(R (R Z5402 u86 86) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2246,Z6170,Z2246,Z2246⟩,⟨(R u127 Z3164 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4720 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,Z5614,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6320,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7154 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),(R Z4968 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,(R (R Z5779 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6595,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R Z7269 u116 116),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R Z7275 u104 104) u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1824,(R (R Z5789 u38 38) u106 106),Z1824,Z1824⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7431 u116 116),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R Z5148 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z6036,Z2084,Z2084⟩,⟨(R Z2961 u122 122),(R Z6900 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4396 u106 106),Z7680,(R u65 Z434 65)⟩,⟨Z1343,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1343,Z1343⟩,⟨Z2257,Z6182,Z2257,Z2257⟩,⟨Z3182,Z7027,Z3182,Z3182⟩⟩,⟨⟨Z682,(R (R (R Z4747 u48 48) u76 76) u112 112),Z682,Z682⟩,⟨(R u94 Z1529 94),(R Z5625 u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2510 49),Z6328,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z7160 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7292 u122 122),(R u65 Z31 65)⟩,⟨(R u20 Z924 20),(R Z4999 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1900,(R (R (R Z5812 u38 38) u48 48) u112 112),Z1900,Z1900⟩,⟨Z2787,(R Z6636 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z271 u38 38),Z3868,(R Z7480 u116 116),(R Z271 u38 38)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5190,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u34 Z2138 34),(R Z6076 u104 104),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u63 Z3025 63),Z6923,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z483,Z4506,(R (R Z7795 u116 116) u122 122),Z483⟩,⟨Z1392,Z5470,Z1392,Z1392⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨(R u94 Z3219 94),Z7047,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4869 u38 38) u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5678 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6428,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,Z7182,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3703,Z7339,Z88⟩,⟨(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R Z5023 u38 38) u76 76),(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z1970,(R Z5840 u106 106),Z1970,Z1970⟩,⟨(R u127 Z2840 127),Z6668,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4036 u48 48) u112 112),(R Z7613 u104 104),(R u15 Z318 15)⟩,⟨Z1265,(R (R Z5356 u86 86) u106 106),Z1265,Z1265⟩,⟨Z2155,Z6103,Z2155,Z2155⟩,⟨Z3082,Z6959,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4608 u38 38) u48 48) u112 112),(R (R Z7829 u104 104) u122 122),(R u15 Z531 15)⟩,⟨(R u20 Z1408 20),Z5540,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2342,(R Z6232 u122 122),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z7079 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4911 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u88 Z1649 88),(R Z5720 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2574 113),(R Z6467 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,(R Z7201 u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z3756,(R Z7391 u122 122),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨(R Z1070 u86 86),(R Z5054 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,Z5866,Z2015,Z2015⟩,⟨(R Z2884 u24 24),(R Z6700 u122 122),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R (R (R Z4106 u48 48) u76 76) u112 112),Z7662,(R (R Z378 u4 4) u24 24)⟩,⟨Z1302,(R (R Z5382 u38 38) u86 86),Z1302,Z1302⟩,⟨Z2229,Z6151,Z2229,Z2229⟩,⟨Z3124,Z7004,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4676,(R (R Z7852 u116 116) u122 122),(R u15 Z621 15)⟩,⟨Z1447,(R (R Z5582 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2384,Z6280,Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z7115 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4949 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1796,(R Z5755 u38 38),Z1796,Z1796⟩,⟨(R u20 Z2657 20),Z6572,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3538,Z7234,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7279,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u34 Z1832 34),(R (R Z5797 u38 38) u106 106),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7458 u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R Z5159 u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2104 u33 33),Z6042,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2977,Z6905,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),Z4420,(R Z7685 u116 116),(R u65 Z446 65)⟩,⟨Z1370,(R Z5417 u86 86),Z1370,Z1370⟩,⟨Z2266,Z6188,Z2266,Z2266⟩,⟨Z3194,(R Z7031 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4792 u86 86) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1536 94),(R (R Z5639 u48 48) u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2518 49),Z6335,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R Z7300 u104 104),(R u1 Z40 1)⟩,⟨Z943,(R (R (R Z5008 u48 48) u76 76) u112 112),Z943,Z943⟩,⟨Z1907,(R Z5817 u106 106),Z1907,Z1907⟩,⟨Z2796,(R (R Z6643 u104 104) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z282,Z3876,(R Z7486 u116 116),Z282⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5329 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2142,Z6084,Z2142,Z2142⟩,⟨(R u127 Z3045 127),Z6928,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z502,(R Z4526 u106 106),Z7804,Z502⟩,⟨(R u20 Z1396 20),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2319,Z6218,Z2319,Z2319⟩,⟨(R u63 Z3233 63),Z7051,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,(R Z4875 u38 38),Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5698 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6440 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3439,Z7186,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7367 u116 116),(R u1 Z104 1)⟩,⟨Z1023,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1023,Z1023⟩,⟨(R Z1974 u104 104),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6678 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4070 u76 76),Z7621,(R u79 Z334 79)⟩,⟨Z1282,(R (R Z5366 u86 86) u106 106),Z1282,Z1282⟩,⟨Z2192,Z6111,Z2192,Z2192⟩,⟨Z3087,Z6969,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),Z4626,Z7835,(R u79 Z556 79)⟩,⟨(R u20 Z1412 20),(R Z5551 u38 38),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z7098,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4919 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5727,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u49 Z2597 49),Z6472,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7220 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z3773,(R (R Z7396 u116 116) u122 122),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1075,(R (R Z5081 u86 86) u106 106),Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z5872,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R (R Z6707 u116 116) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4118 u76 76),(R Z7667 u104 104),(R u88 (R u68 Z385 68) 88)⟩,⟨(R u94 Z1315 94),(R (R Z5387 u38 38) u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2237,(R Z6159 u116 116),Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R Z7009 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4694 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1478 94),Z5598,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6288,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z7139,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4956 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,(R Z5760 u38 38),Z1800,Z1800⟩,⟨(R u20 Z2667 20),Z6580,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3553,(R Z7258 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7284 u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z876 20),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1871,(R (R Z5801 u38 38) u106 106),Z1871,Z1871⟩,⟨Z2768,Z6623,Z2768,Z2768⟩⟩,⟨⟨Z247,Z3849,Z7466,Z247⟩,⟨Z1168,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1168,Z1168⟩,⟨Z2122,Z6052,Z2122,Z2122⟩,⟨Z2986,Z6911,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z4446,(R Z7777 u104 104),(R u65 Z452 65)⟩,⟨Z1377,(R Z5447 u106 106),Z1377,Z1377⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6202,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3201 u30 30),(R Z7036 u122 122),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4822 u48 48) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1545 94),Z5650,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2527 113),(R Z6340 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R (R Z7171 u116 116) u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3670,Z7305,(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z965 u84 84),(R Z5013 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1918,(R (R Z5824 u48 48) u112 112),Z1918,Z1918⟩,⟨(R Z2804 u86 86),(R (R Z6652 u104 104) u122 122),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z294 u86 86),Z3881,Z7570,(R Z294 u86 86)⟩,⟨Z1248,(R Z5339 u86 86),Z1248,Z1248⟩,⟨Z2146,(R Z6091 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6934,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4540 u48 48) u112 112),(R Z7815 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,Z5510,Z1400,Z1400⟩,⟨Z2328,(R Z6223 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R Z7061 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4888 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1606,(R (R Z5704 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6458,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3455,Z7193,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R Z7378 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1032,(R (R Z5039 u76 76) u106 106),Z1032,Z1032⟩,⟨Z1978,(R (R Z5853 u48 48) u112 112),Z1978,Z1978⟩,⟨Z2859,Z6684,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),(R Z4080 u76 76),(R Z7632 u122 122),(R u79 Z343 79)⟩,⟨Z1287,(R Z5371 u86 86),Z1287,Z1287⟩,⟨Z2214,Z6135,Z2214,Z2214⟩,⟨Z3107,(R Z6975 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z577,(R Z4652 u106 106),(R (R Z7841 u116 116) u122 122),Z577⟩,⟨Z1424,(R Z5559 u106 106),Z1424,Z1424⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z7104 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4939 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5735 u106 106),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u113 Z2633 113),Z6478,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,(R Z7224 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3795,(R Z7420 u116 116),(R u1 Z199 1)⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨Z2037,Z5922,Z2037,Z2037⟩,⟨(R u49 Z2921 49),Z6884,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R Z4277 u38 38) u86 86),(R (R Z7672 u104 104) u122 122),(R u88 (R u68 Z396 68) 88)⟩,⟨(R u94 Z1320 94),(R (R Z5398 u86 86) u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2242,(R Z6166 u122 122),Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R Z7015 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4714 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1482 94),Z5606,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2401,Z6304,Z2401,Z2401⟩,⟨(R Z3316 u112 112),(R Z7151 u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4964 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6588,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7264 u122 122),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z7288,(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4992 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5805 u38 38),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2778 u38 38),(R Z6631 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3861,(R Z7472 u104 104),Z261⟩,⟨(R u88 Z1216 88),(R (R Z5183 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2131 u106 106),Z6068,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2991,Z6915,Z2991,Z2991⟩⟩,⟨⟨Z472,Z4470,(R Z7786 u122 122),Z472⟩,⟨Z1387,(R (R Z5460 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2295,(R Z6207 u104 104),Z2295,Z2295⟩,⟨(R u94 Z3212 94),Z7041,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4855 u48 48) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5659 u48 48) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2531 113),Z6416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,Z7334,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z972 20),(R Z5019 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1923,(R (R Z5834 u48 48) u112 112),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6660,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z299 u86 86),Z3885,(R Z7575 u116 116),(R Z299 u86 86)⟩,⟨Z1260,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1260,Z1260⟩,⟨(R u34 Z2151 34),(R Z6098 u122 122),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3063 127),Z6941,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4576 u48 48) u112 112),(R (R Z7824 u104 104) u116 116),(R u15 Z513 15)⟩,⟨Z1404,Z5519,Z1404,Z1404⟩,⟨Z2338,Z6227,Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R Z7065 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4900 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5715,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z6463,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,Z7197,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R Z7387 u122 122),(R u65 Z129 65)⟩,⟨Z1048,(R Z5049 u76 76),Z1048,Z1048⟩,⟨Z1984,Z5860,Z1984,Z1984⟩,⟨Z2871,(R Z6691 u116 116),Z2871,Z2871⟩⟩,⟨⟨Z353,(R (R Z4096 u76 76) u106 106),(R Z7657 u116 116),Z353⟩,⟨Z1292,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1292,Z1292⟩,⟨Z2219,(R Z6143 u104 104),Z2219,Z2219⟩,⟨(R Z3120 u122 122),(R Z6979 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z588,(R Z4664 u106 106),(R Z7846 u116 116),Z588⟩,⟨(R Z1442 u84 84),(R Z5569 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2373 u38 38),Z6271,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3265 63),(R Z7111 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4943 u38 38) u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u33 33),(R (R Z5748 u48 48) u112 112),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2645 u116 116),Z6488,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3531,Z7230,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3814,Z7426,(R u1 Z213 1)⟩,⟨Z1129,Z5116,Z1129,Z1129⟩,⟨(R (R Z2052 u38 38) u48 48),Z6031,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u113 Z2953 113),(R Z6894 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4344 u106 106),Z7676,(R u1 Z415 1)⟩,⟨Z1328,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1328,Z1328⟩,⟨Z2250,Z6172,Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R Z7020 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4732,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1492,(R (R Z5618 u38 38) u106 106),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6322 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3322,(R (R Z7155 u104 104) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4969 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1818,(R (R Z5783 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u113 Z2727 113),Z6596,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,Z7270,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36903 ok36903)
