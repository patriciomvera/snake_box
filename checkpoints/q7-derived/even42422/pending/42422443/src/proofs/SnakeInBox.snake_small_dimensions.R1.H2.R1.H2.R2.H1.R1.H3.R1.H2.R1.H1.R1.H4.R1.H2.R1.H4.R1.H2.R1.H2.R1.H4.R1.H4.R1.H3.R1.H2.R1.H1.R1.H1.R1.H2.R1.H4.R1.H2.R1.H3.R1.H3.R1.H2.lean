import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s27223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393360) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 138550679928886) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206032956583854226) (lf 7453115184498247565320) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 1098971775351783466) (lf 8389615707) (lf 8389615707))) (node (node (lf 9740061028098951421956) (lf 10939662414) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 35737416622097) (lf 747672311309844488) (lf 35737416622097) (lf 35737416622097)) (node (lf 1126020867820175514) (lf 7305757404690416893960) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105593) (lf 990907372917112880) (lf 2105593) (lf 2105593))) (node (node (lf 1243039678521868292) (lf 1135012667535654928) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 136352328261800) (lf 90166933577764) (lf 136352328261800) (lf 136352328261800)) (node (lf 7449944167) (lf 9002839847275296391180) (lf 7449944167) (lf 7449944167)) (node (lf 3227955) (lf 9003002001051137835064) (lf 3227955) (lf 3227955))) (node (node (lf 1319055) (lf 116558702215196) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 891817742196850748) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 7453313358275015016484) (lf 16443662515) (lf 16443662515)) (node (lf 3178845) (lf 134148204101736) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597575) (lf 136352529055768) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 917582) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327672045637) (lf 6272640657369000624136) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926889558125) (lf 945849387216158762) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13624369291) (lf 136352529055856) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 945830694914506760) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353237) (lf 909801898499457032) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 7748515314347014651954) (lf 3260681) (lf 3260681))) (node (node (lf 204809) (lf 783718697226534936) (lf 204809) (lf 204809)) (node (lf 9224227824150620029082) (lf 882810541734133802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807751488355205487820840) (lf 7748542315054057996300) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440961) (lf 990895279363031100) (lf 3440961) (lf 3440961))) (node (node (lf 1319069) (lf 102265856147496) (lf 1319069) (lf 1319069)) (node (lf 13356277897) (lf 107759119622212) (lf 13356277897) (lf 13356277897)) (node (lf 13724936103172250566740) (lf 7748542328248197529636) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3195245))) (node (node (node (lf 4630814725) (lf 864786790463569966) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 7822284280641524072506) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164807) (lf 765686710423339016) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224522429) (lf 882806686598234160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5301723143) (lf 954848888546885648) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 882810539720867852) (lf 101717107957911) (lf 101717107957911)) (node (lf 942147) (lf 738667311950757900) (lf 942147) (lf 942147)) (node (lf 3391773) (lf 945853785262669874) (lf 3391773) (lf 3391773))) (node (node (lf 12550627467) (lf 12885426200) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 111063492804656) (lf 16980091037) (lf 16980091037)) (node (lf 7584194667) (lf 7231871364596804927524) (lf 7584194667) (lf 7584194667)) (node (lf 3342663) (lf 990899677141106756) (lf 3342663) (lf 3342663))) (node (node (lf 11342749829) (lf 9298023796645367906344) (lf 11342749829) (lf 11342749829)) (node (lf 5033730061) (lf 1098987168514957382) (lf 5033730061) (lf 5033730061)) (node (lf 8121147447) (lf 846767993437683750) (lf 8121147447) (lf 8121147447)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 1135014320695902262) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 1117009263874179150) (lf 61026184060967) (lf 61026184060967)) (node (lf 189124053745688) (lf 7453286321284087955464) (lf 189124053745688) (lf 189124053745688)) (node (lf 2056439) (lf 891820483057057840) (lf 2056439) (lf 2056439))) (node (node (lf 221203) (lf 1116988373152940048) (lf 221203) (lf 221203)) (node (lf 31339772715033) (lf 90164181729316) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876069) (lf 990868890009862156) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8117450199120411656248) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638221) (lf 138546787237912) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268019740704) (lf 990896933328093234) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129722695729) (lf 909817289648767012) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162451) (lf 945866979402203210) (lf 3162451) (lf 3162451))) (node (node (lf 8486322024707362447522) (lf 116559910174766) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618231379) (lf 120959097733212) (lf 50033618231379) (lf 50033618231379)) (node (lf 8658034805) (lf 7453367402570055188518) (lf 8658034805) (lf 8658034805)) (lf 3441023)))) (node (node (node (node (lf 286727) (lf 138551552344080) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 119859250413626) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852433491) (lf 630578721870413832) (lf 7852433491) (lf 7852433491)) (node (lf 16980599027) (lf 9002812842170206535722) (lf 16980599027) (lf 16980599027))) (node (node (lf 1138699) (lf 963886881576763476) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 74773166424072) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869853) (lf 846751503716155400) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 120953259130928) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 116555749425168) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 1098968476817285156) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449927751) (lf 846753703007846412) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 7453367414664683094076) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 105015977803836) (lf 14295801989) (lf 14295801989)) (node (lf 16846315699) (lf 9002839860469435924516) (lf 16846315699) (lf 16846315699)) (lf 3162467))) (node (node (node (lf 1597587) (lf 864780749122306076) (lf 1597587) (lf 1597587)) (node (lf 32438747488267) (lf 14227996756) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510330785989) (lf 7231871349203642138632) (lf 121510330785989) (lf 121510330785989)) (node (lf 68726792364093) (lf 93465736970282) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944059559947) (lf 92361661284368) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620322978) (lf 105012488110088) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 945830695786921992) (lf 778331) (lf 778331)) (node (lf 3244301) (lf 7453376416366379712562) (lf 3244301) (lf 3244301))) (node (node (lf 1946378259) (lf 92364211552280) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 945860936517435434) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860028456) (lf 9002920912068589207564) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3547567) (lf 1098981670956924988) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 117659019165736) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1098986069003329604) (lf 1663051) (lf 1663051)) (node (lf 139104933028069) (lf 9002920925262728740900) (lf 139104933028069) (lf 139104933028069)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (node (lf 12684976269) (lf 7896161332227578953792) (lf 12684976269) (lf 12684976269)) (node (lf 118211594469526) (lf 846751500763267080) (lf 118211594469526) (lf 118211594469526)) (node (lf 9445872513900345000124) (lf 990893079265738800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95667109314694) (lf 864783491727163408) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669463) (lf 909804095509356556) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925349) (lf 7748380185467472363532) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 9003001997752602951730) (lf 3408159) (lf 3408159))) (node (node (lf 1286173) (lf 917528) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 6980100144) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 765702099828031524) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260747) (lf 1098986069003403332) (lf 3260747) (lf 3260747))) (node (node (lf 56628540203047) (lf 8043735271623384268840) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628101) (lf 111057922941002) (lf 7315628101) (lf 7315628101)) (node (lf 16712130791) (lf 990883183661023270) (lf 16712130791) (lf 16712130791)) (lf 3539321))) (node (node (node (lf 11208417415) (lf 1135014320964337722) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 136347495825486) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 801715507710803976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 107759387836464) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 638992) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 860290893927120932) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258149) (lf 6789203536828359393292) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 8117459206319666413624) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228684) (lf 1117010363385823256) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231151800) (lf 860290895269298232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990771) (lf 90167201628196) (lf 1990771) (lf 1990771)) (node (lf 3342675) (lf 111057923014730) (lf 3342675) (lf 3342675))) (node (node (lf 1384489) (lf 7822284274044454305838) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 7248609375) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8658034793) (lf 891803992932794406) (lf 8658034793) (lf 8658034793)) (lf 13086425104)))) (node (node (node (node (lf 1106053) (lf 107214866432024) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 12885540928) (lf 57728185999369) (lf 57728185999369)) (node (lf 5704933445) (lf 6789140484234552836104) (lf 5704933445) (lf 5704933445)) (node (lf 16846315739) (lf 846770195682263082) (lf 16846315739) (lf 16846315739))) (node (node (lf 2885902347) (lf 1135023667417153620) (lf 2885902347) (lf 2885902347)) (node (lf 11216124826914795094032) (lf 860290892048072712) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725718556701) (lf 7748515291257270468616) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 134148204068912) (lf 3285391) (lf 3285391))) (node (node (lf 14429642887) (lf 1117010363385823248) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 105014501376038) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911015) (lf 882782499758440460) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 9002893916859104002108) (lf 3277113) (lf 3277113))) (node (node (lf 1318945) (lf 85769423798300) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 909834889686761540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727597867123) (lf 7748515306650433257508) (lf 68727597867123) (lf 68727597867123)) (lf 3342691))) (node (node (node (lf 73733) (lf 954870333855924252) (lf 73733) (lf 73733)) (node (lf 10994736881380117200906) (lf 14630649946) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098999269653364932) (lf 747672311913824264) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672121417788) (lf 882803388063301680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887580933094851559428) (lf 105557411430416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 1098983321566609416) (lf 1499191) (lf 1499191)) (node (lf 1810593) (lf 1098953083654569992) (lf 1810593) (lf 1810593)) (node (lf 3490065) (lf 891810590002561074) (lf 3490065) (lf 3490065))) (node (node (lf 3959644179) (lf 1116985074618007576) (lf 3959644179) (lf 3959644179)) (node (lf 1423172670715281436) (lf 105015306240048) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7181262891) (lf 990868890815528972) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 8117477227315245695044) (lf 3260741) (lf 3260741))) (node (node (lf 1400995) (lf 138549740404776) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 945864779774967878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298276040563618513108) (lf 990882085223497764) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 11409850508) (lf 9298113881832055013440) (lf 11409850508) (lf 11409850508)) (node (lf 8120885333) (lf 945830694041813000) (lf 8120885333) (lf 8120885333)) (node (lf 1056891) (lf 882808885621522480) (lf 1056891) (lf 1056891))) (node (node (lf 82208726765350394861289480) (lf 92366493253648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651925158) (lf 105012756545548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 765688909715030028) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7453331383668640809016) (lf 3522847) (lf 3522847))) (node (node (lf 4093911069) (lf 1116992771199516696) (lf 4093911069) (lf 4093911069)) (node (lf 1564859) (lf 134148203995184) (lf 1564859) (lf 1564859)) (node (lf 7584210991) (lf 8117333094534983532580) (lf 7584210991) (lf 7584210991)) (node (lf 3440973) (lf 909835983628353606) (lf 3440973) (lf 3440973))) (node (node (lf 88859811120682653817520134) (lf 963862686750916648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495245658788495372) (lf 115455701016658) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16577880247) (lf 7231925408891845099558) (lf 16577880247) (lf 16577880247)) (lf 3391869))) (node (node (node (lf 1122313) (lf 981890282822516800) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 1135043453861691504) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 7305739390291907379208) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 990900775847247920) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 917520) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 891802892548751396) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564549) (lf 9002812825677532119052) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 909828286778523704) (lf 3326251) (lf 3326251))) (node (node (lf 990895282651873420) (lf 1135043453861691416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 891813887665029176) (lf 1597507) (lf 1597507)) (node (lf 7852679219) (lf 7453286336677250744356) (lf 7852679219) (lf 7852679219)) (node (lf 3277145) (lf 990907373990936658) (lf 3277145) (lf 3277145))) (node (node (lf 57727112241189) (lf 954858786031042606) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211795902611) (lf 134148204101727) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303956283577) (lf 990883184735125542) (lf 141303956283577) (lf 141303956283577)) (lf 1335312)))) (node (node (node (node (lf 1597573) (lf 117658683621400) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 12885819456) (lf 101716168319113) (lf 101716168319113)) (node (lf 761941) (lf 8117306057544056471560) (lf 761941) (lf 761941)) (node (lf 16846119099) (lf 882798992701292586) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476770955) (lf 1135024766928781398) (lf 11476770955) (lf 11476770955)) (node (lf 11289668611578869858322) (lf 891787499385962504) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16980353243) (lf 8117459179931387346952) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 9002839868166017318962) (lf 3350935) (lf 3350935))) (node (node (lf 204823) (lf 10469212184) (lf 204823) (lf 204823)) (node (lf 102816351084699) (lf 105014769352746) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108016365720617126) (lf 7748524300655548481548) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277117) (lf 909830486070214716) (lf 3277117) (lf 3277117))) (node (node (lf 2214797329) (lf 95668786282536) (lf 2214797329) (lf 2214797329)) (node (lf 15503909063) (lf 990899682979577924) (lf 15503909063) (lf 15503909063)) (node (lf 13724936103172250681444) (lf 9002893903664964468772) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260777))) (node (node (node (lf 2483134469) (lf 1116999920441557020) (lf 2483134469) (lf 2483134469)) (node (lf 12550758539) (lf 16912449648) (lf 12550758539) (lf 12550758539)) (node (lf 134155184283844) (lf 6567806576947399835656) (lf 134155184283844) (lf 134155184283844)) (node (lf 139105067245757) (lf 97863514603568) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1171471) (lf 136347495104528) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 860280996711710732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 827459) (lf 7231862344203410636812) (lf 827459) (lf 827459)) (node (lf 3277077) (lf 909824988243640370) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 963865983540641816) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 107764957872176) (lf 12685107357) (lf 12685107357)) (node (lf 16846250155) (lf 1098955282677858316) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 8117513256112264724548) (lf 3211591) (lf 3211591))) (node (node (lf 1315106069458231330) (lf 7896071247040891846696) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128656485138570) (lf 108858631249990) (lf 128656485138570) (lf 128656485138570)) (node (lf 1135041812513980628) (lf 765703199339659302) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3195253))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1135012667536048192) (lf 1433647) (lf 1433647)) (node (lf 189124053745748) (lf 1098953083654111240) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105595) (lf 990895278289027120) (lf 2105595) (lf 2105595))) (node (node (lf 10035244966473436872712) (lf 864786790262095888) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1515577) (lf 1098983321835044876) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 882782497342357516) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 9002857885863061717048) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280076) (lf 105560632983576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222010417) (lf 891817741525762098) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407344877742) (lf 828752495148138532) (lf 131407344877742) (lf 131407344877742)) (node (lf 3408207) (lf 990900776921169990) (lf 3408207) (lf 3408207))) (node (node (lf 100616656707719) (lf 100067235512366) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322848423038629232654) (lf 1098993765584724050) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9150697582724241866934) (lf 828753598149492774) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 1135012670153392192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959233624260750) (lf 860264503768612872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 828737105206640648) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969217) (lf 990902974870536240) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182981046451145162756) (lf 954868679756480528) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 105565532897448) (lf 945846088077295652) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443547813) (lf 7748461250260765179916) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 945857084065988664) (lf 3244337) (lf 3244337))) (node (node (lf 188431) (lf 100066027552796) (lf 188431) (lf 188431)) (node (lf 680003) (lf 105015709368376) (lf 680003) (lf 680003)) (node (lf 111830139851395719213236274) (lf 9002812838871671652388) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3391835) (lf 1098993765584830546) (lf 3391835) (lf 3391835))) (node (node (lf 31338833174537) (lf 105565330604086) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 6789032397843495747592) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905708437688) (lf 882798990016774186) (lf 136905708437688) (lf 136905708437688)) (lf 107215269134352))))) (node (node (node (node (node (lf 155653) (lf 10939662352) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 105565599039546) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206034056095482002) (lf 7748263089678137262088) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 7231925411090868355114) (lf 8389615675) (lf 8389615675))) (node (node (lf 11342520455) (lf 13087146062) (lf 11342520455) (lf 11342520455)) (node (lf 62126769446959) (lf 860280996443275272) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126020317460381850) (lf 7453331357280361742344) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249018049) (lf 115455700910128) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 7516831760) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 105014367191076) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 7231970430594467725324) (lf 7986815079) (lf 7986815079)) (node (lf 3277107) (lf 101162318364728) (lf 3277107) (lf 3277107))) (node (node (lf 1564833) (lf 119857237147676) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 891816086688284732) (lf 1613893) (lf 1613893)) (node (lf 16577880275) (lf 8117396144929766834212) (lf 16577880275) (lf 16577880275)) (lf 3342685))) (node (node (node (lf 1204363) (lf 138551552344088) (lf 1204363) (lf 1204363)) (node (lf 101166412513416) (lf 16643981390) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241820741) (lf 747672308155727880) (lf 6241820741) (lf 6241820741)) (node (lf 68727329366109) (lf 945849387484594218) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624500363) (lf 138549404860528) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 990896930509520904) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832803997) (lf 909801898767892488) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 8117450195821876772914) (lf 3293449) (lf 3293449))) (node (node (lf 466969) (lf 11274616856) (lf 466969) (lf 466969)) (node (lf 9224227824150619963546) (lf 882798991828877354) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282160193960349040680) (lf 8117477196528920117260) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473729) (lf 9003002003250161090620) (lf 3473729) (lf 3473729))) (node (node (lf 1581217) (lf 105564391079976) (lf 1581217) (lf 1581217)) (node (lf 1630345) (lf 107764958199876) (lf 1630345) (lf 1630345)) (node (lf 139104933028083) (lf 8117477209723059650596) (lf 139104933028083) (lf 139104933028083)) (lf 3244397))) (node (node (node (lf 9463472261) (lf 107214061289518) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 8043645209526441345082) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211661586583) (lf 765686710691774472) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 891813885987192880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5301985295) (lf 85769423388688) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 882782499154460684) (lf 135802102669491) (lf 135802102669491)) (node (lf 942115) (lf 747674507178983436) (lf 942115) (lf 942115)) (node (lf 3490077) (lf 9002956961756329164850) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 639000) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898730652) (lf 115461539381296) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8389501035) (lf 7453232293481722200100) (lf 8389501035) (lf 8389501035)) (node (lf 3162443) (lf 990899677409542212) (lf 3162443) (lf 3162443))) (node (node (lf 15369314469) (lf 954855485617061928) (lf 15369314469) (lf 15369314469)) (node (lf 7315628107) (lf 111063493050442) (lf 7315628107) (lf 7315628107)) (node (lf 7986798647) (lf 882796790993518630) (lf 7986798647) (lf 7986798647)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 878307492936286266) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 1135023662652096590) (lf 25841409253391) (lf 25841409253391)) (node (lf 189124053729304) (lf 7748434226463977652232) (lf 189124053729304) (lf 189124053729304)) (node (lf 2056431) (lf 909834881834975280) (lf 2056431) (lf 2056431))) (node (node (lf 417811) (lf 12214255632) (lf 417811) (lf 417811)) (node (lf 66524279136297) (lf 105014366699556) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 76972793659404) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 882806689014251576) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 1117009263874179096) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171361) (lf 105015306682418) (lf 106115557171361) (lf 106115557171361)) (node (lf 13577380161132323242088) (lf 945846087204601892) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195219) (lf 945866979670638666) (lf 3195219) (lf 3195219))) (node (node (lf 8486285992611741450374) (lf 11677859886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618214931) (lf 120953527591004) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131113) (lf 882796793409601574) (lf 8121131113) (lf 8121131113)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 107212852920344) (lf 155659) (lf 155659)) (node (lf 31339370061833) (lf 12483166266) (lf 31339370061833) (lf 31339370061833)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (node (lf 16980599019) (lf 7231952432688632627242) (lf 16980599019) (lf 16980599019))) (node (node (lf 2885787659) (lf 981901280086278228) (lf 2885787659) (lf 2885787659)) (node (lf 62125695639569) (lf 860285394489851912) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718605853) (lf 846751503984590856) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 120953527566384) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 1117009263874179088) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 105014500917286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798631) (lf 7305793435686459179020) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 8117450201319434911804) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 7822257242551085383708) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 1098983325056270396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16309182643) (lf 846766896878944292) (lf 16309182643) (lf 16309182643)) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 878307490923020316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 138552693194836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134705007206611) (lf 7453232278088559411208) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658419804) (lf 1098971775352274986) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140957195) (lf 95660598820880) (lf 1140957195) (lf 1140957195)) (node (lf 1089971177395601554) (lf 74773770788872) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 990866691792273416) (lf 778327) (lf 778327)) (node (lf 3260685) (lf 7748524321546269409330) (lf 3260685) (lf 3260685))) (node (node (lf 1946378251) (lf 954855485616750616) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 105014769811498) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 8117513225325939146764) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 7453376426261984362564) (lf 3178821) (lf 3178821))) (node (node (lf 417827) (lf 119858042454056) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 909835989198389318) (lf 6107553867) (lf 6107553867)) (node (lf 139104933028053) (lf 945846088681275428) (lf 139104933028053) (lf 139104933028053)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 13087752250) (lf 13221601413) (lf 13221601413)) (node (lf 12684927117) (lf 8043735284817523802176) (lf 12684927117) (lf 12684927117)) (node (lf 135254360342678) (lf 882780298319101960) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153060609606779068) (lf 101162049536048) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 26939175854089) (lf 954855485616750608) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 909832137485139980) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 747674510937079820) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 1098976173398753330) (lf 3440927) (lf 3440927))) (node (node (lf 4093878299) (lf 16643981336) (lf 4093878299) (lf 4093878299)) (node (lf 516151) (lf 7248273456) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 7305676355290286866468) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 1098986069003436100) (lf 3293515) (lf 3293515))) (node (node (lf 88858040197222780681601030) (lf 954855487496159272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241689613) (lf 1098989367538212938) (lf 6241689613) (lf 6241689613)) (node (lf 16712130775) (lf 91266444820518) (lf 16712130775) (lf 16712130775)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 107215269249088) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 1135043453861691470) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 9002812823478508863496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 1098986069003108400) (lf 1958079) (lf 1958079))) (node (node (lf 14161207443) (lf 14227767312) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 882810541331480612) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 7305712370893166362636) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 891813888537444408) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489084556) (lf 1135026961187029016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9445602264933595545760) (lf 882810542673657912) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986913395) (lf 1098968476816900132) (lf 7986913395) (lf 7986913395)) (node (lf 3539287) (lf 1098989367538286666) (lf 3539287) (lf 3539287))) (node (node (lf 26940786663461) (lf 7896071250339426730030) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438020455122562727954) (lf 134153237332072) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121032761) (lf 909818391173873702) (lf 8121032761) (lf 8121032761)) (lf 85766403489808)))) (node (node (node (node (lf 1138821) (lf 107215269134360) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 116561118134336) (lf 101716168335525) (lf 101716168335525)) (node (lf 7852433491) (lf 6936714436824497684488) (lf 7852433491) (lf 7852433491)) (node (lf 16846315707) (lf 7305793452179133595690) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033517067) (lf 981902379597906006) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161333628944) (lf 882810539452432392) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8389369885) (lf 8117450172732132589576) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 134148204101680) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 136347495825424) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 91266445205542) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781959) (lf 882782500026875916) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 891816087292264508) (lf 3359035) (lf 3359035))) (node (node (lf 2214830105) (lf 1134992876326469660) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 909834883244310596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528306159701) (lf 8117450188125295378468) (lf 66528306159701) (lf 66528306159701)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 963877533110681628) (lf 2483101701) (lf 2483101701)) (node (lf 12550791339) (lf 136354072559706) (lf 12550791339) (lf 12550791339)) (node (lf 120960574963908) (lf 747672312182259720) (lf 120960574963908) (lf 120960574963908)) (node (lf 114852565098911132447113276) (lf 891810587452260400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537246859) (lf 116553869885456) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796967) (lf 1098953083654496264) (lf 31339772796967) (lf 31339772796967)) (node (lf 17181671584) (lf 1098953083654602760) (lf 17181671584) (lf 17181671584)) (node (lf 3522833) (lf 9002902918560800620594) (lf 3522833) (lf 3522833))) (node (node (lf 3959644171) (lf 1134999473395925016) (lf 3959644171) (lf 3959644171)) (node (lf 1423205656265465914) (lf 105015708942384) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040943819) (lf 990868891083964428) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 909834883848290372) (lf 3293509) (lf 3293509))) (node (node (lf 1466531) (lf 7084369471799921393704) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 990900776048754758) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135043461982863588) (lf 90167202086948) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539313))) (node (node (node (lf 1543577607) (lf 14631329882) (lf 1543577607) (lf 1543577607)) (node (lf 12617859212) (lf 963875880890449984) (lf 12617859212) (lf 12617859212)) (node (lf 5839167513) (lf 990866690986606600) (lf 5839167513) (lf 5839167513)) (node (lf 1007727) (lf 891816085010481200) (lf 1007727) (lf 1007727))) (node (node (lf 10035172900632860393480) (lf 1116985074618007568) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 76972794044428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 801717702841729036) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8117414170323392626744) (lf 3178789) (lf 3178789))) (node (node (lf 4093878285) (lf 963872580610506776) (lf 4093878285) (lf 4093878285)) (node (lf 1564855) (lf 860288695843356722) (lf 1564855) (lf 1564855)) (node (lf 7449731119) (lf 765702103854563364) (lf 7449731119) (lf 7449731119)) (node (lf 3457357) (lf 8117513257211776352326) (lf 3457357) (lf 3457357))) (node (node (lf 100617059377319) (lf 981877085260431400) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495254456089526284) (lf 115461539594322) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577781975) (lf 9002812839971183280166) (lf 16577781975) (lf 16577781975)) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 981891934036115520) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260774) (lf 105014367084580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 7453313342881852227592) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 108858631045168) (lf 8658067521) (lf 8658067521))) (node (node (lf 945853788618670227) (lf 16643981328) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 136902151184567) (lf 909832139095752740) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564517) (lf 7231952416195958210572) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 909828287046959160) (lf 3359023) (lf 3359023))) (node (node (lf 990895282853224588) (lf 92369446043676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 565315) (lf 945860937456959544) (lf 565315) (lf 565315)) (node (lf 7986896947) (lf 7748434241857140441124) (lf 7986896947) (lf 7986896947)) (node (lf 3293529) (lf 9003002015344788996178) (lf 3293529) (lf 3293529))) (node (node (lf 31339370061863) (lf 963865985285799982) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410819158163) (lf 6051162634893771505672) (lf 120410819158163) (lf 120410819158163)) (node (lf 140754200477940) (lf 91266713714726) (lf 140754200477940) (lf 140754200477940)) (lf 1597456)))) (node (node (node (node (lf 1138823) (lf 117660831105048) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 136352327729216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7852433477) (lf 738665112659066888) (lf 7852433477) (lf 7852433477)) (node (lf 9298289549712696230074) (lf 891806191687614506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624254603) (lf 119857707090010) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 909832137216704520) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832853149) (lf 891787499989942280) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 9002857882564526833714) (lf 3178761) (lf 3178761))) (node (node (lf 2214797321) (lf 864776894657298456) (lf 2214797321) (lf 2214797321)) (node (lf 138001260109979) (lf 860285396771553322) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500754985) (lf 8117459182130410602508) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 945859282820808764) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 7084333443002902364200) (lf 4362346521) (lf 4362346521)) (node (lf 14430036103) (lf 990899676537126980) (lf 14430036103) (lf 14430036103)) (node (lf 13724936103172250681428) (lf 7453376408669798318116) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 1135014318951071772) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 138555109113976) (lf 15772115115) (lf 15772115115)) (node (lf 1761367) (lf 6789167505832317108232) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 97863783039024) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3154255887) (lf 138546786795536) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 105012756086796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 7453223273088327909388) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 909824988512075826) (lf 3293461) (lf 3293461))) (node (node (lf 12550643867) (lf 95665028186136) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 107758515421232) (lf 16980091067) (lf 16980091067)) (node (lf 15772246187) (lf 747687701318516772) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 945863680867319876) (lf 3227975) (lf 3227975))) (node (node (lf 10773348921001831055364) (lf 8043645199630836695080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 108864469827654) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135043461982748884) (lf 7231889380094826070054) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 954870335600754742) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 9298276011418640646208) (lf 26941189349415) (lf 26941189349415)) (node (lf 189121772027928) (lf 6936777487219280986120) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105591) (lf 103361072824368) (lf 2105591) (lf 2105591))) (node (node (lf 10035244966473436856328) (lf 954858784151683088) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 35737953558569) (lf 1098955282677751820) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990851) (lf 891789696731316236) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 7305793459875714990136) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186381) (lf 1116998268757737496) (lf 103914386186381) (lf 103914386186381)) (node (lf 96716463925156082222497824) (lf 891810589130145842) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 62129856946281) (lf 846766893926055972) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 108858899759174) (lf 3457359) (lf 3457359))) (node (node (lf 127005875314855) (lf 102266258800686) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920488879339945998) (lf 120953259130943) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 846767996390572070) (lf 2039929) (lf 2039929)) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 1135014321366990912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622121) (lf 630578720997998600) (lf 35737416622121) (lf 35737416622121)) (node (lf 1126020867820241098) (lf 828737105475076104) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249050873) (lf 111057654333488) (lf 17249050873) (lf 17249050873))) (node (node (lf 1243039678521868306) (lf 963875879145439248) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1116998273120780456) (lf 990896932388569124) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15369543845) (lf 8117396131735627300876) (lf 15369543845) (lf 15369543845)) (node (lf 3326257) (lf 9002956965054864048184) (lf 3326257) (lf 3326257))) (node (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 1098983324787834936) (lf 1614019) (lf 1614019)) (node (lf 16577896691) (lf 6936804524210208047140) (lf 16577896691) (lf 16577896691)) (node (lf 3473755) (lf 120953527664732) (lf 3473755) (lf 3473755))) (node (node (lf 57728185999399) (lf 116560447045686) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056162730178) (lf 6936606350433440595976) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200477880) (lf 891806189405732906) (lf 140754200477880) (lf 140754200477880)) (lf 13086867472))))) (node (node (node (node (node (lf 90119) (lf 13087146000) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 12482887738) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 8117197971152999383048) (lf 1744981) (lf 1744981)) (node (lf 8255332411) (lf 7453286339975785627690) (lf 8255332411) (lf 8255332411))) (node (node (lf 11342520453) (lf 138549404860494) (lf 11342520453) (lf 11342520453)) (node (lf 62125695688721) (lf 765686709819359240) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 7748479262460251439112) (lf 1810525) (lf 1810525)) (node (lf 2105537) (lf 115455969345584) (lf 2105537) (lf 2105537))) (node (node (lf 3691192343) (lf 138546787237904) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 90167202013220) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 7453331359479384997900) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 1098979471933636664) (lf 3309875) (lf 3309875))) (node (node (lf 1269911) (lf 10469900316) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 945860937725395004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880243) (lf 828752498369429540) (lf 16577880243) (lf 16577880243)) (lf 3318163))) (node (node (node (lf 1335435) (lf 878294296783290396) (lf 1335435) (lf 1335435)) (node (lf 101166412497032) (lf 16912449614) (lf 101166412497032) (lf 101166412497032)) (node (lf 7852499029) (lf 6789149491433807593480) (lf 7852499029) (lf 7852499029)) (node (lf 68727329366077) (lf 990885383489945642) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7453250302387237781643) (lf 1135043458626453624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 990866691188293640) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353181) (lf 8117513223126915891208) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 882803390479368242) (lf 3326217) (lf 3326217))) (node (node (lf 3825410057) (lf 819747494782369816) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 891817740988891178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196222757368004648) (lf 909804097522712588) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506497) (lf 103361341620284) (lf 3506497) (lf 3506497))) (node (node (lf 303139) (lf 11274928168) (lf 303139) (lf 303139)) (node (lf 1613961) (lf 107759388057668) (lf 1613961) (lf 1613961)) (node (lf 136905641320661) (lf 909817291662245924) (lf 136905641320661) (lf 136905641320661)) (lf 3260781))) (node (node (node (lf 11074084997) (lf 963877534318641198) (lf 11074084997) (lf 11074084997)) (node (lf 12684976293) (lf 9150539925943575281722) (lf 12684976293) (lf 12684976293)) (node (lf 135804116066455) (lf 801715503818473480) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975708) (lf 909828284765110320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745222795) (lf 783718697226534928) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 891817738975625228) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 6789149493632830849036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 990889781536456754) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 14227767320) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 120959097602096) (lf 1564735) (lf 1564735)) (node (lf 8389533805) (lf 747687705076613156) (lf 8389533805) (lf 8389533805)) (node (lf 3195211) (lf 9003002007648207601732) (lf 3195211) (lf 3195211))) (node (node (lf 1026913085091496068) (lf 981877083783938088) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241738765) (lf 111057654505546) (lf 6241738765) (lf 6241738765)) (node (lf 7986667575) (lf 891803990382477350) (lf 7986667575) (lf 7986667575)) (lf 3408249))) (node (node (node (lf 11208351879) (lf 954870335869190202) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 119854284357710) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 8117369107938839773192) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 990899676335603760) (lf 2056383) (lf 2056383))) (node (node (lf 679955) (lf 12482723856) (lf 679955) (lf 679955)) (node (lf 66524279136281) (lf 860285396368900132) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 76973062094860) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 882806689282687032) (lf 3326247) (lf 3326247))) (node (node (lf 121508719763613) (lf 1135023662652096536) (lf 121508719763613) (lf 121508719763613)) (node (lf 141300197728441) (lf 105015306715186) (lf 141300197728441) (lf 141300197728441)) (node (lf 13577380161132323242032) (lf 990882084149395492) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3277139) (lf 990902975675990090) (lf 3277139) (lf 3277139))) (node (node (lf 8486322021408760414342) (lf 136351119769646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222141603906) (lf 1098999263142862940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 882796793678037030) (lf 66528306077753) (lf 66528306077753)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 1597464) (lf 286739) (lf 286739)) (node (lf 57728186064937) (lf 136351925076026) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241820755) (lf 738665108900970504) (lf 6241820755) (lf 6241820755)) (node (lf 16980599003) (lf 7453313361573549899818) (lf 16980599003) (lf 16980599003))) (node (node (lf 5033271307) (lf 116561319690324) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446929) (lf 860288693024784392) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389369941) (lf 9002857859474782650376) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1098999263142838320) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 1135023662652096528) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 882796792805621798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 7453367388276404027404) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 882808888037507132) (lf 3506487) (lf 3506487))) (node (node (lf 1564823) (lf 7822284264148849655836) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 891820491177246788) (lf 1630279) (lf 1630279)) (node (lf 9224480056519836713138) (lf 7305793448880598712356) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260771))) (node (node (node (lf 1089541) (lf 89620667285532) (lf 1089541) (lf 1089541)) (node (lf 10994736881380318601250) (lf 14362214486) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134704470319301) (lf 7748380183268449107976) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658419772) (lf 828760191729549360) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946263563) (lf 196624) (lf 1946263563) (lf 1946263563)) (node (lf 1089973376418857106) (lf 105012488142856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 990866692060708872) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 8117459203021131530290) (lf 3375377) (lf 3375377))) (node (node (lf 3959660571) (lf 981877083783626776) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 105014769844266) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 945832894541742092) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 891820485338775620) (lf 3195205) (lf 3195205))) (node (node (lf 1351843) (lf 11275206696) (lf 1351843) (lf 1351843)) (node (lf 7181295691) (lf 909835982755938374) (lf 7181295691) (lf 7181295691)) (node (lf 136905641205973) (lf 945846088949710884) (lf 136905641205973) (lf 136905641205973)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 1597518) (lf 13221798021) (lf 13221798021)) (node (lf 103365502861452) (lf 954868681635692608) (lf 103365502861452) (lf 103365502861452)) (node (lf 135254360244374) (lf 891787497708060680) (lf 135254360244374) (lf 135254360244374)) (node (lf 1139548161054572732) (lf 101162317971504) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 26939175837705) (lf 963862685005709328) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968418983) (lf 945832893937762316) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 747674511205515276) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 1098976173398786098) (lf 3473695) (lf 3473695))) (node (node (lf 51131384569883) (lf 16912449560) (lf 51131384569883) (lf 51131384569883)) (node (lf 516143) (lf 12818677808) (lf 516143) (lf 516143)) (node (lf 7584211047) (lf 7453250307880231714852) (lf 7584211047) (lf 7584211047)) (node (lf 3342667) (lf 8117477228414757322822) (lf 3342667) (lf 3342667))) (node (node (lf 88859811120685952419553314) (lf 9150539916047970631720) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315431437) (lf 990907373118521426) (lf 7315431437) (lf 7315431437)) (node (lf 16712130743) (lf 91266713255974) (lf 16712130743) (lf 16712130743)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 954870336271843392) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 9298122900026426048596) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 6936804508817045258248) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058960071049406) (lf 909835981346619440) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12013756563) (lf 14362001424) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 882795693293994020) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 7748434228663000907788) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 9002902921859335503928) (lf 3260715) (lf 3260715))) (node (node (lf 990895282853224602) (lf 136347495825432) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1153027620231151776) (lf 882806688410271800) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255348851) (lf 7231925407792333471780) (lf 8255348851) (lf 8255348851)) (node (lf 3178841) (lf 1098989367538319434) (lf 3178841) (lf 3178841))) (node (node (lf 31338833174565) (lf 864786793483468846) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953392339) (lf 134148204068959) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950943288) (lf 945847188461338662) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107212852920336)))) (node (node (node (node (lf 1204357) (lf 13086867480) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 117660629778496) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241820741) (lf 7231862342004387381256) (lf 6241820741) (lf 6241820741)) (node (lf 16846250203) (lf 7453367404769078444074) (lf 16846250203) (lf 16846250203))) (node (node (lf 9597722763) (lf 117660831318102) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 882780300131205128) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 882780300735184904) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3318163) (lf 7231952437086679138354) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 138546787516432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393259) (lf 105014501408806) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 8117477222917199183932) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 9150539909450900865052) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 945863686705791044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727597867093) (lf 882795693897973796) (lf 68727597867093) (lf 68727597867093)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 981891931620196380) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 138553095848026) (lf 11745452171) (lf 11745452171)) (node (lf 134155184283858) (lf 9002758780282980319240) (lf 134155184283858) (lf 134155184283858)) (node (lf 114852675792886373586534460) (lf 945853783786012720) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537246853) (lf 117653515730960) (lf 10537246853) (lf 10537246853)) (node (lf 30239992635415) (lf 860277698176778252) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 6125057699778824273932) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 7748542335944778924082) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 11677319192) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114716) (lf 105015977410608) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040943787) (lf 76973062553612) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 909834884116725828) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 9150404808059149271080) (lf 1351717) (lf 1351717)) (node (lf 128657491845314) (lf 108858631045183) (lf 128657491845314) (lf 128657491845314)) (node (lf 1135043461982863572) (lf 1098968476817358884) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3424627))) (node (node (node (lf 2617319431) (lf 917539) (lf 2617319431) (lf 2617319431)) (node (lf 103365502861452) (lf 9150548936441364922432) (lf 103365502861452) (lf 103365502861452)) (node (lf 8120885273) (lf 74773770403848) (lf 8120885273) (lf 8120885273)) (node (lf 974959) (lf 909830483788398640) (lf 974959) (lf 974959))) (node (node (lf 10035244958226898321416) (lf 1134999473395925008) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653869361651826838) (lf 105012756578316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 828739301008605196) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 846777891995222072) (lf 3195173) (lf 3195173))) (node (node (lf 6241361933) (lf 1116994970222805016) (lf 6241361933) (lf 6241361933)) (node (lf 1564847) (lf 882810542271004722) (lf 1564847) (lf 1564847)) (node (lf 16040943791) (lf 9002776810074652622884) (lf 16040943791) (lf 16040943791)) (node (lf 3490125) (lf 945864780378947654) (lf 3490125) (lf 3490125))) (node (node (lf 96218610196615) (lf 1116985074618597416) (lf 96218610196615) (lf 96218610196615)) (node (lf 1495254456089477132) (lf 115455969452114) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16577781943) (lf 7231952430489609371686) (lf 16577781943) (lf 16577781943)) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 105564055928896) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 12818571312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733373595) (lf 7748461248061741924360) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 108858899480624) (lf 8658034801) (lf 8658034801))) (node (node (lf 5704491033) (lf 16912449552) (lf 5704491033) (lf 5704491033)) (node (lf 136901614297257) (lf 909817291058266148) (lf 136901614297257) (lf 136901614297257)) (node (lf 6778560549) (lf 7305739392490930634764) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 9002920936257845018680) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 7822176177757792567324) (lf 270351) (lf 270351)) (node (lf 581699) (lf 105015709335608) (lf 581699) (lf 581699)) (node (lf 8255332403) (lf 8117369123332002562084) (lf 8255332403) (lf 8255332403)) (node (lf 3342681) (lf 115455969525842) (lf 3342681) (lf 3342681))) (node (node (lf 26940786663433) (lf 1116988373153480750) (lf 26940786663433) (lf 26940786663433)) (node (lf 133604958691475) (lf 6124949611188743929864) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058410315284664) (lf 1098969576328986662) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 107214597963792)))) (node (node (node (node (lf 1204359) (lf 119859854393368) (lf 1204359) (lf 1204359)) (node (lf 101166412513444) (lf 138551351017536) (lf 101166412513444) (lf 101166412513444)) (node (lf 696389) (lf 738665112927502344) (lf 696389) (lf 696389)) (node (lf 2072701) (lf 909820590197129258) (lf 2072701) (lf 2072701))) (node (node (lf 13624270987) (lf 119859854573658) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 909801897895477256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053766869) (lf 891787500258377736) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 7305793456577180106802) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 963856087935844376) (lf 270361) (lf 270361)) (node (lf 7010609527555859234970) (lf 860288695306485802) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642281) (lf 891789699013197836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 945859283089244220) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 783718701655769128) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 107759119401023) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13724918087124272316500) (lf 891802893152731172) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3342697))) (node (node (node (lf 303109) (lf 11678277678) (lf 303109) (lf 303109)) (node (lf 15771984011) (lf 9150449851752004452406) (lf 15771984011) (lf 15771984011)) (node (lf 5839151175) (lf 6936741458422261956616) (lf 5839151175) (lf 5839151175)) (node (lf 141304224719069) (lf 1098976173398310960) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5301739535) (lf 10469212176) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 860285394758287372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 7748371178268217606156) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 9002920932959310135346) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 12214255640) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 108864469516336) (lf 12953559197) (lf 12953559197)) (node (lf 1126030764498567338) (lf 6789149506826970382372) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260743) (lf 945863681135755332) (lf 3260743) (lf 3260743))) (node (node (lf 10773348921001831055364) (lf 864783494948585512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241738821) (lf 108858899685446) (lf 6241738821) (lf 6241738821)) (node (lf 2023543) (lf 765703203366191142) (lf 2023543) (lf 2023543)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 107214598438966) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 963886874261880910) (lf 26941189349391) (lf 26941189349391)) (node (lf 1549304248285167640) (lf 7231925392399170682888) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105583) (lf 103361341259824) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 963865983540641808) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 747687704472633380) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990819) (lf 909804095509233676) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 7453367412465659838520) (lf 3326245) (lf 3326245))) (node (node (lf 121506572230797) (lf 1135012667535654936) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 909832140035276850) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946225) (lf 882795691481890852) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490127) (lf 1098987168515031110) (lf 3490127) (lf 3490127))) (node (node (lf 127005875364007) (lf 105564793733166) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 120959097700444) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147509) (lf 846767996659007526) (lf 8121147509) (lf 8121147509)) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 116561319460942) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189333009) (lf 860277697908342792) (lf 26941189333009) (lf 26941189333009)) (node (lf 990912328639266970) (lf 9002839845076273135624) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105597) (lf 111057922768944) (lf 2105597) (lf 2105597))) (node (node (lf 1243039678253383684) (lf 105560632983568) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 136352328261814) (lf 990882084351082532) (lf 136352328261814) (lf 136352328261814)) (node (lf 134155788124324) (lf 828739304229896204) (lf 134155788124324) (lf 134155788124324)) (node (lf 3162419) (lf 990893080071340088) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 105563585773596) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 882810542942093372) (lf 1630403) (lf 1630403)) (node (lf 16846332147) (lf 7231952429390097743908) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 1098999263142936668) (lf 3490139) (lf 3490139))) (node (node (lf 57727112241161) (lf 12214730806) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043744303020015894674) (lf 7231754255613330292744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200461496) (lf 93465468076074) (lf 140754200461496) (lf 140754200461496)) (lf 116561319460880))))) (node (node (node (node (node (lf 155655) (lf 136352529055760) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 116560715481146) (lf 57728185999397) (lf 57728185999397)) (node (lf 5704933445) (lf 630578721601978376) (lf 5704933445) (lf 5704933445)) (node (lf 8255135803) (lf 801734199408476202) (lf 8255135803) (lf 8255135803))) (node (node (lf 92368171745412) (lf 138551552344142) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416572945) (lf 105012487651336) (lf 35737416572945) (lf 35737416572945)) (node (lf 8389369947) (lf 8117414143935113560072) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 1098993765584617520) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 963886874261880848) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 1098983323445657636) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 846753702739410956) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 1098979471933669432) (lf 3326259) (lf 3326259))) (node (node (lf 1269903) (lf 136349911810076) (lf 1269903) (lf 1269903)) (node (lf 15369674949) (lf 105015977771068) (lf 15369674949) (lf 15369674949)) (node (lf 16846315731) (lf 828752498637864996) (lf 16846315731) (lf 16846315731)) (lf 3514795))) (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 7852433477) (lf 6936723444023752441864) (lf 7852433477) (lf 7852433477)) (node (lf 68727329235005) (lf 990885383758381098) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1155085) (lf 85763786211344) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 74773770526728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1135028616763703452) (lf 945830695518486536) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195149) (lf 9002893911361545863218) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 864783491727163416) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 909832139498405930) (lf 1548349) (lf 1548349)) (node (lf 13282196226605860044840) (lf 909804097791148044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522881) (lf 1098981670956892220) (lf 3522881) (lf 3522881))) (node (node (lf 319523) (lf 116559507521576) (lf 319523) (lf 319523)) (node (lf 13289160840) (lf 1098986074036666436) (lf 13289160840) (lf 13289160840)) (node (lf 139104664576213) (lf 909817291930681380) (lf 139104664576213) (lf 139104664576213)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 981891932828155950) (lf 13221568645) (lf 13221568645)) (node (lf 11476967565) (lf 9298113878533520130106) (lf 11476967565) (lf 11476967565)) (node (lf 135254360342726) (lf 828737101985349640) (lf 135254360342726) (lf 135254360342726)) (node (lf 1153060609606975676) (lf 945857082320945200) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745222791) (lf 11274616848) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 891789698409218060) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 7305658327697637818380) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 990889781804892210) (lf 3359007) (lf 3359007))) (node (node (lf 8043618171440365453450) (lf 14630469656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 12818645040) (lf 532543) (lf 532543)) (node (lf 8389501029) (lf 747687705345048612) (lf 8389501029) (lf 8389501029)) (node (lf 3244363) (lf 107759388131396) (lf 3244363) (lf 3244363))) (node (node (lf 1368103) (lf 1134999473396236328) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 111063493083210) (lf 7315480589) (lf 7315480589)) (node (lf 16712130803) (lf 945847186716229670) (lf 16712130803) (lf 16712130803)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 102265521045562) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 1135026961187029070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104575551798932480008470554) (lf 801715507442368520) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 107759119401008) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 12885426192) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 860288694903832612) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258181) (lf 1098955282677366796) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 9002893914660080746552) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730829) (lf 117655261069336) (lf 121508719730829) (lf 121508719730829)) (node (lf 869299194305118368) (lf 1098983324385181746) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13577380161132323209264) (lf 90166933192740) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3293523) (lf 990902975944425546) (lf 3293523) (lf 3293523))) (node (node (lf 8486322024707295297670) (lf 138550143057966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 12818677864) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131065) (lf 8117459196424061763622) (lf 8121131065) (lf 8121131065)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 138550948364346) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 6567779555349635563528) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 828755797172748330) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885804043) (lf 1117009268907638868) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333678120) (lf 828737104602660872) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241820701) (lf 7453367386077380771848) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 7248609328) (lf 3252619) (lf 3252619))) (node (node (lf 12282159239) (lf 117655261069328) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 891803992060379174) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 8117450174931155845132) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 882808888305942588) (lf 3522871) (lf 3522871))) (node (node (lf 855771900466610318) (lf 981870486714171420) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12027736550504854511682) (lf 891820484734795844) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2007157) (lf 7453367401470543560740) (lf 2007157) (lf 2007157)) (lf 3309923))) (node (node (node (lf 872488965) (lf 107212853329948) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 138552827412566) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206597) (lf 8117315064743311228936) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 846774590507466800) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946296333) (lf 100059182202896) (lf 1946296333) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 74774039224328) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2105565) (lf 74774039298056) (lf 2105565) (lf 2105565)) (node (lf 3457297) (lf 891810589734125618) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 92366493253656) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 1098983323848310826) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 945832894810177548) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 7748542345840383574084) (lf 3227973) (lf 3227973))) (node (node (lf 1368227) (lf 136350717116456) (lf 1368227) (lf 1368227)) (node (lf 5302214667) (lf 945864786217418822) (lf 5302214667) (lf 5302214667)) (node (lf 139104664461525) (lf 990882084955062308) (lf 139104664461525) (lf 139104664461525)) (lf 3482023))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (node (lf 12617859236) (lf 9150539929242110165056) (lf 12617859236) (lf 12617859236)) (node (lf 1108003719927611542) (lf 909801896485978120) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609204125884) (lf 1098979471933243440) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 26940249612297) (lf 981877083783626768) (lf 26940249612297) (lf 26940249612297)) (node (lf 7010591510958326464662) (lf 990868890211549196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 7305676342096147333132) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7231970454783723536440) (lf 3490079) (lf 3490079))) (node (node (lf 2214830093) (lf 864791188308672536) (lf 2214830093) (lf 2214830093)) (node (lf 1581247) (lf 134153237332016) (lf 1581247) (lf 1581247)) (node (lf 7584211023) (lf 7748398213060121411620) (lf 7584211023) (lf 7584211023)) (node (lf 3391821) (lf 909835983359918150) (lf 3391821) (lf 3391821))) (node (node (lf 88859811084653856798556166) (lf 8043744278822639026216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628045) (lf 115461539561554) (lf 7315628045) (lf 7315628045)) (node (lf 16577880279) (lf 1098969576328527910) (lf 16577880279) (lf 16577880279)) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 963877535526600768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 1117010363386036310) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139091) (lf 7231952413996934955016) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 945864778902454320) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 14630469648) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710617518104) (lf 891817740586237988) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7315693605) (lf 801717706465624076) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 8117477220718175928376) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939724) (lf 138546787516440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 891817741928415288) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852679251) (lf 7305712384087305895972) (lf 7852679251) (lf 7852679251)) (node (lf 3211609) (lf 990907373722501202) (lf 3211609) (lf 3211609))) (node (node (lf 22542605918217) (lf 9150449847353957941294) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092925651) (lf 134153237332076) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554745) (lf 990883184466690086) (lf 136905775554745) (lf 136905775554745)) (lf 107214061027344)))) (node (node (node (node (lf 1335429) (lf 116561319460888) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 119859653066816) (lf 101716168335497) (lf 101716168335497)) (node (lf 7852499029) (lf 7453223270889304653832) (lf 7852499029) (lf 7852499029)) (node (lf 16846250171) (lf 882798992432857130) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403029131) (lf 1117010368419266646) (lf 10403029131) (lf 10403029131)) (node (lf 63225878470707) (lf 891817738707189768) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832853205) (lf 882780301003620360) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 828760195219259442) (lf 3326211) (lf 3326211))) (node (node (lf 1677910025) (lf 1135043453861691408) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393243) (lf 1098969576328912934) (lf 138001394393243) (lf 138001394393243)) (node (lf 15503777959) (lf 7453376395475658784780) (lf 15503777959) (lf 15503777959)) (node (lf 3178813) (lf 909830485801779260) (lf 3178813) (lf 3178813))) (node (node (lf 4362346525) (lf 9298113862040845713436) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 945863680263340100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 112434676557187077582389332) (lf 882795694166409252) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3228009))) (node (node (node (lf 106501) (lf 107212853608476) (lf 106501) (lf 106501)) (node (lf 15772016811) (lf 16643981424) (lf 15772016811) (lf 15772016811)) (node (lf 134154714497220) (lf 765686706665242632) (lf 134154714497220) (lf 134154714497220)) (node (lf 139105067245789) (lf 990889780730806320) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85771370446980) (lf 7516389392) (lf 85771370446980) (lf 85771370446980)) (node (lf 65424633258023) (lf 738667311078342668) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 738667307924226060) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 8117477217419641045042) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 864786790262095896) (lf 10537361555) (lf 10537361555)) (node (lf 12953559227) (lf 107756703440944) (lf 12953559227) (lf 12953559227)) (node (lf 16846250187) (lf 1098955282677825548) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 9002920942854914785348) (lf 3162439) (lf 3162439))) (node (node (lf 1315073083908046852) (lf 7822284270745919422504) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 119860392116362) (lf 108864469794886) (lf 119860392116362) (lf 119860392116362)) (node (lf 1117027414004498644) (lf 1098968476817391652) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (node (lf 12617810060) (lf 1116998268758130752) (lf 12617810060) (lf 12617810060)) (node (lf 8120868889) (lf 74774038839304) (lf 8120868889) (lf 8120868889)) (node (lf 115457138689183988937637950) (lf 945859281344233520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035244966473436872716) (lf 11677319184) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9076653868811560468630) (lf 76973062479884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 846753699786522636) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 846777892263657528) (lf 3227941) (lf 3227941))) (node (node (lf 6241624093) (lf 963875879145439256) (lf 6241624093) (lf 6241624093)) (node (lf 1581121) (lf 882803389875388466) (lf 1581121) (lf 1581121)) (node (lf 16040911023) (lf 801730896981262372) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 990900776652734534) (lf 3359055) (lf 3359055))) (node (node (lf 127005338443943) (lf 1134999473396514856) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 1098993770618060882) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 828753597881057318) (lf 16577650871) (lf 16577650871)) (lf 3506557))) (node (node (node (lf 79790579942186610048679940) (lf 107215269527616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 107764958093380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139035) (lf 8117396129536604045320) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034753) (lf 1098987168514752560) (lf 8658034753) (lf 8658034753))) (node (node (lf 1243008891927805956) (lf 954865381221548048) (lf 1243008891927805956) (lf 1243008891927805956)) (node (lf 136902151184553) (lf 945860936114782244) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443547845) (lf 7453313345080875483148) (lf 16443547845) (lf 16443547845)) (node (lf 3211569) (lf 8117513249515194957880) (lf 3211569) (lf 3211569))) (node (node (lf 221199) (lf 95667980976156) (lf 221199) (lf 221199)) (node (lf 614467) (lf 101162049855544) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 801730900605157412) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 1098993765584797778) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128487) (lf 102266795671606) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605361377491) (lf 630578717843881992) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284664) (lf 1098969576329019430) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 105564055535632)))) (node (node (node (node (lf 1335431) (lf 13087146008) (lf 1335431) (lf 1335431)) (node (lf 92919873962120) (lf 14227767374) (lf 92919873962120) (lf 92919873962120)) (node (lf 958549) (lf 9002749773083725561864) (lf 958549) (lf 958549)) (node (lf 68727732084845) (lf 9002920928561263624234) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11476885643) (lf 1135026965952036954) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 945860934235734024) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733455517) (lf 8117477194329896861704) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227913) (lf 7453367409167124955186) (lf 3227913) (lf 3227913))) (node (node (lf 3825410057) (lf 1116978477548142616) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150620029098) (lf 860290894329774122) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860044900) (lf 891789699281633292) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408193) (lf 990895279094595644) (lf 3408193) (lf 3408193))) (node (node (lf 12953329821) (lf 100066832859176) (lf 12953329821) (lf 12953329821)) (node (lf 1630405) (lf 107764958167108) (lf 1630405) (lf 1630405)) (node (lf 13724936101522781798484) (lf 891802893421166628) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3178861))) (node (node (node (lf 565253) (lf 878301994572759086) (lf 565253) (lf 565253)) (node (lf 102816082649227) (lf 100063074959414) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038389123694614) (lf 7453250292487068925960) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719037) (lf 846777889042399280) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5301723147) (lf 864776894657298448) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957927) (lf 860288693293219852) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 738667311682322444) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 8117513246216660074546) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 12482723864) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 108858027065392) (lf 16980123837) (lf 16980123837)) (node (lf 68727060930667) (lf 6936723459416915230756) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 9002956971651933814852) (lf 3293511) (lf 3293511))) (node (node (lf 1315106069256880132) (lf 9150449844055423057960) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315480645) (lf 1098987173548294214) (lf 7315480645) (lf 7315480645)) (node (lf 8121147479) (lf 828753594659766310) (lf 8121147479) (lf 8121147479)) (lf 3342709))) (node (node (node (lf 10134560903) (lf 1116999922186387510) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 981901273039798350) (lf 26941189316623) (lf 26941189316623)) (node (lf 1549304248285167640) (lf 7305712368694143107080) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105535) (lf 1098981670956531760) (lf 2105535) (lf 2105535))) (node (node (lf 188435) (lf 95665028186128) (lf 188435) (lf 188435)) (node (lf 66524816023607) (lf 860280998322323492) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 945832893065068556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 7748515317645549535288) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730843) (lf 116553870327832) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288176160) (lf 945860937054306354) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70926084186217) (lf 891802890870849572) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539279) (lf 8117513259410799607882) (lf 3539279) (lf 3539279))) (node (node (lf 6715398561535624495238) (lf 11677581358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 120953259155548) (lf 1728595) (lf 1728595)) (node (lf 8121147497) (lf 7305793449980110340134) (lf 8121147497) (lf 8121147497)) (lf 3408255))) (node (node (node (lf 9740061028098951421958) (lf 117660831105102) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 62125695688745) (lf 738665112055087112) (lf 62125695688745) (lf 62125695688745)) (node (lf 1126020867820241050) (lf 7231970428395444469768) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249050817) (lf 1098989367538040880) (lf 17249050817) (lf 17249050817))) (node (node (lf 1243039678521819140) (lf 1116998268757737488) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 136351858475176) (lf 105014367158308) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892455) (lf 828739304498331660) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 990893080339775544) (lf 3195187) (lf 3195187))) (node (node (lf 1319063) (lf 10469621788) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 882808887433527356) (lf 1663171) (lf 1663171)) (node (lf 16443662547) (lf 7305739405685070168100) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 1098999263142969436) (lf 3539291) (lf 3539291))) (node (node (lf 31339370061861) (lf 136351656640566) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929188018558074372242) (lf 7305541231908302716936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 93465736511530) (lf 2056315) (lf 2056315)) (lf 117660831105040))))))
set_option maxRecDepth 524288 in
private def p27223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf621eec4ad07b90fae1bc83eaa0870854821436f83460dba81cc663207140de0d790369f070dec7c1504186f64102822c1b1208940ce1a890329fcb145c7f2500d8a6240327f0c37f1fc13f8e1bf8fe29fd3162c7f44fd386fe3f4a7dcc4ef1f713f460d08fd09fbb0dfc7ee4fc786ea3f1a346c3510d1909ce1aa827284f30d5413c438b86f60e2a1dbc37f076d0ed61bf83b485a30d4c16842d586a60b5216bc35305ad0fee1c083fa864b0d44192431f86a20c7a18ec351063907960d781e483c306bc0f041e7835e079a153c1b3054d0aae0d982aa88070e0420143fd87020ff20efc1af03bd0b3e1a982ce85a70d4c16945bb818a16ea157c1b3055d0aa60d982a8855b06cc15642438362090a1cec37d07390ee61bf83b887770dfc1dd4401870210021b4c34f06d10d9e1a78366a0b30df482c41c5835a07127e6c1b31f993ece1a98fb2a0e33e3c1d340c784e2031c04346c98d9205ea7e7c34f1f9d41be01f8384a0db03fc835d005070941a626885b28e171f1c38550678dbe0a6a832c59d20c70e1439987bc936b038c4da50619ffe0c0282fc6bb0f79050e0a18796a0bb018403683a6a0b719b4137818ea0b301b428b839ca0af031c062802a870b0dcc1c25055894212ca1ffc38107fd26ce2098f388d8b1ca4362494f826a181c1f08468924b253c4d9892705be24924d9c2eb05ca26ca4a7c2ed05c60ba44a75053a0a6055c0a98c04a0a72fec0aa8c869a530efc1e68d28a0a3102c79f504f9e8a10447b9504d8cb6198432249b586e600fc07e900507090ffe2c583fe926326d4498504b87020dec21b5049827202cc0b450478ba60e6422643ff81e20ffa822c37f0a76137a190c3510641410e0228a3d80c2021a378c71b0de126d651e82e705ba26d251ec9bf05c228f2820c04d071524c64a8893105b6256a81fc0190042021a81ed035206d40ee00e8086a0731974325503780c2079281ac5150a2219b2522c233063d0a6e0d5829a93df0a144f74995932a29141948a4ea067183c190503187020ffa817c50500ae149403e902d8f361a8e3c286a2a05702ec13446998a1615cc15b84c503a21a643c8432386a20c8a814c3510c1e0c8a813c13b02dd09de1aa8276a04b0d3c0cf8366a047139c292422b8352022c115501f84e6348e2ab855509bd117e21e845e9a270e741d3436f8d0a0dba687cd231a26343c1df8d329a27348c80f83bd1a2540862738384a03f0f0c691cd271a460f24686501d8242311a4ffd01d203e27e417589fea03f0b741728a1aa03b252c49e82df1281406e33086590bf5406610781f51995405e6198c5703ee32ba80acdc303fa399a809c3510afa16041925011878a0f047a1500f86a215f42c0831ea01b06a404982308e671e1439941c589f601340e2500b89f216ca804c0e5007a104c7d790079f4603f235dc7850d75401639a86bd8e361af2801c4cf09a2186a7c7c5171f1d0dae1a7868503460daa800c67f0c953ffe34281a306d9099e2a8834d050a02ec13347ab8ce218042a284870c6215943e887d30f553ff633f836c9ff719cc1ae4ff989d600cc7db4ff78dce1b4a7fac571083e038c07e829b0dfa1ad27f9cfdf0cf619b27f8c121083e03f27f7c279013a0ee27f6c093045d1bf63e586fc91b309fc14488d89fd73fac27984ef1e953fae6cb84eb1b313fa6078840285770d2c15d4fe786fa019c1ce4fe5857e3e3a7f1c09b076d3f8609e8139076d1bce3ee86f28d831f4c36047438e861d5a7efc60b0c12137a0f1c1af03c53f7604d83b89f1f06bc7c74fdb869e1a0c179836e9fb30d3c1b74fd782ee035a7eac12f08d53f4e04d83ba9fa3128c2594fcf83460dba7e6c58b01e20aaa0b9c57b09be17242db417182e205f40b94fcb884e3f2607180fe837b13a40de4fc78a1a016c1ca4fc580f63f0e36a869d8f9a1a722fec1a50da606f22fcc5fd0cb617e27e0c20903753efe344872a9f7b080c0dd4fbb8c4610942cf4fb9834a00e40df4fb7834a06fa3d1c7c10f453ed6312859e9f67175c08982d29f63104c07280fe9f5f13cc0df4fad8bae044c2254fab81fe3e8e36c86b98f4e1ae23d0c18102fe09dc33382d48f2f183423f46e586fe14ec05183b88d1f12f4292468d8c2e0c7a25dc56109c6189414886f70df21a3434787a10f2e152425d85228dbf1bf43e587b68c9f3e8c36f427586aa09d2326c64d0cb2193a34cc6990dc91cfe3c2873e9f53195c2b387db0e871f743d447378f961d0a344c6890e6d3e9e0d681c49f4b1cdc7d1c7cb0f251d4e3d787529f4314bc2968d4c8dcf1f2c3734f9f878639923b2c52f0a5a3852348c6910ec93e7628283929f3714943cac68d0f291c0e34887029f330e7c68e47398d1a1ce26fdc39f1bf51bfe1cf8cda8dc31b843e686fe8e971f34370427186aa09c234ac6950e953e5e37087cd0dd13e4e7c98cbe8e031f2c36f46eb8e021f043754f958a0e14927c9c4fb1a211abe3d786ae82230434088802a821f043c085802a86db0d3c1b64f91827a11fa7c7c06d03c90d7e1a3835e8b77197c32e823504e916d62dd84cb0b693e367c68ef3079a3b727c6c3c707823b927c5c3cd1e113e260d7802109a6079a7c3c2bf05f906ee0d281ba854306bc26882a103cd3e160328069031d2386141828d11c13e0e025838a97e700c401b803d17e5) (q (ReplayFast.packedGroup 6 0x1bba511c3371445434e3ca872ca1a3185c11d8322a19f404404350cd8d8205620b7c13d093605ba865c4c909aa16da14fc239053d403e80783daa1930d7c85bc15921131b0c392507d817a035a51bd0b10709288e860823306da05f40c090bc9437198c8404a0d83020db214fc29f00550c3633e907c827304b41864137826e04e401549e5842e09da186c32d0619261e16582aa8d9b1abc366494b8ef21d62479c13702d9159e32d86610c95099e479894b04ce3ffc50d828d146d129633e860f0c95099e2b388f30342252c7ff8a1b146e261c1338a23094a19e44c3894b0a8a42244f28a0d06563972844c0b921123fd2511c8f3130e28dc4a58fff1436159c0d080a721922834252867912961514301832b216e12142438a22a19304ec0b450c7878239a2862c5cf0cd9430e1d590bf8aa60f6a2c2c5850cd9429627481b70a4a428e3ca86d49477197413b49e5827642fa4c3c94b033a3ffc50d4267946e252c4f28fff143619e42b381a111e6099c4c385450949099e2b389e50342029c13384a5894a28ea379c5390485099e51b894b1ffe286c33c855111e615142b287a90de6099c1138252a03f185c1914a338a8a261a511d01f02dd26be30684990c95261e05d85511fe9159e4798987146e26bc057856713ca252c7ff8a1b051a0654194832f141a28ec1199029030e42042a58a23017a28cc807d05b01ad26be4a58fff214a286a2b3c94b1ffe286c1468679032a154485190c306520cbc35686af0d62283451d86f30e461ec4307867d04ce1f7c1b085670c96191c11381fb0942403c12789af038616da861c0bb0502035a860c2330cb219741918187210142fe11990bda10242ee3318322861b180c18650b98ce642de1af90b58c6242363dd871e9297252c47944a58cfa1294259494b946e252c85b894b068228dc1938a3b0ce2151485a908d143542de146833d143542d619e894aa13b003c3a083949467183c1ed83a9075628cc24c909ca16705dc85050b18dba1cd2857c6f30d5942b624c84b2a157181c1d5846aa15308dc29e50a7821e0b524a5ca3712960cfc50d832711e6261c852c28d0cf2065c05790a1017a288a2e1c6190905153637e87890536170c2a6878ca0f3153c83c50a3850202ec850c35f20fe035a152c613027e0a94192509f8aa20a0c84f5081846609d24a5ca3714761514338898709260c9c4a58a1b11e60a34840509fa10a1ecc2b2508b8a8a19c4249812f0c020eac318908b08d5252e2a2867109260c9c19b8a0d129604b430181930c621f5c3618159015e23ca84ec1450901426e36086c8a13318c43ecc6c50fb1425e09a846aa12b01840f14fd79fae0562849c13d090142462a783daa11f1804235508d833a0d7c39187ad21121592845c71b0fad4206842871f0e461eec3d69080a113153c5115087828a18642405085832e420e33c835ea10318c43298564a0ff1ac4392507d894a41d283dc0451f4d41e605e83daa0ef1eb42b347b38e4e1eca83ac1a1096541ce1d58e62a0cb153c2b3505b8eae1ab2828c6910e6140f60fe8d66a0571ccc36750219c9a39041e68cd4a03f04f4519501180ba017c0c750098d261b3a7fdc17b0f213fd606b85650d661eca7f8c01b010d3fbe278906486df0d3c1b74fed8c021f027eac0c504e13f2e078858b05593ef627885fc9f770d5482d4d1386fe344a34cc1a70d313ebe1aa901e9f3b06bc81e4a4583563fd24a7c37f1fdd24c620f9050924b00c47f848d989d63eea3f3c4f31f691f96254894e8fc70f1c80847e1806a40823efc34d20551f761aa8a448fa7249449847d1851623623e6c3471ff51f2e0d290088f8f14c47f647c189523f523d0c1830f411ebe1ba8f9c8f0f00f47d741bd834a06f23c2c03f1f951df62e485f28e5313a47de429983560a620dbc1a5036d0d861a38360845b06a41164231835208c2117c1a9045d0ec61bb83b0871f0dd41c7439586ea0e5215ec34b057907460d381d0839b069c0e641cf834e073a0e5c1a7039509a61a6826885730d2c15c41b9834a06e214ec1ab05390d761a3835c86b70d1c1ad43e986f20fa21c8c37507210e4e1ba8392872f0dd41cb43e586f20f921f3c37907cd119e254846688d712a423543db895a0f6a365c7290d951c9e39487268e1f1ca438746b38e521aca0bdc78702f51b0e3c386c28eab1e1c3aa475d8f0e1d7238dc7870ef91ac63c386b0801f1c6c00746fb8e361bea36ec71b0db91a9638d86a48e0f1c6c38346938f0a1a4a3b9c7850ee51d9e3c287668f5b1ebc3d6475b8f5e1d6a2bcc7c70af11eee3e987d08ef31f4c3bc474f8fa61d3a3c6c7dd0f191a5e3ee86968eef1f743bb47578fba1d5a389c7dd0e251c263ee87088f4f1e9c3dd47718f4e1dc238cc7a70e311c463d387108e8f1f043a346f98f821be2354c7c10d511dbe3e6876e8def1f3437b47898f961e22343c7cb0d0d1d863e587608caf1f8c32b47db8fce195a3dac7df0cad1e463f286568f1f1f8432b478d8fb6195a2bcc7b50af113163c684c48f171e2c26247898f121312368c79109891b3e3c784c482f71b3c0bd46cd8d9a05ea365c6d102f51b1e365817a8d2f1b1c0bd400f8d2e003a349c693001d1a2e345800e8d0f1a1c00741bf834a13ac0df430b86920c2a186c349061911a62548468887f12ac21f43d9895a) (ReplayFast.packedGroup 6 0x2efc27285e312d225444ad85c5021213041ef9181087e2d643b5870f0e0a4472260c121069e2efc2f1895b06a225545d78435098212844b844c186562e0412587cb15dd12e602b807d0d361a2428280ad072a10f45eb42b98cbe060c259414f96de10f45b940ab961602ac04640ad89ca178c81740ab874a19a45859195031a11341a9834f01562a5c55480ad02462a3417c8123151a465454b8505006e0d4c1a781e9042629f427481bb0daa1e548b18524815b2aa401b80a70cbe19a40568155154610bc2148ab10be62a7c2f1843d12d102b655481830cbe062433480ad153e10a4216816b156217cc8b240ad880a060c0c4843d01ca247407c816b0d6e10bc3b78ab10bc6117a055c037161610140568121015607a4260805700fa1a6c35086890d7212e43be80e101be040432f83530cd20d3c0a780af16c222bc15c82d90e1b17ec4ff42b996160d148d082b90f5e427438648af86a622ba8d0caff04262dd284ec4ad018605ea5b0c35511551df601b80fc897300dc25c44c1a32a197c3348bb715de084c2fd8b6f167a17ac06688b88973038c03e86a10d7203f2055d19506a20d4c1aa81df03c2013c00d801d099e134412182af024200dc20280ab176e2c945ac81a90116038c07e86b50d761a1c3de8379097213045d79185085a2efa055c121006e10141ba877d0356038c07e86b50d6e1a1c34e80ab00f11df61ba84ff006e2d8c58d81a901161df45af843d01ca42723bec0a70cbe060c0c48429085a05ac5b0877d16ce05548b2c5e3123d02b68ca835306aa45940f081e703d2013c056812109d200dc89740ad806e2edc09080ad00fa12d4896519f8daa06ea8b2c353069e13fc8b28bb7015a07a410282f916e902b6090805706ea00dc202807d0d361a241ca843d179e460421680ad16c545962688037080a13a41049165233e1b6c0dd519f80ae00dc351919d824201f28b2c20906a20d4c0908b5d05522d625aec0e322c92c9e2b89184815b069407180ad037a06ec2798bea815b1b4c36d86870d7602b407f408da32a0d441a9835520820e2c0088013002a00b4023804b03be079c0f484cf09a213fc12183b901192af63b386da811b0d441a982af031a19a455e8b2706ee02348ce8b5d176e2c945778b5909d206a429881bb089a1b4c81887890aee2eba8cec37706a20d4c157818d0cd229f45418aa91516069429884e9089a06ec81886d3153e15dc3c44b5d80ae0d441a982af16ba2b7c572919b8352038c8ccc687232f048434d807c96bb015c1a88353055e06945ae86890d0e0e5407280e3175710ec8188b5e96bb1b4c89c4b2797562c9c54d8af316ba0dd40d4808b00ae038c565d19722712af65688ac5157a2b2c53c8ab515720dd40d580e300ae024c0de91978d261b6a8cac35306aa464e28b806d03cd46468c885eb0bce2faa8c8cb750bc62dea8c7c35306aa0ed41db84cf0036079a8c6c01b016d462e51b8fb6a31314141c7518788da3f4a8c2c5e3083e16728c1c4f7085e3e0a8c0c35106a645fe078858b055d45f63d185488e0b15c4071917b05361c1437e86bb0f6e03f4175859ca2f70b7c16e917981fa417c2ce517794320a044f1517593fa286416e8948a2e7128c50951718b020aa28b7c329141d45b61a9916b869e0bf258ac6db0e662c4620e838496172c441aa834f162a2c2c2b08a1913c60a04478516992fa25ec1958988a2cf178c133516581fa3e8c0de51638bb60bf28b0c50500ae0e528afc03d01fa3e8c0dd515d8cbe19a42fd50238a0a408a8adc5e704cd45662bb80e707d1455e7db91558b3a454e3d386d8a2a30d441a982a9054e132c00a8fa6a293452417d514f89ee011c1c5514da29a0b6c1708940a29b248c16e89a2a2970d4c1a782f8a293197c33485f2a28f01148a2c4f91f4d450e1a98355228301840ef513f8692180c3c650a18cf2067414690a0a27b1c9c3ed50b1a16206ea89dc1b1035e09ca227c3f9089d16162c485848c63180c31850dd8056415c86e5139807a06da89bc0af032a056289ac5a70b5e348a899c27504ee08dc0eb84dea17f030c85f51318d221312897c07d225b3f0c0dd512b828a186423f51298d0217da893c4a3224b1a0483a5123a0fe0d82095c0ad02560562890c33b2051447e19e836ca23b171408482bca2230bdc888511b8926426288cc6dd0da1445e7478caf040236ca88ac2051acd444e27a8384a2231a0c7ec5099865a4262887d10f041a07fc6d9510f9ad2081c747510da21a443c6c282011c95443e10782091ab144366238c7904063042874c32d21d1442e088844ca2130b9408291078b820af2882d1051e06179c7c051058bc617ac78350658a3a4192798c113089d03be68787e31e620f347b340eb81de03ac0c7510387da111a880c3510276063a87fc13b0645261e1508986a1fb074c13c50fb8c0e425a87cc1950ce202bc5194fd7832a1ac43618fd6a1ef1c3415d46cd8d9a035a87ac3ed089543ce02a81d0a1e31a1425950ef8d0a3f42876c33d1ffd43ae3008630a1d3151484c410b82160b3a873c1130899439638787daa1c7415c13b447d87020dfc23e50e18d961d7a3ecc7d902b1437e3618714a13304b4301909902b1402602a85072011437611a8274a1b71e543c550d783a609cc138866721ad43660e9827721af062c16a50d58d76))) (q (q (ReplayFast.packedGroup 6 0x108420783ad17c22f4c5e3846d231d15060c6857106a60d542a0854314fa164c0f481df127207822c9c50503560dcc1df8af3151a2b7c2978b270d9d150e2c7865f0cd20d541a79143042e2b8c57385f50ac217944fa8a570502244a2a0c57106a20d4c1aa854103d208240ef81e122862d4c00d84cf0a5e090c541418d852a0632055c14f0a862bfc5b18041230202ac5e781e912a1150e1b991950b262bbc5ac8bbb034a01048c080ab175e07a42b7840f03761b4c36d86d90e661e9c3f0859f152e150c3c445938f5e460405581e90b262c0c5e9804112a3103c457ca370375164e05581e9230214141b9835106a60d542a08af70ade103c2c981e7099e1344157802304862b7c01f81a90a5e40ac1c2459386e60d441a983550036007403082af14fa13543f082430e562b7c0d4895081570d441a9835503be078400e80aa8a8301040d2850506e606ec7de86db0daa1ccc3ca83852046148c2c985410f11053e0a78a8b115d2a8e36a87950a46158459c47afa32a0d4c1aa8b550f5e2d62545d19506a60d545518aa916821ebe5728b6500821ebc0ef81e9037607a428286d50f2a148c2b08b308f5f01040308a8b04121ebc0dd4b4186a20d4c1aa8b3d85520a9c268801d03cd2a8e1a8835315452aa61a88353174e45c45aa4aa396b245c45df48af86a20d4c5f5917116c5053e14a814f173e06360c688af15512a7e04c8242915f46545db805715fe01045f3835306aa2d1c10081bb0db61a8c03d80cd07920efc5688bdd1786026c54688af03ce004405b8a9b82ce093a457c4cf1fb906365f3835306aa3e240d7818d031201840f384cf07920f341df8bdd15a22f0c021809b1fa600ac23680f2829f053c59e8a9715362a4c5d1914303d22ce42b088af03712a6e8ca804115362ab45dd9143042e07a45bc81bd0daa1e542f590229537010454b83bf12aa2a3454d852f1506450c58c856103d222bc7db4a9b877e25545a985690aee2a7a4aac041152e2a6c8a181e912a92a7e1a98355168207a40ef81e12286006c2678a9f077611b41e48aa2968301041a98355168a2a7c0dd86db0e660e141e483cd080a2a8c5a08a78968b010454b835306aa01840f384cf03761b543ca85230ac22d0c1e483cd168a461c55d4b53877e01041b98a9703561b4436e8b5303d206ea5a9c35306aa077c0f091430036133c1dc8a9a952f46541a9835509fe14140f38061152d2cf60a7919506a60d545758a7d15de2c1c581914300c214140f48ae303ce158426885230f262cf41df8af2967b0dcc0d58a8d15be14bc5a98788829f0d4c1aa814f03d208240ef81e115d62c0c49cc01b099e0efc1dc8af2829f465449c814f171a2bbc5dd804f808246540dd86db0daa1a8c3998795070a013c2b08b3c809f0d4c1aa85230a5213fc0f3804f08ae01f20a7c14f15d62c0c1df8af30a0a0dd40d58a8d15be14bc59386cf0ad22d4e2bb8af706a60d541e483cd15f62ad42158b4188da026c20083bb003a133c0f34b27806a141402b873f0d461ccc1ca807d08a60e123d7c035079a0efc3d7414f8a0a015c019814e963b00cc8584b1b8dba06ea3d7c50500ae1b4c36d86d50d121a8c3ca87af00fa01ec2918199017a15842ad900e958b00cc36981bc951b0d441aa89698a76028c121495583761b545a0879512a715842914939974e2efc58380410a0a015c0a7c1bb0da61b6c36a86890d461e541ca807d08aa1492046cb0b232a0d441a98355011a131c27084c9099613ec27b81e103ce07a4027801b003a018412182af12720e1c0a78bbf17d62d9c5838bef165e0dd428281ab006614bc0dd86d30d121e241ca8577087640c45eb414f86a20d4c15783550486053c5ac8ae516c62c6c5b283750a0a0694019852f03761b4c3448789072a15bc5d5414f86a20d4c157818d0cd206ac2b8844d2062254c4aa814f08122eba4aac5e306a20d5412185050972149456f89510f25254e2b88bb715fe2f3c019843d0812039c0dd8abd07d1254628283750f1214c429783b9178d24e65588aad152e2aa453e8a83151614bc1ba85050bc606942b890db0a4922be85185228fa714bc3c444b98a0a14943ce86dd006606f20a7cbb715de2d645df80330ae2178c2ce91530379042635d80fe81571344157408d961646540c683510cbe0d4c3348355069e02341d2844d0156077c0f0914b009e006c00e84cf09a213fc2fd8243055e1f4c58e8b5316de2dd454684b9029e042225cc42d16f610fe07184c10453417c492410986ea0e543a081a906a20d5401880e30242003c4a98229127102ae585808d074a02ac202865f030607a408484b9155222bc21f8ab0923b0d441a99170915f141427285e30a4a1e4c3cc87610f4e13045459181153e10f4072856f07d113062728b268973023426088af00ae07a42028353069e00c4090807d0d421ae43b884b905fa2fac090919108be2f3c492918101c62d8a25cc1e90062015c090807d0d421ae405684b923022d9c07180fc915f197c0c1843e8efb0e5425e83e8898307a420283510cbe0d4c33485db0be616942fd842d0552084c260476b87d21c16348873c898300c402b812100fa1a843b8845f179e2d7c5ae8af682132c2c8ca865f03062b1454b8109087f10bc2594109961646540908031176e19a40c6844d080a197c1a9834f0be6) (ReplayFast.packedGroup 6 0x38c202804f08562e542bb83e908aa1ebc7ca8b9e829f013c5ac80e3007a1b845d3814f16fa06dc07184050da61b6c37e86bb053603fc2bb8157172a10ac5cc414f807a038c02786d1029d07260e4857304591b86279857103760a6c0e6c6fd0da5053e0a786d3037612dc25a829b0dc207320a7c7010dfa053a368c249158908b65608355045a27841248b211546013a116c41f08322e9c1168b988ae71f2402c4299832e4322131c29b053a0acc183815921121f32116c351069e059c3218342839301640e48b7d008213d458a804f037607ac59a41c984ae01643e4810916aa013c1a8835503922c841828aa313b50726071803d151a2c2c5c88ba30a56132426a837709de3edc36986dd0dfa072430e822c8393013c0d383550b722e9c2b886250da20a6c0e489e6845b00f453b84ef1f6e1b4c36c86d70dce1bf438c87a3045a2c84585852b167215242b08b9e845b038c0278345060a14bc1168231053a0ccc19a82990a92099413180910ae615d433c8151056a3fea42bc00b05391f2620e859989ea01048c541338e4e1f2202cc10915ca01645748aeb009e0d441aa813315be0c142cc89da8e0f0a7438386d08f7f0a74130c6fd0e2d097e027834504be09847fd4133951a2bcc1df8b0280b304245758ae502662bdc2bb8ab510ae0d441a78b0300b224741a14059809e2ad41248adf15c6096c58184ed064e29cc30e87bf160e01642cf4a798cbe0d4c334834f0be60bf2099cab510ae04ca3dfc351069e1efa48ec16707922bea099c351069e04cc58387bf923a0d0c0b387be923b190c3dfcafb07922c0a099c571064e2ad4539804f04922c0c56f8ae304b6016446c8afb077e2bcc04d846d076d0166297803f01c60dcc02783450f6e1ef43df86e70dfa1aec02c822f045a0a6c07f80fd026604140c983c90d2e1afc0ac4059834e023c02c800e90af0d441a7841515f6059c1a18643084e2c1a367c4c909aa16c20a7c1cd097a0a6a084c14f1552042455a918115ee2bac1a8835306aa0a9c15480dd004615a426a824315be2c0c297885706e6013c0d386cf0a0e2bfa42bc4110ece0fac23283bf1fa62bca2ccc25b15c504265549181009e069c1a8835306aa247455682a705524544011856909aa090c0848b1d15b22f5c5978373049610442978b8b169e096c2cc8b7b04322ac456a8bea8b330d541a78b5e82130d441a982a7055213541aa8023048615a406e8aa9009e29e4084824b15822ae455d825b10ad042648e8aad06a60d4415484d506aa0a9c011824314f215a406e8aa92302199432f86470b322c845948109163d1666027852f0b3218945be885704b62cd242bc427007e0d4c1aa834f13b245ec4ee4599809e069c1a98355069e279c50e8a0110ae072416f87890f6e166253cc35106a60a9c15484d506aa008c121856901ba4544556891d1552460402786650cbe29e45608b210496191c5be8abf167129e602786650cbe0d542138a790496191c5488b43170a2ca455fc25b0c4a279a53cc373009e069c55f8ab9043214bc53c8ad515a12a462138373009e069c332865f0c8e04245b48b1f043214bc5488b8715ab1f84283902a8213109c01f8351069e18945a28a0f143a1ef41948108955b24745f78ba315aa109c5568b79009e0d441a98355069e0aa426a8b0b04962cb45c48b6116992ab61b9804f06a20d4c154915109aa07a410c8b0b155a2f9c5a68b2d00aa1f84283825b0e561c040e74b6184b62d7e1ac89dc95532aa427884eb17452aa61a88353163a13b48b88bee829f0a540a784f509e62aa25a9c015004602da457c7e722a606fa0a7c14f16be1074027804103da22ba0a7cb5f029e2d840209181123a2f3c5f58b5303752d8602781eb03d20d4c1a782f916652d7e8c0804f172a00f458e8b5303762d660f58b3896a715bc20980e50da61b6c36c87610d761e9c1f480fd08aa16725a2c4130ade3ed2593c59d164b11541f44b1d852a2aa2585c35106aa2a7a577c5451fe92b9e2f2859c829f2b9c020804f03e206f436d8733029e0d441a98aef22e22b62577c041009e07c40de86db0e662bbc585835106a60d5404c824309aa0aa2585d181165210441c24aef8082013c0f881bd009e141c1a88353055215a42c08373009e069c36987890a5e2fba573d181172a0de4027850703e2069c1a8835306aa0a9c15480230ad2135401e8243037a2c8436987890a5e2e8a562cb211547096c59c4a978bd61492549c12301f92a2e2828522926f0a141468936950715fc8184a7d8afe137a51bc125075925562ed859c829f109c1c2408d808222ba027c08d1616053c02749518d4a01f249cc6a30759053e0a782152285013e046804f0f5f1ebc27484e715d51ebe5cf84f515fd013e046804f16151b1e38586c68b270a3414289e88a8711b41fd4541a29a267a210c42713690eb602b807c831b1794133414fa32a0e9a055c4d50b65013e0a79195009e2e345cf8aeb174614140558a93041200cc55181ba815746545c685052286085c0f48b3916d615842f281b921461482027c14f232a02ac2b8818d075a2bbc5dd84210412013a210d19517760efc5a989550a5e2a3459243ad831a15045818041075a2ab48a1821703d22de40dd85e50daa1e5481143ad808214142b881ab06e6015c1048ac5163a1a243c483850726)) (q (ReplayFast.packedGroup 6 0x476607a8976a3af16544a251d5840607ac61851d39f9610da8e8c20f03ea08046a251bd8cde16548de51cf8046007406451cd82260b5a8e5c98501ea28a2466c4551199447617985f4a1cb25e407a89fa8b8b0d2c2e290e5223947260be847ea38f128421c51c5821a10028e1cd950402325215dc10505751a2e34e868aa383126424051bf843e074c17e8224a25b44b403b50e7a1ce2a2a8dec48d0c692b960198ae4a37703b40c751b99f1a33fc67983bf19ed46de31486251e0146d60e982fca36714341cb51b1828a04fc20051af81ca0fa28d4d1a9037546b60198b2f00ae3f128d5c11305a945f68be86d6a35343c43694aad8a1a2ab28d3cf691a6a0f047a3519f8dee467a8d2c197065e1f328d1c121191546862428bdca32b190c5ee5191a0b23f9c13841f3841a07cc6a2518f84ce22b417288e2a317099c4fe82e5129146161768958a30301a40f2517b892e2f72660cd9719820f046d349d1925e275422a89d0a2cb05141924d939b26369c6cb83bd1b61458e03681e2a2a7302c0fb8c1aa24301a4890464f8a0e2d0c327852286230c4415651518756349a8a6c65d0cce17ea8a1c06100be0b5a899cf97039d44c6371873f1f8d448616281e4a23f0efc60b5115878e0f6a889c031182943ce28385229fab1b947ea50f18dce1f1a873d02d00f5438632e86670be5405e10790169b47074c16a4d939b46364c1e18d8e9b470efc1e48da29beb37d40fa8cb0a1bb286413390db85d62522682c9bd13aa0bac4974d039a0a0efc6814cb9a1b6363c1e38cb8a1b70f341df8cbaa1930f0468450c39e963db41e08d389fab15647ea83b8a16715c4071829c8537038c14d4a61882629820e4c5770391098e01c8262a16344ec86e50ab9a4644ca807c5cf201d2b9e2728ae696f710345bd4b5989d62d62574c20115d12a3601c8a8c9573138c55c4b5d807a2d724c3c069130d427e33c909e9f3b450c7ce494f86aa253a851c41b2055427601c81baa11b139c83750898186430a09ac13521552cbe0198b2e8a9b07f42a6444f8b9e113a0b7c1a102dd415633e90548fc30dcc3f047c783521f1a83bc0bd033a1f3483f80d2979f104c5e75067a21a07fc1068c1aa0bf022c820c52f045d40ae2788384a04711b41dd500f89ba136c088802b073611327fac5d721cd3fa60cf911e9f6b127c7da42bb8b820aea7e0c23315a93ef604c809504e93ed61f68f909f63008c00a8163016d3eae0c2817f02d53e2629983ba80cf019c0c74f318416084488a4f158a0e073a784c5850559206e0d7837d0a2e3f7a40cc8191036137a5f7c197033a066c4534beb97d60f241df8f1497d73c2c1e18f0897c325f450980f512812f760d190f097af1974331864497a719ec2f94bcf807a298214dc57105352f1e21e9158977f15fc2014bbb8b020ad25dbc5810b652ebe27c82131f4d2eae0008384974f44c41f44b9981c615c483384c08f0f06943c38ff70f8d2e561199120971b1cfc36d4b8b89ee3e0a394c04109d210741c287350dba1ca25c4c03d1f6d2e160218099016d2a4e072840b15252e06209859c96fb08548a34b7b82ae189c5304b798426071235bc69d0d6d2dd601e80fc96e706a412d87c696df1a943a04b6b80aa44ba5b4c2bf05512d9e125864696cb178c2cb4a738f6e29ca3e9c1a909c61f4a5b0c2ab06492d7e0f481c48a7f07a47d3451f8a7e147a5acc6230b2d2d5601c8728969f13ec8204b438a0e01540fe81ce965f13a47e04b2d8c8616e2594d0e107b52c9e82c83a6964b0c148064b1f843241ea116c4f504592c1e344876107d20f9c25e83ab071d29862b78b071f612976530845514b9236626a84028147028c46c4b1d8b020ab257bc28d15ed2c5606688a6961703f4583d05f0b3d2c0e80280f895ff116c57dc76f0e592bde33c854f033a2bce1b090770e452bae846862e95d300bc0668ae5a25a020256fc3811fd12b6624980af032a19c4197828d2166432256ac619028a0c8a562c4b507092afe2f581fb0a492ae6107895285430afc15082aa956b13948c24ab18d761d9c59280fc955b016c0e746ab8d721aaa554c0ff07d61d8435a4aa38bc61162548c60d08f529de0d284130ade03943e58a770f0d2a360a98fab1f6d29de36986d90ec21e9c5934a738b2e25562a2851e923b06943c348d98a760eea420d0a303751ebe1078d6a897f12fc1d847039f5a0aaa376c5050da3015c1c94573857e07922a6c50721e50c262828524860f1d2c34542b7810202bc07c42b5857e0aaa131d0071f71097e2eb8f30845b01047db41cd8472050418e41c981ce0a740e68fb6836f00f418280e304621bb437387030da60a7425b8fb6829f0104889405980b2053c0e484050b31053e0e4840500b20424027835106a60d3c5aa8ac1007a038c0a782b3056a0adc5b581b7045a2e8c7db86db0d7603fc0a4825f174e0d0c2d582fc84bf00f40848b5501c62b041248b211f6e1b6c35d80ff01fa064c36b86f90db21e9c36986fd0a5e0c9c53b804f034e0d141aa834f0ae20a742cf88d9060e0c24310826302b22ce412f88410d7e07ac2a6828e836f2d54027814f05662dac01e81b71f6e08b62778ba2836f2df45aa80e3007a10141a9834f0da61b6c36c86d50ec21aec3d3879501fe03f40ab8b99229606dc5d382fd09e615c44aa41b783d2) (ReplayFast.packedGroup 6 0x1a0425949d58c1648824dfd13b0056415c030827691a726fc469828d13a9375e0f581ff1bad2efe0ce90828aa710e45df843286bf06741af41018aa642fc0808268a507448c06b5281807a06ec7d180f6a4ff15fc1fd527d833a034c83f835ca07b40f473284271d1949ae725926b1ab149ee74184111ccd49e629b83b4a4ef314c1e18c4ea4eb390472483c91c992a7e54f824ea4e7196433085f2a1cf198431b8bd282031d7437a40fb8202000c07d4acb834a07bc02a8aca8f63015c2b084e3041e439a2b1c3ab0a9e19c42a284870c02158c3d8871b0eba11ac1edc17707b549c607280e31d4149be2138598962300c45884bcf89e62f3a5a2c4eb1689261e0748986a1f30a1487c526189ea498245fc199117d47de2e791f6a38318348e042bb85ca0aea8f2c5cf23c9428e01a90a2a13b13bc84e51ab8bae46aa8b1c51722c549b62998fdc889f04342274b29895a2ca2383c1ab0e0d2ac60728ab083db372c0f68d66a4d707c46df52698bce17ac74852678886100a928c41d24a149967478e3b17323a4a931c5e320c524c620e8930a45f061423f506389e200fc21390630b4140f621284231cd536a66d4903ca3ab10a45a747b38f6648e2706c52d0a5e38328e8d11722a7315c1048d689a8b35146f98db303de32ba6a2cd45183a07c46194d4584123512841d0830f671ecc9174f73881610647b94da9a3a247548a94d559b521f1c6aa4fc39b4a07f46a14d459a8e07f46d94c25806601e47e18fb6981713a47c041f983f2309460d8c0b03f63042612cc25040e07b46184c25984a31e20fcd263042207e41028d44a4c7498c69e81fd1b09498e10481ef1bad498627684e71b65497e27484ef09ea3d1a92ec51103c5496e2138e92a4b30efc6b04c2583e2309292bc50703e2429292ac5710b3d494620f8e6aa07b40f462a9251181940f692a903d1a75495610481ef1b95494e62a82071819494610481f11845493e6ca8d4103fa3052926c56f0b3d34fe69f8c89182607c46134d3fa49a362c0fe8d3ea49b07bc1048dda9ef33de47a584091e793de6203841b1ef1492e02b8055198d37a602b80551bd1492601f84271fdd491e02b80551b8948b62c5922ca48b13bc0dd524389da3faa91cc67906c11b8607186e0a45f19e42b251ff81e210da800c23302760ce41914d0f84660cec12744698c0204bc245846893fb132c15649f187020dec21949eb8a660ed23f1c49d0c8903be68780ef0fc60f3c1e58f3493d3126c83a49d993fe46e247dc28112ed1f3e2d98436801300241ca471380b60742384c7130cba1c247f4893711c21f3c22b8fd113e11f3e32e8fe911c247fc4f447138cba48e4384c709246e0bc41b7470992b20c9c91b8337067e1c4c133922f0e1227f414289d88e131f3c4c289e3141628e409687090d7e40023e7c28512ee0a1433a819917ba121405788fa8e2722b447188f104ce2f7447a88bd090a19d446b88e50e121f3c318c5450c611c2638487132212096c09c49599ffe27ac4ac524182fe12ca4accfff12b1285622a8a14a127126c8494ed19d9e3b5c1df8ed0a47f010c05b523d844a0b1410f4ef59dea3b9c1df8f0680df0cd403785b6a4733fa449b923911c148ee0b39074a473115c7e888daa46f27ac4ac52358942192a2c9c59313e327c452648bf8336064c45f49f1850227c24f4c28d050a27a246dc8f912120a0c46d5233867e3ffa918c13b06720c825b3c6630cba2d9a917c935050a252246ec45511b948b60788400a3671264322517784ce239c17588aca1d30d0c1274e0f9c1a382c1df8e0ea003124c89b4a5380b646ca4fac93b115927ce19f900093df23d419788bc93d3115c4f447f790060a0c3fb495992b2235a4f5d177051a0a144ee495991e20a0c473493b88ae23aa487c25b0f0d23ee4bb89db21d2279a46ec90f11f62372487c90f050a0a04529490f93d60a344f948fb91f60a0c48748e19276238452b828113e9238647089ee927748b44894937927624dc4588283115524ee4ac88b7050224ea916c8e111fd48ae7e58432802f005c01280b6a31b00448c6522996a60ab2188c66b0cce0b5c0c78311244f19ac8ddc0e92375474e58e91d2a44b3eb417e52238cee0d72910c5b70c89487e287839c8fcb28545018a170fca284a90ec5810555484e9098a188d170394345521b8a0a2ae290ac535048501be2639214803f007c00d801103b2043c037510ba3d6442a8f4c58123d148660e184fca42f06c40d68250a42b13242ac5213930a0ca450552118cd6198c32e9204a41f0c941a1520d8a660ee2905c5812015482604b8095031d481e00880130191481681a81e6a40710cc21c857f0b6547a68f48436a4030b944ec51ff8cba3f428fec05f022947ee2508bdca3f303d44d347b58fea0b943f44607a1121d7439243f787ee163219ac4d109aa156209ac4ad026a181c3da426184c20cd28fbc3ef089547d60d781b305a147c608991f0a3e73f2c7d651f1a08e15628f7d13f0c060cb43e7862e8f6b1de43da4fc580663f1459750c99e32432478751ed834644428f5c38106fa111a8f4c1b30702162c26f47a183a61e82878d0f10e55479e32185b4a3cb0fbc22351e387de3eb2833d067041644328f0c01103cd477e19586030b2a18ba8eec0c9031d471622691c5088d476e09a894b2111)))) (q (q (ReplayFast.packedGroup 6 0x3ab402b8c251ade35d2612c4eb184930e661c8d711ae70e7c7554d7198722e9c01b8ec118c31ec471a4c39974e0fac1e78c39098502a609080e506f200dc05444c3824203941bc8405006e0e7c63280a980ae10f463084c3097a0e543a086bd0d4a003c07c80a900f13196756842f1d6530e65d3812107d6101401b84eb0ade0e7c6308c391d5d318609080e5006e015c21e83e9261a1da261cc5e322f12e9e1f583cf056e2554214842f0a5610141e383a518c63184635837901ca14ec275856f073e30e462f81a918ce10f42828ba692ab0e9463242b7878e0adc1f5895508520ee475a4955879e0f1c4aa4c25923a309436d80af0d7603ea6b7c04d1d8a316e29f80ac856f0f1c1e782b712ab0ee475b42b7878e0adc1d283b918c10ade1f5842f080a0f1c15b89550ade039421e8f2307d21c148b042b7873e0fac202842f18b635bc0728037078e3aa475983bb024211949718769038a1af435281e9056d35be1e38d6e98b70fac21784050242316c3e58eca9adf0ee46b8495587723af21f5c3c7079e2d3c4aa83eb002a0374011838b099213dc6b781211ae64c2420f8262a6133af48118ec89ae735d48118d709adf0fac5a78955073e037401b81211ade102c9844d6f9ade098c6bb43eba61e0fac4aa8b4f073e35bc7608d77024203941314d6f806e048462d8d6f1ae6015c21e916101ca1d04986c6bd0d4a03e494bc0af00f10fae98683eb12aa2d3c1e3903120fe10ec94b530d87d625541e793131d7e40c421d930ca6274c3421e9311873e3ab2987c3eb12aa2d3c01b83c7079e04842059309206210ec986907f252f35c41cf8eb9252e3aa2986cb4f1aea0e7c7628ead252f4a5c8b05309969e35cc1cf8ec11d562cbc104893992721b6a1f5c3c709960e2c00983eb083e102c9848eb50afe3af2985d2970dd90fae265838b002613541e383eb1e470ee475c43eb92aa0484265838b002613542b48b4f078e0f3c62d8d751ae20eec1cf84651ade0fac8118d7287d703941f5870525cd316e2718037165e082436d8ae50d761a8c057807d000e03e24aacb4f078e0f3c79183a5181e3194630839f18ce317c282895509ee2aa4009801518b64c2626a83b898b70f3c63284ef078e31849838c6301ca2a345968c5a92ab303c2778c6b1f72178c36c86d50f4e1e544aa85a09e470e946328c611e462aa400a840b18c64c1e2bf907f88da1002791c41f18d53c2e79184271e151b1e83f80d48577041436382baa10b0ca4842530585ba0a0c3d95303825a0cb40ac52cf89924b3a980c28d11d546b610491ac9203240446a828d13812406144828b12014bfe12d905ea5fb10bc5a74b4384b62d0a97dc33f06d94be62c282ae95df19c457752f7851a420a97ac439204610da979c1130bae3ecc16b81d3060145e62b780e522f12aa6217817589ee0e2a06dc4b71551035606a817501b54bc605e90a0a5df174418082d49f3f0efc7cf52ed867e4a6a975c4d51fb918c63388630a30b1a0c7f44ba3898e13442dc4b9f85e617342fd4b9189d206e259cc2e923092c864b682e714ad2b067d68f8e826f04dc0b44307860e073a4b4cb3912d22c845d18355173e15844f1496997460d441aa896917224ba41e38ac0a5d3029c12380589643013c12d8b209e7b10742058f3c8f6303343d852e7887a4582972c0e508264b8e2b783eaa5c3109c2088ec2a5bf012c05b5133a26608ba25cc6e7045d11e62748209097111de23c847708654b7609e81a1093605b296dc0bb0d994b660bf8fd8a5af172c22352d58b5a169426f52d386aa155c33652d189321e5a957c043255d4b3e26a85b88fb31a241c7462f8fb218ba803d139007a038c8034145828a18641904aeb95d60d72099c1330bd9440e1f691e52206112433085d3030a044426f83b3090542d685a835c8b8705142e14abd957a06ea308c6110c2a137a207c4f1081d4b362a28ba4a597012c964c09b016d4b1e0248fa6a58b105c5cd52a7a3124a9c55152c3a5564ac2960c6dd0ee92bee272803f15f54afe25684a9012614c41d852bd801602c295dc68113a92a8e2558aa2a5731b7448e52b78bc64ad620f845895f712ac20d85e30e1f0e1457d8458857b1c3c15e52b38e621dc4952440f881e4aca828d05107094ace1c29051256312a4255856f07c94abe04d802aa55b12ac090840b08b64a84955c7610ed94aa638292a0a54f1dc439e52a58242116a8c4c4ad09564622951c77108b54a8625484ab01ca0f9a94fc057072104c63738091046204c4343529d8bd614a294dc67f06d14a66017807aa52f1d0436e8b2e8203189427585488187030c080529586a6173433652939f0a079a948d28f1361437e2c282a8827304b409c90df226d455e2799156a51f1654133528d8926121c4c1528b9d1639e41e38ce08b07161c2c1866ca513031413a519fa33e0a3a2bdc57d0af619b2943c4f90b714a162e485c709bd15962a7856481b3067406c526b864e3ffa4eac5cb0be526f60ce8075050e036689180d8933b0a3491c499b8c1a18243308bd30b5616a48e283991fbd236e2d58bd291a319ec32248c58b462f4a040c5cb089901fe040800100fd164e462899d11a20a044de41fb8b26236a0f6d26b03da081c0fd8d3a8a27144c33648c9899213544ea48c591920a3414188c49193266c14288c8a443) (q (ReplayFast.packedGroup 6 0xab41be83811097097c6eb88510fe711541334105901a288c3f98859109604141a58195090a04b4196884d095a02f434bc6970d7e44da437c4ad102921b6333827290d748cc23d486388f643b4431443189b613341bd83810b6610c2431c027003202dc8ee436d8cb20db2415c37f07022a42409d09112961f023fcc0af260511ee3fc886b10ee009c00c837f07024c3c431830d105602dc40988730c1a126423d48138ff202bc2a780bd06fa0dfc1c083ab025e2b2459488130206041c224886e90c721ac43b837b06fe21ec338854510c64b8c436887307563cd2431c7f9004e00641bf8381105602dc24980af2132349c43183ab261921b643b85450ce21fe443580bd06fe4b8c43986010756121c8488f670eb2128c3dd886d083618aa971c49b25c54c3e0cc8812a61b170c4395309830a05fc0b653078b9647aa97fc17d09654b8e09e847ca547153c43e51dd86f60dfc077516f817a21f27edc37d07020414083885b04be22223cbcb1d1f9603b43cb4dd785e61734169817f1fb533062c383fa997332e46604d8f865e45a269ed16f22d1343617682e912b932ee30688db080132d66db85611b692f9e2c1840091bf2f9c1e68ad08083010465d803b1b1d010601c80411a190c5629c8315048507ce6eb81f31a791f4647e88df078207ae65a81eb0fa132d66658203196929f61be839914fa317a490d20923b924564908285115123fe48a88fe94b315fc2dc48ff943223fc47849a7934e0a2c4754915922a239c14589a2922b0a2414688c6850f24541438a58a53b0a2447c51cba3962522933c26d04a1497e906925e8157132405552618302197413a525f8dca09ca8e6c41d0119465e0868c5ea0d715fc2005025a4be49846cb84e31b293c8e2d185a909bd2e7e19e902494af1a0c5cf48dd91c2237449b491391c224dc22b81fa91ff0a1c4d648d391a6244c145828911fd244e489828714ad3c567c782769d8724244e5828714993afe145828d136d3ade1f884369d5f198c1394ead84b614bc78a8005045d3aae10c91469d471a042fd4d439a8607dc1018d469a8736cc0f58df29a83107c7a449ed88da10da47ec8fd1a8207dc6ca48fd840607ac6f148df91be080c0f58dea91bf36940fb8d428a77135429d47d183ee32fa13dc7d111be09f413d88fc91bf237c14389ec87f30df41cc810d08960fe426f4d3d9bae34f40fb8d849baf080c6eb4e9f9b0a178c6c44e9584ae02641274e358296038407f4e038232037c5ba4ab188162ac242bc30510ae08c26e8c1ff011b13d40464d758d0235ce2e585fa98cb19ec3238c618cc22f4a62fc5cb0895316e83580fa984b175c8e64ac184761d9e30b83248a7708dc7d742b795820adc1e6853b1ada38c427782b7079a1d9c62e812115d114ee29d82b7079a309474a82131ae9309615b83cd184a38c255fc507157d30961e682b70a761e740f48ea5174f138c2b0929c95830adc1e68ea5079a0adc29d81e90dba42746b686a50ece317471880cd18be01fc6e8812504263a523b3c53b03d20f3415b83a31d3a3a9428287670f3a1b7484e8d6d042a31923b3c4e303d2148c2b08e308a770f3415b83c71d3e3a945608c5d07463a742828c611d4210f429d8767072a001c1da8465174e1da471a4ba7856e0f345608c5d07463a74752850518c23a8421e8767071e30946e884e3001a3a9c37886dd174e2d545be8d6c8ecf0adc1e68c251ba238c434487930e821b7415b83cd1582317475284e307463a746308ea1001a3a9c2b08b55151635b4106804518b514ee15b83cd1582317475283a31d3a3184750843d0a0a0f1c74f84cf0a76380c6b98465184a374484a825920be1bbc39f8767072a001c71ac40b07cd35ce1e383cd056e3a7c29d8533099e2b0462e878b1ae635d66128dd09ae709d484a4c25879a0adc6128ea49ae302841db4d6f8ee21162630c2b7079a0f1c74f83cf1d4611b41da83cd056e25a46308ac118ba0f1c74f83cf1d4611b43c580eb07463a9426784d508063fd481b8c659ba2309662f8e30958331841e682b712d20f3c75183c71d3e01c45608ea108da1e2c07583a7076e0ed405084d524ce063a560c3cd056e3a9461282b7079a0de41ef802f1d4a0f1c74f86e51c062b040d4808b1ba207f402a919724e21a1a560cac120b102a620580a898c711d40a34c61856e0f341e784b11d45317e15b83cd0ac2138c1e38e9f03ee141c29187930dce4bfc3728e0298b72ebc74a4c3988564c1a612ce9d1c621ec601787b0974f0f1c1e682b71d3e030c372905f1c0529ce29b847307752556951873c8f1702741db451f96de0eb21f5c47324f1003621e850506ea178c204856f14e6003400383950e7a1a2439c87a70f261e2c28f8596856f0adc1f5839f1d5d0fae1e783eb056e2554202803709c60e941cf8c5f174e3192183c25b060d2e9e2f1812122f125566b9842926210ade1f58405006e0adc2148955174e30941d28c6118c530960728a738ade1414275843d0bc60fa43b187610f2a29ca5d3cec101520e94633495587d60adc214842f080a3b0c05484c3874a31aa15bc3eb079e0adc764842d12aa130c75f42b7879e25541e783eb080a015c15b8d750242309215bc3cf056e004c01b84fb1d8a048462d42b787d6101401b83cf056e13245d38c39085210b47648121073e) (ReplayFast.packedGroup 6 0xa563b087b72499097e3ae871b07560f6c847401985d64692007c37d07020064224817f001e47ac082c65b0965030633f92fa817f10742058f38804f153c97b4019801e136c26684d709a6006440c8027061a4494218889708ae2222013c01910be20ca00cc00f0032009c4f88bdd0d0211ec2598bef068e05f423e80bf08a6041c12f8830817f207440b80c11029009e007837b0702009c41084510866205a013c00f06f60e0421980268033003c00c830d0862009c40b84511041009e22983e280334494007c00f004e006405f84a3016d02fe05f8851001e009c00c80b702924b8c1868859102e0dec1c08f3d020a030444f8545113903061d5841d018102fe26d84cd06f60e0498380bf0292128c18685b112620dc441c40e79c8239141df8e4c817f003c0138019016d01062bb88768053117c21e80e70aee4aac1f440218a3a3ea2007c0290042128400784db2096402c983885080530084014930711121ffc44a885b108a20ca014c37d06fe0e040208889102e223c8f584490fea3f6c33081850696120c3fe888b111a21f40cc916f25460eac1b88b29025e00a2020c041112e208442780be8083136c26684d709a60df41bf838108ae20648f584490fea16f433081850696207c24186750fd2207440a886f075602f42a790910eb6195c3008823057600a414a804087c3095c12883370485003e010800e820b221c2a2888281830dec1be837f070220fa010c3e1020a128c250849700420304417402180422004402880907561514429402180420eac4298467015e20dc2a2883a88cf0df41bf83811a2e10f46904021906a227c010889c820b041c22984ab090a0dfc1c0888d10b21ff443e8195015e02f42a784671116170c082886511220d24096909b0ff1119e09783ab15922ca21f0c37f07021fa440a8467102e1b2c18681051016207405783e107563482365c817103e0dec1c088230a8a3cf2233c81f06fe128c25084971016208c40e80af0a8a4542007c851260e136c266837b0702003c01484671016207c41184a30a8a205c2d88f7888cf47ac32d837d070211241bf81850cc2120c3fa834b0b7a4c1c05f883906e23f4441a882f106e20ec3f684a9075619c42a78601017a1e443ae909086e30df48f5837f070211240c2866109064c1c26d84cd111621f444688910b620eac2b185450bc63db205fc4db099a0dec1c0840508ae16c4452885d114100a618684a1101602fc418400f90a247ac1be838108920dfc0c2866109061fd41a5810300520a540a48041032602fc00784a104bf222c43e888d025e0eac9518b29017a1ff2007c851029200a414a8041017e47ac1be8381089206141bf86610906062c08186670fea4c1c12f84850182003c44f889d1002008687c8ad90042211a060c883110e1fec87c8ad90042210a007c1930696003a05fc37d070211240c2837f23d619842418405109e129a020c37d23d60dfc1c08449030a198424187f5069616f4983848506f6208440e8815103e19d42a7813510220c84193908b104612843218931102d003e1bd837f0756010409784a906e2003c3bd877f0eb61c9c36590bf017a1fbc40387b5104d003e09781ab0f82119c32980e722b22ca43b480bf0182003a41cc88f094620e242dc30d11320dec1c0885b1129217e3ff8895108b21fc4228195015e217a422c28d050a211242fc54f017a2bbc06b88990d5a04143ab88930756424242ec5451ef1216e2a288631ef1214e1be837f0702214a42cc37d06fe0e04229883125c60c344458891111a21f42a283ab10a73d8c21e8f50908b008442240298052095a41fcf2f087a3caa413c021234a488c194908110d1203e1d58fec8feb0df41c091eb0cb64c1c12f880f10be115c42d8fd1094221743fa882710c22b6487c8021107d0aee1be838108920dfc8f581850cc2120c081825f0576213c40e880f102a0d2c186881f10161fa42a7812f0756065405e8b28909f4c1c22b830d01ea20e215dc37d070211240c2837f23d61984241930704be216c447881711160d2c254830d10621ff40c9812f22de0aea406c5cd1d4500a60148a91109d0f8e22a888e80532a44193848509b600a4266837f0702163c32185b310b22cb415582ad0b860c3c429860107c60b64179880d08f619cc0cd8aea87c70e041bf85c310a60c0c983885106fa32f421e83e31a1616646768d7e9a170dec1be837f1db6342c6c68e131e56048c01c80fd21aa403265ec38106f632f476f8ced8246203265ec37f0702166465e83c11b412cb626d84cd06f60dfc1c085b3260e2144596843d1d4233b41e08eb4965b0dec1be837f1d523a741e08cea95230dec1c08931080a136c2668b2c909f412c427494b8b9a0b4243dc5f904cd21de07386eb860a0a74375900c90e70694277852d22323eda435cd8f1a79218e26d84cd0b66449c2dc48498d060da2415c4370c8610ca412cfbf07091f3e33086590bed1c4e286871283e7198432341ed83e607b2082c4991055008623d8863020a212487682b10042134c3e781e510d620923e7c4db099a0dec1c0836f05ee20e44058457106212843e7486b899a00647d3903f1b512126082847b109243b4405484d858e0792425c19f2221212626d802906fa0e0451182ad109643b4413410588f6218c4358a23101a041442484db0052))) (q (q (ReplayFast.packedGroup 6 0x160c21b4e798cc239e274ec83f0be539e629e8b029c8b063c074889a9b4318648b24d8f89f217e26c6c5c903cd2b2e00d8aca9a7b41740f34d298af6402a442c6831109349e7c281de9a4740d494946418cf60bf231dc63b0c813456581866c9a170d54139827500ca337267bc06503c926f600d89bc99db19ec94a4cdda06a0792086cfcd021932f6213904e937b00444de4c61a18a174c26f4c5b91ce22b416e88e297d70e6428c4bbf84ce25348848a008c2f185c26f4b6f86aa143c7f34b6b819a01fa308ccff19ee0f0c67d43f78c220fda596c0eb20611906320866c9653107420f84191e892c0e2ea85d109bd155e12c87910aae155442890e08a6f14dc3364af3955217e2575c5ef0be219b2565c02302292b2667e85e31a012a466cc85e31b2903ce0798816946728cc2f585e71e4d28ee1b38369030228ea52cc12118f528ce76c85e31da9283628c882e909b145442649f1824231b24dfd193074d26f600e884482db061c0c0816c936b058c0ae818e90e310740908b11099a1cd40038870935f04540c7499d884e02324cdc57b09bd18be10b90948c53188c3148e5e8c0304bc300862e918b13dc2168a58914b23ac45680f51179228e41786449143099c9008934913f055c31489889133048c44c489d89e606e244dc585055522661598a44912f3f2c8438ade8ed710f4072856f0ed61fe244ac141027e00aa449c7950a4d08fe11f8141217909ae135818e912306d44418201040632c220ac41508b5223e33e90ac911b03c42c582b4911713947ca488989ea26d2443c4f120dd1e162138785200a40aa442c5cd2239220e6b58e910412316223fc3b9076e14dc23f488185b23cc4833925290ff04b4301862e801b1394006487d8a1a1e2243cc6d50f2a2a2a210c121084121de20580fc90eb00cc0f78b6a884313c421046df8ae20acc14d86df15cd21c63528512860f03941bb81a701260c1a3e9c56f0fa521be26885b690d70cf418048678ad20ab2430cb6f0ff1215e203808c8e0b10f43fc870522b120b612b825104760d0a414c07d10071adc07c47ff807e316a3fcc43d1f8d16fe2799254804316fc33a80208dc71b8c3f8c6a30a251df602b877c8fdb20d442947c180263fc23d5c043219d1df621e812101ca116c3b686890ec21df2393c57109d61894297859f0f6e1b9c37e88568d97047c8bc410d90c2043422445f7879e39a226cc5cb0bed036633c80d88683127c1dd406b8a8a1eca012c19509261fe200bc0170f221fc405d806b100618d419380250e4e20a2012c017068201ac3f880250f2202ec14285510c6a0c9c44288790cf22efc850835f078e1ffa012c4d900d600941dc8635002e1e443f882850aa20c9c3e087ab0fda21c200bc635067a005a1a0c635067e200c31a86cb068220b2365c7910fe202ec03582851006154431a83270d9620a433c8bbf21420d7c392875d078e41e2401c149002d1f063c880bb0c6a0c9c393c72721410a0622a83ac80d7005c26c80250c6a0d0419e83b90672200c440886711460a0443a87c10e4a1c6c3f687e91135019e035806690d302bc7eb48659e2e0f0c78f48638c8615fc8d8903290c3111c7fa85cf05550006000800701f9097e243854f04bd217e338854521d517d6333865d0be9217624b84b302fe43d242dd1310e2521662bf842d206114a62c084f9163a0aa400a81d31f4d149e29484b50a4d144e018919c8a1f143c289400f801e3c8a429c00f21c514ee007853a90a3003c96a484f801e4aba308c00f0c21211e0079102826f003c09b4845801e26fa421c00f133520fe0079284907b003c853429f801e0a7a00fc00f003d20ee00791349073003c8584837801e42aa41ac00f1a4520ce0078fae9063003c7f94173801e05ca417c00f1fbd043e007810e8223003c088402b801e00aa26fc00f09bd18ae243854f0a8a19c4300825f0fae18aa413c6e5076e27ac9444823807a15c48ab4821831219b240ac4cb1029204e33888129013067440447c18ce61f02407c487101d207e1ab886a8fc718343f1481d833a267240cc5c71189205e00782590f22415a40ac4d123d1204e1428a32902308247e245c589561712405c67323bd1fde20f8f7285031e443fb8281050a21d23fbc7f70f2120261408360900f19f44d7435b8e4a0d6a402c033159520061e18c928fff1c943ae90be8ffb0bdc42447fb8cba28323fac2710cba06047ec47ef880610d222fc2e90a3a117a3f6d0930936196483a47e98c06121c1d59096804f15140ce80268f830cac1af47b585ce26f23c8c83d0eb744ec3ad80168ef70eac409475b8cba41d490b81ad03622a6a00bc017242d192630686488e4f029c90b46cb868218d232bc2d1059e196c96c4635835a06c4127436d863a05f41b6831e8c67102c20e8ede8b8718d432886328b7b16ac63045b18816358a2c9c50709d207c429244db89ea139c6b344cd807e133226bc5c90a31134e01f80e5099b2c0c1c24483865a287213dc27b0b2511f6515832f130111ee66e8e63079a39f2233cec31d7e4a74465445f8cf22bca218c00f0b4a16b485543e385ee4bb21edc24704490e062e682d486ff1a0c19b836886fb3a2c7cf8e7886f7430c6948f37078e345209ac3490cea04d21b8cbeb1e323c3c1de8f20869715447d441358a9e04d215dcfa50611) (ReplayFast.packedGroup 6 0x2da031c0630f82031c02180b7132e1974335903520e9018e79c80c70086021c0cf82ff1c96463472080c70086021c0308dbf00c6390c0a490bd007e423439587350d121af43fc8e471f9a3f24716419f83da031c02180170f8240ec043810f05da067c0f6840305d914e615683351e110bb618082ec83db07b40638043010e005c3e0810f207614e40cfd18d00ba010c0cf8fe92202196c32e9143108a0ab426a84cb048641ec127453983da100e0638043010e0cf48c641ed818e010c0438061002e1f04087903b06a60c0479c92ef059e20f472082ad0cc2100c8c680c70086021c030903521fe3924123842303da11de0468d5888070ce48c643e1807e41b2188cbeb105d0bb60638043010e018402f88fd05a9031e1d280c685c726cc2128f3e84d71a0433e85b483d7429c428413985da0b8a063c0c706de23fc63140c798c623fc7ff8139048a011482180c704fd04e60f58c63062209ac47f8fff17ba40ec3408a57027217cc2e390311262269a0f5c3110d0209ac3e0801718c60e8c7fa85cb1ae6442c2f98bdd1ffe011409ccd8f067a0cdc19f8251044e07ac4b988c7134204e44d8426b862240ec3e0801718c60e8c8a58403228e14e452b8bdd08564b5c8fe85ab0b4a17c42f7825104ae429c1b1833710a20f8496985570c36135c23b826a8a73005c13d82f90aae350c3e8853910a11f460ee84d68807452c188903b21c210e421b8681092e2754750840287fb09444cc825686230c041888cd9080a0c448a3858f18c60c041ab87c103462f7482a8497076e32e401e827f0b3209641fe906f040626c44d5862b13490ff68408f47078e3442188c8d918c60e8c17f830120761f0400b83fd008a41ec8218087021e132c02e81a31ffe0c444de827e87fb0bfc7fa8301069e068c5ee8685134e24c41fe90312156223c2c1833524ce0dec3e89290a0ff080c04648d998c60e8c17f8ff520761f0446c907b0996424a46cc2ff1fea236421c8301069e12bc8498ea1066a499c3e88267135211544914c638f82318a81bc53707693e7681184d520fd236621b843925ea11b446c4f3781da03a479b82a89b1f40dc7ce84c709a2439c2dc45398a720942670c53707752f1e6af8d63178e355a66cc5b5232a3ffa631c3a51b1e3ffc34281a317ba11ec3728c6304a117de6708cd90bee3992670cce107920f2c6724ce19d160f346704d8fa186426c6c783a504a21b9423d509ba186431417c83530c2a426a862c3a508f52ce624d912488f72ce423d50c3874a0c0479c90209ae71a047fa82f91ae542fe452828b2395245648a892e9b1f363c83d50bd883a39027a2c67f1e8927b64f68438a17316e485ac3350af514de299853698c740ec3e0834f008a433c7f4833718c50a8e15182d6808f011c55450ab88da0ff24d3c9a71451164e2c984e910813ce679c90aaa16333b417c50ad8c7249ca4ccc233068509fe13f89ad118e0a144cc427f84fe09f414589e284ff23c413f88d6a157048c49150a78a7214d4575509ba1c21a042fc9273252a0be2171c2e31279350e8a58aea8ca7194c85c4d1586a6345247ec667132d07ae6a188fd079a07aa59ccb39218e339259cc3bf1671185690683b9076e185457540d981760362682c4a715be10da59cc3c719b12c866828b391641265e3e0903b108a09ea11cc2390055262e4c589970656263284cc419083e3a3284bd2691c96178c7275095960620f281dc0152075424e21c8437092e100a848d1630a2e4642847cb070d69420679985991b4941be2748203233d0b2620982c889a7104426944318eb610c265dc6091975412e0cd904a826f18d409b4785807e1e12431c42b10c5217e243885e90a744ec429453b899214ea09cc4930271205626a8814906f1d6c41b48338eb620ca11fc0c5047d4196236842909920eec01184cb08014176042808320af005c01549af838e26ba53eca7d010132ee3308cbaa09f104c8bc504b8aa24c12098c1a9026140fe33a906482730cb409c464f83fa193a14fc1b3053d40d60b1815d0f55273679c89cca0672b5456f500f886e10e424f8402a00b46341284ff38d0e1cac1c24f3f881a108c79f49cd939a26dc175892a907b47d441e482b86763f2c4154ff1848a483a7f6c33b04853bbe1df8eee9fcf2d341e68aba96c316049434141804605045b04fdf9daa38fc1078c6c9fb731bc1e68c7a9faf0f1c7774fc585ee0d0a7e1c32b0ce642d2241c48314053ebe8c9821e9f4b04442254cbd997a30041df8c08997b0f341e08ca2813f027c12149b3a09e32f44d94f95840236ba7c5c2eb04cd3186630866c9ef3489c1534f7383d20bfa7a2c60d0cd93cf60e381e1135f013c81a487386ee21ca052c185014a043a050c023014226ba77ec323027e226c18f4d839dfa08246c149afa02226ba440c88122193ce679c826697d7174c5f54f3985da0ba44a04f3786a2063a007c635001e191a798c03322593cbe07584368d973f0c60b42c980621b2a08ac2c902293cae1e18d609a073cac6814e4586a20c647224f2b878e3e2a791ce5b189207f46e04f0f9ab6396c1048c4896f713945bd4ec38b96045275fc4e709c639a275ac12118a5334e66982b71c75113e58182d687f3403c1fc844e9d53476449a461789e213d49218db6864b0c943098616948704bc5214ea18af6)) (q (ReplayFast.packedGroup 6 0x13bc8964f11992e3c4289ac213048e09c27a1ce651e8215847a151319bfa3a4471c8e671d1e109c3934feb9ede34b41e78f748c2f185c7f5486f898e21ba355c6ab01f1447e7478caf03ea37ca887d11f183943268878e4d1e06080c6c3447588ea35c2631cc63078e3cca681cd0321913e567ca8d111a6a0f246984f959f2a3d1c1e58f7a9f2b0f3c1e68f4096cb13945b24c1998323e52896d12d1b6613ac6da428393ce28e41418a1ca25b13a427284e31b6d05960dd924502c91e167348e930f0a38ea891ce69223b02346b4501d9cd637e471887271cd13de611d824e9e7f07f474840c586a640dc1db83b5058e0312365c3bf0d95325e79f91c2991f3de410781f7185d200664b8801191d2ff664b8c8f078e2ff226dc4db1aba13a473343f180460fc47d2410d9fea043244dd01d11354466732808d1ac92dbe5b782768193025406446e18dc239aa5f7cbf703fa330a370ce310dc2357248dcbef12354436049822e9a7b443469e4f959f2a32aa886d1e10715034e0cc80d2a217021410d5109874a0892881c517074d376e64481f51bb503460ce912301a14406100820f019a32fa875d09704cd42ae8558266a1cf235c47788e523b623a2871c9a113620cac4d14ef781523bda7edc6a31f7b001c03e477d88161df2756c1f71d593d168c68fda933f1b944cf45d38ba63ef2120c34f1e89031606282408a771d6c29d43f989960fe2010c4ab004118062458600801f19ec00750db964e088a6d1c36924c20d9a155cda3031643f2076c2ab01da0aa209bc1a1026d2286450918b050a463a222c445031d192633e84990c9135ee0e991aa902f205c67dc83504e924d649a826691a7196c67d45958b2a234a13cc2791af543565198266a19f0b4416790c78cb64902861c39d074d24d64ee82eb126942ae4be82eb1231429e86d8a18854f46ec1534fbd8732111a517ca2f08aa2532480cfbd04ea05b405b42e182420b82143c901050e275a84dc39f1fe920e60ea8838a0d3449c2414dc19ca6370472b87051c5d417672d85e31cbd40ee1a991489c2700542b9c2b509a215ca6ddc6e70e021f1c7098aad1b7540d6733808d1acd40761a882a6a01f021482e8fe9846a3eea7edc01716a6213a7e4c21700c5184e4a488ad050a24d2152c833054a3eea1b6c36d0646184c1554f79995607d46f74c1f8242312a201c457080522d622888b48ff709c43fd8272967b0fd407942e185c201f23d7c8911b6a1ebc60f426f967a437c1378f7887eb20cc1fa8fbb902e09c261ac1f7041e30d260cc20f040630627d7c2f11f5d3cbe797900e9e7f083c1018c149e6f1a0474e4f119aba399c1048c4a9de728a49808a129ddf02cc76ec0b500553b3e15f8b3c8b0f0b1c17e447d88fa120c2c382e28847108c7884ea183a6087a436c0ab089e0bf2079c271030e062c07942a390da0a8a73cc21f060136fe8b183a69b1f155c410c81704e9207e6b28e890412314a151c83304e2062c151881686370b04161831b1042063a241c81f090645a256acfcd086523de47b866c91f346ec97c48f7935e1562460c8f911820ca447b461b95aa186a405c46f1f750c6e0c7831b101533063068cc08623198c188431f863e0c7432c92fe9ae700742b94c618cb631826b7c93f129a0cac4a0458795aa48b418f831d0b0e46c2630c6610cce31826a1c34d25b5035605780d499ff153c5774cfb8cc2199c3348c6099b33cdc1554c6387820f347b44beb84ce250c1758a1095bf08141088dae94df179c2f58d3692b7256c7694a5584ce284c16f89fa9497370c3898e6094932634525848b14a1291e00e80c9237529068db8f070c4e3bfa51ece5f1cba188c72c4a0d8a6e3f4a4fecc3304b6310a4f7cc6f077e31ca4f6c9ef11cd27567ed8bf8814b062c05249bd830205aa4cbc997137a0f2c1e68efe937b33fc1e48cfa933f43fc56a9278877b0ef44cf83c91ddd0ef67728eff077a3bca4d9c8070aa526ae2d385af09bd269e4f68ade933f3b841e18edc9333482405b49979dca3b841e78cf2931702dc8dc447788ee39021fdc58307f508f611e80b692b73b3c1e48ed6847b026c11e853c8a830fbc21b42db85b61502483d17d0375051e00e814688830fb4220903691fb048c80e48d9877a39f213cc08d1d9d09061208278911f30342cc8c4a90b7107420f8ee6828f006c0a38f848d6f2c0c16845a18e62178c6b7459b8b4212dc2cd42e18d6e03ea16dc2e112820b6c49e42e185ce0b844fc48458c86231228acfad1f1e111c2248515230103b60768322901746ec156447d88fa284a05fc419017d186e30d898b14a20cb452047d1887a216a335c48d1015186e4c5832f0652291a2f8c9071166115448545c797ae2832201c45314dd0bb6176840308a211544a2440392b6114c52742ed94aa255c22b8a4882cb13cc7c040c782ca057c0c74063818e010c04382ed00c61a0c7f4918c85db018c176915d018e010c3e085c7016d0bb606387c1008602dc1d2808700c6017c02e903b05da100c2f88eab048e49cc87f82f90b9a0b5c4fe907a8be3031c3e08043016e018c1d280a700b2171e81a91248807029c125805905ff05840ad818e85db031c0218a3c80c70e9403142e58cce39e20cfc4c720d104e6133813904ce267c172892280c7067c17f80c700861f0403181ed973e) (ReplayFast.packedGroup 6 0x32fc5a783a523aa0e7c2028c071a5a347444fc03101ca10f40908b070d361ffe5af83ac85c30b8469283cf1eca318c44f83a50ffe328244fc2e11a4a318c6d284ef1b4a0e94650812115d239ea3ffd1d5073e3d840548f4e85c30b843ff8f33007e13b420e83850e561cd439886e70d7a1e9c44f8f6121020124123824b016e387478b8e7b011214bc5a2822f1ed6096c6f58a93175e3bc244fcf3309da00fc20e83850e561b9c8408049048e092c05b8e1d1e2e0224297823106060c147d847ff802e0b8479983c91eca00fc2768bc3029205740b181671e2e10743e48da50092091c70e852f113e3dac31287270ffe298475c8ca11ec203c43d59011042a00ac0f483a31bd6022473d91331e9d227e77e8f610856227a77ec41d01ca0f82269c12109a5227e20e889f0ffe328244fceab1de2048c4a247cb80023cc2170c2e10f96227c7b283a5073e32840908efd1ed6188c18681a117ba48844b78961117625744b885e715ed3bf67ea8f4e913f460c21481671ed63d8477e8f168f970b843e58da5113e460c2148faf1ed5227e3e58da5074a32841cf8f4f05c2227c7b58fd5885a1df47b0489f9eca163c1258f170c9a227a3e5c7cb074a32827d8cfcb1d711f2e277839f1e9e048402b8fb1225d0b860258b4f07160e946d2839f098e138426584f719423d3c7b580571faa3d9420b812110ea37ac1708b53231a1f2a170c03302923ec41704fd5883e04847ea812110ea37ac7a7805700ca2d4c3e5c7cb225e3d840f490311fea07927eac14901f61ae436c8ff89f63080473d4769a5ca4ae43b44faf9ec23bf41258f169dfb03942b7841f168a1edc3de87610d760fa4492843d19420e847a74d838db21e9c36d803d0ade2ac45c043f989aa0fe26bcc6351af113760d891f28513066c14443f789ba0fda67dc67d1f61286e3338a1a835f079426881af098e33ec0ef486d976e21b223ec32708f914ce2998fd496833ebc112481786a23bf21fcc4dd07f11d6e3ad881684df2d0413743f789a20fda56fcadf1b053fb62d588d09fbf125c9104fb18c1a46ca2fdc5c90bf5363634085fb101a3632773d02d0a253b4e603919d040232fa458c193032a065c4584ecd85fa3a8418049a3934626c2765c45704cd3b2612b8fed04a13af680d914d0a793ace6b9907a9d4f461c23684d50f1610047d880ea9aff08442f58125205d01a60f4806280cb071c027918d00ca01a44da4a3d951635fa1fbc5cf07ed26f60c389bc8c5328f4314916891b30f2446c43f187e21984333853d11a515562aa90a89d37449417e470d860a276a32fc65f06a619a41a7870c9d330d541a792369483290476c8ed30c463b5a54bc4bd096e084454b4e3d88563b9a16fc26714020b7c50e4dd3821a0ffa2c2d01302811116222866c863718d48dd82ad0636225485d431b8b0a0c6a6bcc895205131868fc89729437196c161889a8e870eac83c8743207d1f7650d87dc841b3f7c106820b19112e062b78b8085cb31842234073800e01cc94040a5814a0b9416a4887884e221a678c5f90319081e10391cc8593179c16444c38832055c07d4309806608140dd428186120a048b043679c7a3b2c6e98ecd19e20d9c6bc8ecb1d323acc43c84c29d330e7c678c3671af238f47658ea7077e3af483f83cd079233c47648fe308da24c26e9c5611d990bbe08f835905dd21e6274820910f22cba635c4e910f206e2327c4e90412015c897436786ce092c90743679d96193c74c8e3d1d9a1584635836710920da40bf865b05a6462a635ce9b1c7a3b342b0864f1d320d6450c464f9f4631ac766920f1d96138c6e98ea716f2193a704c5611359374e76684ed241e3e8c63592170426193e6e98e3d0ac2193c123825b1c11485e02492c7099238f4107856107920efc7648ebd0136461c7e980b725c2127c4e5520f9d9a0adc678520588da028a3ffc121083a1ffa7d1c21900c537d67d180fa934725cc19789a2986b30d46fa4fa584260c020b9d0cb0b6e05cc2bf8fa48d8f0a34363881ca403280c87d8a16a3fb27dc16e893ea153182c85451f5928a099c1758a128e2f1b9c38b51f3906a48520f9c65b03e547ae05a838aa3d32d3c12b4d819b020efc6c3490789de241a4cdc86f09f2266a8f0c64d0c9621bc27c882ea3bf133c26490cb11453a7e17e801f06011f3e3e7864499b33a7c2f585e71b690c6e18d8cd89ae7132c2638d7305691f4e1bc87d2a3bb47cc6124ec3a52a3b0a8ecc3ab23931ab43ab9078a22b0eac83c428985120b9c1b048098ce215142b2406b8a9e01aa3d9c7b30e4a1ac43ae911501ad181e303880885a347d4168858109bd470e2978230a267143489951b781d630e242ec49707da217425986612391437e33682c321bd44be019912ea363048462a4c459c7231141048d56a33b32dc5fb820919c544c68988e5aa32b448c88fd25b1cd1405e80b911e9bb7376c10781f7184d463e33682c7240946060908c1aa2fb10a41c551799882306c6508787196145be0068d6297a7172c5e94f2f8ac232aa088c439136a044479746298c4e18a474951699d1618947465165894219328aec12117f944ce12d805b2265454627584e31d21171e322904d0b8d074628381d0a29328a42a28a2aa28719743318646a0770d3c755903aa277183c65ec67d0c8d2ff665e8bfca25b))))) (q (q (q (ReplayFast.packedGroup 6 0x73e00b896901322e140a4815d02c6404401e802b1f6e037436986db0d121aec07b80ff07463cb409184531f8e3b8c7e48de2826304c402084ef05c20efc0108c9500663edc369810d1e9201dc15e84ef192a00cc7db86db0d761b4c34486e702422dd40728f3b0856073a15ec6890dce0b841df8021021a3d2403b840508163cec0e7c4af12d214b405b8b530112025c04c8a8320d6385c21d846f096208bc4cc82590226110c6918f2d1f8e378a098c04109de0b841df8021192a00cc7db8e67192a00cc36d81490d4608040908fbd2501043617083bf004201dc0208131192a107c0e781491ff21b6c35d810c839f0b841df8021008201dc0988c95057a247436986e7016e022404c8e1723860c0c36d86bb0b1e25a421b892501c63a9440a917f086e2d4c2589093039e266215ec91d0da61b9c05b80890132385c8e183030db61aec4b484ef096226646c189251e76038c75283ff22fe073e2218ff48263107c098856f0ae23cec75281cf170a48fc70b8089123a1b4c37382298452470a0e7c0f1002e25a40ae816302ce4044824802a826300f40988167115e3c32098c03d170a385c3c3915710e6096427f8e67121e378c31785e71dc503b601e889d22be3f6c36d402180ee460c02084ef00420e946588121073e3d7402b8891225d00861d2804109de01dc17083c70a5a0e7c076891d0dae1e8c09880210a9104c620f84ef0a5a189409882bd1046073a15ec61f0c42107c48e86db0d76380c36986fd007a179c2ee8591057a21ca098c41f123a1b6c35d8121000244bc1008130857b326c5558aa7039e142428687db057a0a6a010c2e1078e010403b839f01da008420f891d0db61aec36c87a70d4615142df830b0242073a185c001039e080428941cf994e319c2148dd282f73a5405b4021923a1b5c3d186d90f4e107c277804b230614b409886250fce040425e856d0ad646c448e86d90f4e107c2cd85e10bce1c6436d86a30d761b4c344803d036a000407d8149016e02640bd802115562a9c1a5917882f72ee45da8e1b1f5215443c34021a25e01e41ca839307ae2bdc0108349066504c620f891d0db61aec70186a30da600f41bb8e5b049239cc62a91b1169237f402b80fb00f21e1c09881951a85043609080fa81db0104067c4ef14ed01de17083bf07863d041e38d310096033c1d2838b073e32ac27b8f5702423df420f8bc300ee3dba067c2e107860efc7a08405019e3df421683a5073e3dbc6558bc31ead033e20282e107860efc7a0858f086a033c09080ec819f0b841e183bf1e820e9403bc2e10786010401e807709de06ac76281b51956033c003805500ae457c6f78f5703d23f9456f40cf85c20f0c02083c71a6232ac03b83bf1e82012c06784ef007a2f6c5ef852d03763cc436d86d90d761e9c07d859f0b3605242b6856b0bc202dc04c8e25120e1e1c2a882851f5101de02082e1078e0f0c69883bf1e82189430f891d0db61aec70181cf0016001c07080e31d8a04341d280771955033e1008e8880ef247436d86a30da61b9c78f803d17b62f7c1248e250f0e470c744825d0616080438a8077019e05ea086c12119560e8408641cf924a03b61d28caa80830b841e383c3008234c46d7824b00820b841e183bf1e8236bc1cf8f57074a32ac5a7840510ca00c409080ed1ede10b47be84eb0c4a06ac762810d821a225a0d5c0e30ae22c2a076c057169e10140728a9280830b841df81ab1b2a0b841df83c71a22092c78682471c2e073c28584f90b3a18740768ea500823cec2bf842b0b7103b627c8049035a16049058fa720363af48a68849107e399c07690d9246d167677182471c2e012473383590b3a0c0c1828ea5163a008c5a981ed061a28722ced00d0e2e0cca285c2e1077e0f1c688824b039e3d2477184e18bf2456a114c3031f95073e78682471c2e01240d68969039e325475582191e921f0413e923f1d4a05740b18eb32022399c6f1802b07462dcc0788f2d0dde3cec39f87f8839f0b641238e17012606a40248ba1173a0ddc018812104522ebc8a28de303d201547338b7304b61bbc37486a30d261d2c03b80df01c2038c0e781cb0196033c0bd850b21ed08a678682471c2e3d2413e8ea51cce08a479d888d1f9a378c158805503ea2dcc12d8f97039509f607185710dd508a60728229168906ae17083c714c2460c0d584e1080a10a413e83a5073e329c6588c9b01ca10f458387b7168a092c64444e1969e09f61d28c1a83570b8413e84fb03560e7c6ce43afa32e1c0a0d5c3c714c2460c13e84fb1b6a13841c688671b5610a40d585711ba635da0d5c071230236d420f889f05b2015c1c680310a5a0ddc2ce85e11ba635dc0d580e3148a249435a86bb0d121e2434387bd0a1a14241d7859f0722187c2e2459d9ba6107c6bb859d01c608a244fc5f919b2258a433cdb5083e2f0a13ec3c714c2012c1c5917d073e101413e8dab1786367213ec39f009645f4018918304fa3d547ae812109d615bc8278ab10f7a2d141258f1284fb015c13e86ef0d462d7c289427da306012c8be838b080a227c7bb84eb00ae14b413e86a10f4e1ae4492800b01ba038c760824b048e3c6c71086252386167c181886684fb0484018851300f2091c7418e2104fa44325e1c0e50062048421e908f01f92a4e0e281e9087a144c583869a94c3) (q (ReplayFast.packedGroup 6 0x8ae27d80f90b66071417b85b9080a231497e807b03d22c7c5bc9127039f120c1a18c8b234634240ab825d162903e65a780f925fa13ec58f8b79035a10b42d582c9039e20cc29d8835048a137c2b3822a839f10144f981c503d219f4325824b11ba315c6e68e8b1d0a339402a80e502aa073a164c9f3244903e63318b790cc206b427d80f9105e08ae1cf851881f301ec0e284fb0b660bdc2dc88c50cca198c33092fd03d22c7c5bc81ad073e14640f5883301f2094c8938fc481f310141258157016324dc83491a280f701340588aa900f613ec58f8b79046603e40e281e9246e315c74782e11b9903e603d82451ffd02c603d8245094a0c6403d824504ba13ec58f8b79038a02c407c88c502e207a411582c9019a3a14745840d02ad0b2609088a6845733346978d3300aa039420681cf8062048441440f984ba05c40f480f91a1239746ee8f2506163ca207cc0f91a723a4c0668fff13d903e616488bd1d16033469940b1863201ec122817109f62c7c6458cad20a602c465488c5059232ca058c4fb163e0c64604803700f609146458caf01ca02c45bd8cb2816313ec58f8c5700f6091464582330606071405882f7246d02c690585b318d215a40e788fb117901ee18c8b79009a13ec1528b1f065a0c645bc84fb060607140f48b1f00f6310c62b8c3313fa302411586e90e962ab41cf8c9c80f70c64129833b038a07a45bc804d006201ec6688dbd1bfe03340588e2308160bbc0908e2b01f205545548e26816303340e281e9118a0bbc715407b8632094c19d833916f207140f4807b19ca37340588e85118a0b8674981a980aa144c2f182e081632de46e68055011606a401881c503d20de4072919880f707140f484fb009a0c3c66680cd016201ec1cf8de881630de43f58ded02aa45f46f8407b811606a403d86a70d3a144a03dc031016205546f891d51bda1a2c03d430f80aa0c3a196ccaf1d1e37cc7148d35019a096c46b431996f213ec58f8319048e092c0e2804d065a0bc405b8b53012e0db2183c03100aa141c183415798ae39746e68e8b1d0a00c402a81570242144c0728802865b0a9418181e9259648dc62b8dff1b9a39f402a900d0fe21bba18cc4fb048e092c8f590ff0cb23f4203ac91912e601d445e430f8dc62d0a185c0cd05df01542f1929905c340b415a42c98c4e262207cc0f900f2001400386ab016103e6350869f0d721aa495e80f8858b145484842618c4a098215ec37300ae3fca15ac1fd1115098618282608223058c04d846d230e3a9c3c584d502210a1e145874284fb1894931426184c242ca131c2131f1d097612e815702a634ca12ecd0902aa3c820f7c1211891073e3df833083971c9c13e8f348393407472841b786ea21f20d5cb5f0a49067e417864a82a3119c2ca8286828b02a478d413181c20f3c098839f1eae0e945548c9b009a04846ce84ef15d239ca098c0e1028a04c41cf83a5193504c609883cf0082107c090839f1eae3d548ea846d08523674916826301c60ada0a2c39f1eb904c620980e50242098c1cf8d9d038a07a47398b6b0d421ae449240e1826234b40498cbf028a151c0a880e11f3105465a78405009a2aa469b80e50ade07141cf8d1d087a0fa43b187390ff2332c5bc821519fa0b2460341459f3204c46968093197e2d3c202804d01c22aa469b80e509d615bc21e829507d103860988093197e2d3c0708435169d04c60498cbf169e10141c18f9323aa10b46988d370c4613ac1d28c070062048409880f10b1610b402681ad028a2de40e28fcd19c61fb41789236828b34dc2708cfc826334dc0d58cee81ef4194214838b002600547ce40e1885e10b47f583a50efa301a020c2e1077e0f1c03b8d110082024e27781b5074a0e7c6038d1d0242015c769912e80ef0434016804105c20efc01080771e92010c0498f0d09de3edc36b87a30a5a040431286d90f4e1b6c35d8c95083e048407d8e031c6a1f9c2cd81510ada15ac2f08c9517422e7427781b51cce3c442ae87cb01963fea049c10d005a010427782e1077e00847db86db0d7601dc7a48043192a2e845ce81b507860c9c1248e671e22385c3c3825d083e249409080fb1c0603843e581950d2d01de17083bf008201dc010810d002a00b40218c9509de069429683771f6e1b4c36d86e70dfa1aec0988ea501c605140e5812101ee05240cf8e17012608bc0db88050d0e09647868de300ae190c8f38f2d0686295c8c9419f992a13bc7db86db0d763a9407181cb049207240cf41cb880a04845ba41c99e1a3a940718c9503923cec0908876839332548358471024203dc19691c11299067e4bd81c91e7610ac50380f5127d05167528303053a40342bb8e171e7610ac8358249028904c6086802d008213bc17083bf004200547db86d90e221b4c3738043192a160458e921d06060ac48068e17061e3c340988ee3040a0bbc733413180420b841df810d005a01042778077002a3edc36986e70606403470b831905621c040218c9512d20ad41608de303de01540e58259240e0b12086c2e1077e0104010810d1e9201dc09884ef039e385c049852d057a06d427781cf049e399c70b803d1f6e1b4c373822f2386096412d83031bc6190c91f8095012e46344b48343033e0b16258818e833f05fc162914103ce44440cf42c5858a0dba15ec1b51535) (ReplayFast.packedGroup 6 0xe7c5e08b5116aa1b4c3449188872f141425684ab03e2016c0dd8b8d072d08b611683a5175108b6021801707060efc5e58f4507922f940888bd9045a104436987612541134e1e48be5009213b404d80b70706052408884d317b119a65098a07065628aa332c19d2505197e88190c28c772a6c128446987be11a2317cf83074d189e6568f2f18a518861b6860d0ad1187e338911a8c3b142428a451983b607644178596833f159c28c819e8c2b33a467c8cf50e0a33120b2c1bd02c917865978033127117764758a2914264bc450f45c59386272c4db92f11195013e0278ea68223013c088431b809e0c6a222c04f0889028602780a08b7f013c4cd42e5809e0b922cfc04f21bd167602791b68b2f013c8c741eb809e07aa153c04f054d165602789988b23013c47b458b809e23e21fdc04f07f5160e0278a0c8af7013c4da4441809e11020a3c04f028d15d60278ce08adb013c8dd40c7809e031a2b5c04f16590bfe02782fe8a6f013c29b4569809e40da2afc04f2169151e02786148a73013c31d451b809e34a228ac04f19b9143e0278aea8a17013c6934509809e3e12033c04f00cd138602787aa893b013c2874413809e2482206c04f17cd0ffe0278f0887af013c9044395809e15ea1c9c04f252503ae02780ea86e7013c418436d809e19b20c7c04f031d0d5687a83ed245d0d4e8188335809e0cd42c14351809e14e40118a46869f0674146854f017a1ecc40e434b908214820fbc013004607da198c01306610d2619c82330666093a1a2c2eb24450cce10981c303820a920b8c1a1094641244798edd02e10cc60118fe883ef20e442941f5809e42e2067c9af0445024e04980411d1d024e6b381f51cce0e7c74783a518aa0484067881f079e1064049804b259605240fb88831bea24720fbcc551ce613dc1c5842d0efa3a0a067c39f1ce603dc74180cf01523a448c1809283eb3a3c0278d670706055c0f483cd0792338c7448065013649b453983b708ca11b4741927b0ed23a44031888118aa2134575866d0c7a04844448e391ae62eda0abc1e900c60406198815702020f3480b410182ae0cc46d481e902020ccc1a281f703ea2fd21a2c33302ae04041988da903d2301c0fac049228a109c61a4157866236a40f48157041e07d40e28de282af0cc46d481e902ae07dc0e28c2882af36a40f481c519290406198833302ae04046ed4157866236a40ab81f704962fd20abcda90496301a080c333066236a40f4834503ee2fd40248247258e405c8a28c21099215841df83c9186a14bc0808c2b191e18940ab809b204630b21a2c333066236a40f48c31180e012480b9145021a0f2461a8247258e026c64786251882132492f825b1fa6279c24e89e086670cc46d481e92032083c0fa80491be60d147d343319b5207a4198833319c601249638e8f068b13247ee810c86670cc4747833303d236a40e283cd20290cc619981e91b52071480a841d0fc21cbc3d181fd06920cc41a28cc30496091c6e68f231b72189429790630a3a04021a2c33303d236a40e2901503fa0d121a4c33303d236a40e2901503fa13e49638bef068b0f346e6433383d236a462a81c518960ccc0248bef079a315a199c1e91b5207146258fa70992315c1998bf7077e3f7462743339b5207a462b81c5079a312a198cc591e7e373a11cc1b104710cb61098d731f4d0c66879830f8f260c2e37387011d590c1e96384c91fb90c1685780d685df25e44fc832f14010a9611982a485c329442a28a4c859324342a28908857312243bd42b384660c740c387dc80ef01dc6d9424d809e012c4cc413f8c6a08cc11f8323049a04fc0e0802b04bb07547dd422b9d2a48fc12b41cf89de13a4747418380823d1a084cc611245016627d8f82809f016402781c7030604241d2821f229504260c18109009e071c1aa834f043a09ea0c4c8b1117e246a0c1c2b900b201345548059038a013c0e38a7904460e9402c41098306042453c8b328307042459981cf04562a1c1a883530cd20d3c0c18b3504ba45ac09088db1add060e0e7805925fa073c125805902122ccc0e28351030606241a9866904ba45ac0b588db1f8909760e78b4f00b1073e12e85db039d0976571803d009e495c5a341cf821245b4599410985b2197a02cc04f06a20d4c74c81cf166609740848abb00b22cc497482b31632092c59a830513ed097674c8969014e3f9a0e7c1cf1d323f9c4b441cf85b23a6453a804f039e141c4b484e706e60d441a28355069e029c974810900b22c64598822b0496038c5438b4d166a01540fe852f060a1a64501870713b62394505857504ca06742af913d247108ae10c903a839f25a446f8b47039e013c1a88355014e4ba40848b2b16c6096c38641cf970e25a40e780a711bd073e568824b00b1055e3d287a70f3e13942b787d30a36165a058c6370c7a26ba03dc0b100f6169c5a740f997ba0bf203dc0b100f616945a7407b82ae03e4058857f25fa01ec0e281e909f62c7c5bc85b5080a073c27d8b79035a3eac4364157a5fa2f7207cc24b1ffe2d3c123824b016215fc97e807b038a07a427d8b1f16f210142d2815701f2120c9658c8b1bba3c9478e8e11060e3c6207cc24b09f62de40d6930910d902c697e807b038a07a427d8b1f16f203e446285b90b66101417b822b0496091c0ab88330161))) (q (q (ReplayFast.packedGroup 6 0x26445d283cf0a8a2e6c24c899282a7002c256815502a602bc5cd8b7f1206190c9668904827b126c09e81a102d5105624d83b6856b0b9496b86ce80e7002c1d2839f00e6101421682b515322a8495481ca856b08a403cd2ad176101ce15a83a5169e2fcc5a7839f00da105420d80791772048410484e9225e01cc57240798d261d0435280570242144c03c910104122d2220dc00b02ea00540088b4f073e2c0457882290efa1a4c02b812108322be43a08afd20d6216435284af08de426c03e81e903fa145456e4417883208a220acb4f073e0e9420b42b580da0e7c00583a5056a10bc5a78bf3082a105e5558a7f153246243a086dd1f722aba20ac15300164ab420a8bb1108a2e0a20ac1210d26015c3a086a5252d0ad61cf83a500da0ad45a7815515fa2a945d98bdf081f082409085e0856b002c2168155154a4ab45e64261908e0e2a0e5d1890d262aaa05ac4b50fb21db2036cad3016a101415a87310ee20984567806d158612ac0df841503962b1a15ac06d158600fc05a8405056909860368ac3007e02d4202826100150ad6569829589ce0e12130c42b15a62b34116c4e720a24a82036c0b5080a01b20e5c121074629ea05ac0b515860e945a7839f14f62fcc5698ab7158e08248c481210a3d02d620e806d158602d453d83a3158e2b4c0dfc50d211904961f584af06d902d60368ac30956048422d87710e622c442768ad680db0e941cf8a7b04522b1a005c22d00da002c05a81bf169e0e9455b8ad314f6049459741bf80da02d4005822d080a0e7c56392a715a502d6116841f001608b405a83a5169e0e7c0df8aab254e2a620dfc22902422ee457881cb25822cba05ac00b037e10a413080b50016012c1cf822d15461dbc3dc84c10eea1b7459785e30ee21e6415a92a717662ef45878af116b62d641968a9716e102d61168261254e02d400583a515310986005839f177208a41d28aaa845312ac09089550d2506fe0df8071001608b41cf84ba837f002c0df83a5154106fe005822d25621d843db83a5037d072e25585e308b906fe116856f156a2aaa05ac39f001708b400581bf016a4b120dfc1bf016b02d423c822c837f08b45d2800b1736188c25684a90872297c67d8a62816b002c036822d095206fc5618ba517362a5431180b507862e4c1d18f45171e052424a87810f061a2436e81ab123a2c348218aec816b06fc00580b4837f08b420d800b037e2a94005822d007e0e8c5d985a117bd06fe1e48be915f608b205ad2c50459002e116840f083e02d40058ba5082e06fc5768049048e092c05b8b2316fe022404d80ff03961d345ab86f1045106fe0058417045a103c20f84ab123a1b4c36d87370ee603fc91f92a5152904465c9852d076103fe04d80990d3102d6116840f0bfa2e5c95887610f6e15bc55a8ba08017103c1168ba509d6105c254816716fe107c312800b172e0a54972400b881e08b420b816716fe2e940a4841f00162c8c1308b57016a02cc31a815d02c604440788b9300564afc03280670e8a2c345c787390355002e31284ad0952091c576803d037e2f3c36986db0db22e5c39b86bb0f4e481407f87e71726002c25f440f881e00fc116841b20561cc43b886a9045a106c01f84d31555109e25684ab08b61db43b886890e621a2a207c22d0836105c00b8043007e103c2698be917a20efc5e281111e89105e036822d158600fc213841688f3109c25592b32145105e2698ad2835712b42558a5280db01b40d58ba5007608b434f8be8835708b41cf83a5177a2fa455791890a0a13942f1868908f21e4c0d58b0480db08b4255806d073e0e9420b84bb0d3a178c22c876d0d1246241e383cf0d551a7625684ab17722aac02b83910e7a1dc435444bb895a12ac25d873d0d6a1a745dc46b58956178c8c4845925862ec225dc4ab0d221dc495884590bc62f4220bc4050812105c5d88aa117a22d3c2f1847915f1105e20b84bb154a03dc1e38a9c8977105c20283c7095a12ac25d86d30d124a7c355cbad01ee2eca25dc4bb17be2cbc5a78afc897703dc8ea8bc5165e2bd2036c06d079a2e82036c22d00da00ec34f406d845a12ac0368a9507462e3c8c485e30e7a1dc495a406d845a04940368b2f15d9049625586db0ee64ada036c06d0d562e3a036c22d0d6a12ac2f1806d16da049423087750d4a2dac59d406d8bc61ad403681a9161901b635a851700da084c0f182590dd62c8c1228b3b16fe033425d46eba0be1ba43ca85270ac22cea35ac20f16751aae3d88b3a8d5312ac20f92a48d4f0e7c5d0469f8836134a34ec39100ae2aaa34ccb23257e2e4a345cbab0721134e25584d289e313c48158fef0e5a12f47cd45fd88122e5a2d0d02b0a1b3efc8c444d38b4240aa116cbf10a1a08b41d18ab2845b14341cf8ba9045a0f3456d422d8a1a17f45e5839f175208b458481ad09a517f628683bf073e2ea2286cbc10d161a243c985fd162e14345f68b510d2f138c0ab89528bfb08b458485fd20862aca345d18917d917f625684ab00ae0e44344879317da141455c8b50845b08b456d85fd0d1508b61168b508d2712b4255929e845b17f45d483bf179608b41008fe307922f94236885717b119b610081ba8bfb08b401984ef17da08242fe8bed095a1a24376839f178108b6559822d15b619b4345c3cd175119b61168adb17da) (ReplayFast.packedGroup 6 0x11412b4313840613a41a542bb929215144a641e58ac201020efc5e3008244120a3c147074a31f20afd15f0db6001c3f84147873e3c147768121028e193c6c4414782420e7c7768057028e3c04782815f0a261a8435c81df09863b620efc24b1a02393c3d88f0682bf083c7274147874a0e7c7828c7d1dda00c409081471b12475477d92e70e821a943ff41478242193c77641018a6244ca063c2bb25cd02c62f781110b4616a441a409f83d2018c08081e90d06118423c82f303462f747ff809f1f1e005c03183a70162448467b81e5031e031c1268011003a499c4108313217e125c0a340b1898e133c79b842f0161027e0f0850b03be3cf42678317013e057c802447988c207a4031906688df15c4924446183d20714031815708c211bc442907088df07140318a230a52375c8384461838a018c6df445d9a1a24cc17589c0884f18dc31e836c82d743340b54425870e228a0fece691f3e398a076c4e5041203b20d4c1fd0351108e2f1803d113a429436c84bd0f4e2ad2058c0b11745106e0ff9138835f06bc0ab4417848a09c202fc4050ad624c202ed18d00be01721f3cfe108fd0f964bf89771306476c4bd43cb849e0d0c31d9074873b1b2c92743919e720ef21aac5371fb90d4629d909485ff048489742d59b0235f2166c121200d0b0e0918a5880bb017417f42ad8b52168c41a8cec855308cc91b427b9f0e39e210dc67d246906460d981911055074616182cd043506ce2c0833b055a00540ba858106760ab401186430f2e0aa431f86390366074494a85b723be13e41aa8ec9104e03ba0e8c58106760ab401186430f2e0d547c480ee8323160419d82a91f963eb4156801d032204442ea839d059a13dc31f8639252a06cc68a859f0a760b347e5833f074a088c79c827b071d06462c0833b055a00540ba864306aa13dc2c0833b055a06cc3cb80231f1216ac41a863f06a206441548fcb1f5a007490f82b101d20e945ee82d516d20c040f481d107220f2c1f283c71ee202a47ac43e59ebe02a47a643cb995a0f1c64f439187220f061e283cf19450e461c883c5079e02a47a84391878a0f3c7b141d1872207445ff87d11805074692586e303a21c4c68e439197ea33243be8cc685ab3eb490f854b0cce0b540e3925d0e120e421cbcef91dd61df463d4391a5160e3c49a917701761f7c37a86b101ae0f141e78e7c871f311c723877d1c850d5619d8581061a48a2116c0bb0cc908a60ba80151505082e12c87911069000600091ee8397000489f41bf80021b320d5c0010f1d05ae00086c882a700043c641118c7e18e41b640ff844a087c2878586816b00f401f8d5c810f12741d34079a1963f4a039c67b0f9d01b682c8b6e80771094211400b880e395a000c03b001612ac03c803f083a01b4039808700022aac580812100922ebc0ab845b16261dd402a8950800301cc0368079083a12ac5558b7716920484105845b0eea1af435280010a25021e039806d155601e420e8121010d01ce0368079083a00fc14a80730e5604840918a8f016a29fc83f8a88816b00ec0058049175e091c5408a89150a0c2c557407380f2107401f84ab15fe0a52036c3a300da01e420e80b515e201cc5dc40b580da03fc54c8079083a00fc00584ab1d562dc409180b481ff01b403c841d007e12ac09080b588b61dc4398838509da2ef203cc06d0076002c05a8b8f00960e940ba8a99085a01e205ac39f0076002c25684a907461a9c54a8031024202d426484f9174a2bb41048b2f0da61b6c39b86a300fa3f740028110816b0e7c1d18a95255a2e5c09086a7007612ac0a980ff016a2e4c7f1846d1736106422d87750dba2cbc576804904964b7405b415380164ab45cb857f024212ac3a4877108b611842028152816b2e9495f8b23016a002c9568b970afe048425684a9095614b41e183b11736001421585130d421dc423081538bb616da05ac03b0412091c576408789562bfc0a74073a0fe2cfa036c07300da107411481bf155501ce036800b095a12ac20e81bf00e62c047558b770246116c05a842680e701b420e81bf09ea053c213872b02461a245bb81ab1f922c4a036c07300da00ec0058b97174246243a0873b0dba1d1c043842b009e2e4c95f8b23048e2bb48128b88810f01cc5cd8087082e2a52043c0731742462439e8771010e2c3400584ab0832116c0918b6d1d562bb4274803d072d021e01d80430956018420c845b0246021c10b8b6c80e70e9400584f700da00ec7c18405085a08a4550406d881601b495087630e7201cc95087630e720e940e54073a3122e82036c4ad095212ac203806d07ce0f94001835480db12b425587630d221ce4398838f072212d45d5403b82a60f04116806d00e600ec25684a90956101c0b583e707ca0d5600384b7104a0e420b5c073078208b40a9840700da00ec25684ab0ec61a4439c8731158a0e3a0a9c3c1045a002c0b5815309620d54039841d037e2f421e0c00b02d6054c258835500e601b41e083cd17a90f061d1807300da4ab41e68aae845b002c0b5815309620d54036807300762ec420e822d17710d56236878b0b3905ae039806d07820f345e4413d90ba196c09e4155888e431c224415380e601b41e683cb17c504f632c835480e701b40398153095a12a41868ba5027a29942a28a6682a712b42548153131e)) (q (ReplayFast.packedGroup 6 0x26dc4659125139a272c1a789c2832712145ee8193090e041c8938459137604f4133892708aa26e222cc459224e099c2478923095a233c09e88cc895b0d3c4d2448f93a604f44e84459a24e3ce20c9c10711aa449c13390ef138211744eb814d869e271a083c973020e121424988d5015e2f744d189c111aa271c97889d6820f25cc244848f090a116449689c9032647ec21289d31376273c467828d068e041c4e280af017a4bc40a681be88b3116449588a923f602bc4978927100e24a419392f088b318345ee8807064e1164212840104ce11544d44459919602bc2e241af83d206ba224c493234a0cbc85b4447a2a6083c1018c1c888b4bcc17e44338f26148220bce671cd6370c36f8e30880312847f6425d802209721fcc5cf07f108a62168228806700cc33643f783222eda1a2c19b06890a2633c82888743132c1fb431da1fe04ec2c4831c872702d437041ad835a478214bc1ad0b7d0996761836c818b27ac06241eb9c8a162a050c09d014106c60d881ea84b7259c1468956836f34d40708f948357194c841410d8efa33d2080cf8b129902662a2861e80433d1403181ab004207a4021810d239a3d1a010d23f0742026404481e90086008410b8100804300847814101836e04347ad8f691c5204046f941b780423a3a0d5c25b074a018c0d5821701cd06ae03183a504b648fc1d1809909d207a40da81a5016a06ec36986e70d121c048e68e631b8639a459b8df91cc21d945258dbb201a164c0db87f90846170413285e9052e18142bc81aa84b748fc04c83a500c60e4c10b84e903d20e8c0dc86d30daa1e542008729082e141c12d86971c31105e6f28ddf0a0a1a5a200c7291b763cd46f0830b1c290e4e91f8097013202248c683a509d2018c1de83a308020dbc1c944019c1e07a412c84010372383425c86d2872706d410e8d8d126e06d410e88dd11c212c47fa84570bc60e4c83f81fb1c7a174a200c1b51dca1074864808c8587139c16143f1883a107c7a543e98ade102421e83e887970c3496743af8b9a20f219ac335080103ae8e780ea873710140ba90988733003466d4325946621ea184d14d09ad06ce2c081b30b7103b6090841f01d90b562f284f0840b07fc1028c4885872afc869829484f3097c3eb885e84c7212451d88a0830b38b4727846f1c8105a61b788dc820b22945f0828d239500ae7f081a125ba3f8c0b44003884a10ec202810507320e7c01580030bb6488489385ad0b4a172c00b842b09be112c1d18fad075e06146ba81eb0ece43a417b8f8f204a055c22c87750dba1db43b080fd03721c3c6c891591ad9000e082813d000649e46b889eb0f1611140c784af088610ca001c10507460e7c00182630242048c4f782c284c7000c082839f00560e8c07e9025027a10ec202845b0eda1dd43b887610dba1cc43cc838504c610ac25a8d9306122002131c00304c604141cf802b074603f4812843b080a3edc16a80771b22305454b91ae8007098c08283a3073e00ac07e90250876101413c868517ba3f442158b531f5a4874192800308b50c9607e902502420c9460a8c9118ba45647888abc864b443c7b9808c84f304141d1839f005603f4812843b080a0bf41808fad03d210ac6c9827902420234400427988b62c6c3ba4263820a0e8c015839f01fa409421d840519722ff48ae845b0eea1b74336847a81fb00fc01e911280071dd43b886bd0e62000c07e402b884a13e40d68105073e0e64015868517ba0dbc7ff842b04960e8c7d6826302ae09e480591f70abe062c20b427986de1a1409e85a50b9647b40f585691066457448a847a805710940d68105073e0e6401582792442449c2d2885108560d0c62f83af095909e61258425027a482c80580ab23ee15f48f183b5030a0bf47f882791f5500ae27c81ad020a0e7c1cc8425027a00ac9108681224e16942e58851085615a47d683af1aea07ac13188330d1a120c91b81559caa39441df8e5c8057109409e802b01560ed2015c425241613e40d68105073e0e641cd8155048e01241f8802b012e0f5c192811308860bf425d89ff09063b420aac105073e05542158fad05fa09e62158fad13b10556082839f01dd000e001838524e1041622484470cce19840aa84af085e128c24292d7020a062c0c28ff523ca163c212813d080a12fc80580ab076a0f2c13c82d907cb0dbc4ff427984f208ac260833707c911366cf81011a8d09e617e91b9170a138491f814103d2120c1a18278879711344ff82fd23722e1491f8141079511361158327066e12dc22684c186de279403144b783260654456444d84ce439c057844d146a283c4f391db14491136337887f0c022822224cff5027a10b42158bdd244212da082c449089a10ac08244bf885e0e9a25dc4a3086705541cf8432895b0614560444180e20e9a212c4a1095a10cc82a817f208e109400b85af105e086c0c885ab23f619f409e8405096e3fd42eb8fb305ae4bcc1d1844106da0c04109870903d2364c046888f059a38c225bc9ff05fa12d64cb8fe3077912b682a817f208e1094250839f085a0552212c017094219f421291c6827b125c09e44ab929235ec51687f30b9a453486c405b80b6218428944a9883e1daa24ec0411ef512564c480f51299069e0d3900888f342c418044619ca631243be8e568697012c0bd43178086) (ReplayFast.packedGroup 6 0xc0e01e81bb0db61ccc18189ad16223d0a181d1cd192500ce03184bf25962e2c24e84050a8600cc31389ac806713a401986d30dce1c047048f671c4e0b343e3900d16863b1c12c83031d9e37c22a1ce091b610d46031824b020e111c1e483c3192e4b2c020820f0406305a100cf7f1b6e32cc1008106802f005c1a84373802e0dca269c01709a50b9600b82e48163005c05842ad802e0ab228cc0171ddd098600b8260833f005c0cf44f3802e171a15ac0170569139600b851882e3005c0b8444f802e113a26fc017112905ce00b8172814b005c05244d7802e1ada188c0170621114e00b88d288a3005c4d54433802e345220dc0171605106600b8e9c882f005c53e4415802e2142201c017109d0eee00b88428683005c41f4325802e20ea18cc017105d043e00b810e8627005c26f430b935a26c4463897306c22682183c63308321074541927f0afe3b8400a80230936150c4c542ed85da28a41a78a5d12bd039e1b7825b01ce0e941cf8229071d039e073902084b70bb4113828d1452100c12d845104cd039e7268e4101ce0f247f18fdd1c92126436742278be2114c11342d58c220f3c7eb422789ae22ca106c24b0c9a092c103c6291455061684b818524a2105c01f8157040e372c74888991c71081e16182d51b9d08161dd80ee828b322c06d84e3040e31fc0a28bfb189215841028c1304062d5436a8795073e2a2c6404205840e31fc0a28bfb01b60f3c5a78c87073e10bc2148204840f05145fd83cd1915051606d8145182631241018207239a31fa103c207190e322c06d8c490ac2051460982032306323420f85e3007a0c4c25e84e4840f322c06d8c490ac205146098203040e31fc1cf8c6b1901081e1e48c8a828b322c0a28c8301b60efc1e18c7f190e47541cf9183040b3214640800d191905161028c6d0092051406d809b189207b42b090dc840b08141238c3c840b081461382071916036c18c8c48840b084c5bc824718fe089c61e41458bb605141028c49048e30f410681e9038a089c63f420d9916036c2b084e3135a084c6138507061610ca102cc1301b6322c27185db1892080c2b081b911261b520a2c5f9028a304c645804918da036c1238c491092158410689ad044608148c1914d065a240449b42059892036c2b08c7f077e0f246418c87013602dc25184f2828b31b41028c87028a322a103c20703d207146458c7f044e30f412383cd17f5089e645822704a60efc1838c82840f036c60982031891081606d82d9040a081c63f4205a3060c920a2c03d040a491436d877301b60b6419684190bd6118a06dcf2501b60d047928041082a0e9464480db073e3c4c07b8144882b036c20a8f2481b7341c20d80db08cb00ac96540db81b6341a20dc0411e4910561e78f1e86830f3478640db9e1a396c79283c91e3e010401f84ed014e036c79384cb06823c6c76a8411070a1cd436e841b082a362a06dc0db24de362a1a0ce5b1e4a0f2478f8041013600fc539926d09da132c2878f1b08220e1439a86dd08ca0c341a04465a47e02dc64480490066362a1a0c5b501560d0220acf1f0136012420a80b681b7341c792804900820f2478f809b016e052401f8fe308ca11b406d8f1a87c33ce416d901b2529037e02980df0d0d054e2ef8152852f432c14b40118426004206dc41101ca036c1f045b3815e41f22d0c0af215506f626d90350a461e6c3ce87330dba0e140de8d5c89e7472c8c2917503a648da19ac4f30669167e0c084308b3b08cc75790008b274bb419f8ffd04a60604127827500922ebc5b343518382070c0e983508b1710746a04589824235ba2c3cd691d26108c747457d9ac208246274447888e445a1f5c3eb08ea0edc4f5878b031e006c01182648af301048d34571a4b235722b5c12118ad157e2a281aa85330eac14c44e589ca45545c843198ac2138c18c45378bf243aa298d20b14ae45c2294c41d083e3662290ca0b21f628c228fd043129514561198da08a1b10dc03a450b8696095a275c3f725362eda273c7f504e513864be891905ba25e2172c5b7219615fc17244d7916a22e2269cbb70156134a229c45308ae2442190c5b3090615f419043738b46082c1b9435b90d20d6a269c6b713fd065e0ce81971185132e215804e80eb461403a4449815e1122261c11106850ffe07883fe8983008c50d414382860ee225fcc19103d0a6e14d8c44897707f47ee85f68973107420c8e6488d713e4963437d9f9a3f2c8d5903282bf13bc090815f248907f61be88d903f90a6609780af226e0a6435f86510eee11aa005c00b1ca112b61258ffe891f018c10c836e86a3435c11a835088bf117c6db90431bee0e947a583f1007e018c10c8f0705863e0222fc3a51f023d2c1f8907f1d251166882887a866b13bc605432d824627c2070c0e11a69004619680111c250ba617a880c81d703ac19a411d825a05aa03ac2e90346444403191cb1ffe0cdc193923317ba1214452811d083e107420584950a8a170c3eb875507aa02bc4b980750516314462588c518b10ba68e58fff066e48cc4528459023b251408e8981140e0ba4515445984ce125422b8919127e0d860ca82e9815e02620c9cea913c104ce174851d08be0d8432a8132829b041c1868107090a46840c9848d11aa06844eb92211382099c22e814c832746840838193090a)))) (q (q (ReplayFast.packedGroup 6 0x37c1c980cb2329037e936811081970f249368539098640f488c409983fa190c1c98099077e465204cce7f133a358203bc2d91e8a00842b88d688087000c19f918d16a6092c01980cb246e0cfc016821f1d9a197c0588bd2805b085c80740038132092c00180430066087c03a833705ee0d8c01680cb03d209241d38b410a2e09648c880df204a0d5c133807703062a442f1815f233d026612480330196000c021807505ee092c10f8363005a07a41d38b410a2e09648c880df087640941ab841d0e1e02341c287350e621bec3b8828f08b6460409085e30ac232ca03bc0a717ba3f8c2368497126227d44a28a29140e28ac4c08199013101d60018043019600cc1258075231a197c10f40758006010c0658033049609241a1821f16a601d417a8681257626fc5dd8da100ee12cc2cf810480ef172c253842b0862062c2254075a37e48da001c0330496092405b8095012e000c19b807500ee085c07e81f71d423b343318585257503f619b923680eb000c19b80b7012a092403a807784e248da03ac033042e032c8c6865e800702dc019800306860d8c1788acb07ad000e0198fc5016e01d403b85b506860d8c0014077819600f4019809503d2092c19380a70c2e06ec36b86f906860d5c1b182f107ae0a9c0818077020e03f45ee410782ca12dc0834165917a0a144bb4107820e239404c88f4820f0a144ed809913cd01de30b803d03d2029c149919f069a02ec4c28077096e041a03bc48500ed041e0b5812d141503f60fb80fd0cce198c2c683a107de129a07ec4fd106d01de21c8b29145101d61a180b70136092c065836307ae00cc04a8fc501120924053807701be14a407e88a5239645244a28a2b0332204c03a40fda432364c24281e922f610dc2a08443106e0e9c7e481650ac2278c5108a0b23b628c206fc0030b69032e019824b0492463419392df009603f41b18365067e0cdc17882f707ae040c56580df01961c2408383a5043d05966a9844d1b4d041e8c981e70b2e131c130900281970bdc17892df0112012c965838303d22d4c05382d904b207dc198854b038e085c06591cb0ac2099c5ee848507aa1d443a9870b0faa441c5df91bd13f5037e01992cb03d2092c12480df04b2010403b8e291ed21f1c7fb913881bf4b2c12582d9008201dc0108caf0242184a065c4050196037c27481b90da61b9c08387c7194603b41668f6d243a3aea083cc4301da0b34715921d1c0d037e60e8d531b4e048401887c70dde1a8c1d6839f1b3d032e20282d901963e8406f83c3020e08bc6a8839f155210a46a58d55001a353a083c4e30ac21bbc37486e70d2a1e5437b879f051e0a442a481970f9a1c943ae8107017a41dc90d83dc820f065c4c883b1025e112206fcc171a9a0484018822f0dde1a8c1d6839f1b35032e271856105b200f40dc906f0da61b5c0cb86e70df20a440659041187e03b41668e1f243a3812065c4e303721b4c01e856106ee14b448387cd0ce61c84392870b0eba032c83b927d14d228fc0bc9106819700f40d2887901be032c1ee8a69220e28fa07ecb53049600cc96f92370b7607dc124866701fa0cc410b8ecc81fb012c6c78b8b0be501d66db8d971aa6369c878888680670594031824b049200cc08380750f5e06bc07e83a6835f055c223918d25964b7c0208095041e080c0d782b1057e2e6460740fd8496018c0b28447049200cc0838075225a1ebc8c68157109a424421d839f083e3c4407e84af0e1e0d542f1804080eb055c8c18f11074e1074162842b23ce01d42334165820e053c14d88fe82bf03f430b8cb502ca1b6c399815f07e20e147a5415f8ac2162c0af8cb0829f0cfc47f410780c608c41d381070402073c1258231016a06ec36d87330066018c1248b53231a0c0c426851722c644840a782c5085641ac23884af0962202a181c1cf239a312c6e18c1f10e9053e9289035029e312c0768e6a84630e7c019804b155208040e7810700c60c0c7c184c7007a06e436d86a3084208c489084b1049908c66308230884331642118c54860700cc25092df0066012c554810716a6463425884af07ae0994180829b866e0c2a132d0e124e60992118d24700f908061258063181a00c41248d49020e00cc0538d670402012c5548d6b024206a421f80ad1a76355c7f28d5e840330346ae841d1aba35a46b384e30a5e2b8424283270fc2047639a86a50e561b9c09088710a2601fc002805100a6065408e8230820f00cc031824b04922d4c8c681071ad230341008d6b2306136c0ab8d5d0ae62c4420e872b0ec20efc6b08c39058a2f1a100c24b020e018c606824916a646340ab820125be357421085731aad08066b38157012a06bc15882bf1732355a083c03300c6092c124918d020e080496f87af012a247436986fd02ae06bc15882bf0535080612580630066041c92885991e21041e8c187c91e2100ce031824b0066041c10092cb06060d441048041088d0d4693b8c56860735a47958d64840312fc1008d6907923572100cf1109721662083c0330496080425c810722310806083803300960e6c031824b16a646346b28e8b18a613bc16681211c6e15cc43a8dc88067018c125835100660c0c96584bf093a26b42b08627040203b46d84303806610e45948bdd08cd00ce1a880630496092425f8033204a0c0c6d88e091b5d) (q (ReplayFast.packedGroup 6 0x143c06a836b013e0f8471f400b8b5218dc33d836d0682172c94a80d5023616ac18680a1013e190c1d2849924fe002a050c6430c6e02141d2823d1a06126425880a1076d060e4568499128e05ac82d908881ab168c2d480d504160c3424c818b123222b430989491286060c4a3418b8c863ffc06a8667061a062c0cb88bd130a25fc0c9834e832f03d408d419385b23a8a06ac6430c6e143c06a867b06d1035631b867b0c8603542d4817881ab18dc33d836d0b960c342d483410a1e4a54321811b0b56126493f80d50a1e064c3198b4f0a15064e1b685cb0a1e0f8407f822302b62c9a06ac499090a01c40239213060e138406a9237104e155206acc5b01aa1ab435787770e461f9484291fc831716ac1868be0823716ac919830d130223ac08d8327143e28a47798807144e060e8ec816a82f34a541b6881704760d0208dc5ab061a260491988eb015e1772030c5ad0b4a0c4c0d890450b5608dc11d81791092060c0c581e700c20f6c834811a831716ac2d685a5208a06c41898237047605e44248183043a088c12390c4830707840ab82db21c638fa0bcc5ad0b4a0c4c0d885ab04920914893836f105905ae0ca85b2803b007412e416788be32ca0b2c58f03bd05860e984e482bf00d415e409981323c3a0adc04d15e5054604f8150823b106c168411b9caa39741e38cd6822f18ac2f18562807700ec785410786121052081ca6f159103f669f810881e335ac6738e93213a00e41e686d30db61b5473586890d461e541cf83a51cee0a0462c40df9e723bd2065c45511d9027e04f827e816b17bc40c80b10b52082c129850f084e08d411b860d040901b62f9927321c2172c036409f816a027c17988fe813f032c8c2809f144648cc18540cb85f202d647f80b50d063f640c0914d14ae3c5205ad01b00c617e41d384f7229a1a044068ea31a1608dc1a04099828a083c06d4091866220cc1fc81c12215023e5ee849711d223c4193827911dd0236755822a80cf40e40cf4043800a08aa019c0050066010c0248247061a46346bc40438066183c002830d02f646345a983171a1e010c10f808d00ce19f42cb4067843e343c81c921110c63eb2021c033000a3de4687804300ba47c417c4043806600147ff860f08f100ce002830d231a2d4c58e803300ba010c2358e95049e1bcc90a82430a1e133c17d81e31849010e019830d231a0014021867d04563a54127821f0de648542cb404380ba0c345a98b1d0092091c10981c3016e309404d80670c82010a033c30d009202dc04d805d0066001405386632072460c10d923705b2055490988a517c2064c33c822c80bb00147ff40438086198429e845280870c441b6403d800a4b7c025834b175e0cc2019c033061a2d4c58e9233088a0be42f785a90b460dcc41b84cf0316105a019c30d16a62c742eb8c2502260774019867f0b2608dc13684510482103422540338226111462f8cbb055900861768226800b00040b39125000a00cc01092370066010c01e865d049246d413940438d0200f691d800080670cf4000402180660004010816708720c340fe809b0a8e02ac25d40338002059c1868033224a16d2019c00102ce008425c81fd0136056c0b0847f09761324019803d0c5e019c28c403d80ba100a019c30d029203c48a487848043092c1d28001067a059c74d8001004205840ad821f0a123a8491e8412805b015c0e782fe804300040b3912510d500164358001808600cc0f4824b04922d4c8c6800125964b7c0258089000a0e9410f808d004238ec6b48c57059a161c8c1839a804346345a98249049600cc02192cb25be022400283a5043e02340f48021005a359c6068d611aae10fc6b5918307863592016c1cf037100860f4824b00421b6c3518c0d0a26015c03b4021a59607a40e7839f004210848c19276804300f436d86a3024200841d68e72804300f436a87950db61a8c3698689009603b41408e771c66460c1cd82cc800b07a412c802d000a00846a48d67181a410427180310dde1ba439f86a30f2a0a0403bc39f1abd00860e7803d03761b4c36d86d50dce1a243518795208230dc6fe82811bf500166ff8d691cfa073c01e91a88003010c01981e904962d4c000802d00ee0964124824b0066010c26d80b503d20c9c0538005004235246b38c0d077e3584413852f15c20f246b2846d0b62032a010c0a70492092c01981e900864734002c4db016a2cdc6ae8df91896399c0dd852f0da61b9c11780050122023c408912f0236045c0df40018496010c0198b53231a0b64000802101fa02361508ece804307a45a982d91cd235a40468021223e2eec10f4001808600cc0f4824b000201de734841d2245000603b80990b1e092c02184db016a00cc0f482d90a8a26144f1849301be087c0e3810703761b4c36a86fd0f2a040c7338e310a46149c07184bd0a06140433780010539041e6ae8103877e030c51040cb823a0a5204cc0770132010c01981e9049609248c682d9232a032c07ec21f01bf3d140108570819707a48ca80b50196079c27f854524a206f2065c32705b20bc41a181891b424a342a28a19130a0d6c47840778132092c0218033014e01dc10f81c71472279c4c488f5017615441348195060902661258043006601dc10f89bf049600cc0218077043e0cec19f81e905620bd413d82c70132) (ReplayFast.packedGroup 6 0x259409081230d8d014e5a780530496091c01a8059040e092c123803500a6016402492c9094e3ffc30d815480b30124326914300b2003c51480a716a64b248c688211af205544f08945069a3ffc24c8189132a230433a80bb0246046433281bf022a2632029cb4f24a200d612580350076014c3fe810480a7092c12380350076014c7ff891280a70414028c7fb0426368a01dc4ad11fd00d601a809f109648dc01a809f03861a042fc821900da18ba01ac24b25ba43b45a7830d006a0c040a88fe301bd00d612592dd21da2d3c059830d048e01240e18035122605747f1803b00a220cc1fc825a80a3084c0e989ff1da2216c334403b863a167480f81d7062500d6028803500a2092c3268247009200ec23e80b302da48dc03a8901226a0d6490683bc806b00d4125864d145207ec029801714aa2904528828d1219014e12381fb1452070c12580a704260ccc89a8273106619a405c818702da198c47580db21424bac240856114923c8201acb4f006a014681e820c806b092c1238049020a05b491b8901226a17d2003c051006a001c62b405180a200d462b805300f62de47478e9303523732029c07d006a35a47478c570c9e014a03ec0350ad5014601a8c57000e0144029c39f1ce90146747803518ae393408f80311afe08441d680ad1d7e1a6c749868922c24b9c21d82291d0900d61d28e69083a00fc03181e9006a39348e68d69042a37341618e8e806b018c0f48fa32239001e73480071ad213d458887350dba35a427a803500e247440dd400780fe0484734841d006a04fc1c2812d0e6a39d43528e8f000e01f40f4815704223e3c72682b1057e499471d846b01c6339405784cc800f39a420e81211696001c0288053099a0524057819519ca06fc02492c90496052c0aa407f824239a420e8035116e04fc1c287350e621a943b8807f1d1e1474231413f9d7e3a3a096c38d0881046e1ca8297001e4a1a08ac12d1485044604983c70af902768f390cb0285006e00d8023013a04540c740ff9b3e02a46d640fd883a00aa06ecd691ab618946b540d5873a010410481f118560efc61440bf80164382045c1311e5901962d09176809f018c004402b805600240278e411afa3b8c1018ee50ac23b8c1d18c6b1db5013e004802b009e091c7728ee307463b6c2828e0b1c82410c6ea830f0d2d013e01580091dca0e8c76d8cf32086013c82183a31db63b8c7208dd51dca141434b91b9132e1e4c90286890ff23b7a027ce0b0a5e022c6ea8e4102ae44ca015c3a5001331ec0278c6f00ca30440048c7523aa31dc01583c318e500ae0278c6f017e2fe40328c112596092c0154009817e2fe40328c11009e31bc1238c3b0a5e0e7c638837518f2138c072800918fa460c1258c770786119463940bf814e02fa004c56f0a0a10f41f487630d221ce400484c4817f013c6378065182201341cf8c7118f202fc8ea8aa918ea003463e4065836a220463c80d5009e31bc1cf8c6b18e1013e63d838313aa0efc1e48c7318ee01942028411009e31d2032c38301fe03f41df8c73013601241e48c7700ca415c06e80b7029200fc276906c81ff275463780ff079231da07fcc1118de03fc9378c7c81ff31bc1df8c73099631d46088c6f1102215a07ecc79188e055c1118e0881ab158462340bf97f20f3c63b40b5879e0e2c1cf842d1dee3ba2058cf51078a3d62050c00b0bf10216007800b215a234203ac07501622f8203ac075092e028203ac8e7016225f40ca8a11143202840578085143a124c87c854506c2021c4ee8d33140623fc8c68b531f821454843912b0466100c03a824b1f9a074493682aa816302d4509912704ce028405f80b5142625047e8865901623e4205fd173016b028424d91251d962502058c3ed142902864738a19142e284488a87590eae1de43dd87a9014202c450e86710a8a1fa442f856514060c9c15482528163239c50b8a19142244543af86b30eb21de436083ab061a25f40ca80af016102864738a171432284488a875f0d661d643bc874f0d820eac05380a1143a0c344be819501631224097816b02b2480447f9237064e0202050c545090e0f4a046c0bd0571021e05e8cfe810b1834042840104cd02164a0813d142902063078b95046604fc04b824f009202da039c00b00e5003e632800b801e002c5ee400f8016003c042811b0cf6021c32580810972027c91b80b104490206005800f0cf6021c32584b302fe05f404285a30b5216ac1cf8f8302ea0204009822908fe023419d84dd04a102361b6850f01fe220404f814d2515021e042800b023616ac18686390776330428580be810b16ac5a785a9010e3e9c1f1800b023619ec04690390c96406c5d78085016a091c139408d8b52021c7d383e3001e002c08d85a3011a04441058084811b172c2f790da810f0134005811b0972070404f4085a46e12e2007c00b023616ac007809f229e12e2007c30d0b560214005811b02ea12e41f181048017190c186800b001e02348a6400f8b4616a4005820b0cce035431b86430b560c3433d80a1001e16440438b4f043e03f2050c5a90016190c2d5830d099e14d48a682531f0600cc8c690c28017190c2d485ab00163e0c8f4400b814216ac31b867b252a16a41b685c90b960d04005818b1a7a07546898554831718dc287800b0446028633d86370c86))) (q (q (ReplayFast.packedGroup 6 0xe945fb8b4f036a0134037842d042217ac0638cde80ab00bc1d2801100aa03845fb81a9198501560178b4f074a055c02a842d00222fdc6618cdf00b61bfa02ac05300b100be5a783a5014e0f3c629839f1d1239c4271802f015239247408b79085a01640d4805480a714dc008800506960e7c1d2804b1ffe06840299127094605b498488f307ae3a7c82b40538a6e00147ff801106960c341cf83a5000e0b64029807d00da107c748406d883e01b203eca2914c60b841a7890c80db01f46b54053800e0374029806d00fb31642078e7680db189404c842280a73a4431280da809b01340298d5919e235aa029c07d0bd617e4008800700a6063402c4053873e17e40088007074a475447e896d11721514029830d123e02bc0368ce680fb001c727807d23aa391c1cf800d1c8501f6003801100dd00be0178d7e809b359c27d804d0a7e425c1d28c551c963a4400391510022338c09883cf005e28dc74486a123aa1e9c5c08e8280df33541e78e4880db337c1cc8ce280b3339c1e78e8c80ab330c1e78dc880a3141c02a8ee70a4900ee74880f1074a1eba01acc4d184631642548c50805300a400884fd0cfa191c009830d0086206c324867d0c8e18240f991c5164d00a6008830d008600a46a28807197a182c7e980d4805300148a18013135a19f41868807197a2d4c20685ff1262232c4ba89c9011a270a009c013029e0cfc0148005014100a60318011060223f44408922803f0044127401d80222a7a009c4a10cfa003c4038567003a004c02585751ffe0c041c8401d861a05ec008c24b009200d4008801d09424514326401d838600741258011001e0c3401a804925923ffc8b2867d0436128418c81fd074a10b41cf80670426076c4ff838e803b0044186824b16a625640088035048e0124410832516cd00461258029002200743fe92370022070c01a82470092007c5a9875b10421694870401fa24e00d200ec01d005200440e182470092092c00f803b002e014201dc21304320bc41518145024224da00fc24b0076016400e801f049601b4256807d0a8a462c037407d93fe3b5a036c01d003e00d4024824b00fa01b45cf89fe80db092c0248035003e0074964849706e1016600e801f006a0124125806d00b201f425682de80fb3b444ad849f259101b6008807d042601b203ec01d003e092c25682df00df3f8c768406d803a00a400f8049049601640368ed104c60b7a036c09b24be07b41414059849600ee7ff82fc803b092c7ff803b0052004401a8247049648dc00e8170807b0a3447a403b8052012412580b7095a120c11f92368053001c00f80350092092c0148e5102aa0f2496484a31cb100a600f804900524b240fe8049016e025c04a918d003e00d4123824b1ffe12c425784830b2a073411f8323130e205418d866306fa406c28d84368053007c00881c3006a128c8939202803f00ec1d28011006a01241258fff073e00f401480b702da05c4892801f1d3e01644ff842d071d00a601e803b074a00440e1839f006a091c024824b004602cc04b806d0bb60ba4340802924e61064870823c80533ffc202842d243a0c7c24181ef1cae394c0148e2e80db3ffc02c842d24160c8423040598c5243ac17e909b145e099a01ec39f04963ffc01d8035080a01242178429094612c42578b53016e4634126826521d62de417e82c11b820734241403b84963ffc01a803b085a460c1d280110386091c0248051003a05c41cf803d12022d4c05b80170aae025c90e89ff06420e5c19682ba80a3092c4ac403b84963ffc91b824b048e00440288383038600d4024803b08520fd410981d30bf227fc0158a410242253201dc24b048e00440288383038600d4024803b05662cf410981d3086a056c13389ff14661624015403b806a10d4123824b006a012425184af09622d4c05b85951f7608fc165826e802300ec0e2801080a723f484b85f912e100462358059000e00d4123824b087200447358049077e01bc73f401180920164003846b00da1894008807d049600d403f80b3000e18940088e410872125c7ff8007095e341409184d900a501fe05b814900fd00460088157136101fe2028e410bce166c3de86bb01f6047c0318c4a80fb092c0248247006a0164235806d0872001c03783bf04fa39ea037c09b14e64b2487f849f02c61e2c7e9856d0af6135408782ae80db092c06d81c50496417472f8035080a394401f84f102ae00446788e3e80b3001c2358035080a091c12581c5258e07242649131086e10e48c3803f052a1cac37380591cbe41742378e2e80b309f47008367164a39fa029cb210a8a11744b84035848e012401a805300b20c3427c83cb0b6a0d048c28ea3250e15fc5b08baf01e648da02cc05304963ffc082405384960164036800f14523ffc00380a705920b842a28679128a014c091812101a101b602c8a2904963ffc01a82470092029c2da830d169e46349648d7902aa23044a2812302421b1c5f0405980b22d3c25c4059849600d48c180591ffe091c25884af09f201248a2811b00da2ebc03782fd001e4a1c5b081f50afe03ca037c2f5054601ba036d0bd21b645340b989ff02260f5a02ccfff09f23e8c82190bd04d6046c8a689ff219621bc08e4053921a02f45314035969e00d4928805321da0c3401a8007014e28a416482e10a8a) (ReplayFast.packedGroup 6 0x4e02485af094200ac004802d073e0e242168397002602d40868cf8802700b40098011221100b601580490cfa47ec21285a700161284202830d096a0ef44cb860d24da00b431086e50026033c2ec90d703d2237423b4049894219f432286090c16193419f8bd70fc60c341da9055084a16f40c08439074a0e7c1c384f300921fbc011804b04a209d40da81c5042605a4026404b848a0c5476688371e720b5422c404996a61fba022c64519820b8a01fd0ab1f160ca449f40178a6e17e400b803f19b2099a01fc03f0bf2099c01583a50bd6162a01fc335005607fc0dc86d50f2a1b643d38dd1007e21ec02283a51e9101162f3802a807f00fc2f2868f15cd00fe0388ba702cd00ae01f8071005601a48e6403f809207a4038802b007e011400b8d8709da0e1439687951ab236141d1856114790126038804e808b01c407e401780e2012c755805101fa0114024804b16fa005c755805100e200ac00883cd07461852022c04b1d56014427c804500220e94029404980963aac02884f9008a00441d280491df2014e2bf85b70856265a024c07100963aac028802b16fa376400b8e97080e1c141d18eea808b0e940258eab00a22df402280110dca46e2022c011204245340244017802e0144008804b09f23aac1d2804516fa45c4152805300ad005e0258eab00a20e9402a9147002e014c0088057a46e408202ac04b1d56147c0258eab09f2410c16784d702fe432c82a80aa80a3015c02885db009613e47558b7d07ca195c02a405780a2176c008804b09f23aac1d280450b02451c90583f7010616dc94d825313fe0a7c250922a80a30144133804b1d56451c0418b7d002213e41d280450142453480d8b6100ae094c02c91710d0205e202cc381053e03a48e9405780963aac0508b6116fa0e94022805722e2474c01183ae80af091402b804b1d56203202bc04b16fa3aac8a6827301422d8480d80530b0200441d2923715aa050424b83b708f5014e27c92ed09d60dfc2984051809601148a28011009613e4755804501060854028848f00aa27fc8a6901b01421a042fd83950b72449c029806104a501564a584d7219e134c25090ca80a73fc426f834280a308540258eab00a2014c32b826311420914273405391c2005c4ff40518746012c755914d042a0144122804984e60122028c21500963aac8a687fd246e14ec08386810235012e247805100960e94038904300c63e8c0e185f900a6005c04889ff10b60082029c91324a2425c51491f513c2293c06c890a80a301441228fa306d50146122804b002201140318fa3010617e487581370209012e025824500a20e9421b801120863e8c2fc853704ce040c0298eb702160fcc0b48a3b13fe028c7c640539f4614dc0319043201e123c91b405180960e9402291ff00c6020c11c91d280973e8c02583a50022011421b8fcd00c6410c0e191ab134e0292025cfa30096410c1d281848097012c7d1804500c608540e185f9167a123c470404b9f460114247909700c608540e18b3d246d01261b79236808f00340fe403b8076003401d8049094612ec264830d0946011c90140498096011c876830d00a225bc4ae88bb00922582028c03b000e43b4186805108ae01f2028d0ed05d601d2025c04721da0c3448b8a7114b629ac024c101069d011e34089e9034212cc1f5912721da00ec186800d008e25944b58961083a41ca023c007024601f420e8a251cc60eac51a403d801a17da01dd0ed00ea0c3401e8a38807341d432e827304ee05b412489bc806b1514003402f8932128400580790932190c0518252805b01249644015893227aa006c007002a00b4025800d19ce00bc01a8cb723aa0e7c1cc8cde806b012c01a83a517ed00d60768ce6801b0054016804b005e138c1e38035007200341048b2f0da61b6c36c86d50d121a8c3d38795050200ec07b839f1cde39dc2f1856f0812149c2a28b6480770e7c736400d878e00b40068047074a03dc627400d801a0e941cf8c4c801b00d40da8015005a012c01784e3001a00ea023c3a518a100d61e380150a6e00b4025802f00a2011c01a8d6b22de01da01ac3a516f20e7c01a4047805a0f1c02880150a6e012c01784e3008e02a403b8b79073e37140d48e7680a303dc8ea8d60808f14dc7438d630bc62de40ab80511b8d0056016842f155200545a78047009600bc271805500b2014c1e3805b00da03dc628805702420824897406d878e0444627805705fd016e6b18c391ac10166016804b0dfe00b45548015078e0e7c7378c391cd9015627b802d085e2d3c023804b005e138c072840b145215141cf80551abe336c6268a8d0412394c16681b319a5015620580e507be10f402980a9181a2a340a28643056a29b2029cbf7081e32da025d18300a500be016804101ee3a0c6718131074a02a462a402d805e0e7c1d28011009631546b38093005a39ca025c02f0022014c02583a5073e05d4216840509c601546af8c4d1cde082409080e522bd0156017805300960e940ba842d00aa30343be8d6280ab00bc029804b074a05d4216805906a2029c02a91ad0c9e21e498583c30332472483e405981360f9c965402f805e016465b81b7073e336c1d2840f17ed016601783cf1aca3a241cf8e7100ab0e946298eb50c9d00be02a802f00b101565bc805480b30e7c66d81b709c6)) (q (ReplayFast.packedGroup 6 0x1eec4f68011246e23fc478849310be18c447788e51f820ccc00183fc802b0024005801111fe449c00a401185b200240058010802b002417a88e311d60b640058075115a066c478800511ea12342a2904b11ae0d2447286031f8500264568009090a005483a865904ce1154476801711de3ed449d40178012001424388f4802b099c004800511ea22f4248848b11d623bc09e80ca80270c9c195801f04662392004c26700123ffc00288f5011e27d2004c01304ce22b48bb800905fa01d445e800511ea0064392871b08ae23ac065800511ea04f47d6846911dd002609080088027001447a88f122ee004c47f9237002a128c00b82fd0a8a3bfa00bc4a303a600e200ac8ad1276099a009d177002301d4456819b000a23d4478800f80d623a2004c02b0011000620288a5000a002c007836f1ffe101419b8267051604241788001251e1252000c005001e19d419382d9080a000400885c10bda1f0c3e287bb002a004c24a4015927e03d44bd40138c06072c2ae862c8023439449e4001880a2294007856102ce03340008d38801f10148e5400b83461a147ec805d05ee027c00682f717ba0bcc0d18685000a002c1f5846d08e611d424b850d0a1e18745d1853280170bdc04f800d08f5001600b8499090a004c18680050142002c1b588a5001e163c00a8267020a2f84008801b21560a645f54015802a099a00dc2eb128d0056186801306d622940c48017239604145f086750266042400a801121562fac1758183010224d2008c0112395005601f8011805600241a781211285003e00280a1061a004c005836b0312008433e8647227617fc86a921304ce441433a804103ca2f842ad8347007e48e40a9871c8017005c00280a1090a004c18683272466229413380750cee472c082835f0e4a21a4855834f12fd0016017800b002e12c4009830d000a0084007918d0022010c00a802910de00cc8614015805e005c18680130962002c0028021001e0044021918d093219f406082fd1d4203ac0648fad21861344437805f0039003e060802c800b00bc0058017093212c43218005004600540928475076e006c2eb800e805f005c25880c100262d3c1d2800b1d9a244c006400f81820bf2005c00b001e027c006400f8026002c18682f7020a0032005c013002e126433e80bf00164aec1fd800f000a12c41f5830d0a1a00b6082847a80470dec8b385788043005c017801503e6049200eca290c8e17fc4c088eb144e023450f4017802e1294010867d0c96182c00e80170026003c33e81ad04ad008600b8807002e008c1b58021005a028c47f8046805b005c3268013001e19f432586090b6e13dc0d6856700460dac01082550b060e42011c0170042003c8304021802e003c009867d061a3ffc011802104563b32011c00f0359008600b830d0456089200fc01f04a5005e0428bdd0046005c009867d004203e418088c91f4a076c0e982c70b220c6431c84fc80470c3400b800100422de41d28bdd010a3b3491b803c804302145ee830d002e000433e801305b20bf4259817f004641343228bd705ae183c1ff91dd0fee0082011c8c90322309416b844f0cce13dc07783b50dca0ee404e894f00460d4a00bc017002600b401883a5169e08840398bdd1e7100c6039802d002619f40188037008a2f748fa40378cfa00b400b91ab009100c60168017032219f47e790cf13fd00b600b8013061a0cfc45291cb17c20a34015802d03f20884084402d969e49d200bc0730cfa00b40098017006200dc024cfcf13fd00c600984f7073e2f7417289ff01cd005e33e8073005a413467d8569002e04e425a826702ca051a00bc02d002601cc00b836f044a27fc5a7824b132d00b633e9241002600b4169819119f648b48948fad006207640ed801721862d3c884403197ae19f4009833f0fee0f84010402da09a17442e6802d0062004c27b85b68063004c0188037a1960ef47ee8996806319f47e78f38805b17340e38013061a074c01692ed114a062449a90dd017648dc2a887df0dea1ac403280d6805b19f47e7904d005a13dc0e9923724e900b682685cd0ba216dc009d1fb00ea012400591fb00262fac8bb80bd061a019486e84a121420c9c252803e80271094250830d002600b40188b53000a26ca018c049084a128433e9055001603e40bf85af01de00c401185530c1a201c1d9819108a210cc288844e8063012425080ef0dca109482a800b23f60c0407c8181241a43f446e803c805b012400591fb00260c0433e84a101f241540be85af073e10b4968802d000a40e40b08066805b10b41cf83a500160c040f485af080a00b403d80311a3e34bc3be8c0880630ac40188cad193a32a41e087d10ad20b1c6194031824203fc01880a90c9e3dd2018cf5b01622d7423f856909823ac2016c39f074a0e0c18081e9005a00dc1e383cf0062012c0458f4d1ea6138c23f8569076a0de407280890046286c163852b056e379c2bb81a680970f3c0548f6f0f620032018c2b11932329464f87d10ad20b1c617402d83d20ac4070802d180a300c5ff83c30fa230045fa89eb02c100b6018802d1a32346c1bc83c31a2e11fc2b486e50112008c50d82c7199e33ac925919a805b00c409084e305620eb4282877d0d361a9469586890e021e741e186d10a9a486c5458d21018603144ee834f1155) (ReplayFast.packedGroup 5 0x48a21001200045148005000e01d434280031fa22f744c28485092e28c4407812f0efe1b1493591368013002c0038075000a000c87c83610012277c5118a048013000c005800506c20024003807517ba125c7ff832721160cdc504400b8012001c03a8bdd092e1a147e8800b04ce00144bf8117130500260008005000e01d400190ed1ffe260419b8361140d00160028009136200045158a39000e01d4005826700062f7424b8a25050e28d2004c005000e01d47ff8337141e0dbc0008a2b1472002c13382f1140217045ee8485092e289409a8a3480030014000800700ea002c20285b5001a4942000c00700ea002c00284050b6a43b400040078022002433c8003051a003c0038357000a20741af82891f160b744d182e905dd004639286b1000600241468007000a00444c4816b1449004639187ad000600241468007002220244bf401180122b640014009801e001c001819d000a215451c8985065e002439286c30d621d743aa80af092644dc095802501ea05dc093812f0252282c5148a310c32125c24083a91442034c1ec83d107a613b40af4009800a28e40038985065e19cc0078003033a0d5c1af834506ba23fc91b8267001245d2007c005129a2524003800315b22462003c03b001e28842a28006801f00440018027002219cc001819d06ae004c13390a706ba1c7c3dd87250e36003c50587e9146219ac5148949027a115451640138ce60044001819d06ae1a044f49125090a005405e8013129228c43da83ab135a0ba48ba835d0e4a1c6c290800f8672003a009c003033a004a00ac003033a2884009c28d0abd00460018005002628840088a24800f000c510828d000d004e01d832b00060c9c0078a0b00230a3401a400f8ce6000c05e81a1001e1a044f4801305b200444a48a310f6a181c4d6834913c5004e09d90d12036400491890ff0bf6156494a889b239e07aa008c34f0005003e00180bd001e153c008834f00060a34133819d1f16475c043862b014e05bc4a3401180060a340d0819d0946409c0538aee801f099c4cf867300060d5c853800f1fa2128c860908713c6181c518400f9292099c22b8a2880130bd425540038012002c03a88ad11e2000c46382e7013e066c002800f11e9000e0018009001601d4456819b11e2001447a8545002622f44f68493213e06ac00a88d7002223bc7ef84970f42316c77f401391e2001447a8545000e001447a8009001601d491b8b3911de004c00ac8f1000a23d442f87d704be23a2008c00900160412001c2d90012002c03a800511ea005445e91a50e3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27223 : (runProg 6 (evenMask 217) (s27223,get4 s27223 0) p27223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h38 h44 h76 h86 h88 h90 h100 h102 h104 h108 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4032 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z982,(R (R Z5520 u26 26) u90 90),Z982,Z982⟩,⟨Z2134,Z6723,Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z7410 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z167 u36 36),(R (R Z4638 u103 103) u120 120),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1190,Z5967,Z1190,Z1190⟩,⟨(R Z2345 u111 111),Z6830,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7553 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R u10 Z485 10) u26 26),(R Z4858 u72 72),(R (R u10 Z485 10) u26 26),(R (R u10 Z485 10) u26 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6223 u116 116),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2595 49),Z6981,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3557,Z7684,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5108 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6498,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2947 113),Z7230,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3742,(R (R Z7852 u116 116) u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4116 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1020 u116 116),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2153,Z6764,Z2153,Z2153⟩,⟨Z3188,(R Z7476 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z238 65),(R Z4724 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,Z6007,Z1274,Z1274⟩,⟨(R u112 Z2386 112),(R Z6860 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3355,Z7591,Z3355,Z3355⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4922 u76 76),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1496,Z6310,Z1496,Z1496⟩,⟨Z2669,Z7010,Z2669,Z2669⟩,⟨Z3616,(R Z7728 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5223 u26 26) u90 90),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u100 Z1848 100),(R Z6559 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2991 u26 26),Z7266,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5656,Z1065,Z1065⟩,⟨Z2229,(R Z6790 u116 116),Z2229,Z2229⟩,⟨Z3219,(R Z7502 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z318 15),(R Z4761 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,Z6062,Z1370,Z1370⟩,⟨(R u49 Z2521 49),(R Z6915 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3452,(R Z7620 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1546 86),(R Z6370 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u38 Z2756 38),Z7178,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3651,(R Z7763 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u86 Z902 86),Z5267,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u38 Z1931 38),Z6599,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3025 63),(R Z7309 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4468,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,(R Z5821 u103 103),Z1136,Z1136⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6810,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3253 127),(R Z7522 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4811 u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1402,(R Z6177 u88 88),Z1402,Z1402⟩,⟨Z2541,(R Z6955 u88 88),Z2541,Z2541⟩,⟨Z3500,Z7648,Z3500,Z3500⟩⟩,⟨⟨Z711,(R (R Z5035 u76 76) u103 103),Z711,Z711⟩,⟨Z1631,Z6434,Z1631,Z1631⟩,⟨Z2872,(R Z7207 u88 88),Z2872,Z2872⟩,⟨Z3697,(R Z7805 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z965,(R (R Z5424 u26 26) u90 90),Z965,Z965⟩,⟨Z2084,(R Z6694 u118 118),Z2084,Z2084⟩,⟨(R u44 Z3083 44),Z7354,(R u44 Z3083 44),(R u44 Z3083 44)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4048 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z986,(R (R Z5527 u26 26) u90 90),Z986,Z986⟩,⟨(R u44 Z2139 44),(R Z6729 u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3151 127),Z7422,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z194,Z4652,Z194,Z194⟩,⟨Z1200,(R Z5975 u88 88),Z1200,Z1200⟩,⟨(R u38 Z2357 38),(R Z6836 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3318,(R (R Z7561 u88 88) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4886 u72 72) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,Z6231,Z1465,Z1465⟩,⟨(R u49 Z2606 49),(R Z6990 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3572,Z7689,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5114 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1753 100),(R Z6526 u118 118),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2956 113),Z7237,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,(R (R (R Z5569 u26 26) u90 90) u120 120),Z1037,Z1037⟩,⟨Z2167,Z6769,Z2167,Z2167⟩,⟨Z3197,(R (R Z7486 u116 116) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z249,(R (R Z4734 u72 72) u76 76),Z249,Z249⟩,⟨(R Z1283 u90 90),(R Z6018 u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6872 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3375,Z7597,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4929 u76 76) u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,Z6326,Z1503,Z1503⟩,⟨(R Z2673 u36 36),Z7015,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3620,(R Z7732 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5229 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6567,Z1871,Z1871⟩,⟨Z3002,Z7271,Z3002,Z3002⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4372 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1110 86),Z5732,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6795 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3226,(R Z7508 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4773 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1377,Z6069,Z1377,Z1377⟩,⟨(R u113 Z2526 113),Z6926,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,Z7629,Z3462,Z3462⟩⟩,⟨⟨Z671,(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6391 u88 88) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u22 22),(R Z7188 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3666,(R Z7767 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z935,Z5293,Z935,Z935⟩,⟨(R u38 Z1941 38),(R Z6623 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3049 127),(R Z7316 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4512,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z5835 u103 103) u120 120),Z1154,Z1154⟩,⟨Z2318,(R Z6816 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3259 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z6190,Z1412,Z1412⟩,⟨(R u49 Z2545 49),Z6959,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,Z7656,Z3519,Z3519⟩⟩,⟨⟨(R Z718 u74 74),(R Z5045 u76 76),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1654 u88 88),Z6450,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2912,(R (R Z7213 u88 88) u118 118),Z2912,Z2912⟩,⟨Z3706,(R (R Z7815 u116 116) u118 118),Z3706,Z3706⟩⟩,⟨⟨Z970,Z5457,Z970,Z970⟩,⟨Z2107,(R (R Z6703 u116 116) u118 118),Z2107,Z2107⟩,⟨(R u44 Z3088 44),(R Z7368 u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R (R Z3976 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4076 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R (R (R Z5534 u26 26) u90 90) u103 103),Z990,Z990⟩,⟨(R u10 Z2145 10),Z6752,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u127 Z3162 127),(R Z7442 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4672,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1205 u22 22),Z5986,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2367,Z6842,Z2367,Z2367⟩,⟨Z3324,(R (R Z7565 u88 88) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z556 79),(R Z4892 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R Z6282 u116 116),Z1479,Z1479⟩,⟨(R u113 Z2633 113),(R Z6998 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,Z7696,Z3585,Z3585⟩⟩,⟨⟨Z758,(R (R Z5169 u103 103) u120 120),Z758,Z758⟩,⟨(R Z1787 u36 36),Z6538,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2966,Z7251,Z2966,Z2966⟩,Z3774⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4164,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1048 u22 22),(R (R (R Z5578 u26 26) u90 90) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2183 u108 108),(R Z6776 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3201,(R Z7491 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4740 u72 72) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,Z6026,Z1341,Z1341⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6882 u116 116),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3397,(R Z7603 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z630 15),(R Z4935 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6350 u88 88),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2719 49),(R Z7031 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,Z7744,Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5234 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6579,Z1897,Z1897⟩,⟨Z3012,(R Z7288 u118 118),Z3012,Z3012⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4400 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5737,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u44 Z2245 44),(R Z6800 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3232 63),(R Z7512 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z374,(R (R Z4781 u72 72) u120 120),Z374,Z374⟩,⟨Z1389,(R Z6090 u116 116),Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R Z6944 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7635,Z3467,Z3467⟩⟩,⟨⟨(R u10 Z683 10),(R Z4989 u76 76),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2815 63),Z7198,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3674,(R Z7774 u118 118),Z3674,Z3674⟩⟩,⟨⟨Z941,(R Z5300 u120 120),Z941,Z941⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6663 u116 116),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z3057 127),Z7322,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4534,Z141,Z141⟩,⟨(R Z1176 u88 88),(R Z5872 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,Z6820,Z2328,Z2328⟩,⟨(R u63 Z3266 63),(R Z7535 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z6199,Z1425,Z1425⟩,⟨(R u49 Z2549 49),Z6970,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R Z7664 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R Z722 u74 74),(R Z5056 u76 76),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1659,Z6459,Z1659,Z1659⟩,⟨(R u49 Z2921 49),Z7219,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3729,(R Z7838 u118 118),Z3729,Z3729⟩⟩,⟨⟨Z974,(R Z5491 u120 120),Z974,Z974⟩,⟨Z2113,(R Z6711 u118 118),Z2113,Z2113⟩,⟨Z3110,(R Z7393 u118 118),Z3110,Z3110⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4098 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1010,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1010,Z1010⟩,⟨(R u44 (R u10 Z2149 10) 44),Z6760,(R u44 (R u10 Z2149 10) 44),(R u44 (R u10 Z2149 10) 44)⟩,⟨(R u127 Z3166 127),(R Z7451 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4692,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1256 u26 26),Z5995,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u112 Z2377 112),Z6852,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z7577,Z3328,Z3328⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1490,(R Z6294 u88 88),Z1490,Z1490⟩,⟨(R Z2645 u116 116),Z7003,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3602,(R Z7710 u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5208 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1799 100),Z6554,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2987 u26 26),Z7256,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4184,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6780,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3210,(R (R Z7498 u88 88) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z300,(R (R Z4749 u72 72) u76 76),Z300,Z300⟩,⟨Z1362,Z6042,Z1362,Z1362⟩,⟨(R u49 Z2512 49),Z6907,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3417,(R Z7609 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),(R Z4960 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1534 86),(R Z6362 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2744 113),(R Z7036 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,Z7755,Z3644,Z3644⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5262,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6591 u116 116),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z3016 u90 90),(R Z7293 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4420 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,(R Z5751 u120 120),Z1129,Z1129⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6805 u88 88),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3248 127),(R Z7518 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4802 u72 72),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1394,Z6098,Z1394,Z1394⟩,⟨(R u113 Z2536 113),(R Z6949 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z7642,Z3493,Z3493⟩⟩,⟨⟨Z695,(R (R Z5009 u76 76) u120 120),Z695,Z695⟩,⟨Z1617,Z6414,Z1617,Z1617⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7203 u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3682,(R Z7792 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z951,(R (R Z5418 u26 26) u90 90),Z951,Z951⟩,⟨(R Z1999 u40 40),Z6671,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3068,(R Z7341 u118 118),Z3068,Z3068⟩,Z3879⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4550,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1181,Z5954,Z1181,Z1181⟩,⟨Z2340,(R Z6826 u116 116),Z2340,Z2340⟩,⟨(R u63 Z3273 63),(R Z7542 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4852 u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6211,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2576 113),Z6976,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3547,(R Z7676 u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5102 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6486 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2935,Z7226,Z2935,Z2935⟩,⟨Z3735,(R Z7842 u118 118),Z3735,Z3735⟩⟩,⟨⟨Z978,(R (R Z5510 u26 26) u90 90),Z978,Z978⟩,⟨Z2125,Z6719,Z2125,Z2125⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7401 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4008 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4038 u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z983,(R (R Z5521 u26 26) u90 90),Z983,Z983⟩,⟨Z2135,Z6725,Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z7413,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4640 u103 103) u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1191,Z5970,Z1191,Z1191⟩,⟨(R Z2347 u111 111),Z6831,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3297 127),(R (R Z7554 u88 88) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z512,(R (R (R Z4880 u72 72) u103 103) u120 120),Z512,Z512⟩,⟨Z1447,(R Z6226 u118 118),Z1447,Z1447⟩,⟨(R u49 Z2596 49),Z6982,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3559,(R (R Z7685 u116 116) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5110 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z6499,Z1712,Z1712⟩,⟨(R u113 Z2952 113),Z7234,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4120 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5564 u26 26) u90 90) u103 103),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u10 Z2154 10),(R Z6765 u88 88),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3194,(R Z7477 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z239 65),(R Z4726 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z6014,Z1277,Z1277⟩,⟨(R u112 Z2387 112),(R Z6861 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3357,Z7593,Z3357,Z3357⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1497,Z6311,Z1497,Z1497⟩,⟨(R Z2670 u36 36),Z7012,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3617,Z7729,Z3617,Z3617⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5224 u26 26) u90 90),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6562 u118 118),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2992,Z7268,Z2992,Z2992⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4340 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,Z5658,Z1075,Z1075⟩,⟨Z2230,(R Z6791 u118 118),Z2230,Z2230⟩,⟨Z3222,(R Z7503 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4765 u72 72) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,Z6063,Z1371,Z1371⟩,⟨(R u49 Z2522 49),(R Z6918 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3456,Z7622,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4971 u26 26) u76 76) u90 90) u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1549 u90 90),(R Z6378 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u38 Z2761 38),Z7180,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3661,(R Z7764 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u86 Z903 86),(R Z5285 u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u38 Z1932 38),(R Z6618 u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3036 63),(R Z7310 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R Z5822 u103 103),Z1141,Z1141⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6812,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3254 127),(R Z7523 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1403,(R Z6178 u88 88),Z1403,Z1403⟩,⟨(R u49 Z2542 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R Z7649 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z712,(R Z5040 u76 76),Z712,Z712⟩,⟨Z1644,(R Z6438 u116 116),Z1644,Z1644⟩,⟨(R Z2880 u40 40),(R Z7209 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3699,(R Z7806 u118 118),Z3699,Z3699⟩⟩,⟨⟨Z966,(R (R (R Z5428 u26 26) u90 90) u120 120),Z966,Z966⟩,⟨Z2096,(R Z6695 u118 118),Z2096,Z2096⟩,⟨(R u44 Z3085 44),(R Z7359 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z987,(R (R (R Z5529 u26 26) u90 90) u120 120),Z987,Z987⟩,⟨(R u44 (R u10 Z2140 10) 44),Z6748,(R u44 (R u10 Z2140 10) 44),(R u44 (R u10 Z2140 10) 44)⟩,⟨(R u127 Z3152 127),Z7424,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4656,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,Z5978,Z1201,Z1201⟩,⟨Z2358,(R Z6837 u118 118),Z2358,Z2358⟩,⟨Z3319,(R (R Z7562 u88 88) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z550 79),(R Z4887 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z6238 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2609 49),Z6992,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3575,Z7693,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),Z5131,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),Z6530,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7245 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4148,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),(R (R Z5571 u26 26) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2168,Z6771,Z2168,Z2168⟩,⟨Z3198,(R Z7488 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4736 u72 72) u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1285 u90 90),(R Z6019 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6878 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3376,Z7599,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z620 15),(R Z4930 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,(R Z6338 u116 116),Z1504,Z1504⟩,⟨Z2700,Z7023,Z2700,Z2700⟩,⟨Z3632,Z7733,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5230 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),Z6570,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3003,(R Z7280 u116 116),Z3003,Z3003⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4376 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1119 86),Z5733,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6796 u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3227 u118 118),(R (R Z7509 u88 88) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z359,(R Z4777 u72 72),Z359,Z359⟩,⟨Z1381,Z6070,Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R Z6929 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R Z7631 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6393 u88 88) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,Z7193,Z2806,Z2806⟩,⟨Z3668,(R Z7768 u118 118),Z3668,Z3668⟩⟩,⟨⟨Z938,(R Z5295 u120 120),Z938,Z938⟩,⟨(R u38 Z1942 38),Z6627,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3050 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4524 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z5837 u103 103),Z1167,Z1167⟩,⟨Z2319,Z6817,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z7530 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z6194,Z1413,Z1413⟩,⟨(R u49 Z2546 49),Z6962,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R Z7658 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R Z719 u74 74),(R Z5050 u76 76),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1655,Z6454,Z1655,Z1655⟩,⟨(R u49 Z2914 49),(R Z7214 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3724,(R Z7816 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z971,Z5458,Z971,Z971⟩,⟨Z2108,(R Z6706 u116 116),Z2108,Z2108⟩,⟨(R u44 Z3091 44),(R Z7374 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z3979 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R Z5535 u26 26) u90 90),Z998,Z998⟩,⟨(R u10 Z2146 10),Z6753,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u127 Z3163 127),Z7444,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4676,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1208 u22 22),Z5990,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u38 Z2368 38),Z6844,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3325,(R (R Z7566 u88 88) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4901 u72 72) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,(R Z6283 u116 116),Z1481,Z1481⟩,⟨(R u113 Z2634 113),(R Z6999 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7702 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z759 15),(R Z5171 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),Z6539,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2968,Z7253,Z2968,Z2968⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4168,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1051 86),(R (R Z5579 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6777 u118 118),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3202,(R Z7492 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4744 u72 72) u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1343,Z6027,Z1343,Z1343⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6883 u118 118),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3399,Z7604,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z632 15),(R Z4936 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6354 u88 88),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2738 113),(R Z7032 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7745 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5236,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,Z6587,Z1917,Z1917⟩,⟨(R Z3013 u90 90),(R (R Z7290 u116 116) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4404 u26 26) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5740 u120 120),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u44 Z2246 44),(R Z6802 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3238 63),(R Z7513 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4782 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1390,(R Z6091 u116 116),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R Z6946 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7639,Z3488,Z3488⟩⟩,⟨⟨(R u10 Z688 10),(R Z4996 u76 76),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6402,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2826 63),(R Z7200 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3675,Z7783,Z3675,Z3675⟩⟩,⟨⟨Z948,(R Z5304 u120 120),Z948,Z948⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6666 u118 118),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z3061 127),Z7331,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3875⟩⟩,⟨⟨⟨Z146,Z4536,Z146,Z146⟩,⟨(R Z1177 u88 88),Z5887,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2329,Z6821,Z2329,Z2329⟩,⟨(R u63 Z3268 63),(R (R Z7536 u88 88) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4824 u26 26) u72 72) u90 90),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1427,Z6202,Z1427,Z1427⟩,⟨(R u49 Z2550 49),Z6972,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R Z7665 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z5059 u26 26) u90 90),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6470,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2927 49),Z7221,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3730,Z7839,Z3730,Z3730⟩⟩,⟨⟨Z975,(R Z5496 u120 120),Z975,Z975⟩,⟨Z2116,Z6714,Z2116,Z2116⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7395 u116 116) u118 118),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4100 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1017 u88 88),(R (R Z5540 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2150 44),(R Z6761 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3175,(R Z7458 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z227 65),(R Z4698 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1259 u26 26),Z5998,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 Z2378 112),(R Z6853 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3351,Z7587,Z3351,Z3351⟩⟩,⟨⟨(R u10 Z576 10),(R Z4910 u76 76),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1492,Z6298,Z1492,Z1492⟩,⟨Z2656,Z7005,Z2656,Z2656⟩,⟨Z3613,(R Z7720 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z764 15),Z5211,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1800 100),Z6555,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2988 u26 26),Z7257,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R (R Z5586 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2189,Z6781,Z2189,Z2189⟩,⟨Z3213,(R (R Z7499 u88 88) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4750 u72 72) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z6046 u88 88),Z1364,Z1364⟩,⟨(R u49 Z2514 49),Z6909,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z7610 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4963 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1535 86),(R Z6363 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2745 113),(R Z7174 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R Z7756 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z887 u22 22),Z5263,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1922 u102 102),(R Z6594 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z3017 u90 90),Z7297,(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4444,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1130,Z5752,Z1130,Z1130⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6807,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3249 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4806 u72 72),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1399,Z6099,Z1399,Z1399⟩,⟨(R u113 Z2537 113),(R Z6950 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z7643,Z3495,Z3495⟩⟩,⟨⟨Z705,(R Z5010 u76 76),Z705,Z705⟩,⟨Z1627,Z6415,Z1627,Z1627⟩,⟨Z2860,(R Z7204 u88 88),Z2860,Z2860⟩,⟨Z3684,(R (R Z7794 u116 116) u118 118),Z3684,Z3684⟩⟩,⟨⟨Z952,(R (R Z5419 u26 26) u90 90),Z952,Z952⟩,⟨(R Z2001 u40 40),(R Z6689 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,(R Z7350 u116 116),Z3071,Z3071⟩,Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4552,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1187,Z5955,Z1187,Z1187⟩,⟨(R Z2342 u111 111),(R Z6827 u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3291 127),(R (R Z7543 u88 88) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u10 Z482 10) u26 26),(R Z4853 u72 72),(R (R u10 Z482 10) u26 26),(R (R u10 Z482 10) u26 26)⟩,⟨(R Z1442 u90 90),Z6218,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2577 113),Z6978,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3551,Z7677,Z3551,Z3551⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5103 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6490,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2940 113),Z7227,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3738,(R (R Z7849 u116 116) u118 118),Z3738,Z3738⟩⟩,⟨⟨Z979,(R (R Z5514 u26 26) u90 90),Z979,Z979⟩,⟨Z2130,Z6720,Z2130,Z2130⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7402 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4040 u72 72) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,(R (R (R Z5524 u26 26) u90 90) u103 103),Z984,Z984⟩,⟨Z2136,Z6727,Z2136,Z2136⟩,⟨(R u63 Z3137 63),Z7415,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4646 u103 103),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1192,Z5971,Z1192,Z1192⟩,⟨Z2348,Z6833,Z2348,Z2348⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7555 u88 88) u118 118),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4882 u72 72) u103 103),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z6227 u118 118),Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z6984,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7686 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z6510,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2953 113),(R Z7235 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4124,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R (R Z5565 u26 26) u90 90) u103 103),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u10 Z2155 10),Z6767,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3195,(R Z7483 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z244,Z4732,Z244,Z244⟩,⟨Z1280,Z6015,Z1280,Z1280⟩,⟨(R u112 Z2390 112),Z6870,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3359,(R Z7594 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z585 44),(R Z4924 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,Z6314,Z1499,Z1499⟩,⟨(R Z2671 u36 36),(R Z7013 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3618,(R (R Z7730 u116 116) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5227 u26 26) u90 90) u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6563 u118 118),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2994,(R Z7269 u116 116),Z2994,Z2994⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1107 86),Z5691,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2235,(R Z6793 u88 88),Z2235,Z2235⟩,⟨(R Z3224 u118 118),(R Z7504 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4769 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z6066,Z1375,Z1375⟩,⟨(R u49 Z2524 49),Z6920,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7627 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,(R Z6386 u88 88),Z1553,Z1553⟩,⟨(R u38 Z2767 38),(R Z7185 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3663,Z7765,Z3663,Z3663⟩⟩,⟨⟨(R Z914 u90 90),(R Z5287 u103 103),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1933 38),(R Z6619 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3037 63),(R Z7311 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,(R (R Z5829 u103 103) u120 120),Z1142,Z1142⟩,⟨Z2295,Z6814,Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R Z7527 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1404,Z6182,Z1404,Z1404⟩,⟨(R u49 Z2543 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,(R Z7650 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z713,(R Z5041 u76 76),Z713,Z713⟩,⟨Z1645,(R Z6442 u118 118),Z1645,Z1645⟩,⟨(R Z2883 u40 40),(R Z7211 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3703,(R Z7812 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z967,(R (R Z5429 u26 26) u90 90),Z967,Z967⟩,⟨Z2104,Z6699,Z2104,Z2104⟩,⟨Z3086,(R Z7360 u118 118),Z3086,Z3086⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,(R (R Z5530 u26 26) u90 90),Z988,Z988⟩,⟨(R u10 Z2143 10),(R Z6750 u88 88),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R u127 Z3153 127),Z7426,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4664 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1202,Z5982,Z1202,Z1202⟩,⟨(R u38 Z2365 38),Z6838,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3320,(R Z7563 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z551 79),(R Z4888 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z6255,Z1471,Z1471⟩,⟨(R u49 Z2610 49),Z6993,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,(R Z7694 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z752 79),Z5141,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z6534,Z1765,Z1765⟩,⟨Z2961,Z7248,Z2961,Z2961⟩,Z3771⟩⟩,⟨⟨⟨Z35,(R Z4158 u103 103),Z35,Z35⟩,⟨(R Z1045 u22 22),(R (R (R Z5574 u26 26) u90 90) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2170,Z6773,Z2170,Z2170⟩,⟨Z3199,(R Z7489 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u38 Z256 38),(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1286 u90 90),(R Z6022 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6879 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z7601,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z621 15),(R Z4932 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z6342 u118 118),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R Z7024 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R Z7738 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1874 38),Z6571,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3005,(R Z7281 u118 118),Z3005,Z3005⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4392 u26 26) u90 90) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5735 u120 120),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6797 u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3228 u118 118),(R (R Z7510 u88 88) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z365,(R Z4778 u72 72),Z365,Z365⟩,⟨Z1382,Z6079,Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R Z6930 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3464,(R Z7632 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z681,(R (R (R Z4978 u26 26) u76 76) u90 90),Z681,Z681⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6394 u88 88) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2811 63),Z7194,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3670,Z7772,Z3670,Z3670⟩⟩,⟨⟨Z939,Z5296,Z939,Z939⟩,⟨(R u38 Z1943 38),Z6659,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3051 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,Z5842,Z1168,Z1168⟩,⟨Z2326,Z6818,Z2326,Z2326⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7531 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,Z6195,Z1414,Z1414⟩,⟨(R u49 Z2547 49),Z6965,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3522,Z7659,Z3522,Z3522⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z5054 u76 76) u120 120),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1656 u88 88),Z6455,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2917 49),Z7217,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3725,(R Z7817 u118 118),Z3725,Z3725⟩⟩,⟨⟨Z972,(R Z5461 u120 120),Z972,Z972⟩,⟨Z2110,(R Z6707 u116 116),Z2110,Z2110⟩,⟨Z3093,(R Z7386 u118 118),Z3093,Z3093⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4092 u76 76) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R (R Z5536 u26 26) u90 90),Z999,Z999⟩,⟨(R u44 Z2147 44),Z6754,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3164 127),Z7445,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4684 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5991,Z1235,Z1235⟩,⟨(R Z2371 u48 48),(R Z6845 u116 116),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3326,Z7568,Z3326,Z3326⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4902 u72 72) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1482,(R Z6286 u118 118),Z1482,Z1482⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,Z7708,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),Z5176,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z6546,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2977,(R Z7254 u116 116),Z2977,Z2977⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4172,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1052 86),(R (R Z5580 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6778,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3203,(R Z7495 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4745 u72 72) u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1355,Z6034,Z1355,Z1355⟩,⟨(R u49 Z2509 49),Z6901,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,Z7606,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6358 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2739 113),(R (R Z7034 u116 116) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R Z7746 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z864,Z5245,Z864,Z864⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z6589 u116 116),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R Z3014 u90 90),(R Z7291 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4409 u26 26) u90 90) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5741,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u44 Z2252 44),(R (R Z6803 u88 88) u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3241 63),(R Z7514 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4783 u72 72),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1392,(R Z6094 u118 118),Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R Z6947 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R Z7640 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u10 Z689 10),(R Z5000 u76 76),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6410,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2847 127),Z7201,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3677,(R Z7784 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z949,(R Z5310 u120 120),Z949,Z949⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6667 u118 118),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z3062 127),Z7333,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3877⟩⟩,⟨⟨⟨Z158,(R Z4542 u120 120),Z158,Z158⟩,⟨(R Z1179 u88 88),(R Z5899 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2330,Z6823,Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u10 Z472 10),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1429,Z6203,Z1429,Z1429⟩,⟨(R u49 Z2551 49),Z6973,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,Z7666,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),Z5066,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6482 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2930 49),Z7223,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3732,(R (R Z7840 u116 116) u118 118),Z3732,Z3732⟩⟩,⟨⟨Z976,(R Z5506 u120 120),Z976,Z976⟩,⟨Z2119,Z6715,Z2119,Z2119⟩,⟨(R Z3119 u116 116),(R Z7396 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5541 u26 26) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u44 (R u10 Z2151 10) 44),(R Z6762 u118 118),(R u44 (R u10 Z2151 10) 44),(R u44 (R u10 Z2151 10) 44)⟩,⟨Z3177,(R Z7465 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z233 65),(R Z4700 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),Z5999,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2380,(R Z6854 u118 118),Z2380,Z2380⟩,⟨Z3352,Z7588,Z3352,Z3352⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4915 u76 76),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1494,Z6302,Z1494,Z1494⟩,⟨Z2665,(R Z7006 u116 116),Z2665,Z2665⟩,⟨Z3614,(R Z7721 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z766 15),(R Z5219 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1817 u103 103),(R Z6557 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2989 u26 26),(R Z7262 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3800⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4314 u26 26) u90 90),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u86 Z1059 86),Z5606,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2191 44),Z6782,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3215,(R Z7500 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,Z6050,Z1366,Z1366⟩,⟨(R u49 Z2515 49),Z6911,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z7611,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1540 86),(R Z6366 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2750 u118 118),Z7176,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3647,(R Z7757 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R Z888 u26 26),(R Z5265 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1929 38),(R Z6595 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3018,(R Z7305 u118 118),Z3018,Z3018⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4460 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,(R Z5817 u103 103),Z1132,Z1132⟩,⟨(R (R u44 Z2265 44) u48 48),Z6808,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u127 Z3250 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R Z4807 u72 72),Z406,Z406⟩,⟨Z1400,Z6171,Z1400,Z1400⟩,⟨(R u113 Z2538 113),(R Z6951 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,Z7644,Z3496,Z3496⟩⟩,⟨⟨Z706,(R Z5011 u76 76),Z706,Z706⟩,⟨Z1629,Z6418,Z1629,Z1629⟩,⟨Z2863,(R Z7205 u88 88),Z2863,Z2863⟩,⟨Z3686,(R Z7795 u116 116),Z3686,Z3686⟩⟩,⟨⟨Z961,(R (R Z5420 u26 26) u90 90),Z961,Z961⟩,⟨(R Z2002 u40 40),(R Z6690 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u44 Z3074 44),(R Z7351 u118 118),(R u44 Z3074 44),(R u44 Z3074 44)⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4624 u103 103),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1188,Z5962,Z1188,Z1188⟩,⟨(R Z2343 u111 111),Z6828,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7544 u88 88) u118 118),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R (R u10 Z483 10) u26 26),(R (R Z4856 u72 72) u120 120),(R (R u10 Z483 10) u26 26),(R (R u10 Z483 10) u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6219,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6979 u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3553,(R Z7682 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5104 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2943 113),Z7228,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,(R Z7850 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z980,(R (R (R Z5518 u26 26) u90 90) u120 120),Z980,Z980⟩,⟨Z2131,Z6721,Z2131,Z2131⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7408 u88 88) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4024 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R (R Z5525 u26 26) u90 90),Z985,Z985⟩,⟨(R u44 Z2138 44),(R Z6728 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3140 63),(R Z7421 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4648 u103 103),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1199,(R Z5974 u88 88),Z1199,Z1199⟩,⟨(R u38 Z2356 38),Z6835,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3317,(R Z7556 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),(R Z4883 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,Z6230,Z1464,Z1464⟩,⟨(R u49 Z2598 49),(R Z6989 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R Z7687 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5113 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1752 100),(R Z6522 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2955 113),(R Z7236 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5567 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u10 Z2156 10),Z6768,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3196,(R Z7484 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z247,(R (R Z4733 u72 72) u76 76),Z247,Z247⟩,⟨(R Z1282 u90 90),(R Z6017 u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2399 u102 102),(R Z6871 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3373,Z7596,Z3373,Z3373⟩⟩,⟨⟨Z618,(R Z4926 u76 76),Z618,Z618⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨(R Z2672 u36 36),(R Z7014 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3619,(R Z7731 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5228 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6566,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2997,(R Z7270 u118 118),Z2997,Z2997⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1108 86),Z5692,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6794 u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3225 u118 118),(R Z7506 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,Z6067,Z1376,Z1376⟩,⟨(R u113 Z2525 113),Z6923,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R Z7628 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z669,(R (R (R Z4974 u26 26) u76 76) u90 90),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6390 u88 88) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2770 38),(R Z7186 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3665,(R (R Z7766 u116 116) u118 118),Z3665,Z3665⟩⟩,⟨⟨Z917,(R Z5291 u103 103),Z917,Z917⟩,⟨(R u38 Z1934 38),(R Z6622 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3045 127),(R Z7314 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4502 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1153,(R Z5831 u103 103),Z1153,Z1153⟩,⟨Z2317,(R Z6815 u116 116),Z2317,Z2317⟩,⟨(R u127 Z3257 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,Z6186,Z1411,Z1411⟩,⟨(R u49 Z2544 49),(R Z6958 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,Z7651,Z3517,Z3517⟩⟩,⟨⟨Z717,(R (R Z5044 u76 76) u120 120),Z717,Z717⟩,⟨(R Z1653 u88 88),Z6446,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2884 u40 40),(R (R Z7212 u88 88) u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3704,(R Z7813 u118 118),Z3704,Z3704⟩⟩,⟨⟨Z969,(R (R Z5430 u26 26) u90 90),Z969,Z969⟩,⟨Z2105,(R (R Z6702 u116 116) u118 118),Z2105,Z2105⟩,⟨(R u44 Z3087 44),Z7366,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4072 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z5531 u26 26) u90 90),Z989,Z989⟩,⟨Z2144,Z6751,Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R Z7432 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4668,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1204 u22 22),Z5983,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u38 Z2366 38),Z6840,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3322,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4891 u72 72) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z6259,Z1478,Z1478⟩,⟨(R u113 Z2632 113),Z6997,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,(R Z7695 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5167 u103 103),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1786 u36 36),Z6535,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2965,Z7249,Z2965,Z2965⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R (R Z5576 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2179,Z6775,Z2179,Z2179⟩,⟨Z3200,(R Z7490 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4738 u72 72) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1287,(R Z6023 u118 118),Z1287,Z1287⟩,⟨(R u112 (R u104 Z2494 104) 112),(R (R Z6881 u116 116) u118 118),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3395,(R Z7602 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4934 u76 76) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z6346,Z1516,Z1516⟩,⟨(R u49 Z2707 49),(R Z7025 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z7742,Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5233 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1875 38),Z6578,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z3008,(R Z7287 u116 116),Z3008,Z3008⟩,Z3830⟩⟩,⟨⟨⟨Z88,(R (R Z4396 u26 26) u90 90),Z88,Z88⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5736,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R Z2241 u111 111),(R Z6798 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3229 u118 118),(R Z7511 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z370,(R Z4779 u72 72),Z370,Z370⟩,⟨Z1388,Z6087,Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z6937,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z7633,Z3465,Z3465⟩⟩,⟨⟨(R u10 Z682 10),(R Z4980 u76 76),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2814 63),Z7196,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3672,(R Z7773 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z940,Z5298,Z940,Z940⟩,⟨(R u38 Z1944 38),(R Z6662 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3056 127),(R Z7319 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3873⟩⟩,⟨⟨⟨Z139,Z4532,Z139,Z139⟩,⟨Z1174,(R Z5860 u120 120),Z1174,Z1174⟩,⟨Z2327,Z6819,Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R Z7533 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1415 u26 26),Z6198,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2548 49),(R Z6968 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,Z7663,Z3524,Z3524⟩⟩,⟨⟨Z721,(R (R Z5055 u76 76) u120 120),Z721,Z721⟩,⟨(R Z1657 u88 88),Z6458,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2920 49),Z7218,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3726,(R Z7837 u116 116),Z3726,Z3726⟩⟩,⟨⟨Z973,Z5462,Z973,Z973⟩,⟨Z2112,(R Z6710 u118 118),Z2112,Z2112⟩,⟨Z3101,(R Z7392 u116 116),Z3101,Z3101⟩,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4096 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R (R Z5537 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u44 Z2148 44),Z6756,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3165 127),(R Z7450 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1248,Z5994,Z1248,Z1248⟩,⟨(R u112 Z2375 112),(R Z6846 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3327,(R Z7576 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u10 Z567 10),(R Z4903 u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1483,Z6291,Z1483,Z1483⟩,⟨(R u113 Z2636 113),Z7001,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3598,(R Z7709 u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z761 15),Z5177,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,Z6547,Z1791,Z1791⟩,⟨Z2986,(R Z7255 u118 118),Z2986,Z2986⟩,Z3795⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4180 u120 120),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u86 Z1053 86),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6779 u88 88),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3209,(R Z7497 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4748 u72 72) u76 76) u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1356,Z6035,Z1356,Z1356⟩,⟨(R u49 Z2511 49),(R Z6903 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,Z7608,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z645 79),(R Z4955 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1528 86),(R Z6361 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2743 113),(R Z7035 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,Z7747,Z3642,Z3642⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5261,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6590 u116 116),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z3015 u90 90),(R Z7292 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4419 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5750 u120 120),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u44 Z2258 44),(R (R Z6804 u88 88) u118 118),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3247 63),(R Z7516 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z377 u40 40),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1393,(R Z6095 u118 118),Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z6948 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,(R Z7641 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u10 Z690 10),(R Z5006 u76 76),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1606,Z6411,Z1606,Z1606⟩,⟨(R u127 Z2850 127),(R Z7202 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,(R Z7791 u116 116),Z3680,Z3680⟩⟩,⟨⟨Z950,(R Z5311 u120 120),Z950,Z950⟩,⟨Z1989,Z6670,Z1989,Z1989⟩,⟨(R u127 Z3063 127),(R Z7340 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3878⟩⟩,⟨⟨⟨Z162,(R Z4544 u120 120),Z162,Z162⟩,⟨(R Z1180 u88 88),Z5915,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2331,Z6825,Z2331,Z2331⟩,⟨(R u63 Z3271 63),(R Z7538 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u10 Z480 10) u26 26),(R Z4842 u72 72),(R (R u10 Z480 10) u26 26),(R (R u10 Z480 10) u26 26)⟩,⟨Z1438,Z6210,Z1438,Z1438⟩,⟨(R u113 Z2575 113),Z6974,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3546,Z7674,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5088 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6483 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),(R Z7224 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,(R Z7841 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z977,(R (R Z5509 u26 26) u90 90),Z977,Z977⟩,⟨Z2121,(R Z6717 u88 88),Z2121,Z2121⟩,⟨(R Z3120 u108 108),(R Z7397 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4112 u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R (R Z5559 u26 26) u90 90) u103 103),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u44 (R u10 Z2152 10) 44),Z6763,(R u44 (R u10 Z2152 10) 44),(R u44 (R u10 Z2152 10) 44)⟩,⟨Z3182,Z7467,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z237 65),Z4708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,Z6006,Z1273,Z1273⟩,⟨Z2381,Z6859,Z2381,Z2381⟩,⟨Z3353,Z7589,Z3353,Z3353⟩⟩,⟨⟨(R u10 Z579 10),(R Z4919 u76 76),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1495,Z6306,Z1495,Z1495⟩,⟨(R Z2668 u36 36),(R Z7007 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3615,(R Z7727 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5222 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6558 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2990 u26 26),(R Z7263 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3810⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4320,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1063,(R (R Z5629 u103 103) u120 120),Z1063,Z1063⟩,⟨Z2215,Z6785,Z2215,Z2215⟩,⟨Z3216,(R Z7501 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z315 15),(R Z4757 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1369,Z6054,Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R Z6914 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7619,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1541 86),(R Z6367 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2755,Z7177,Z2755,Z2755⟩,⟨Z3649,Z7758,Z3649,Z3649⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5266,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1930 38),Z6598,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3024 63),(R Z7308 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R Z5818 u103 103),Z1135,Z1135⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6809,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3252 127),(R Z7521 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4810 u72 72) u120 120),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1401,Z6174,Z1401,Z1401⟩,⟨(R u113 Z2540 113),(R Z6953 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z7646,Z3498,Z3498⟩⟩,⟨⟨Z707,(R (R Z5029 u76 76) u103 103),Z707,Z707⟩,⟨Z1630,Z6426,Z1630,Z1630⟩,⟨Z2870,(R Z7206 u88 88),Z2870,Z2870⟩,⟨Z3688,Z7804,Z3688,Z3688⟩⟩,⟨⟨Z964,(R (R (R Z5423 u26 26) u90 90) u103 103),Z964,Z964⟩,⟨Z2083,(R Z6691 u116 116),Z2083,Z2083⟩,⟨(R u44 Z3079 44),Z7353,(R u44 Z3079 44),(R u44 Z3079 44)⟩,Z3882⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4628 u103 103),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1189,Z5963,Z1189,Z1189⟩,⟨(R Z2344 u111 111),Z6829,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3294 127),(R Z7545 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R u10 Z484 10) u26 26),(R Z4857 u72 72),(R (R u10 Z484 10) u26 26),(R (R u10 Z484 10) u26 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6222 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2594,(R Z6980 u118 118),Z2594,Z2594⟩,⟨Z3555,(R Z7683 u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5107 u26 26) u90 90) u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6495,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2946 113),Z7229,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3741,(R Z7851 u118 118),Z3741,Z3741⟩⟩,⟨⟨Z981,(R (R Z5519 u26 26) u90 90),Z981,Z981⟩,⟨Z2133,Z6722,Z2133,Z2133⟩,⟨Z3124,(R (R Z7409 u88 88) u118 118),Z3124,Z3124⟩,(R Z4028 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27223 ok27223)
