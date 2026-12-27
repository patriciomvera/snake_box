import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s23859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214866579514) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 981880382318706734) (lf 57727112241161) (lf 57727112241161)) (node (lf 1966286) (lf 1044956066809110620) (lf 1966286) (lf 1966286)) (node (lf 17249018101) (lf 8117450199120411656248) (lf 17249018101) (lf 17249018101))) (node (node (lf 11476770955) (lf 819750793317302288) (lf 11476770955) (lf 11476770955)) (node (lf 7583686697) (lf 1080980466318344264) (lf 7583686697) (lf 7583686697)) (node (lf 2040033) (lf 7748515291257270468616) (lf 2040033) (lf 2040033)) (lf 17248952545)) (node (node (lf 117108525670533) (lf 774704902915325980) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 945832893937762316) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 8117513225325939146764) (lf 1990887) (lf 1990887)) (lf 3162439)) (node (node (lf 8117288054694580748428) (lf 1080956277062467624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1098971775352168490) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 828760191729549348) (lf 16175194343) (lf 16175194343)) (lf 107212852920336))) (node (node (node (lf 1597587) (lf 117660831105096) (lf 1597587) (lf 1597587)) (node (lf 127555698237606) (lf 1080963973643763766) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206032956583854226) (lf 6272559592575707807752) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315707) (lf 9002893916859104002108) (lf 16846315707) (lf 16846315707))) (node (node (lf 81000834017453136398098442) (lf 102259413696528) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 1117015860944044108) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 8117234002149041668108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293453)) (node (node (lf 12416376969) (lf 1080949679992602652) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 882786897200971796) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 6936741465019331723284) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 1564827) (lf 8855256905078282829868) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 891817741928415288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2105585) (lf 990895278289027108) (lf 2105585) (lf 2105585)) (lf 131954482479120))) (node (node (node (lf 13221601413) (lf 1080981571400237142) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1080966172667117626) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 882780298319003656) (lf 14295916693) (lf 14295916693)) (node (lf 1153058959936684220) (lf 9002956971651933814852) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 11745222791) (lf 131948912115728) (lf 11745222791) (lf 11745222791)) (node (lf 3422855189) (lf 105012487553032) (lf 3422855189) (lf 3422855189)) (node (lf 105180088500219139439820828) (lf 8560036924712169029644) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3211559)) (node (node (lf 6107144219) (lf 774711499179786280) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 101161445556260) (lf 1548349) (lf 1548349)) (node (lf 66527500509225) (lf 9002839851673342902292) (lf 66527500509225) (lf 66527500509225)) (lf 3342685)) (node (node (lf 319523) (lf 1080958476085690412) (lf 319523) (lf 319523)) (node (lf 1477237857281687560) (lf 1044940129527726140) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8121131093) (lf 9002812839971183280166) (lf 8121131093) (lf 8121131093)) (lf 1008913529384468508))) (node (node (node (lf 1122313) (lf 92363272028176) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 1117009263874179136) (lf 12684992653) (lf 12684992653)) (node (lf 14430134471) (lf 7231925392399170682888) (lf 14430134471) (lf 14430134471)) (lf 2023663)) (node (node (lf 14161191059) (lf 6420223628153316507676) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 860268902083624972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 7231970430594467725324) (lf 1827031) (lf 1827031)) (lf 3359035)) (node (node (lf 51131384569869) (lf 819747496258879528) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 134148203995172) (lf 1564735) (lf 1564735)) (node (lf 1925323) (lf 7748542319452104507412) (lf 1925323) (lf 1925323)) (lf 3441009)) (node (node (lf 127005875364007) (lf 9150539918246993887276) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 1044943972181205062) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781943) (lf 7305793456577180106802) (lf 16577781943) (lf 16577781943)) (lf 1116999921515298860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125435793466) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 95662612480046) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 17249018089) (lf 8560181064089500958776) (lf 17249018089) (lf 17249018089))) (node (node (lf 11476885643) (lf 95662612267024) (lf 11476885643) (lf 11476885643)) (node (lf 4362444841) (lf 1080987063388209224) (lf 4362444841) (lf 4362444841)) (node (lf 104576584825608357357961242) (lf 9002902895471056437256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260675)) (node (node (lf 1237139) (lf 8043555121041219354652) (lf 1237139) (lf 1237139)) (node (lf 35737953558569) (lf 1098983321835044876) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925315) (lf 801722100888141844) (lf 1925315) (lf 1925315)) (lf 3342663)) (node (node (lf 8117414157133615890572) (lf 9150539916047970631720) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 882803389875388466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943791) (lf 1044932977064558628) (lf 16040943791) (lf 16040943791)) (lf 107214061027344))) (node (node (node (lf 2483101701) (lf 116561319460940) (lf 2483101701) (lf 2483101701)) (node (lf 127555698237576) (lf 1116992771199664182) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045651) (lf 7231790284410349322248) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056437) (lf 8560280145480326545468) (lf 2056437) (lf 2056437))) (node (node (lf 95118293049477) (lf 5100797968) (lf 95118293049477) (lf 95118293049477)) (node (lf 837769598262853778) (lf 8265105228598277226574) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810525) (lf 765688905285795852) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 12416458901) (lf 954848888547278876) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124557991190806554) (lf 909808494965243924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638257863) (lf 7231925398996240449556) (lf 15638257863) (lf 15638257863)) (lf 3227987)) (node (node (lf 1564815) (lf 8855274919476792344620) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 990896933730746424) (lf 127008023109831) (lf 127008023109831)) (node (lf 7718199347) (lf 909834881834975268) (lf 7718199347) (lf 7718199347)) (lf 878296495806578716))) (node (node (node (lf 4764803079) (lf 756690501989793808) (lf 4764803079) (lf 4764803079)) (node (lf 3020251173) (lf 116553870278720) (lf 3020251173) (lf 3020251173)) (node (lf 14832804037) (lf 990866690986508296) (lf 14832804037) (lf 14832804037)) (node (lf 1007735) (lf 8117477228414757322822) (lf 1007735) (lf 1007735))) (node (node (lf 1140973581) (lf 117653516156944) (lf 1140973581) (lf 1140973581)) (node (lf 4094107669) (lf 860288693024784392) (lf 4094107669) (lf 4094107669)) (node (lf 121510733455517) (lf 8560054939110678544396) (lf 121510733455517) (lf 121510733455517)) (lf 3162411)) (node (node (lf 12550643867) (lf 7822194198753371848744) (lf 12550643867) (lf 12550643867)) (node (lf 4094124077) (lf 107758515421220) (lf 4094124077) (lf 4094124077)) (node (lf 136905372803303) (lf 7748479269057321205780) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 1466531) (lf 963864884029259820) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 909834883244310596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355885498580) (lf 7305757423382114566186) (lf 136355885498580) (lf 136355885498580)) (lf 878304193461829676))) (node (node (node (lf 9740205152082650513412) (lf 1008898681950502928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 1080987063388209216) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430036119) (lf 6936804508817045258248) (lf 14430036119) (lf 14430036119)) (lf 1827007)) (node (node (lf 14161240211) (lf 756690504137375772) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 747674510333100044) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695200) (lf 7305793435686459179020) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3350935)) (node (node (lf 86322065875085) (lf 8855274917277769089064) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 990883183862710310) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 9002956945263654748180) (lf 16846250155) (lf 16846250155)) (lf 3424633)) (node (node (lf 8486322021408760414342) (lf 9150666019036560490540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322848423038629232654) (lf 990902981514461258) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66528306077753) (lf 9002902918560800620594) (lf 66528306077753) (lf 66528306077753)) (lf 107214061240366)))) (node (node (node (node (lf 1335429) (lf 116561319460928) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 8043735274921919152174) (lf 7046897705) (lf 7046897705)) (node (lf 102158438002440724053245970) (lf 6789032397843495747592) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9445854497302812360888) (lf 9002956965054864048184) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944059559947) (lf 1080959575597105168) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583834157) (lf 1080977167783411788) (lf 7583834157) (lf 7583834157)) (node (lf 121510733439131) (lf 9002956938666584981512) (lf 121510733439131) (lf 121510733439131)) (lf 3326211)) (node (node (lf 12282159251) (lf 783712101364776988) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 860278798225293332) (lf 8120705081) (lf 8120705081)) (node (lf 7852597349) (lf 891794094777729044) (lf 7852597349) (lf 7852597349)) (lf 3539273)) (node (node (lf 778263) (lf 783720897457799212) (lf 778263) (lf 778263)) (node (lf 13222035588) (lf 990896933328093234) (lf 13222035588) (lf 13222035588)) (node (lf 8855513644349823500462) (lf 891813885987192868) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13086818320))) (node (node (node (lf 4630618117) (lf 131954482479180) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 9150539923744552026166) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 8117233999950018412552) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248985309) (lf 7748524331441874059332) (lf 17248985309) (lf 17248985309))) (node (node (lf 94568470126730) (lf 123151745286160) (lf 94568470126730) (lf 94568470126730)) (node (lf 8929061901273685835922) (lf 9150666041026793046100) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294605) (lf 891789696731217932) (lf 51133398294605) (lf 51133398294605)) (lf 3490079)) (node (node (lf 1515669) (lf 1080949679992700956) (lf 1515669) (lf 1515669)) (node (lf 138001394393259) (lf 1044940126843371540) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 9002812830075578630164) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 6509830173) (lf 1008900880973955116) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 1098983324787834936) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443662515) (lf 1098986069003108388) (lf 16443662515) (lf 16443662515)) (lf 107212853215260))) (node (node (node (lf 11208302727) (lf 85766739034128) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 136347495497792) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295802005) (lf 7231871349203642138632) (lf 14295802005) (lf 14295802005)) (node (lf 2105595) (lf 9002956974950468698186) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 1008922871206674448) (lf 1204243) (lf 1204243)) (node (lf 7852204053) (lf 891787499385962504) (lf 7852204053) (lf 7852204053)) (node (lf 14832803997) (lf 9002812825677532119052) (lf 14832803997) (lf 14832803997)) (lf 3244337)) (node (node (lf 12550627467) (lf 9150359772062875484200) (lf 12550627467) (lf 12550627467)) (node (lf 4362575901) (lf 111057050353700) (lf 4362575901) (lf 4362575901)) (node (lf 136355549880550) (lf 7305793440084505690132) (lf 136355549880550) (lf 136355549880550)) (lf 3539297)) (node (node (lf 88858040197222780681601030) (lf 1116987273641558060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173398212802) (lf 1044942872669577284) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986667575) (lf 7305793452179133595690) (lf 7986667575) (lf 7986667575)) (lf 107213927022636))) (node (node (node (lf 11342520453) (lf 819749693805658128) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 117653516157000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711868629) (lf 8117396129536604045320) (lf 16711868629) (lf 16711868629)) (lf 8658034753)) (node (node (lf 5704491029) (lf 8264898035527627112476) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 860288693293219852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843361) (lf 8560172032700990390284) (lf 1843361) (lf 1843361)) (lf 3522881)) (node (node (lf 88521223348365) (lf 1008898681950699560) (lf 88521223348365) (lf 88521223348365)) (node (lf 8657575993) (lf 860288695306485802) (lf 8657575993) (lf 8657575993)) (node (lf 1925293) (lf 828753594659684388) (lf 1925293) (lf 1925293)) (lf 3539321)) (node (node (lf 31338833174565) (lf 8855256906177794457646) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040714443) (lf 1098989372571549770) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259417144) (lf 9003056040948131495986) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 981891932828155950)))) (node (node (node (node (lf 1335431) (lf 131954482479168) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 9150666020136072118318) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361344659) (lf 8117197971152999383048) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056427) (lf 7305793462074738245692) (lf 2056427) (lf 2056427))) (node (node (lf 42333143965709) (lf 100060658843664) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583637521) (lf 981902372551442508) (lf 7583637521) (lf 7583637521)) (node (lf 120410684874907) (lf 6789068428839538032652) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 14429905047) (lf 837755297698627612) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 801722103908155412) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852564517) (lf 1044916484390027284) (lf 7852564517) (lf 7852564517)) (lf 3260747)) (node (node (lf 1319055) (lf 8264925065921484406828) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 1098983324385181746) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974511) (lf 882808885621522468) (lf 1974511) (lf 1974511)) (lf 117660831105040))) (node (node (node (lf 9463472261) (lf 981901280086278228) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431499) (lf 102259682181178) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135043605) (lf 765686706262540296) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007261) (lf 8560199085085080240196) (lf 2007261) (lf 2007261))) (node (node (lf 5301739535) (lf 113254932742160) (lf 5301739535) (lf 5301739535)) (node (lf 7852204083) (lf 630578720997998600) (lf 7852204083) (lf 7852204083)) (node (lf 53332555767837) (lf 1044912086343516172) (lf 53332555767837) (lf 53332555767837)) (lf 3260709)) (node (node (lf 1515657) (lf 8265105201110486532124) (lf 1515657) (lf 1515657)) (node (lf 9224227824150620029098) (lf 105014769303588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 7453313349478921994260) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 1319069) (lf 954857684640268332) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 909830485197799484) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846315699) (lf 1098989367538040868) (lf 16846315699) (lf 16846315699)) (lf 954870333855924252))) (node (node (node (lf 11208417415) (lf 1116978477548142608) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 123151745384512) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002017000365523092) (lf 7231889363602151653384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105535) (lf 9003002015344788996178) (lf 2105535) (lf 2105535))) (node (node (lf 5570453523) (lf 1080981565829988368) (lf 5570453523) (lf 5570453523)) (node (lf 7852040213) (lf 1044909887320743944) (lf 7852040213) (lf 7852040213)) (node (lf 778327) (lf 7453313345080875483148) (lf 778327) (lf 778327)) (lf 3408183)) (node (node (lf 1286173) (lf 7822203205952626606120) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 120952655151140) (lf 12685107373) (lf 12685107373)) (node (lf 1925227) (lf 8560172037099036901396) (lf 1925227) (lf 1925227)) (lf 3178857)) (node (node (lf 96218610196615) (lf 8265069181109560524844) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 945864786217418822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 7231952437086679138354) (lf 16712130743) (lf 16712130743)) (lf 981891932693938220))) (node (node (node (lf 5033271307) (lf 954857684640038928) (lf 5033271307) (lf 5033271307)) (node (lf 3154485265) (lf 954876376337989704) (lf 3154485265) (lf 3154485265)) (node (lf 2040023) (lf 7305757404690416893960) (lf 2040023) (lf 2040023)) (lf 2105593)) (node (node (lf 117108525670547) (lf 6715389547731715719196) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 882782499154460684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 8560181039900245147660) (lf 876647) (lf 876647)) (lf 3227973)) (node (node (lf 121506572181645) (lf 927833887450136616) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 909820589593149482) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 882798990016725028) (lf 7584211023) (lf 7584211023)) (lf 3359103)) (node (node (lf 2751782921) (lf 95662343979054) (lf 2751782921) (lf 2751782921)) (node (lf 16040714383) (lf 1044950569250971730) (lf 16040714383) (lf 16040714383)) (node (lf 16712130793) (lf 9002857885863061717048) (lf 16712130793) (lf 16712130793)) (lf 107214598144054))))) (node (node (node (node (node (lf 90117) (lf 927848738104918074) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 1008901980485582894) (lf 3825541157) (lf 3825541157)) (node (lf 16107962574) (lf 1098999263142862940) (lf 16107962574) (lf 16107962574)) (node (lf 16712114409) (lf 8560172056890246201400) (lf 16712114409) (lf 16712114409))) (node (node (lf 13624254603) (lf 837765192095219728) (lf 13624254603) (lf 13624254603)) (node (lf 4362461201) (lf 1008923970718318664) (lf 4362461201) (lf 4362461201)) (node (lf 136354475983060) (lf 8117450172732132589576) (lf 136354475983060) (lf 136354475983060)) (lf 3162371)) (node (node (lf 954848892909928580) (lf 7600833263271384809500) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 990868890211549196) (lf 4362543159) (lf 4362543159)) (node (lf 1892547) (lf 9002956940865608237068) (lf 1892547) (lf 1892547)) (lf 3211591)) (node (node (lf 8117414157133615939732) (lf 1116985074618302504) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 860288695843356722) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 846774590507466788) (lf 16175194319) (lf 16175194319)) (lf 94568939094032))) (node (node (node (lf 7158066364012550996100) (lf 119859854393416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 1116992771199598646) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056095482002) (lf 6567707497755597504520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 8560181066288524214332) (lf 16846250203) (lf 16846250203))) (node (node (lf 81000834017453136196747268) (lf 102259682131984) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959873587) (lf 7896161339924160348238) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 8559955859918876213260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490065)) (node (node (lf 1237129) (lf 85767007830044) (lf 1237129) (lf 1237129)) (node (lf 33539064487979) (lf 891817739512496148) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 9002776801278559600660) (lf 6912794663) (lf 6912794663)) (lf 3490127)) (node (node (lf 1826971) (lf 9150404810258172526636) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 891813887665029176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248952553) (lf 1044938474622779428) (lf 17248952553) (lf 17248952553)) (lf 136352529055760))) (node (node (node (lf 13221666949) (lf 1008926176385433690) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 8043735281518988918842) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785989) (lf 891787497707962376) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056891) (lf 8560280149878373056580) (lf 1056891) (lf 1056891))) (node (node (lf 13892706439) (lf 136347495497744) (lf 13892706439) (lf 13892706439)) (node (lf 7852154917) (lf 74773166325768) (lf 7852154917) (lf 7852154917)) (node (lf 15101305051) (lf 6936741460621285212172) (lf 15101305051) (lf 15101305051)) (lf 3227943)) (node (node (lf 6107389979) (lf 774711499716657192) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 105015977410596) (lf 4362575931) (lf 4362575931)) (node (lf 108807751488355205487820840) (lf 7231970434992514236436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3318163)) (node (node (lf 352291) (lf 1116987273641525292) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1098983325056270396) (lf 1663051) (lf 1663051)) (node (lf 16712114419) (lf 8560118003799113007142) (lf 16712114419) (lf 16712114419)) (lf 1080971123422527516))) (node (node (node (lf 40134926016521) (lf 92363808899088) (lf 40134926016521) (lf 40134926016521)) (node (lf 103365704237196) (lf 1080981565829988416) (lf 103365704237196) (lf 103365704237196)) (node (lf 16577650899) (lf 7305712368694143107080) (lf 16577650899) (lf 16577650899)) (lf 2023615)) (node (node (lf 12013723795) (lf 6715371533333206204444) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 666609717040283660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 7305757406889440149516) (lf 1827023) (lf 1827023)) (lf 3391803)) (node (node (lf 85835946946058649289785356) (lf 7822239234749645635624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 860285396503117862) (lf 532543) (lf 532543)) (node (lf 1925291) (lf 8117477200926966628372) (lf 1925291) (lf 1925291)) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 8265105209906579554348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1495245658989871116) (lf 1098987173548294214) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16577650871) (lf 8560172053591711318066) (lf 16577650871) (lf 16577650871)) (lf 878304193596047406)))) (node (node (node (node (lf 1106053) (lf 13086818368) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 963865983540854830) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 630578717038575624) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956185273) (lf 9002902921859335503928) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13624369291) (lf 954858784151683088) (lf 13624369291) (lf 13624369291)) (node (lf 3020234769) (lf 1117024657037197384) (lf 3020234769) (lf 3020234769)) (node (lf 104576584825608357357895706) (lf 9002920909869565952008) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3285391)) (node (node (lf 1237127) (lf 8264916049926136627228) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 1098955282677751820) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 828743699055018004) (lf 1990851) (lf 1990851)) (lf 3375433)) (node (node (lf 270359) (lf 8855446054063609479208) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 891817741525762098) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911055) (lf 1098976173398310948) (lf 16040911055) (lf 16040911055)) (lf 107214866432016))) (node (node (node (lf 4630585349) (lf 117660831105100) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 954863182198439990) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 7305577260705321746440) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056413) (lf 9003002003250161090620) (lf 2056413) (lf 2056413))) (node (node (lf 774704907278172292) (lf 116553870213136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089973376620322978) (lf 8265105231896812109908) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555817045) (lf 828739301008506892) (lf 53332555817045) (lf 53332555817045)) (lf 3490077)) (node (node (lf 1319061) (lf 963856087936237596) (lf 1319061) (lf 1319061)) (node (lf 103916399648939) (lf 945860935041040404) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257831) (lf 7305712375291212873748) (lf 15638257831) (lf 15638257831)) (lf 3277139)) (node (node (lf 8191210140627507527822) (lf 94562832351276) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 990893079467360312) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577896691) (lf 945863679390810148) (lf 16577896691) (lf 16577896691)) (lf 878297595318222876))) (node (node (node (lf 4765048839) (lf 774704900767711248) (lf 4765048839) (lf 4765048839)) (node (lf 4094009387) (lf 117653516124224) (lf 4094009387) (lf 4094009387)) (node (lf 16443482325) (lf 1044909887320260616) (lf 16443482325) (lf 16443482325)) (node (lf 1007727) (lf 8117513257211776352326) (lf 1007727) (lf 1007727))) (node (node (lf 1140973577) (lf 123151745384464) (lf 1140973577) (lf 1140973577)) (node (lf 7852236857) (lf 828737104602660872) (lf 7852236857) (lf 7852236857)) (node (lf 14832853149) (lf 9002776796880513089548) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 14698127515) (lf 7895981175048344272936) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 108864469516324) (lf 4094124061) (lf 4094124061)) (node (lf 132506789404841) (lf 8117414150532183326740) (lf 132506789404841) (lf 132506789404841)) (lf 3473761)) (node (node (lf 88255274378863047984037892) (lf 981879282807177260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233316286277107722) (lf 945863680263340100) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2023543) (lf 7453331375972059414570) (lf 2023543) (lf 2023543)) (lf 94568939257900))) (node (node (node (lf 9740205152083120300038) (lf 1080956277062172688) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131403384971431) (lf 1117024657037197376) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 7231952413996934955016) (lf 135804116164807) (lf 135804116164807)) (lf 9445859000902036996286)) (node (node (lf 14161436819) (lf 756690504405811228) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 860280996711710732) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088922144) (lf 7453367388276404027404) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375425)) (node (node (lf 103914386186389) (lf 92363809095720) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 1098983323579875366) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 8560280123490093989908) (lf 15772246187) (lf 15772246187)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 819750793988456494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 990902975072010314) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872528070710259515496) (lf 9002920932959310135346) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107214061273134)))) (node (node (node (node (lf 1597573) (lf 119859854393408) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 8855392014166615818286) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020455122562727954) (lf 6936606350433440595976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 8560280143281303289912) (lf 2056315) (lf 2056315))) (node (node (lf 42332338626571) (lf 1116988373152940048) (lf 42332338626571) (lf 42332338626571)) (node (lf 7583670289) (lf 963886874261880908) (lf 7583670289) (lf 7583670289)) (node (lf 138003542139083) (lf 9003001974662858768392) (lf 138003542139083) (lf 138003542139083)) (lf 3350935)) (node (node (lf 14429642899) (lf 8855220867485170778140) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 747678908379611156) (lf 8120639529) (lf 8120639529)) (node (lf 7047258181) (lf 909808493555646484) (lf 7047258181) (lf 7047258181)) (lf 3162443)) (node (node (lf 86441664369572614215221262) (lf 783720897994670124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 116561454579844) (lf 990889780932476978) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974385) (lf 990893079265738788) (lf 1974385) (lf 1974385)) (lf 13086851088))) (node (node (node (lf 2483200005) (lf 954876383787122766) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 8855401025763917086774) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 8559955857719852957704) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105565) (lf 8117459212916736180292) (lf 2105565) (lf 2105565))) (node (node (lf 774704907278172292) (lf 131948912050192) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094107699) (lf 8265123247394833252438) (lf 4094107699) (lf 4094107699)) (node (lf 51133398294557) (lf 909804095509135372) (lf 51133398294557) (lf 51133398294557)) (lf 3178789)) (node (node (lf 12416458889) (lf 1116978477548535836) (lf 12416458889) (lf 12416458889)) (node (lf 102816351084699) (lf 1044916484390510612) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 6936804515414115024916) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 4362346513) (lf 1080958476085624876) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 882810542942093372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577880275) (lf 1044943972181000228) (lf 16577880275) (lf 16577880275)) (lf 107212853280796))) (node (node (node (lf 13355786375) (lf 85767007469584) (lf 13355786375) (lf 13355786375)) (node (lf 4094009381) (lf 113254932774976) (lf 4094009381) (lf 4094009381)) (node (lf 16443416725) (lf 8560036922513145774088) (lf 16443416725) (lf 16443416725)) (node (lf 2105591) (lf 8560280153176907939914) (lf 2105591) (lf 2105591))) (node (node (lf 3422724115) (lf 1080980466318344208) (lf 3422724115) (lf 3422724115)) (node (lf 4093943829) (lf 909801897895477256) (lf 4093943829) (lf 4093943829)) (node (lf 1008927827197329564) (lf 6936804511016068513804) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3309873)) (node (node (lf 14698111115) (lf 783718698434543656) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 115461539381284) (lf 35738221912093) (lf 35738221912093)) (node (lf 131957033582760) (lf 7453367392674450538516) (lf 131957033582760) (lf 131957033582760)) (lf 3162467)) (node (node (lf 88859811084653856798556166) (lf 7822347323339725979692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1098986074036666436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130803) (lf 8560172049193664806954) (lf 16712130803) (lf 16712130803)) (lf 107213927055404))) (node (node (node (lf 92368171745412) (lf 94562295316496) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664227982) (lf 119852807848008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761493) (lf 8560117987306438590472) (lf 1761493) (lf 1761493)) (lf 8657969249)) (node (node (lf 10182981046450943836164) (lf 8855193845887406506012) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 828739303625916428) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 9002893890470824935436) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 103914654638221) (lf 1080956277062369320) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 860290894329774122) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974445) (lf 846767993437601828) (lf 1974445) (lf 1974445)) (lf 3187075)) (node (node (lf 22542605918217) (lf 9150404811357684154414) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197967) (lf 1098989367538212938) (lf 13893197967) (lf 13893197967)) (node (lf 13872528070710125199416) (lf 7231970454783723536440) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080959579020197934)))) (node (node (node (node (lf 1597575) (lf 13086851144) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 100060390490166) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056162730178) (lf 8559919828922833928200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056411) (lf 7453367414664683094076) (lf 2056411) (lf 2056411))) (node (node (lf 42334217707533) (lf 1080963973643681808) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834129) (lf 1008923970718318668) (lf 7583834129) (lf 7583834129)) (node (lf 138003407855771) (lf 6936642381429482881036) (lf 138003407855771) (lf 138003407855771)) (lf 3326217)) (node (node (lf 10134659209) (lf 8855274910680699322396) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 860288693830090772) (lf 16711622839) (lf 16711622839)) (node (lf 6778560549) (lf 1098959680723779604) (lf 6778560549) (lf 6778560549)) (lf 3293515)) (node (node (lf 1564833) (lf 8855220876281263800364) (lf 1564833) (lf 1564833)) (node (lf 56630687899719) (lf 860290895269298232) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194345) (lf 891816085010481188) (lf 16175194345) (lf 16175194345)) (lf 119859854393360))) (node (node (node (lf 10000343173) (lf 1008922877850550356) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 1080966172667019322) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832804051) (lf 801715503818375176) (lf 14832804051) (lf 14832804051)) (node (lf 2007229) (lf 9002920942854914785348) (lf 2007229) (lf 2007229))) (node (node (lf 5301985295) (lf 116553870278672) (lf 5301985295) (lf 5301985295)) (node (lf 4094058533) (lf 860268901815189512) (lf 4094058533) (lf 4094058533)) (node (lf 53332555702301) (lf 1098955282677268492) (lf 53332555702301) (lf 53332555702301)) (lf 3309861)) (node (node (lf 828750302433935496) (lf 6420241649148895789096) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029082) (lf 93464864047140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642313) (lf 7748461254658811691028) (lf 66528037642313) (lf 66528037642313)) (lf 3178845)) (node (node (lf 15100813469) (lf 963864884029227052) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 945859282216828988) (lf 57729259986953) (lf 57729259986953)) (node (lf 16309182643) (lf 990907372917112868) (lf 16309182643) (lf 16309182643)) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 774711497837576208) (lf 13355901063) (lf 13355901063)) (node (lf 103915460059277) (lf 131948912148544) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 7305676339897124077576) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 9003056058540317540434) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 1080987063388209168) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172407341076) (lf 1098983321566609416) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 778319) (lf 8117396131735627300876) (lf 778319) (lf 778319)) (lf 3424567)) (node (node (lf 33537050976269) (lf 8264925063722461151272) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 127556167467044) (lf 12685107357) (lf 12685107357)) (node (lf 7181262891) (lf 9002893894868871446548) (lf 7181262891) (lf 7181262891)) (lf 3211625)) (node (node (lf 127005338443943) (lf 8043735273822407524396) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458688581) (lf 945864779774967878) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880279) (lf 7305739413381651562546) (lf 16577880279) (lf 16577880279)) (lf 1008900885470511148))) (node (node (node (lf 5033517067) (lf 1008900880973791248) (lf 5033517067) (lf 5033517067)) (node (lf 7583686701) (lf 1080977167783411784) (lf 7583686701) (lf 7583686701)) (node (lf 16711950549) (lf 8117414143935113560072) (lf 16711950549) (lf 16711950549)) (lf 2105585)) (node (node (lf 10537312389) (lf 6862963500321660567580) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 891817738975625228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 7748542315054057996300) (lf 942187) (lf 942187)) (lf 3260741)) (node (node (lf 121508719730837) (lf 963862685005971496) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 945849386612178986) (lf 680003) (lf 680003)) (node (lf 7449927759) (lf 891806189405683748) (lf 7449927759) (lf 7449927759)) (lf 3383707)) (node (node (lf 7046766631) (lf 95662612414510) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 1098993770618060882) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775456441) (lf 7305793459875714990136) (lf 136905775456441) (lf 136905775456441)) (lf 927848737836482614))))) (node (node (node (node (node (lf 155653) (lf 981891933633462330) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 1080959575597252654) (lf 2751766537) (lf 2751766537)) (node (lf 16107962574) (lf 1099005865245966440) (lf 16107962574) (lf 16107962574)) (node (lf 136905641238713) (lf 9002893914660080746552) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476787339) (lf 95661806960656) (lf 11476787339) (lf 11476787339)) (node (lf 7583834159) (lf 1080981565829988424) (lf 7583834159) (lf 7583834159)) (node (lf 1794139) (lf 8560172030501967134728) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 3691175943) (lf 7822194192156302082076) (lf 3691175943) (lf 3691175943)) (node (lf 3825655849) (lf 1044940126306500620) (lf 3825655849) (lf 3825655849)) (node (lf 1892515) (lf 8560280119092047478796) (lf 1892515) (lf 1892515)) (lf 3227975)) (node (node (lf 8117414157133615939724) (lf 7822347321140702724136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 860290894866645042) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 882803388063301668) (lf 16175194287) (lf 16175194287)) (lf 107213926793232))) (node (node (node (lf 1089541) (lf 131954482479176) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 100060658991158) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 6789068426640514777096) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 7748542341442337062972) (lf 16846250171) (lf 16846250171))) (node (node (lf 81000834017453136398098436) (lf 1080966172666970128) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 133602945163411) (lf 8265096221399022469198) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 9002677717688710758412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229)) (node (node (lf 1515671) (lf 1008892084880998428) (lf 1515671) (lf 1515671)) (node (lf 94902964506261946789871642) (lf 891794096455729172) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040927463) (lf 6789203541226405904404) (lf 16040927463) (lf 16040927463)) (lf 3162451)) (node (node (lf 1237135) (lf 837764092986343468) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 909828286174543928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990771) (lf 1098981670956531748) (lf 1990771) (lf 1990771)) (lf 756694358065217564))) (node (node (node (lf 1105927) (lf 1080983770423492698) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 5100863552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 909801896485879816) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056887) (lf 9003002007648207601732) (lf 1056887) (lf 1056887))) (node (node (lf 13892968591) (lf 113254932774928) (lf 13892968591) (lf 13892968591)) (node (lf 7852154901) (lf 860285394489851912) (lf 7852154901) (lf 7852154901)) (node (lf 123709890977949) (lf 7231889365801174908940) (lf 123709890977949) (lf 123709890977949)) (lf 3309863)) (node (node (lf 10537361555) (lf 774711499985092648) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 103360468844580) (lf 35738222026797) (lf 35738222026797)) (node (lf 108807456308923179341512744) (lf 7305757411287486660628) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375457)) (node (node (lf 1368227) (lf 927836086473424940) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 1098981670956818492) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662549) (lf 9002812842170206535722) (lf 16443662549) (lf 16443662549)) (lf 783720904101576748))) (node (node (node (lf 9740061023700435124228) (lf 92364077334544) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1117010363385823296) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 8560090965708674318344) (lf 14430134423) (lf 14430134423)) (lf 1958111)) (node (node (lf 14161207443) (lf 6862945485923151052828) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 105012755988492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 8560136003903971360780) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 85837127663781805736280084) (lf 9150404808059149271080) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 860288695038050342) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 9002920916466635718676) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 8486322024707362447522) (lf 8265123224305089069100) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1495245658989821964) (lf 1098987168514957382) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 9150697582724241866934) (lf 9002893911361545863218) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 95668450885678)))) (node (node (node (node (lf 1138821) (lf 13086851136) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 1080959575597318190) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 6124949611188743929864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17249018041) (lf 8117477220718175928376) (lf 17249018041) (lf 17249018041))) (node (node (lf 13624500363) (lf 963865983540641808) (lf 13624500363) (lf 13624500363)) (node (lf 7583670313) (lf 981897974504865868) (lf 7583670313) (lf 7583670313)) (node (lf 121510733439179) (lf 8117513223126915891208) (lf 121510733439179) (lf 121510733439179)) (lf 3293443)) (node (node (lf 1499287) (lf 8855211860285916020764) (lf 1499287) (lf 1499287)) (node (lf 66524279136297) (lf 105013292859412) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990819) (lf 846758097832935444) (lf 1990819) (lf 1990819)) (lf 3424585)) (node (node (lf 221207) (lf 9150666016837537234984) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 909832140035276850) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911023) (lf 846777889042399268) (lf 16040911023) (lf 16040911023)) (lf 10939269136))) (node (node (node (lf 1409392645) (lf 119859854393420) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 1080963973643862070) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 7453151213295266594824) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056381) (lf 9003056046445689634876) (lf 2056381) (lf 2056381))) (node (node (lf 85771370446980) (lf 117653516058640) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 8265123246295321624660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555817037) (lf 846753699786424332) (lf 53332555817037) (lf 53332555817037)) (lf 3522845)) (node (node (lf 12416360585) (lf 981870486714155036) (lf 12416360585) (lf 12416360585)) (node (lf 138001394393267) (lf 945837291984273428) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911047) (lf 7748434233061047418900) (lf 16040911047) (lf 16040911047)) (lf 3342675)) (node (node (lf 2214830097) (lf 94563100786732) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173319) (lf 1044940129259290680) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846332147) (lf 990899676335603748) (lf 16846332147) (lf 16846332147)) (lf 878301993364799516))) (node (node (node (lf 9597689991) (lf 783712100156669968) (lf 9597689991) (lf 9597689991)) (node (lf 3020251149) (lf 123151745351744) (lf 3020251149) (lf 3020251149)) (node (lf 14832803989) (lf 1098953083654012936) (lf 14832803989) (lf 14832803989)) (node (lf 974959) (lf 9003056051943247773766) (lf 974959) (lf 974959))) (node (node (lf 1140957193) (lf 131948912148496) (lf 1140957193) (lf 1140957193)) (node (lf 3825508373) (lf 846751503112175624) (lf 3825508373) (lf 3825508373)) (node (lf 15101305045) (lf 6936777489418304241676) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 12550627475) (lf 8264916056523206393896) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 108858027065380) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904835915945) (lf 8560136008302017871892) (lf 136904835915945) (lf 136904835915945)) (lf 3490145)) (node (node (lf 1368103) (lf 1008900880974053420) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 990899676537126980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 8117414162626811232298) (lf 8121147479) (lf 8121147479)) (lf 107213926957100))) (node (node (node (lf 9740205152083120300036) (lf 1116985074618007568) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 855780147877691534) (lf 113254932774984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 7305739390291907379208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034801)) (node (node (lf 7748434236364146507923) (lf 7822176177757792567324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 765688908842614796) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843421) (lf 7748515293456293724172) (lf 1843421) (lf 1843421)) (lf 3440961)) (node (node (lf 121506572230805) (lf 92364077531176) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 1098969576328912934) (lf 1564847) (lf 1564847)) (node (lf 1974507) (lf 9003001981259928535060) (lf 1974507) (lf 1974507)) (lf 3473785)) (node (node (lf 1384489) (lf 7822239238048180518958) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339913230) (lf 1044946177043005514) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13872528070710259515448) (lf 9002956961756329164850) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 954870335063883822)))) (node (node (node (node (lf 1138823) (lf 123158389325888) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 8855401021365870575662) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222074355730) (lf 7231754255613330292744) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 9003002001051137835064) (lf 8255135803) (lf 8255135803))) (node (node (lf 42334217674763) (lf 100059853537296) (lf 42334217674763) (lf 42334217674763)) (node (lf 4362412049) (lf 1008922871206674508) (lf 4362412049) (lf 4362412049)) (node (lf 121510733373595) (lf 9003056017858387312648) (lf 121510733373595) (lf 121510733373595)) (lf 3178761)) (node (node (lf 12282159239) (lf 837755296893321244) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 860280997248581652) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258149) (lf 945837291111481364) (lf 7047258149) (lf 7047258149)) (lf 3195211)) (node (node (lf 1319067) (lf 783720898263105580) (lf 1319067) (lf 1319067)) (node (lf 116561454579844) (lf 1044940128856637490) (lf 116561454579844) (lf 116561454579844)) (node (lf 1657395039200723048) (lf 1044936275599491108) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 113262784528400))) (node (node (node (lf 4630683653) (lf 963883583041880142) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 9150666024534118629430) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 9002677715489687502856) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105533) (lf 9002902928456405270596) (lf 2105533) (lf 2105533))) (node (node (lf 94568470126724) (lf 136347495432208) (lf 94568470126724) (lf 94568470126724)) (node (lf 3825623077) (lf 9150666042126304673878) (lf 3825623077) (lf 3825623077)) (node (lf 51133398229021) (lf 945832893064970252) (lf 51133398229021) (lf 51133398229021)) (lf 3195173)) (node (node (lf 1319049) (lf 8265096193911231774748) (lf 1319049) (lf 1319049)) (node (lf 138001260109979) (lf 1098983322371915796) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 7231952420594004721684) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 6509830161) (lf 1116987273641459756) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 882808887433527356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880243) (lf 1098987168514752548) (lf 16577880243) (lf 16577880243)) (lf 107212853313564))) (node (node (node (lf 11208351879) (lf 954848888546885648) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 116553870311488) (lf 3020201997) (lf 3020201997)) (node (lf 134705007206549) (lf 9002758780282980319240) (lf 134705007206549) (lf 134705007206549)) (node (lf 2105583) (lf 9003002010946742485066) (lf 2105583) (lf 2105583))) (node (node (lf 5570207763) (lf 981902372551442448) (lf 5570207763) (lf 5570207763)) (node (lf 7852236837) (lf 945830694914506760) (lf 7852236837) (lf 7852236837)) (node (lf 794719) (lf 7231952416195958210572) (lf 794719) (lf 794719)) (lf 3424565)) (node (node (lf 14698373275) (lf 783718698971414568) (lf 14698373275) (lf 14698373275)) (node (lf 4094009373) (lf 115455096930340) (lf 4094009373) (lf 4094009373)) (node (lf 136355080093864) (lf 7748515297854340235284) (lf 136355080093864) (lf 136355080093864)) (lf 3309923)) (node (node (lf 88859811120682653817520134) (lf 7896134299634698403884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 1098986069003329604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130791) (lf 8560181056392919564330) (lf 16712130791) (lf 16712130791)) (lf 927848737165393964))) (node (node (node (lf 1138699) (lf 94562832187408) (lf 1138699) (lf 1138699)) (node (lf 3154485289) (lf 123151745384520) (lf 3154485289) (lf 3154485289)) (node (lf 16711950551) (lf 9002839845076273135624) (lf 16711950551) (lf 16711950551)) (lf 8657969217)) (node (node (lf 10537312403) (lf 9150341751067296202780) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 860290892316508172) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 7453376395475658784780) (lf 876645) (lf 876645)) (lf 3178821)) (node (node (lf 121506840682637) (lf 1116985074618204200) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 882810541734133802) (lf 565315) (lf 565315)) (node (lf 16108044460) (lf 1044926379994693668) (lf 16108044460) (lf 16108044460)) (lf 3219847)) (node (node (lf 57727112241189) (lf 837765192497971246) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714439) (lf 990907373118521426) (lf 16040714439) (lf 16040714439)) (node (lf 136905775554793) (lf 7305757431078695960632) (lf 136905775554793) (lf 136905775554793)) (lf 1080971124630487086)))) (node (node (node (node (lf 1204363) (lf 113262784528456) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 100060658925622) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 666607514057605128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056379) (lf 8117450201319434911804) (lf 2056379) (lf 2056379))) (node (node (lf 42334217805837) (lf 1116992771199516688) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161132335144) (lf 1117010363385823308) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 138003407790235) (lf 7231790286609372577804) (lf 138003407790235) (lf 138003407790235)) (lf 3178765)) (node (node (lf 12416376981) (lf 85766739329052) (lf 12416376981) (lf 12416376981)) (node (lf 16711622825) (lf 860290892853379092) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 6936723450620822208532) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 1269911) (lf 819749694476828716) (lf 1269911) (lf 1269911)) (node (lf 56630687883271) (lf 882810542673657912) (lf 56630687883271) (lf 56630687883271)) (node (lf 17248952553) (lf 909830483788398628) (lf 17248952553) (lf 17248952553)) (lf 123158389325840))) (node (node (node (lf 13221568645) (lf 1080980471888609364) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 102259682246714) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916741) (lf 828737101985251336) (lf 14295916741) (lf 14295916741)) (node (lf 16443482301) (lf 8117513256112264724548) (lf 16443482301) (lf 16443482301))) (node (node (lf 11745222795) (lf 117653516124176) (lf 11745222795) (lf 11745222795)) (node (lf 4094058517) (lf 666607518017028104) (lf 4094058517) (lf 4094058517)) (node (lf 51132995575837) (lf 6789149493632830849036) (lf 51132995575837) (lf 51132995575837)) (lf 3326245)) (node (node (lf 1269787) (lf 6715389554328785485864) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 105015306240036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642281) (lf 8117396136133673811988) (lf 66528037642281) (lf 66528037642281)) (lf 3244381)) (node (node (lf 1843361) (lf 981879282807144492) (lf 1843361) (lf 1843361)) (node (lf 57729259970569) (lf 990896933999181884) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056519836713138) (lf 1098999263142838308) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 981891931620196380))) (node (node (node (lf 13356032135) (lf 783718697226534928) (lf 13356032135) (lf 13356032135)) (node (lf 12684992683) (lf 136347495530560) (lf 12684992683) (lf 12684992683)) (node (lf 12618104422856248672278) (lf 8560054936911655288840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056431) (lf 9003056064037875679324) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 1117024657037197328) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1098953083654496264) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 8560117989505461846028) (lf 1843423) (lf 1843423)) (lf 3506487)) (node (node (lf 51129237020685) (lf 8855220874082240544808) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 127550328922148) (lf 12684992669) (lf 12684992669)) (node (lf 1958123) (lf 8560181044298291658772) (lf 1958123) (lf 1958123)) (lf 3309929)) (node (node (lf 100616656707719) (lf 8265096202707324796972) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 990900782491205702) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880247) (lf 9002839868166017318962) (lf 16577880247) (lf 16577880247)) (lf 1008913530458210348))) (node (node (node (lf 9597722763) (lf 1080958476085461008) (lf 9597722763) (lf 9597722763)) (node (lf 4362461225) (lf 963886874261880904) (lf 4362461225) (lf 4362461225)) (node (lf 1843413) (lf 8560136001704948105224) (lf 1843413) (lf 1843413)) (lf 2105569)) (node (node (lf 14295474325) (lf 774704902110019612) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 891789698409218060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 8560199054298754662412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 121508719730829) (lf 1080956277062434856) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 1044940128319766570) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 1044928579017981988) (lf 7449731119) (lf 7449731119)) (lf 3506559)) (node (node (lf 31338833174537) (lf 954858784151830574) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079631) (lf 1098993765584724050) (lf 16175079631) (lf 16175079631)) (node (lf 16712130745) (lf 7453367412465659838520) (lf 16712130745) (lf 16712130745)) (lf 981891933365026870))))) (node (node (node (node (node (lf 155655) (lf 1008913531397734458) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 1116988373153087534) (lf 7046766629) (lf 7046766629)) (node (lf 1966304) (lf 1099005860212703327) (lf 1966304) (lf 1966304)) (node (lf 16712114361) (lf 8117459206319666413624) (lf 16712114361) (lf 16712114361))) (node (node (lf 13624270987) (lf 95662343831568) (lf 13624270987) (lf 13624270987)) (node (lf 7583686673) (lf 1008926169741606984) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278219) (lf 9002893888271801679880) (lf 51133398278219) (lf 51133398278219)) (lf 3219847)) (node (node (lf 5838921751) (lf 7895981168451274506268) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 1044912086343999500) (lf 8120639543) (lf 8120639543)) (node (lf 1990891) (lf 9003001976861882023948) (lf 1990891) (lf 1990891)) (lf 3293511)) (node (node (lf 8117414155484147122316) (lf 8855392010868080934952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 882810542271004722) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943823) (lf 891810587452260388) (lf 16040943823) (lf 16040943823)) (lf 95668450738192))) (node (node (node (lf 872488965) (lf 113262784528460) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 1080963973643829302) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 6936642379230459625480) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 9002920938456868274236) (lf 16846119099) (lf 16846119099))) (node (node (lf 95118293049483) (lf 4832362512) (lf 95118293049483) (lf 95118293049483)) (node (lf 133603213598867) (lf 8043744299713359953998) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 747674506507878412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375389)) (node (node (lf 10805747849) (lf 1080949679992668188) (lf 10805747849) (lf 10805747849)) (node (lf 94905178124558541550665754) (lf 909832138022010900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 6936777493816350752788) (lf 16577798375) (lf 16577798375)) (lf 3195219)) (node (node (lf 1564823) (lf 837764093791649836) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 945857083193573432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852679251) (lf 891820483057057828) (lf 7852679251) (lf 7852679251)) (lf 774708756574732316))) (node (node (node (lf 2617319431) (lf 1117024662070427760) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 113254932742208) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 945830694041714696) (lf 134704470319253) (lf 134704470319253)) (node (lf 1056879) (lf 9003056050843736145988) (lf 1056879) (lf 1056879))) (node (node (lf 927837190347636870) (lf 116553870311440) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094107685) (lf 801715506838388744) (lf 4094107685) (lf 4094107685)) (node (lf 14832853205) (lf 7305676342096147333132) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 10537361547) (lf 7600833269868454576168) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 107764957872164) (lf 35738222026781) (lf 35738222026781)) (node (lf 108807751456828358694338600) (lf 7453331363877431509012) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408225)) (node (node (lf 1400995) (lf 954857684640301100) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 891820484734795844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712114389) (lf 7231970447087142141994) (lf 16712114389) (lf 16712114389)) (lf 878297596391964716))) (node (node (node (lf 79791760605864921497911300) (lf 954855485616750608) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1080983764853276736) (lf 3154468903) (lf 3154468903)) (node (lf 16577650887) (lf 9002812823478508863496) (lf 16577650887) (lf 16577650887)) (lf 1958079)) (node (node (lf 12013756563) (lf 756690503600504860) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 76972189581324) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585337444088922204) (lf 9002857861673805905932) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 837761893963087912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 882796792805621798) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 8117513229723985657876) (lf 16846250187) (lf 16846250187)) (lf 3375481)) (node (node (lf 8486285992611741450374) (lf 8855446056262632734764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 945866978798223434) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 8560181060790966075442) (lf 2039929) (lf 2039929)) (lf 107214061174830)))) (node (node (node (node (lf 1204357) (lf 113262784528448) (lf 1204357) (lf 1204357)) (node (lf 3825541129) (lf 1080959575597350958) (lf 3825541129) (lf 3825541129)) (node (lf 102157552558725185994768402) (lf 6272523563778688778248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712016057) (lf 8560235107285029503032) (lf 16712016057) (lf 16712016057))) (node (node (lf 1155085) (lf 1008901980485435408) (lf 1155085) (lf 1155085)) (node (lf 4362444817) (lf 1008919572671742028) (lf 4362444817) (lf 4362444817)) (node (lf 138003542139091) (lf 8560235080896750436360) (lf 138003542139091) (lf 138003542139091)) (lf 3318163)) (node (node (lf 1761431) (lf 9150359765465805717532) (lf 1761431) (lf 1761431)) (node (lf 4362543145) (lf 81370236092436) (lf 4362543145) (lf 4362543145)) (node (lf 1089999768120737954) (lf 882786895388770324) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3457353)) (node (node (lf 188431) (lf 6862972516317008347180) (lf 188431) (lf 188431)) (node (lf 14228693186) (lf 945860937054306354) (lf 14228693186) (lf 14228693186)) (node (lf 16040714415) (lf 882806686598234148) (lf 16040714415) (lf 16040714415)) (lf 13086752784))) (node (node (node (lf 2483134469) (lf 123158389325900) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1116992771199696950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 7748299118475156291592) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 7453376426261984362564) (lf 2105589) (lf 2105589))) (node (node (lf 94567463469188) (lf 119852807749648) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089973376418857106) (lf 8855446078252865290324) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555816989) (lf 882782497342259212) (lf 53332555816989) (lf 53332555816989)) (lf 3440927)) (node (node (lf 1220745) (lf 1008892084881031196) (lf 1220745) (lf 1220745)) (node (lf 103916399583387) (lf 990873288258060308) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 8560090972305744085012) (lf 16040911015) (lf 16040911015)) (lf 3408215)) (node (node (lf 4362346525) (lf 954857684640202796) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 1044936275599810616) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443662547) (lf 1044942872669356068) (lf 16443662547) (lf 16443662547)) (lf 878304192388087836))) (node (node (node (lf 10134560903) (lf 85766202163216) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 131948912115776) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416773) (lf 6789149491433807593480) (lf 16443416773) (lf 16443416773)) (node (lf 115457138689183988937637950) (lf 8117513259410799607882) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035172900632860393480) (lf 136347495530512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852204069) (lf 882780300131205128) (lf 7852204069) (lf 7852204069)) (node (lf 15101304989) (lf 8117369110137863028748) (lf 15101304989) (lf 15101304989)) (lf 3326251)) (node (node (lf 14698111123) (lf 8855211866882985787432) (lf 14698111123) (lf 14698111123)) (node (lf 4362575917) (lf 111063492804644) (lf 4362575917) (lf 4362575917)) (node (lf 136905372803241) (lf 9002857866071852417044) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)) (node (node (lf 56627600613383) (lf 1080958476085723180) (lf 56627600613383) (lf 56627600613383)) (node (lf 129207314800843) (lf 1044942878508122180) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8560136020396645777450) (lf 8121147447) (lf 8121147447)) (lf 94568939323436))) (node (node (node (lf 11342520455) (lf 783720896249823248) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 116553870311496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101255893) (lf 7748461248061741924360) (lf 15101255893) (lf 15101255893)) (lf 8658034785)) (node (node (lf 1220629) (lf 8043537106642709839900) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 860285394758287372) (lf 135802102669479) (lf 135802102669479)) (node (lf 2105569) (lf 8117450174931155845132) (lf 2105569) (lf 2105569)) (lf 3506497)) (node (node (lf 103914386186381) (lf 954855485616947240) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575929) (lf 860285396771553322) (lf 4362575929) (lf 4362575929)) (node (lf 16175161517) (lf 9003056024455457079316) (lf 16175161517) (lf 16175161517)) (lf 3506553)) (node (node (lf 2751782949) (lf 7896026214343152943150) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 1044946171204460618) (lf 13893198023) (lf 13893198023)) (node (lf 13872496543863466164280) (lf 9003001997752602951730) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 963877534318641198)))) (node (node (node (node (lf 1204359) (lf 131952334995520) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 8855446057362144362542) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953375891) (lf 7305541231908302716936) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056435) (lf 9003056044246666379320) (lf 2056435) (lf 2056435))) (node (node (lf 24740957921293) (lf 100060390408208) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834153) (lf 1080980466318344268) (lf 7583834153) (lf 7583834153)) (node (lf 138003407855819) (lf 666609713080860684) (lf 138003407855819) (lf 138003407855819)) (lf 3211529)) (node (node (lf 14429642887) (lf 837755297430192156) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 860285395295158292) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 990873288056274964) (lf 7852564549) (lf 7852564549)) (lf 3244363)) (node (node (lf 1319063) (lf 7822203208151649861676) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1044932977064927282) (lf 1630279) (lf 1630279)) (node (lf 16175194345) (lf 1098979471933243428) (lf 16175194345) (lf 16175194345)) (lf 116561319460880))) (node (node (node (lf 4630814725) (lf 1008919579315667022) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 102259413745722) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045589) (lf 747672307484622856) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248788669) (lf 8117477227315245695044) (lf 17248788669) (lf 17248788669))) (node (node (lf 1171471) (lf 5100863504) (lf 1171471) (lf 1171471)) (node (lf 3825623061) (lf 105013293342740) (lf 3825623061) (lf 3825623061)) (node (lf 53332555767885) (lf 990868890009763852) (lf 53332555767885) (lf 53332555767885)) (lf 3227941)) (node (node (lf 1515681) (lf 8043744272225569259548) (lf 1515681) (lf 1515681)) (node (lf 7010609527555859234970) (lf 105014500835364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076870068535266164902) (lf 7305739396888977145876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 6510092321) (lf 94563100852268) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 891816086688284732) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846315731) (lf 990902974870536228) (lf 16846315731) (lf 16846315731)) (lf 927848736091652124))) (node (node (node (lf 13355835527) (lf 1080949679992307728) (lf 13355835527) (lf 13355835527)) (node (lf 4094009357) (lf 117653516156992) (lf 4094009357) (lf 4094009357)) (node (lf 134704470204565) (lf 6936741458422261956616) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105567) (lf 8560280157574954451026) (lf 2105567) (lf 2105567))) (node (node (lf 5570256915) (lf 1008923970718318608) (lf 5570256915) (lf 5570256915)) (node (lf 7852236821) (lf 990866691188293640) (lf 7852236821) (lf 7852236821)) (node (lf 778331) (lf 7305739392490930634764) (lf 778331) (lf 778331)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 783718699239850024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399599773) (lf 120959097602084) (lf 103916399599773) (lf 103916399599773)) (node (lf 136355549880488) (lf 8117450179329202356244) (lf 136355549880488) (lf 136355549880488)) (lf 3342691)) (node (node (lf 100617059377319) (lf 8043708252224643252268) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 909835982755938374) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130775) (lf 6936804531906789441586) (lf 16712130775) (lf 16712130775)) (lf 954870334929666092))) (node (node (node (lf 2885787659) (lf 94563100622864) (lf 2885787659) (lf 2885787659)) (node (lf 4362461229) (lf 131948912148552) (lf 4362461229) (lf 4362461229)) (node (lf 1843415) (lf 7231970428395444469768) (lf 1843415) (lf 1843415)) (lf 8657838145)) (node (node (lf 14295408787) (lf 6420241642551826022428) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 846753702135431180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 8117459182130410602508) (lf 942181) (lf 942181)) (lf 3195205)) (node (node (lf 103914386137229) (lf 92364077596712) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 882798991828877354) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 846770192460890148) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 3825541159) (lf 8855274920576303972398) (lf 3825541159) (lf 3825541159)) (node (lf 13893165199) (lf 1044950575089516626) (lf 13893165199) (lf 13893165199)) (node (lf 16712130805) (lf 8117414170323392626744) (lf 16712130805) (lf 16712130805)) (lf 1116999921649516590)))) (node (node (node (node (lf 1597579) (lf 116559171977288) (lf 1597579) (lf 1597579)) (node (lf 101166412513416) (lf 954863182198341686) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929188018558074372242) (lf 6124985639985762959368) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315739) (lf 8560172059089269456956) (lf 16846315739) (lf 16846315739))) (node (node (lf 81000834017446539126980612) (lf 102258876825616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124825265393434640) (lf 1008926169741606988) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9224371956933029675210) (lf 7748299120674179547148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 1237141) (lf 85767007764508) (lf 1237141) (lf 1237141)) (node (lf 136351858475176) (lf 882810540257738772) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274567) (lf 9002758786880050085908) (lf 7047274567) (lf 7047274567)) (lf 3391821)) (node (node (lf 1269903) (lf 819749695282135084) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 882806688410271800) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974505) (lf 945859281344233508) (lf 1974505) (lf 1974505)) (lf 131952334995472))) (node (node (node (lf 10000375941) (lf 981902379597906006) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 1080966172667084858) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416787) (lf 846751500763168776) (lf 16443416787) (lf 16443416787)) (node (lf 1810621) (lf 8560235113882099269700) (lf 1810621) (lf 1810621))) (node (node (lf 13892706443) (lf 123151745351696) (lf 13892706443) (lf 13892706443)) (node (lf 7852236851) (lf 1004384089891045384) (lf 7852236851) (lf 7852236851)) (node (lf 12839366271999406669900) (lf 6936723446222775697420) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3162407)) (node (node (lf 3959660571) (lf 6862963506918730334248) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 105015708942372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129453998121) (lf 8560117993903508357140) (lf 62129453998121) (lf 62129453998121)) (lf 3277149)) (node (node (lf 303139) (lf 1008900880974020652) (lf 303139) (lf 303139)) (node (lf 1477220814650114056) (lf 990895278490615868) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2007157) (lf 1099005860212703268) (lf 2007157) (lf 2007157)) (lf 1008895937198424092))) (node (node (node (lf 7305658333200028598407) (lf 819747494782369808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234445) (lf 1080980466318344256) (lf 11611234445) (lf 11611234445)) (node (lf 12618104422856248573974) (lf 9002776794681489833992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056383)) (node (node (lf 12013707411) (lf 6346436651858344083484) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1099000913752653832) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 9002839847275296391180) (lf 1827035) (lf 1827035)) (lf 3522871)) (node (node (lf 51131384569877) (lf 819747495453573160) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332482716) (lf 134153237332004) (lf 103916332482716) (lf 103916332482716)) (node (lf 2056427) (lf 9002902902068126203924) (lf 2056427) (lf 2056427)) (lf 3285391)) (node (node (lf 127005875314855) (lf 8855392013067104190508) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688525) (lf 990900776048754758) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781975) (lf 9002857882564526833714) (lf 16577781975) (lf 16577781975)) (lf 1116987276527599660))) (node (node (node (lf 10403029131) (lf 1116987273641295888) (lf 10403029131) (lf 10403029131)) (node (lf 3154452497) (lf 981901273039798344) (lf 3154452497) (lf 3154452497)) (node (lf 2040021) (lf 9002857859474782650376) (lf 2040021) (lf 2040021)) (lf 17249018097)) (node (node (lf 14295408773) (lf 774704902646890524) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 909804096918732812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 9002920912068589207564) (lf 1925351) (lf 1925351)) (lf 3342661)) (node (node (lf 6936696433977169445004) (lf 1116985074618269736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 1098983323848310826) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 1098971775351734308) (lf 16175194347) (lf 16175194347)) (lf 3539327)) (node (node (lf 57728185999399) (lf 963865983540789294) (lf 57728185999399) (lf 57728185999399)) (node (lf 1835214) (lf 1044956072647655516) (lf 1835214) (lf 1835214)) (node (lf 141303956283625) (lf 7748515317645549535288) (lf 141303956283625) (lf 141303956283625)) (lf 107214866546746))))))
set_option maxRecDepth 524288 in
private def p23859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc32747558efa193a3a9c7790c9d13f63a984fc8d631d5c27e46af8eaa13f20c9c6b103251a46357819280131a44004468d8d1a0022344c68900111a0e341800886530d94194432586ca0c92193c365064d117626c845c88bf136422f43e989b60fa21f6c4db07d90f1e1bc83c687970de41e5441386f6104a274c4d509d1139e26a84e69e2b137c78a4f0f836e3c3a1c9c37d07253a1626f8e849deb071477a439586fa0e52780c1c71e0136ee1b48dba9df30e0c77c4ecf8ab63b3a75cc3811d713a360e48e8c9d670d947594ebb87023aea754c3771d513a261b68e889447132c5114e7d808639f2137c36d04dd0fee27183fa847b071c11e4241838e090211fc1c7047d127e26f849e871f0df41c743d987020f621e9c38107a50f461c083d092bf07244af42f986d60be217ec36b05f90bfe1b582fe88370e0c20d433f86d20cfa19cc36906710cde1b4833683d307140f441e5838a07920f5c1c503d5090e0e382429ceb021473a42a983920aa2156c1c90559108e1c18422883b0e0c20e41e3838a078a1dac37f076911b6270846c85ef0dac17b42fb86d60bea158c1c905610aae0e482aa855f07241574245838e09121d9c37f07650ebe1bf83ae87630dfc1d843d587020f521ebc38107ad10861c18420894f137c25344a389be128a250c4df0941129626f84a49ce30e047384f1186363c42779c3831de53b760e38edc9d5707247554e9586d63a5278ec0411ced115e02184569e3705ac0d54f19806a0e2a399c74f0e651b6e3b586da9e2f15b42874f1582a63a12789c0c1017a008a1c5c37507153c461b585d9021a0bea787c4d50cee13a2146c28b051a22ca39bc61b099619020b2c1af068e04fc0b2472f886238f20c5c66f09b2122420587350e6e1dec3bb87450e5e13a40c5845c9b5719bc25c8f0703621d440b286ad8de61ab2244c1430c2a102c2444d159a2a36ac687842b1b5913ae26a84ea872700f41c94f0d8a5615522bfc5810afe143a785c36b021a0bda2f5c1b10972135433784e90bd63c263a487698ed61da2783c4d5036212e42744f0594be298c2058a669e073c0c782815f02c23022782cc3102b63062781cc271826057463d4e599ada39142178e589e030e042b5850e86770da419d4eff832a067409d46cf8dd21b3a77eceed1df706e40ce81829df303842104ef79de23bd602881e89de7137c270841a9de314cc297866a9ddf08cc19c4eed837204ea503c287140d107e1c180e1083d36ee30e833a9a2b36ec68a84271a2d36ee21a842f1b753abe33d8eae9dd70e0c20f4ee98eba1a663a186989dcf043417e4ee586fe14a41d94ee3838a14ac0f2433d86d20cf2770c3690c3a0cf276fc14903093b762b5808d04853b6e267840684e70db41394ed98a26151a76bc26f1dab16342c4850e8463070c03b82309da722dc4918097136d3b461de851307153b3e0e1807b04611bf63a186fc8d4b1ba43524c83991a324c2168c8292cb14d44b24ecd81e20592765c52b0169398e0538e6300aa008a305c0b50cf219aa2fdc5fb0c1619aa764c07b045d3b1e11a823707ad3b16140829711093b0e2e1850e85c70d9c17146978d2e1bda760c02b07113afe0118111054a0bea75ec7470d531ddc35440b58c32185c28740b18162003405a41e7838a079a75dc08307a925960e289649d73020c1eb4eb78ac215d275ac6ef0e9b1d3c3a64eb38c2a050c1934eb186d21894757c57f0cd53ab626f83690c4e19aa755c5bb01d60ab20c4c5ab0a1e17542e44187830e06540c44ea98a46012c1d24ea783e63a960e58ea380ce1dd635a86978eea1a5a750c04900d13a7e30e866a9d3b05f40594e9b841a072a74cc6850de93a5e103824903953a562f1811905f51c4e38987730de93a4e2c984008723007c00683909d23049c08d81aa9d1f16742cb866a9d1b16e431382ae9d1717d42ff866a9d1316141394e878dae1dec3b34e858c36128a741c5511d0317e4304866a8eb70e042b5808d07a9036e06e80db03551afe3ad86be84e30db41384e7389c6163c1fd4e6382d205c405381ab01b60714056802302d205c473146c7839239ca349c6930d8d1c1e3a187068e031dcc38946858d0a1c0273fc7010eb71dcc3ac445786fa115a364c7730d911cae38187148e37043c0d5468b8d161caa343c6870eb51c0e34387028d971a3c366445788ae0e4a136c36d04d91a3e347871a8d831b043ba86ca9cfb114473dc37d072539e63b986be9cef0df41c8411781c2110408141138226045c0114111822a04440114109821604240114a238c36052c251496580ba07a24afc0df05590c16182831106060c3c4b2430592be288c182897492bf0c1c189895e9ceb0714134823c9ce7037c2d882ac9c1b065c0ce81849bfb37f470083dd1c1937f61ef83e11bf939c60a3814b07ad39be0e2801b0a0607aa734c199033e06120e5c1bf0395206673588191cd139b66668cad0586339a40cc8191b4a0ad46ef4e6b9cd60b2c15982c71b15399e416840b1055206615c82cf1b051fd63d088190f1e0a1c3f347a19cce1fd414187a09cd339a4735ce6b057e0b546c04e6b9b2e0aec6ee4883850a0a6c4414e699b1a375c1618df89ccf0a1414d87888caf196432b8e6580aa398e02c81aa91270a1414d8892872b01041ca4e61807e040a72fc1b706e5) (q (ReplayFast.packedGroup 6 0x3c7473b838f00160034007843d08923f7c0f5818109fe140429583d705620fec5c688c91256291451e8a09144a29cc4918a6d0ba2041c0a18615035e15f405d86dd0eaa0dc47d048c9833606840c08bdd17b22324243892c92570e641dd8a8d17ee121c5ff477580c2034c5888fdd034e066c0d08e7d1e3a0e3c09d84491fbe11cc23e830103022a645388a9b0eea24ac46484af07762ffa464cafb164605745ee477586d60db47718f1d04322bc406688c881a72c441c780d31ced1a563ba8068874b033412a8ea48177136c05d819281a73f741b4836b06da002c006800f004a010c01e804103c607ac0f684ff0a02147429582b11fc2034c5918b4b05822e2a069c36906da09140698b3115762c3458a85150776012412881cb0d661ad43428687074615141f38e9281a70da41b582b101a62b041608ac481a70da41b582b11fbe0f5c5c683df00f23f8c06983bb08922ffa069c1bf00920ddc1b4836b05621a543428683074a0354069845b08462e3a7f1c44916ad1a5634a86b300ce026c0e582c10a2a2e525c6cb27169e0b045c64fe195c22bbc1608ae49fbf197c0d0843d0892128a7eec36b06da3f6e29a805d03d53f6627f801503d53f5e2b08eb89fab00540564fd380f21aec35080a29fa30fbc3ad4fcf8a3e0e7a7e6c4611f97014c1da4fc980f6156c1e54fc786d20dac7e0c0eb0b760ac2795c36906da3f025b5c36906da3caa5b2c1a7033604ea59bc5b105552c465888b3696c701dc051469f8d3e1ada588cb6b16c60b0458882b516c93f16212838e9f8705e47304fc1810208f27dfc3bb0a3e01241d24ed9876e147c76c4fbd88c2107a7ddc4610a520ed27dcc44f07252dae1b4836b05563dc42d88b1105b22daa7d9cfb3063d3ede01e8e769f6b16bc77c4fb38cb2198c098861096cb04c45b24fb186d60db402881e29f5f1b5c3754f259e4a072a7d6c1c7038a09ba79ec5b91e793eae2e782a3060e0b827d4c4ed07fd3d760118f131eb9059e04c81ad02cd3e9e1388273046e076c2874fa582aa189c2514fa386b23b8232bc6550cae09ca7d0c5d1020e0b92372c6db0dc93e7e28d838a9f3b3e7410982051b293e76639820718793e6e0d88141095e3af27ccc11908d93e5e2e685ec81cb03a407281aa9f2b14fc1e04f93801600540594f9186d205240d54f8f82920cf27b2c1071ec93e367b888189f1702047c4c56304813d161ad8f449f0f05246dd489d860622727c2c5b10b913e0e26781bb1dbd3e060a084b31d991c8e2c78eaf018a09cc39181d903b63dfe1da83fa9efb041c2e881930dba0b8a07bc0f701fe008a055c03901553dce7b9814f05513dee02381d49ef310047b3c58f1ecd3dde75784009ee73aac7b982aa9eeb15a41214f738b72128a759c2a31d653dbe0838f6e9ee3037c1544f6f89b20d942e882a305c61b7c3274f6d884611627b5cf1304e53da61c1838109413d9e06282729ecb17441714f63829e06aa7b0c6530caa3d6a7afc03f01553d7611a82709eb3075c137826d0cc23d627adc1d704e63d660d282fc9eaf08cc757c0c51d5d1bde34386f69e7f0da479f4f5580b611a429883b49ea7052c26281849ea3141c2e44f4f8d561bba7a6c1b902fd3d2e32e8ee69e9305140a380229e8f05340d54f4582923b827a1c14501f2060a7a0c5db0cd53cfe310833b1e7b16d43354f3b8d0e1ad2797c1491e5d3ce601880a29e6f15cc0584f3584663b9c0cf8ee08e1b1d2438683c09e67097c0584f318466194432a833d033e3b9a797c2331dce3cb632e833c9e57158c11f4f29836e19dc275471b89c21c6a3a5c70f0e953c9e07d80f50045162613682730b12090a792c6bd0dfd3c8e0d2813a9e4311f42e4448b8c2a0f142454f1f82220bf277bc627094d3bbe08682fa9d8b15e476242a78c420534153833e9dcf08cc13846a78e6a1a9a76bc52b03cd3b460a584a49d9714d41da4ec982aa189c252474d8dde1d3427546a38d461bba763ceb509d13b1605c83ea9d7b059c75e84e89d83186c2524ebf8b0a09c2757c58f04e13a9e34586fa9d2f003c77546b18d9e1ac2027c04d009e06aa731c58504dd397e07585bb055d1dfe005801702051df601f8e628ef70dac75f418b8b9a062a3bcc36b1dcd1dde1b68ed68ee7071477b476b80523a9a146c2890519122626b84888ecb00ac76846198c323aba3b1c36d1ddd1d7e14c8ec48eaf0714765474f86ea3b023a1c55b1d911c8e1c08ec6879b145474b422f838608ba1bcc37907990e7e1bb839e874b0ddc1d242e586ce0b920eac1c103a9074e0e081d283a307040e843c986f20f22173c36705cd0b861b382e08de70d8c72f437386c60dca1c4c37507110e361ba838c88230dec20843a186ee0e821d1c37707450e9e1bb83a6881b0dec206441586f61052207c37b081d122e26b848a87d7136c1f546f18de61bc2373c6f30dcd1b7e37986de83271d3c0c946ab8e9e1aaa374c74f0e451a8e3a786a280131ba400446bd8dd21af234dc6e90d351a363a1868c8d431d0c350470f8ec61c3a36ac76b0da91cc63b587308e1b1dac386471f8eee1c7a371c7770dc51d4e3bd87528e6b1dec39a47218ef61c82370c77b0dc11b5e3bd86d68e7f1d7c39f473d8eca1cf238bc7650e2d1b463b286d08d3f1d9434f44fd8ee613f2341c7730d051c963b987248c9f) (ReplayFast.packedGroup 6 0x1b0a577c03f020600740594ab795de0ad455b4b099d4e0e32570c1ef03952ade0988af08b8f19c41b985c70bd92a3600e80ae947b2dd413380ba925724ac1b080d7147929c62d78a438c06172251eca3d0c762c5c16c8b98947b18ec16182c11669284606c85a9082524ae1b080d712562e141608b1c93e70aec577492b86c2035c49549ed81ae276e15d8b8692570b4c15d8b168d6f181c2e445c78de21dc21b0c0d7167a171c1b08b0d057a2d0a1b0c0d7168e0d840988b3e8b8f035c59e8ae506d2171c586817704c20d7a2e3c2c50c762d7a1b0cae506c22cf42e382b31685171e59e86b716a6171c5ab863d05722d7a2e3c435161a00fc2e346b7885a109c5af863d16ad171e0bb811686c32cf41b08ae5161a02ec16f836906d60db415982b916862d7c0bb835f04b62ce413389eb13da0c442e389f286c30adc59e40d781ae0d84572466987de3ea21b0cfc706d20dac1b682a91ee20aac00e85070b62091459c836116a62d1c586842f06d219a41b6826106be05f45118b5708b23f5c5a784871486284411689da86c32d7c58682d7168505ee73c81d281af0a8406b851b0a3229c206bc17b158a2a3406b8b09151a2b140bd80d705b22b8206bc0d705b20da41b582d305522c7c007801d1786098405741d1802a02ba0e0c1ef0175035e1b4836b16620aac7e38b2b166e2c6c58f8b350b4e10b4150860f0a0e24ac58a850116362adc01b80bb03820d840f782670492072c35986b70d9239e439286d10e862c9c75c85510aaa12142c9821d0826103451e829f1576001c06b81b301963df40e84b37966e0b1c58e4b379f8e0da41b58b3716562cd421680bb06da098479580b1162a05f4133824908b2265a584cb09163f0da41b58b36958b0da41b58f70947b099c14e492b86d20db451e417b86d20dac7b88a8d1f8e0da41b58ac5165605ec2168b1e82f700dc1ba80bb03ea05ec55d8047077a24aa0bdc36906d605ec58fcb37166905ee09c817a9623003c00e80ac958b2a3401b80bb0a423f1c1b4836b06da0b6415482ab01a200742d285070b6209145848b7f17f610bc1e6837501760704359872509fa104c2ad84851fae2fc2546c2a106d20dac7b88a7114db0b6458f4775890e0f2a34bc48108090e9613c828f14090dbe28f8544849f16bc775417b859e0b6458d40bb96220dac1b680bb049e3b8c10d87750d2e2f645ce817b006e00ac560417b86d60db429581eb002e00540058ee304363f741d28b4b15822d7c1dc817b16860dbc53680ad02f229141b5836d1cde071432f81a116ae0f6c5a78fd70ac2128c2d7850e94db0dbc5608fb3114d05ee1b586c7167a2b041b48bff02ee05ec7d98ae516ae0f8445182a311310e961b5836d0a5607ac00b804500163b8c0f6821b1fba146c16382b5151a2e145368ac517320ee45ff8177074a2bba5ffc45302052e765ec86970eea0dac5a38bd30d8e0ad45c34b6589da060a34bc36b06da3b8c10c821b16ca1dd434b82cf168d1a5e1b5836d0a5607ac00a804500163b8c0f6821904363f745ce869708660b3c5ab46978a2e2ffc74986971d9e0b3c7d9c0cd15c93b3e2df836906d602b40bb8f8c9d270ee41678b4a97ff0b3c5604b9d86d60db429581eb002e01140058ee303da086410d8fdd173a2ffc0bc844d02051a5e015869697ff145c1678b4b15822b9401583b9019a1a5e1c5869700cd2f762768bb18b3e101a5cec5bf06d20dac212810302f63e32564c2630ac609123bac36b06da14ac0f5801500163b8c0f6821904363f7459f8b9d15922e8428d803707722f740e586bb0d321bf43ba838b015a2ffc5d8843908662c6c0bc8ba897ff14ac5fbc60317c7167c2a84bdd848e09245c78b7097b30dac1b68ee30432086c5b24bcf887e3baa358c55b0d623b3a3bacba115e201243ba4b8f86d20dac1b6823f1fb208f2127c0bb049e2e365c685150a262d1a5c6cbcf0a362d6a127c0bb049e2c425c1c36d127724ec141894096df0a6c14389fc9647158475d4775819a019a127ca8d049e2d1c5c38b2305762f4c31d8bb2849f2a347ee824f16b62d2c59e83b717062cfc5c78ac1005601245b78b5f058a0afc5868b43171a07b431f8b5708661dd41c54b6f849e2a3459e8b83167e04c458682bd16dd2e6e2d780e1088e3baa5c1c2b905662d7c5b7c63b1685093e5c1824f05760b0415a8b6f0c762e6c0988b1c971f085c7d84b6f966a04c45d8424f951a3f745cc8a6d172a093c0f6820d1f622b12127c24f006e2e3c0e5424f848e2dac5b7824f0c762e125c7c3b70d761ad437e868707163b6421285e70b9216bc31c8b8f084e2e425c1c037151a3f742df82c305b20b3c5c18b8b172a2c5c1db8b8d03da2f6435d86b50dfa1a1c1c585c11db12f660e583cd048e2dac5b74b8d86d63eca591cb4715f70b0c5c34a8d86d20dac1b682ab0552140400b81ea94db0da41b58a6c94e30da41b58bd3166e2e1a536cb8b166e2f8a51ec0810489289627f851d1d760f9c1d14a0980ee027a496c4ed080d24ae3ba876492470da41b688c98ad6023412247758dfe1a6c03446958d2a072a3aac1eb0afb002c73b40bb817639f473b838f007a113c55d8ac105b22b6a1b8c29b050e27ea0d4c8a911120a1446640d389fe0f5205dc77509b2034c5888fdd06d2199c0d48361033606841b5836d1cfa))) (q (ReplayFast.packedGroup 6 0x1d827eec60f0aad3f6604080ae95df05e45774fc7807202ba7dec3b719c53ed61f88eba9f67014c1d941cf839e0e227d8c29513651df614385448d1f07143be40258d1e00927aecfad1eb93e9e76a8fa69efb13647be477b8a161dea55bc0d7156d2b7e01a8ade8ee73ec43b94f8b8a4a3b3a730c0e71cc1317e0d88c5e95b700c456d4c318a2630c21cdc36907351b3601886cc8caf030432b4f2f86ae3cba245c14309153dee28d8fb29d37086c7bd4115822a3a6a5c3c029170d2c6e1008b1a846304341184f5388823ef23b2c1bb1ea50dd61ba87648e87070c3a146f38cee1bca511c25f1f15111e2238fb489bf137c5114fb3806e0e227d1c2530492373a3a7c5130e9d3e767ce82030422312a7ccc48d07ad3e0e06d81029ef7180c7864f638a4a149c3354f198b9e0b8a779c08100fa09c2251c14b09453b8e2818550833b016c1d84197833a065c0c04ecf8aba143a765c52d07653a7e02b81aa9d37077417e4e93841e3e72746c293053626aa695cd2b05860b046af4d2b9a560b646f44d2f9d1a37c416c8d2e9d1b0b0c1608d6e9cdf3bc473281e89cc3068c0d08c939e7a0aba645c1c506fe14d405a4c5f895e13a22c3c5870a1d3156045849507ad31260408242988b137c7b14c3b8cde3e5a618c3b71e312fc612f80ae8eeb19bc7cd4487890e2fc43ba4c2d84663e8a611c7070d7530861ad8640983f037c0814adf885e2b6a22fcadf08bd307606f817708a639825ffc1771cc12fee34d870897b30ba4155468f887e1a3a3b5c0470ed52f3e017851504aa081c0e54bc394760a1c4fa474f877a1d3a5cec521008e08040e94b878a2a3a6a5c2c51503952dfe2b1824296bf0edc1c54b4f8a260ef410685469423121c5084b1d8b622c5e06f82ae8d131a2c3444adf8e621a42271c4e109c616d256dc3dd07192afe224838e9577141c2114a7386560d7a37bc0371e4a0e32366c3e107191ac626e84e307fd1abe13381d28d1f16bc779468d8ac20f422dac053076113f613080b089f70714110441380ba3b2a1cecf090bd90e6e33d8e9e84630c5c17e41cf8dee1512012c0e5179d002601e8043004a00341c784250012169c0e78231183a03542248c4902ba0e7462283d7090a0e6c209439d807a010c60e84491892057406a85a7084a00942da839b8e5a1a94079423180120b6411842598096074a118c009007a010c1e58009007a010c11882cf184908c60068043007a073c12c8231001214642d3838f084a0094007800b0736072c3598725082612141eb8c2d090e13ea1cdc1ed073a2c741cd439d8a020ab4174839b83de307a118c0090a32073c1c78425007a010c012800f001a002c20480d901aa308c12c839d0d66072c16a82cf184e309411883d70c7e07b47d282af055214041748c1f03ea30cc30785548463146416a8c27037e169c1bd8409185a18fc61884fd07be121c38e87190d1e2e14367868b0d5e08c4206851d0b72116c24f83b514e60e6c615439d81aa010c01e8009039e0b546138701001a03646118abf1576003c204863f0c6a30c427e8c2d07ae3e94157839d1e7913f65c28774873b0fc41ea4259848e09641288c2716be30820e7c009071e00f40218025001e15642b081cf01b203546118c1d185a0e7435987010eea13ee2248c3084630b541578c2706420cac610825104610e7628c850705aa0b3c15782ad184e309419582e91842307c1288ae0839f0e3c00485610a0e15642d38425007a010c012800f00160dec27d8c1d185a06fc28c8079073a1acc1e582d5059e0abc1568c27184a0c8419582e91842307c128823103961ac436681cf0d190e7627f855906f61c9427e86830822116c1ce8b8689f700241c782d9007a15842ac85a7188a16d4394871709f61dd603c83df0ee916d6212803d0826121c27dc44918910f2e1e582c3058a30721e5cc2305b230ea004c03d0796322c6268043186a03541c78425001e0034204856107ae121400486c90e4a104c50884fb0b4a319c1698c7f16fe2e7462f823106420aba004c38f001a00f41e58c8b0ac20f5c2428c4d037e010c61a80d515b62b7c21280250022003c005837d06f6102435982c105a60b346338c7f18ea2e747468b7f169e2c5c62f8c9509ea13dc03b84130e5a1b3c004823117b20c8428782a90b6a3a3c5e183190aa12fc627d8412879700f46268043186a0b4c63f83cb07be2ffa1e5c00d007a31340218c350582319c1698c7f173a01e41c78025001e002c62a8b1709ea2fec34e87010796121c5f84bfb804a00f41c78043186a313400682c118ce0b4c63f8b9d00f22fea62ac0790d761a84051815d17ff18fc6494b17859a31d41698c7f0582319c56d8adf169e072c64a81ed1786165c2ce8f3d162e07bc62a4bfb814605745f8c44919252f66295852918aa012c6444bc38aa6155c2808525055e0cb42fd4b9d848e094462f856316bd2e1e1da8c2a970b15642ad8c2104ba090c19582c318452dfe2b1825d0c7e3e941214b5f8656090a5abc61b093d2d4e2b18574969f14540e582c1059a07b40fa8c6718ea31541748b170a0207a259ec56107a92cde2b583d696573cec0e54b27826e04940d54069800e01a21d1c51f077601241d14b1d85d207a258dc5211ef52c5e16682ad05d231d258ac5e31f312c3600a83d48da30d6c7c146c38da2) (q (ReplayFast.packedGroup 6 0x19c47824e878b9a281c4408f97020e3a1c1724d2ba0f2223c50c81bd208e419c085c10d0246042a500c307053619b41438a011a5627d2823cfd5208e02b2840c4ed1c89411e038904696df1e7c3c34a1396de297c1418a12a0fb22ac4698285111522160da888489d706dc2755079a0f241f280ac0a909f6029c08486670cca405283ec4e5080d27c6114822100a2417a4f5c9eb053627c280ad0151dda089c00b868ea0f708a4110806f03d53b1e33b8ec6a0f315cc8295015814e3c9c776484d850a2132803c0eb0841288663a83b91c0927ae4f58a20913b227480388b4913b0c4444e445f8ba20e64083845e94c7248444dc28712212256025901491032254440889a93d70a1c4f54a198b2e3fba50ac6d71ec927be2e789ee941b1fa4141880a940f19c433688b28f3f1e7c142878c93e30a0c4f84881850a22024ffca0f0506296a46cd079141922b64538a071181223646c88ad1119223e4ff888e91b32364143828314c527fe50c829b20f923664ff829b1429223e44788da915b22b414288d891af11cc46b4a1994d20a0c50b4a07850a221a449d07b112629ac1418a189127224c503507ba0f6237283fc8b320aa215a83ec2871405223e4478285116141ee44988b4a0f30a6c14389f89fab002c7ea4a0d941a0a0c5275077876e0dba83ac3b71a2141ce1ed83e119f941c61a58a368e9719d41b943c18e960f02837c67106e5165629d866d0b2941b62d882aca0d719bc3388a689d4b01240148ea4946717342e78a329e9f14b41d741dd8032005400581dd0222017a532c2bd1bb91dee6fc8d33058a375a08ac1150ef528a61888a288bdf19c433a8a8a8a4b17bc7cb8a6514c504960d7835120aa3d3c0b1410b8216049429250478cce19743328655208d417e333865d0cca195482f50698aca0f52823c22904460c5c82f45258a4a411a833c6670cca419603f807d0355015e02b83b2a0c70a8c7b25061811206aa82fcef103d51496292852f044d41763769054a0b70c443a646e58dca0c9275ec4bb1d79162600a80c10b11416624089e69ff714b47fd50578a4a154a4ccc99910ed41560d7835106e5264e4c989aaa0a716646d950178622405a828c2671329413e28085070b21413614187c6932f26bc4cb828310f123ee1a8834311f5412e25d89cea0930d444d5504783d6089a822c13f06963b32821c1c503920be2820c4ed1a793fbe29285509b6715742ba45878b16161a059c013003e02ca6c4c5c101e2026465245f38ed217cc2df8f968fc30c0c7f747df83920e0c2dd850e8fbb1f7c3f0850e8fb71f6c3ee850e8e6336241e545f38ba2041c32e86610e621b6c2f94daf9b660ee46d745f388ba3d9420482a10b7917be2f986450bdd3e767498f9ca077410413b903aa08327e413c88a69327264c1418874927724ec43d503f829606021cec66f0b8212dc1ce503d86861d3281dc9f9051e221a763c1b706a23b1a7cdc09d1f3540e60428240a06f081c0f78c52873b0e742735035842607e41028d74a067132c7684999935a0a0c4ca493b93620a0c4cc48858cde13aa437c09911fd09d649d903310de0a2413a888490df21cc13e886ea06724ec42d885d04ee218249dc93b05160a5413f8990927724ec147827912a540c66978d1107760f2a817c10708b940b664a85889edf075c1104d7f9afe093465d4d89842608146c44d2f9a5e36267b78d891b7d31365fd806687970f2c6264761849a32ba2cac5950ec217ca6c4c2c505b23622362c6c504b140ae1db8d5ea0530e1c25e8ceea04f12044f44c859b5e08146425025894a127c0a78eeaa0470d3c3a64ec789763b1c37950218ce613aa7b7cd2f1a3134ae30a8f6e9a2334ac688501f898612927f7c3510e99266e13d8fef1335369e1de83bb1b4d407601b838ca0370124774836ea0330ccc0d54a6594ca14ec525501786a23ad280ac523074d3a8e0148b8707760124751499b90fa266c14189b2a027046417e4c0f981e331c1dd8cc8a02304e4110417b82f61aca807c29b10ed3f8601b8fe084b3148c12c500d837202c27f0cf251ef528260178fe11411402e01780a11fc31a7c0e543cb879630d41608c669b5703c46d54fb1813225124a7c28d1fc2253c7d8887ca0133ff402e858f1d95401e1838894a00b0a4414988aaa0070a4414988b4874b08440fb8d7484f70e94148829304f62212800cdb518e607ec6274db5842607e46e14d87841e07dc61b4d119b6a34441628d869fef3fdc1488293114d3f9604180ae851b3f941468291052621827ffc3bb19613ff602e81e69feb30dc0fd8c4a992b02f47fa46bf8a422e7435f8544989b0f2c6264c89991232541db8c869fef23041478a4e874b0e94459827711213f967f2828d10d51c1e7fb89a3060626d2360c6c103a51b1636287071d513fee1fa805d0765252e03f816f0165251e4a3894b12851d2e3a584ea9ff30cbc121494b8732252a7fbc307062226727fac08104d91d360db874c9d6b3c3c75a86f28e9b19dc3a686f29dd33ba40334ff38b1e100a7f8c29b10fd3fbe7f78287050a21ca7f7c991053621ba0bec17d01613fb607284229fd7075c1184fe987e21d6a052c5cf0be10286052800301413f9e0298ee49fcb0a3c14589729fc70a6c4d64fe19fc221cc14b885a9fc30a6414d89409fbf3c2427547618ed2) (ReplayFast.packedGroup 6 0x2f9a1e6c6bd0799411e26d84d7208d41ae0978b32888b111477c4ea7885a0e2c753906789ae13642d3840c9ba700e46e9505d8106008a82bc12f16493f3e26d84d91f9d411e03c83c6a06f3a9c819503582ba1302819c4d709b203542074e6580920e826e9c08301592b8628d8ae09ba3009c0334daf86d617643354d7f8ade143a59bc08d166d312e02e8c4a999735fc12a824919952a360078a8c9b0b39940f54d299b0a0b641618d289b4f3c7473e818098b337446e983bb18b121be04d886e999f32dc1618cce9887310c6d38daea03f04e40989030989714d41d94c43989631041db8c4286630cc47ba4d859a1e0b146c24fef8b0a3a247f7826ea02b3cf4155416789161a9c0b35013802a02f40f48e889ffb1d6c7fe83d48b6f16dc2d9866aa013176c33585b708d9401e130817ca00b2cf43ad8ffd817a09c27fac443071d3fbe05e82429fd714ac0f44fe18b5a16ac3354f0d84323c327efc61d067d3ed62ea85d30a1d3e1e2b8850e9e9f19fc78b85d30b8618424aec31b0ef121ae2ec8fea8833023c0bf406d8302023c495406b8832129a000c06d000201aa42ec85d12ba21ac14189729427284c83e4f15875e3d3c767c5310cd5382e7b1855094430c1c44048ad91b222b24a9ca211c1521764a9829b050a21724a9c953050e2182746c41304e6163c7a74e5b884e10cc72d4e8781f603d41b68f130356051c7934e4d9f5a008c789805104e526364ba886d053626326e1c1ef0406370a00cc011003201ca708c10d027537fe2d7841a8fa314042a8429185221f4414d828f13bd0a4614888aa93833fdc43a8e8d138136d646e828f13d10a46469829110f117c629d85f08fa326bc8028a5e8d4726d48018a6a819f06cc06786a306e51f3e3e787d1004535d628080569acf014c039418d8dda1bac36d86e1031a0b8a69dc54901690bfe08682fe91e714a42a948e184323f72332c8e111e60a1447345f38cca17ca0c5c4ab031533e6336906a99bf186c80f4c918c3640ca629c5e3202530ee29a8ffc986f15947da4a2f86b63e1a4b0ccdd19ae0edc66a430d92c228bc1868a5c945f0c2418a8a2e861b0c3450e4c2f8a5e402260bc3f51d9530362cb905697870a5c142895690832104422840b107914964d685251201283e0298eca8e7b09f450741e780a2079a37cc4bf0e7a1be25b7cd9f085a3692533c43119d9258e1858962942f14bc0f246658cca09f414b8a168be717cc4b841ff983607fc6064a6392822544185893c92c3260c4b6830b12c1164629683f50b21285660883bd19a9282660b83b71835281e1de83b91c99280e15289b2940336641ee8d9c93e33c5459e49eb8866109c648495ba06a40dc7fa491b8892190244ecd351a8210b469d47df862a0c344ce41f58fbe07c46258c3703fe30f20f8c1f5041607c462941f583ea31ca3efcdb5042a07f41048d748ee308340f98dc283cf14bc0f341f583ea313a3b3c767087210bc70847679c0a10c46ff46ab8d5630a4617842d18691aae3558439085e3242355cc8708623202332ca690502280a2f9c98b050a256a2ddc5bb200d15de545830b144d14961a38353134d13a61a68a38854b0a944868345123511766b3842d1aad0f8e28d8fe086af173c17042e5877233e20b1c6ab02c50a961a98347135108e61288a08846308cc0a483570679045627483e30e3e1d1a085d0530ae60b94330823103be0c5c8218eef021a08e47c781bd0aba042c333866511261fd47f7859118ea11f47678e7b0fbe284c2d882a5022a02fc2e081ab028e022c08184ed1cb2117453180f1097a280452d445d85360a0c1888a0f1bfa337a172d0530ae6100444982391f1e220423e8a130b820c1c2e7865d08ee2234083857705ca2f0c1518f650dba1b5c399876708ba1494204840b0cda299c26183f1093d0b96183829b05060b944fb8767054628522bbc89304723e3c46c8477111a414c08588811fde11f41c78a130b820c1c3fa8c3b06b23a1c2c3857714c617cc292866d14b602641c390290c7233ca2f9c7670dae3e840e689f10b2b04e41114577860e0a6c3388283122617cc82e4239a0a615cc11c83170cc23bbc11881df20863e3c44987f51fde31d44568ecf08fa06a473d85b120fa0e1c2e08e051c8e0c4429d88b28473414c2b990531f1e227444988810b9e2dbc50387f5021611f40d4907d0b8222b41c783870aee17b445987710de241fc11c84cf06ba27ac0c38131068637ca2bbc5770b2a22b27c7d0531e0b15cc2034c7580e208a261dc65d04720d5c0e38f8e8dcf31d40668cde8dbf19bc7ef8c3a8c9f15941f883d086cb0d942e783070546193c36f86e71e3206360c68326847319743328661037205241ab8f8f02fe0cec11c80fb01ea3c9c0848f9100aa030c118904f055927be4f788569d7b06d475e49eb93d6229275ec0991d793a1e0e382629a57397c58a4a01850e0a6c4fd8099097a13b465049ef909a213a4f5c883113d22064f588808217414c2b9810a911f131476842e5850619c47cb89ef0bd9077601c80ac821741e450c90530cce197433286550aee224c3fa888f037a11f469580a9014e133c1ae840107e20fe4320847702160fd481981ab1f2216fc2e4888d028a14342e6802300de017c80a81dd039a0c0474389eb020e280417286dd0dae1ccc3b3845d0bda)))) (q (q (ReplayFast.packedGroup 6 0x9c23c7ce0f102a1e3c558880f101a33e4717880b10221ec44c08813078a33f43e68cea99fb20443d8801f002602bc1ae847d0f6d33ae1be837f070233d4675859f076e33f2408c80b101a1e3c00f837d0026056404c80ad205211f44084e2f9c1e2054558880f0f1e203400f837d00260e0426784c3099a1ec405688131022202c04c83c5070e33aa3e6c09b0ae61f32707c4e51acf2ac41ff4cf9956210024c0c4c513012ac62c7837f070203141fd44318862355a557ce13077a31c24b4c37f0702160c1fd47b78fae21d43db84770f751ede3d9801f06fa004c1bf838107fa1ed405687b7070e0e646748e3307be38ba43ac87512d120861c08383103a208c25883c51c9e102c23b88209303052c7b44969837639a476f801f0a1216642b9824304e220f43f3c78f0f9a09e43f3483d907a1e1413b8788907b0a3c82647d790221e5c41e828f0fad20f62b989688fdb1fb4143883c92d30a6c41e4875803e004c2b980ae895b12b441445e3818a39ca271d00310d110160dc8f90865321d414a89aa82333e04138401992d200641948a0f09c6046427f85310a6a0e6c7f742f191fa0a54425411989c600647d98f6712ca178c4b48eaf0ac6234c0628405048604641b682f102720bea178c13505e125a62b9832891b706e481f48d388263d9c2da4329865241a42ab4405801a359a194c01906523d9c2da83c188ee1012194c329082600646178f8100c20e5c23b83c091673d1c4c043c188f2253c77383c1131621a414d8970878322d446988b310c621840db83c091a725cc4b48311207922ce0da829b078225aa458c8b105aa0aea458c8b11a360afc68448b1857a0b5c6c548af8cd6125c85d470d8c6618ac33543298032370c6258eaf0456104c4b281190bc63e040e2836d09c6014c030839706fe04bc09c847908ee04d423084731dde06ac15082f101ce0224011803d116a33e419488b311a50ca609e8297053214f4453889f11621c347ca81b10e16213c370814b0652185445748b399f2236c55788b311820c542a08d3f1c0610bc7074aaf852a06d485a8a4e91a72abc4698ab1150206d485a46839b4607ec6b940198d061d7c3418c3b0032370a6d8c3ef1679222644489fb04fe22a200cd0bd1fce14a400c84e306fe15548588db0a17b1a0c05d81f703de04e459f46838d0609d285dc5b7084125564b5828312a9255e4ab88648bc714c42f18fca8ce73a440c043c18ce614ec1e050b58a820f02858c5310bae3f2a6e1c139074b370c1d290b097d30f841ee8be8877f0e1c1df50698a5211e47e54d29892e1162507c583141d2bee6948afaa03315742af866aa0070a3c4b8495792da0a0c4ab48dd8a3623727a3c5931b6a0a6c4324a6984d23d1c5bf48ab852e22aa46dc8db052a29a27f8ced50a1e158c13842f185e24062792c6510b7926367b390691319233614b8295119936d645490b512d9215e42b8283122526363ad826e91bb00dc792838a916b263446e8299052e22d246ec8dd052a29aa351c6a31b6a400c7f84a5f91a6297c4c350b99ece1d6a52fc29514bd42de14c829b12dd27fe4ff88cc93fb3cec5e7488b911609fc13e88aa911727f414a888aa15b158c8564e9d84ba3e22502c079013d22461308e9c8ebf1d7c5028890a16b0a6452d4889852a09f44444a0584fe09f4459489191220a5450250b3806a0e22858cdc31ae207ec6ca50af928a26b414a88769b87081c6e1485f90c20c2c42f49ed84ae27b2856cb7f047e021413950938ac6097c624470d8e1a40826d8c67921252bee57d8db090df21bc43a50ab87de312a24ac49502da134a854c3ef1cee002c00680d30765429e1f783b2a14b0f9c1d150a385860b5416c8d2685770aec16082d31bbd0aee6a782bb1a6142860eb827292bb17644ae45f18b9a17c2695cd2b1d29427e23b8fca9d47083475140a380f205841ef80a2a13b10cc3664f418a0e10826ebc2a31bad13862708f40a13714042aa50619e7a0ac278dc13f06492f4e06d8103023e3c6a560c0bb03f22b0244ec649064d08f611e808520c11d9e3b3889c83cf19840f382fc978715841eb4bb38a9a143a55bcab715c92dd632d846c8e7b1cf44b689fb0502296a39ecbc30e7a26025a3c5050aa12bee6948de50582356a536c4ff0aa128f61f78fe693db00b40ad80a280cb00a403249db86d20db453689db16d62dd451e824b13220d0c4c744198832035a4edcb4714da0da41b689ed16ea158c122801d13b60da41b582a893db2d1c1a0822b04c6023c4f64a6d97662d1c31d8bd314da0da41b58f7115f51a0e2b9885c8387070c03b86829a5b099c11746c18d8234c42168d2c8d8310e42178dec845f01dc84d84f509e61b04117509b839605ec35984f90d9208ba0bdc17b03953e0661d80c518951a9e0a581bb098a060a244c4b31f021a9c244458d86da163433550958a520eba82ec4c31d09054e0a990948b5b00e482e44a38b5a16bc251433b82aa189c19d50998a523f2a84bc5af21070e048415095829e008a849c5831a7619aa253c61b094d3bde0aa8ef68c47187c311850ea12339f4847cae3211b0b645734ea78a2e3a9a845c08b07ad42265e78b48a10f411c0ae8719210b1cfc26050838ac2143a2adc031208e1c4c1c4407b89b6135c03d855b06f141fe27f8574a0fb0b445cf507988c2) (q (ReplayFast.packedGroup 6 0x4c0a188010c3a006c41784af10521e143e984a70c8216fc2b985eb0a7620c2059c22d003711dc00981650166004c257801b105102ce009881b002602cc1cc882a81670f9c00984af06fe0e0c2768e4b1052007c2598320803f004c0a183810706200477b882c8037399c009814307020e0c77b880080271cd40c583e502061cd43c284af0a160df41c085c90026170471d4013850a15cc39a81030a1612bc2e4801b003e0e1c009401f848e0e041c1801f1ca210e46b080b319f618fc12b8e24803f091c1c0842d085e35940598cff0c7e095c713401b86fa0e041c18e371c9e10b472a40138042006c00f80130f9d02ce0bc80b28317040c39a84af0a16102c21885c9031510c61be8381070613b471b842d1c9d062e1c084ed1ca9040e0c5880f02860a140c583fd086213b40814431900a0f144014103850a102c39a84af0042007c1be8013090a02b427584ad0c76040c284842d086112b6142861d0d0212b4320448586b621d2205c2850e6a050c25784a9096212f43db87cd100a0d6c3de418b8e6a062c1f2c4a90f9a102a0c5c73502860e041c1818b090a3bdc40383e5070e1ffa1f2c3830286137c3c2866f09ce1d1c38f83e50ae60a121f2c38307023bdc3d787c9013a0f920c5c5030315142672283dd1a0d140e1428969033e0dfc55884af0a16008400f85090706140c30e857304820cfc25ac4b50559140e55881430f1626043f1418b850a1cd40a18785095e142c281866f09ce1d1c38f818b10061b7c26985c906b615cc2e087d506fa1ce41f282571c411ce61c3881c8dbf050c40182850e6a1e14257850b00420df400983830c3a19ec2e486410b820d6c0818e5883171e1439a83c50f1e062a281c843078a20da142c40707060e040a1828510123bdc23b8735108a12c441284ed0a051ab66fe8cda89d70df41c083831c9e38f41ee8d00896b2c5424144ad895e142c2e444a78f0a0d046d5448b8cb61902205c4b70962210a142c7e7050a0a6c67c8788873b390c67883df1c7108b6257848282cf170436f414382860e0c26f880f0f0a12bc0b387c10f6a1ee43d6818b94220e720b3c1430f9a12a4407878502ce062c417866f03623c1c3a386a92089062e0a180130706137c25780210fce040c0b3801f0286004c1c184df015a203c3c284af0a1617241888ec71b121e720b3c143094e04f44078785095e20ec41487970cde0d2c75e4143831608b40a18167091612bc41484b306fe0e0c40d84771056102c1cc84ed1c95122e0b383e70286062c190c7930f6a133c200887506ba13ac3e941678286062c0b2c82715620ff43f58831050e1e4a0a1c22d031612b40a18401156212d425784ed02ca059c3f6879682cf11dc2814165904a1fa41438790828712b4116818b003e004c0ac80ad07fa12bc1be83830fce0d1c0a1847702ca1e5440e883501320e1c2058cec82cb12d41e2848b0e721ab40b280ef09da0c820a1c4b5028620cc0b38796895b08b425784ad09621f5a256c735095a1f9a39ac4af0fad12b6116818b095a133c23b850310422ac43f482830f21140e3c284af06fa0e0c1c387751c7a102c41a83fd10823b8c29d8e42895b08b40c5837d070611dc3dd840b09da38f41c387b286430df41c083831c6e393c2178d62845b08b442287990fcd08b625788390642007c284837d002615cc3ec82430f3602bc411882d01360e1c662822d0959062e203818b0a0615cc3ec45038f3609e4256c7810fe1062e20385030fce12bc2558f0f0e8a1cd40c5848b0f522ac42b9883c831712bc255878506fe0e0c414818b10562c543fc830b1d6a15cc1a287d2895712ac25647a98f0a12bc419818b0ff60c2c2b98eb5068a1f52281c4070fce142c28485030ae61f6c147879c8f47102c817479985361e6a3c7c37f070617342e787fc8f0b1f9c3d1829b108e142428585030f0a15cc3ee478584f21e043fb477586fa0e0425883c5070e38da257c7e7095e142c28485030eea1f742b984af0f460a6c4234775895e0a3c3d144af895e11f423983ff0fce2ac43f782830f3117c623e83fe895f131c257847d0a16142428185f10ae61f6a2f8c47d095e1e74275c28f0fcd131e23e8406895f19bc2578785048e131c00f8013015e1dd42f884eb01fa33ac31d81868be309e42f88781851e1e3a2f8c7eb16121fc2275c5f1095e13ac3c247758be212bc3c284c7095213443ba84eb89d61e3c13c87aa8eeb025c80b835504f21e3c3ba87f0895f131c3cd87a9095e1e023d4c5f102b213ac3f347858f861ea43c247c388fa101c2b9883f0faa2ac44c087c68f5311f478245f18f22383c50644eb8cde13ac3a487690622408c36f85f10b7e33ac3d485730f8533ae1be838301fa333e26884588dbf06dc18886de98bf19bc62f44c7898e1f32257c4af202e1f9a584c3551f35284618887e693030a0c3f3483f87ce0ffa3fdc37f07061fec58a88348f5b0dfc1c185cd0b9e1eb23fec83f162a1ff240ac61d0c81068e0d1866a902700dc28d83db1612284217cc5d905f1105626c84d708291bde28d86f6845f00bc11748118b3e15d23fac51b03951f9e3c787e70fe9129e1c08383094d1f9e3c785730fcd203e26187cc901b0d5476642bba1460aea3ffc38107061ffc77b88228f5b1eb458a87ba9017333c68347cd87020e0c5ab47b184ba) (ReplayFast.packedGroup 6 0x371c01b8b231b96081c28f83b7039e0f6c7d48dcc88d33ddc0994391808202ba099c8ab0265092e23483b0839f144c0e7423f89ce092c12b8ca8826740ec2a5823f048e0e440478a231e3a0d844438133108a092c6be83bd187121166d183bd187d04ce7e38133024220021c8c54b048e21d442283910496095c6548c0b1f120ef40068e77195d0e462a58247195a30fc12683bd1aee36641c88f88910f36641258d7890eb368c12b8cb8908b04e411f4279808e1484109802b0a2609e22a5c8ab0a9609241298a231e3a373c6e3903b077a21d462b454b84a6095412384b91f12003473b8ce119ca08fc81d83bd0272304a13cc6bf0a8a09e4774423f848e08fc2a5483d85a236922a5c83d0a9622ac114454b910e152c6bb824d195a00e45a18844910f221c455c247113b167c4cd48878a9620f41148875849212e401c8b73108b091c422485d8abe1f8a423c7b703d5152e13d859f107a091c12582530a962ce412b8ca9045200e4422c1350246210e40080ae8fcf19fc30e87950cd61f9c2c087968a97091c11fc563047e3e240448b6b04ee20f413d90530a9619ec30e82210fd621063db84ae907f04d409181aa8a9709dc2a5859d0fd612ba41ec24704e920ee3cd81aa9073037c011449f8c46127a00dc01b05fa149c2a844a58cbe129241bc8bd0506292a41ac02f140920b644388a704fa218a24dc7ef0559054624d81a2824f0544011411b82a20534011404f807e046c0938801105a02b40b4804e90670664791483186d604340d547b586323d6215dc2bb0f6a3432417c23b02a23cb4138482d84ee200401f87870159117e26d836708bd20ae28d901c80b3016402a81aa9053144421c8b5e8f77169c3dd4119985e046461d482786061bca22ec45d104e35a42198d54904f109c2148d5a88bb11746b6482598763f6c18c8e948d6302240d5405b8d62016a3d4c6b10f5112163588484894f1ac425348238d624052410c6b114d119ce3588672903b1ac480c481b8d6222ba40bc6b12175101635884048e1b1ac438648138d622f4a407c6b11d0120363588b26847b1ac411e48098d6241822c6c6b10b19201e3589008900b1ac464948038d62382a3c9c6b10f25200635890648b6f1ac42db47ff8d623f823fec6b11e291fee3588d848ff31ac46d747f78d623e0a3fac6b11d211fce3588e6e8fe31ac47b147ef8d623cf23f6c6b11f21039635880e48fd71ac479f404f8d62013a30cc6b10c311dce35887728d1f1ac434745fb8d6217ea305c6b10c151fa63588e8a8fcf1ac474747e58d623ac23f1c6b11d05036e35880da8cd71ac433541ab8d6206aa3eec6b10b6e3fb23edc56304ba08fc2b58ec88fb3167c2ab47d78a02154a3eac6b50d0e0dba3e9c5010b911f3e3078f0c890f1c04392848687b32aec1ec47cd88fe0c7a3e5c513006a0e323e4c01500e51f1e283857483a3002c0e847c58baa174c3c747c3884216bc30b864089bb0da426e867d0c3a1ea23e0c4931a511ef62e8902e8f77035421784108f730b64692406d8342066c036405b80b63a7a2b5c08d0ad609023dbc6b11de11ed66d282c51b051ece06180228f5f0a3c431408181022fc23d6c35d030d1eae295821b0aa51ea62968ece8027004c7f847a380263daa3d0c013176516b600985ac8f3f004c7c346238026188a0a9c01302a51e760098e4c8f37004c7a44799802634ea3cbc0131e9d1e560098fb48f27004c743479180263c7a3c7c0131afd161e00985868f1b004c7c5478b80263d723c4c0131f4d1e1e0098f2681ef004c07b478580263b523c1c0131e2d15fe009857e8eef004c3bb468f80261a3a3abc0130ead182e009860a8a1f004c76141898026062205ac0130169044600981108213004c08441138026044a011c013004512be009850e83631bb437586db0dc212ba0d1c1a1034502ce0d880b28f03109c409477586b23cd23b8c3411161156e1ee855a8a1700dc57041f18a1607c23afc0611d251d1601b87f48383070456047398a2e42720a7c44f071d01ae0a7806a850b02041424735802609942598f12804b16bc012471f86ce3df2285c2090ee109de13b84b30a1615cc259871f05060a1c40b471f8f3e12ca285c50b0f9509de259827704f21e3236fc3430606375a285c2830f050be618c82f88a1300c45b145059fbe0d7a281c1c50a0a154c275c60f043d12ce25981c51ece071c7318400896712cc3e287e5051e1e1a273ccad049a35da25cc24904aa330a259c573096512d630d864089671fcc3f2829b0f0d12be44e82e2895b14ac10d8ef48957118420944a78bee180433544858b3216847f044318332067c267835b0305102e01e807287cb1d7c42e439b94be42dc4558866870736d446688b287030e0463b83bb1c3d0e061dc83b718f90dfe28b838a86fb0eec6fd433195f641d4697432199ba0edc66b428584b60cc2116cc6d076e31ca0c5c3b9077a38220b2c6b10735050e2e887a28207120420340b389724112009c7e70166120400940b39ace20f42b987a080431974320401f877a375200dc5d905f9004e00d801302861e14257837f07020e0c0108801105220bc00f881b0f6a3bdc0a084ab18be06c4269874701661aa458a810f0ff211b42e78653101a040a010c01302862004517801b095e142c010837f070612d2081c01f0282))) (q (ReplayFast.packedGroup 6 0x161438d491b8b0a0994259836d0a95234e2db8458919b328c60483bd193922ce67985e919e122c621784391a0522be2db888781ca3baa42ecc9d194a10b464f4829905210d421b8e049053380421c8e148feb10cc69e46738f520eca2b3c5671ab230cc1dc8d5c8acf159c1de83b71855159e61483bb1aa111ae2f085dd095d04a62b3866a815702ac4148221025211ac24081ce88d7091c1b680570d0609a441f432f865e09544b0432f9b1e36541db8d90815720a411081d903ae076c0948ff700e23edc12382650966414c1b680570c5a18d431f863b0cd602ac7578271189606640d2832f06be208c3c98330865f09c40cf836d065e11dc0e740ab86da1a0c13487f5015611ac1af81b90ce511ae13284b304760cac084879d01da0cc423588d2815709a413284b31de602ac8494829827204a240ac039010104a611181db0452091c0948db304ca12cc1b6854b0abe13e200fceaf1896310c124801e825308a411181d903b63fdc02b824720a6205478e86a30c5a18d431d885d04ca12cc1b6856304d212bc09487ef09c2104c81848158452088c0ec8ff700ae091c35188150c7620a442ec1cf199611f42e0829090530db402b82470d0609a440648158c763ddc1349093065604a43f6cafb07960ef469747bba15a09ba3d7c563095d1d766be824d19710cfe135854a865f19ac19f87ef0bc904a613284b306da0474094879303560cbc1af471b86da09c44068683865e02245bf45a78c5a18d433544f98bfa1834335443188621542273ca1b060e2942243cce5110e3382234cc691be60ee46fa443190ba152a208cc1119aa0ee466b434d92420d3451d401f98b2104400f8c5a88230edc1dc8c5c87031e54308436f813a026c42842f3823e04ac0d54279870222cc70c4257942a3372099c1cd01761fbc179881d095d015e02b8133048e09e47b38c9504ae0ffc05780b11cc63a2401f843121250a4e6d9826e8513067c0cc818284f3015c123813304f202c42c28ef3015e00fc1448eaf1d7e067c0cc8fa903050a2602b8247115d09e602b8133048e36cc7798257880e100405780b10376133c75780c5007e3bec3f6909284a7196c3288610847f1d5c3f141cf9d5e100a02bc253047e158c123881100ae095c129823f0ac6091c65c81cf181609e41de8caf1cee053c1c78575001a11242d0881516fd09e60998253047e015c12b81cf0ac6091c13c8caf1cee15d40068b7f0526158c13b861d0b420e3c1b68841123509e6129805704ae32e40e78c0b048e0a2465389c10b2609e2144c25300ae095c65c851304ee04cc11f81cf1816084c2b1836d048e09ac4e085930b42210465d841119620a241b744118056104c22d84ab196a169c21683750dea1bfc392869b00d21042144c75d05121bf42db8375085a32d2144c02b0eb21d7434286fd1f7e0dd4414845b084a10b464b841f1969073e129805704ae04bc64b8139059232aa02bc253047e158c123881102660a247b38253047e158c1b682471b46073c2348c3f0776366c8298273215a18742ba80570b421ea2234c1cf04a6368c7db8d99076e366c029813305123d9c1d8845b04a608fc7e88d9d1b4632b4289812f08c234346cf80d5085e2b7c37a8725090e1eec6d086391b49073e12982891ae6368c290868302663d9c656823f048e073c6cc8e77007a0a4e111828a8513094c11f813304ee0a242cf856310e90a2614482531b4611a46cd83bb076e0a4c61f446984a608fc099826b04d2158c1b68277048e14d42098013016a15d42d084e08513094c11f8563048e204414443c98b3e1eaa144c253047e04cc1358269195a158c1b68277048e368c1448c3f0426033401385750b2616844208da50a22406c6cd85351916104c27080128513094c14482939f6e3662144c2531b4608fc099826b04d232b42b1824700620a241e48d9b0a3e073c1fd808d166e0a4c45b809d07c221446d084c90c723e645b788ba839f00c41c289c10b26073c3ad8a00879300c428983851fa2312c6ce8a0107ce01e41c486f50e020f2427c81cf0b262702149c2930136073a145c7af05130a2414588a684a711a412984e70266091c45880b11fb200fc744819f1ece1c6c1ff48b39c460ef463c48b1848e11a412984e7115f168484981330b0a158c1b6827702ca14cc25787ef115728bc058471b83762d922ceca49051e22ea2a2c1b90e35102e6fc82d91a65094e273859f04a609542058cbf03de04cc2738e890182067c7b384690ac6091c7f7858504ca339428a85a10fd615141ff859d18260eec1de8ce319c20ec4237838e8b3b09dc3c18fb709ba3ef467045458a42164c2a286bf0eb2304c73c825919c63ecc2988164881704cc273858508d2158c12a825306da09dc205859d0a5612bc3ff88aa895b12b410d8f110aa9102e129825519ca04cc273858508d2158c1b682770cf6210420581db0f0622ae3f78e6c8817139c33d81330b0a0954129836d04ee102c60988ab0776338c2098535191613843c148ab840e1eba420c67b090a18a44204887877a304a205c20704aa094c02880190816338c67083b70f5f1ebc4b5487586da09ac29588458aa2152e3ca860a815700e405581090809139e2348563048e15d225cc62f0ffd11a6124825302663abc25c84691cc6312c6e484e70b3e3e8a273c5931e3a) (q (ReplayFast.packedGroup 6 0x3352019c037006514fe2a0853f14d51c6e29f89728ccb19e41c040d387de034c7d9433b86d61c6a140c98d067509f613e8281052e19924fcceaf1dba178a47ac03111e900ce017803319390cee59b833b119109f613e892092eb145480549139cfe3b62488c78504e514fe29f853b12e909f6332827d12250a06332828112210936317824c9307007c85746cb8e861b2c7e4495992b2260c6d683df195d260e1ed83dd196d25666598da907c236da009c277002508be128822e8f2706e43c948fb869e23ea48dc56d123502ae13480aa8f473eb43d14957803e2e0a3c4c2770f111dde13b8776853f007c14f429d803e0a723efcab10fbd20be05e882e8d0700dc7cf450b803e142a30fc25d0d0501ae30f806a8aab07342aa45038a062d1a244c34b09111afe10086be911726bc4a4829510f122264448956905b0b4c16a8d408f93222c4b788670506256213fc82d04fe0a544fc45a3801a1f222cdc59b0b46068a088c2fb20860442469c8d3038a0bda4b6c96d06220c3c4c1496d92da0c4c52e4a11885628447204791a0861e42273c4e7060628a255dc311060e28724c4ce011c0e0ee463849639312258c4b74ab781ce06aa558c1f701751f7e3ef80ba941b19fc308449f8b6e127a397ce59141a1cbc22e40e581ca205a534c9db17d224aa4a9c9ab0622270a3c1c5c112a5138633d8783016a138227dc54f09f608840e680bb0cf615b442083808b03160413b879694bf0edc70942498cf6073405d81c5049125a64b4866a82e70dac33d8172942b268c61e81f91ae1268e0f782050406313a3efc1ef167d1f06196880486630cc44dc47698b9e1b6c3b482e1057e17b2052c0a513391ede73b861b001a2f0a184c7df136a0c244d1455581761eda252c9ab0e9a26fa250c54b0aa90d4e0a984a0868b0684252433d868a0d4c48c43398f823f5a0a6c33d029a126c19c4a09956e24aa4a5c153211523d601a8c968a6f177c29b48e386d206aa3f2c8f511c60c2c47345698ad219aa149c01503c5092e02d824b03550a3629385e484f702241218241029a16143ce405f80be1e6a124c1df02e715b405a871a80af073405d862d108d007e3f2828d003e091c3f280571412086c4a5829280af252c3f2801f048e09ec02b82190525015e00f824700ae1f9413d836d0492087c3ab81729413091c3f2899a9297091c3f28b5291a711ac17d482188d63bba3f9c2770f051d5609787548fcb167c00f47a181123fe23b9c03900e51d763ff88d28eab04c410f46258112090a310c08307f513f603f82f28797344457d83b907950e462198d34849b20742ba42498c6a18b440141739b66203a0b7c6210c4a1e82076c3690cd61f94410401f848e007c13a824700ae05bc076803912961fcc00f8f1d200e19ec31684fd015e05cc0bb807d00da20c40d584b302420882076c7f304ee05bc00f8057048e18b47db8249049a414c1c880ed20750e4602982558cf6176c335424d8d06158c81c883e8493091c5b58255049209341b042559672095457540ed82de3edc3ae8391076e03b41248255198d05be00f824702de09d22edc7a9076a176c3c143918722092412a8cc4865f16dc775416f82de1fcc00f8057044608a40e680bb207619ec316832f0f6e1d543b9475d8eba092412a8cc882df1fcc00f8057044608a40e680bb0cf618b41978a090f6e05cc0b787fa9413091c7c987f3003e015c1118229039a02ec33d862d065e211a502c7ff0b91202e02c81e28fe7007c13d4773803e088c7ed8c4304aa0b92197c057048e18b431a832e89671edc3fd432f839a02ec17790530cd502ae5c7819901550a2e812841a815740e427f87fa803f015c055801f05160cbc731867b096618b43b9401f8156007c145c0ab0519007e145832f1cc63abc625801f1e3a281412a824d0eba03b41dd8c388967161413284b306da1d862b6867b0c5a1c6e235866a89c70db4137827100aa26021d2cd971b020b1468542e58e3628241de82e4865f015c3168635048e158c055894f0ec202ac02b86350c5a091c341894f04ca12cc2b1836d0b0a19ac2358a01063e0e94182863b0c7e0cac1ad80b10fe63d9c13980c11016138c23e828b0ce60e3c197480b848e02c4811880a8fe7091c05880570c7618fc316863506821fcc0de84e30e9a202a3b0cb7f002a1d82405c96d11ce027425d880a874b0e943b98f9c9403161413284b306da19fc3ca866a8ec30994259836d0b0a1d847f749818f6e07a23b0c66b0f6e11ac0f4471b99d233c41dd8c148b3b0bbc33543918ec235e2076ccb1049a35ea055c0ab0e36398c0ed8ebf017a06940cf858504ca12cc1b6839100e21e7433d87830b6e1fbc09780ec87232804055871b1cc6075c0ed8ebf00aa02f40cc819f0b0a0994259836d00ae091c1af867b0c7e18ec3c188230b6e1e1c0c08391003e11644c0859c942310d422e4a0d88ba10e472c4a05981e09243ae8fff18152806055871b1cc6076c75f819f0b0a0994259836d0cf63f7c3f7878293032bec68a845d05821b02410c621095d1c6e055856306da015c12386830e3620847f78e75107d208605582470e3608ec2c2826509660db40388109027204d43ce8821044125a627085df095d117e28382428283050422f4961877a0eec7188e35085238ca38dc24700ae088c13482290156) (ReplayFast.packedGroup 6 0x3960728fdd01ca183c20380e50432154450c85010a523c8427684010cfa09ac55a8641162218741578a4e81cb03941f281e3080e039433e857104ee088c0e680bb0e4609e451886290aaa143c3cf810b09711c8e2c88fdb19160cea072c4070e460392504c2331eed27ae74680c1018a0ec2072c27708023abc7b3858f018a08cc2408571063e1cbc0724723880e0db413b85710cfa10047b3858f018a076c3c480b5097219044b484c30e45233646689ea84d70d740dd84cf0cfa1cdc55a8fd707f6067c098818283c709ac0f18fdc924735941ee8ca483c709ac30781e304be09ac10c8a1915f518162378f6c83c7078c1358263161a181431c8b0913b6248c5048be9116d2c361358219080e183c2a88529156b3de455a4b098c5218bc4014afb84de22b2575d0b911912b2639a826c94ef1d6c131426b915a09dc135840706da19f4314840108ee03147b3858f1d1a0fec2aa84b9210509ae13581e384ba078c20045bd89da1172135c8ad04d60a5a072c36d037a11f433e8481101a0c7c73082ef03c203942de486d88ee1c8a135c223080e09dc0ed879f1eee19f41b6826b0fde293a355c213040e31020fbc6ab019a07da14cc29b14a90a5e436829911820a5c4534a459d5e2cdc2f148b7916e29dc14d8a44956b098c33e84ed0c82008430e8ac9119202141fd8400867f071c0ed833e949f04c415d48e58686239217fc46b05fd0a6614c8295149d1dde7578c4b0eee35d413645bd8f3e02d42de47ad89a21eb2540d0711239078e75788ac82ff067c0cc817e80b307340f180bb00b21dfa533c73504e10cd60438b3c85d70bac1768335034606aa50bcc3b03c6285c02a83fa8f6702fc3d94a61923e0d2c51c4a3581fa1eb248bc343122d24661a18918804319540104809869a2022245c65309150bfe17f831e946728cc51a85d1156927c64f8868c8a6f0ea429b4a498aaa1e7a518c6ad05aa310a50fcdeb07ba3342503c5270e1922ee5248a81053622ea501c277016a190219ac1ab066a1dc24f5cf0312c6280c1de8d6b02b63412466c15f02c223324bbc5b7083d258e63d8e1d077a38a2471ce5b1c7e10a472348b19cba390c2168e56911327ac6408429190d218e1ef83e11c351f9e32987e690bb390c68283dd1ca51f9e32d866112d11f9664d83dd1a8d1b7e32d86610cc625a218ac8e3055907d66058215197105c63c38eec82db05c4421409784ee025c4ae867f02da1b7c2b987970ada14041c082ab0c7607d411283148dbf0da404b82770d7f15b43f346ad9912281c71a83bb1c8d13a61c38888861b03043c3416d8ae6165c04b85490a9e09dc18985f90c15025e2b980970372167c18680f501f603f4112831302da204c39a827482db025c0dc830d01f6167c112811f0626210c0fa82770ada26640b68edf1ee20c5600f86de82db025c186859f044a0c4c0b6827486270db413a430f803e25220fec1fd06220c0c518430d9066167c11386ac83ef07dc42e41fd943e0c1c53041f79162299c679416d81ea03ec0b6873505e5025e2b9830f1e6e167c13b856d13320c4c23b847d07fa089c0fe81f7061a258c04b87e51f5240a2189c59f06250c3e18a859f044e0c3a19ec33d09d2247a18ac59f044e3cdc2c9900112ee23a44b588630132337466a8c11197a0a0c35f41fd844e062c13a86ad01820ec20fbc22703fa40040fb896d070e215418a4313844e0ffc7b38274812f0c2418980970fc92b8643d809912152b7e4658097125d0df61be88ce900f043c4034abb95760b4415c8d269577353c15b8dde956f114c2e44aaf810a0bca2ddcfc10c4e16ea4c9c01f13252666235877892672aec52e46b1810a1ac2400c8011ebd23ae06f880486df0dbc769486f875e0ec427f8b0c86fb025c499422d87c22aba0c5c37d031608b21b7c36f10dd219600f89989037118c40d46218b0205920ffc1ff11d6025c432428180fa1882046c08d05011fd64148d350fea35022b4cf2b0ad231221bece0306fa31aa531c2c51bb1269e25c86290f521fca35fc5130d7d25fe47e809910e50afe15f82d71a4925f62e284ae927f2004056427f84fe24fa4aac5b7083507de0fb820f18a124fe4aa8862927b16143d1430f861e25ac188897e86130c24531448990ee272448089cb138e269c0d684888fd73c043f58edc90ab24f404e809b10a924f64948097118d21b6431896b053625f20cecc4b03391b7e4a0893d0dbe24fa42fcf5507f50c4e42f886c861f0c3c1898a50942b2854608431593c20c544d74a1599ba083465545d38ba63c024d1ca151346361a424c7f1095d0bf623582fc833b314c1d7819d0a620bf20ffc09d013621220fecab703fe08540fe8cc0958319ac3d485e4806b00ac01a8c24956f3374608820119790cce199815694233a544b2405982d60162205c40b1b191dc61a682ae8a7b294429e8a4e85771dc415d4a03940633bc0af8c9c940705840ad8d568e5f18bc314833a8e37158462a434d81c62ada152c2a5069a280a356c94f1d1209d222ec72f08ba10dc50845418c3a1fc229fcdfd0d5a15041ed8cd887a314fc38d4151803e081c46e412982520f42072c15101c92ac683685b111c7039c07188e3055529ae09483d68c23007c10183e28acb19e430841298aca04a2514d0530e191fe63fc898092e709dc30545419bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x17a02cc131023e01641b4816d0da101660978481073208a413b80f501f611f473e84f10cfa0efc2cc856d012e073405d88eb168e0214410881914ce01621dfc12f09020e64114894e8733167c25943158cc2199c126802085e300bc7e9869485d7069442f42959362271a0dac2eb0629064e00f89b6828719ec314856d0b2e12e442440cb9d563e947b94063836a242c17889010286240c09e8905036a242c47f80630326032c1df4193836a242c47f81431206064c065c3990195064e38587211096050c48180b9176624341f483ed078a191c326890911fa0a5446f874d109606cc387876d0e221bc40da890b06e617b41a085bf0969050e0da890b17660ff4486406380c604f623e81b51215018e0318aba819711dc4834063920a212c47f806311be23f43a88907027a032c27d890e8197241442581b5121623fc03188df11fa01843408751120e04f40de90530bce032c47c836b021a384440083110b82281437340cb920e23f4083830b0ce2136442581b306c606d4065890a827b136442581b306c606d44858301063a0c5c48788f90ce2041c065c5c101963e5c3b7873303261ef40a1813d081241744844751836a11dc48542f18902243a0dac1b505e11d3618084fb121e0c4447e41b59766243447e8f290ea21bc43a486db109606d482987a7050623dc3a6890f0ada0c44837834117a61b7c235890711f23d947d082a1039a2d0a5e9c36d0cf619ac0b280b503b63fba5d9c84b053623f23a6c36d09f60c0427c874d0c3a23ea22fc2a90556007422f48f5806623d25d4d0530a952e3e57883e117512e0e12e8a0296eb14a48534aafa0a6299c13a4a0b884e20aa176c66b05da208a34ac02f03950906014869481b703ec07a81c700461e6c5574085823e03ec07a81b9038e090400a80850f26036a120c24304821cd420248378ac6071c2c189690d1a3e2481c801504aa0fea346c9eb0bc5108e2db89690845150625785411891130e261868c896741fc5f1427f896609fa3e4c00f002e01ca063c57301c9013602680c689d320dc50544b389d21f220ccc5e307f6067c0cc81a516ea12ca29bc53709c10d9e1b3836314350a4e522829307ad2a0629b862292c332340048c189163404c5bf42f185e2237a444c88912c222c248bc41307f516767b3858f0b39221e63f8e21077a38b2329c6531e490f664ef853b13c10d2647d834907b11196232888690bb26b475a89cc9063180c3e841e584ee1f4c52481e48f531ea41da480b95020d4448b46018fa2172202cc80b00b23bfa2fbc6010bee2074287858b0c52129a1cec85d20e60e720d1c3f1034512761fd81a3811612740d1460d8c1a17f41fd84f9011620c219ec9cd135a0cf475a4ac18c5218bc56049a5838a017401144bb8696269211ec8750cd5049e25d82ac81b7047c0e380db05e6049c11e47fb839a02ec7088eff0ff529ae3018556893b12741eb4831893a29aa39ec61b204911b636f846c81cf16c407345f393d629121aac355209223fa1aac34f06aa247225dd04f093511460c58c43059e1ab21ecc9a5069623f21a6c0e9011612641ec433386d620c41a683328277114409d427d84fa1cf425d85f2866702241994b738aea36cc83f8e770ac2002c7bf453d87a214f2264c4c9030d0f4e24c83d28d571aac6424175816205d44214b6fa0a642844cd4b6b83ae3d9a307d05313360db4335449b8c1e126a4cbc01f132d05b6058803f02d928a6514845c96731f1c2e445e1967211622c6c5e10b192aa626a84d909b62aa2506ca0d1331292631786290ae220844cc85b114912d962aa81ea94ef3aec53b4a0d82662082347c0f50d1d238e3ca8a0c9163238c4584b638ae2152a4afcab712be20641b487ee8fcb1f946a14b5f8b8a18a43178a48968f15b44204ab79f1a102a51ac4d1146924463018ab68cbb09dc48846518ca2197229bc58b0a6d02ae0cf80aa9073072441c47af838e1eba250cc0d0941176e32985da90eb194c5024769838a21d2183c3070ed121060e288408267072409947c184ee1e7a32ec65d0f811afe1b486be92bf102c4af881882bf14940b0815f19312d0e13987bb033e36ea48ac79b03090d261aa88fb06922452080c10101f2008a59cc183028a052c21145259a6637dc0ae8cd2867b0cf42924b27935a403c4e74abb91fa243414d884a9363026443c487ba0a609bc4cd44b790f6279c14d89b081cf0ab415580e71dc112d633e84c30969045625b8114913f2c5c4af810d0809017e7348e0d00be06123c2c7350f0a09c241ec287113d1a3e0e680bb0d1d102e205882d957620b441e8d0c905b0b2c1648d1a8817102c4168d9705ae342a36fc6530dbd2aee16682c7059e353a444c88919051dee55d877a961b0d341544847908e088a57dce7d0f59127e6a58da105b238aa1a2c501068a127a44dc29b1135285e4b285e3142d2b26263838e956b131c1c780e4949f0a6c48f478b83b21e2a17fc2ff063d1c8e04682628c1f0da41544591846a2b221e5cfd704c5039609c80e4855f1ddc7ed41e39c6e394c1db8e4881cb0abc30782af03c6154428080e50c7614a450c8a6d04ee18b431a835906760aac09883ca8acf0edc63142af81ca09740f185710c7618b431a840708023abc2408277055e310c35682d90262159a157c5910e460cec135c223063d) (q (ReplayFast.packedGroup 6 0x1f6a009cd8b000237040668c671f6e379428586bb0d4207bc00f86f7012204bc698843513da37bc31f8dde800308640098df102ee00040be8cd1019a319c7db8de51b1604e46ee8051179e1ad4343829b0b26081c00f8407055e0afc6f485351fa20ed450f847507c614ec52e42bf876e3b6414b85e703ae139a157c0131be205dc000817d19a203346338fb71bca164c14d828711b227ec1db8a1f215637a210cc0131be205dc000817d19a203346338fb71bca362c5e786b30d920a1c2c9801f1b8a1d0c6f590ab080237a475783b7115905f60bb800105360a1c2c9801f02fa08641308f1d1bbe039473542198162008c0e7899082fb097c455909282ef004c6f88d8b0a2a081c0bb8de5003e1d1435a868720ee37a429a86bb0dfa086409c84131d2a42ac1578815143e05f210cc0131be2362c28a820702ee379400f87450d6a1a1c83b8de900ba14d435d86fd0002319c06683750e9e334421283b5215637ac1ed8def200e08640638aef05750a7e61d894304be1dda10cc229142105de0008fb718ce033415f40018002319c17a81770002319c0098df11b16081c28a801f0e8a0f8c35d83b70dfa37a429a817d825e0bba0bbc00118ce01440e28b991f6e37940bb8def07c20f6c6688deb00722c8c2b0894b00c905de0008c67173205dc668817d00fe01f441f417d8002319c01c8139112220620bbc00118ce3edc6f28b99011e287c38d8fa900cb0fcc41f4001802637c400f8d8b170e1aec3508001077a0bfc6f28deb1e3a334455f883507be37ba000c0131b1637c400f8b870d761a641038000802705f4633817719a2362c10280130da60c4c6f280cd1cee39f40058d31059a377410c88e11dae164c132829e802705dc668817d18ce03346c582050d32004c6f4804900c9004e350805d0a560c4c6f283b5189605dc668817d18ce033400f8d8b173242a47fd83f71bd620d41ef8be30eae37bc2eb88251fea19ac3298012862705dc668817d18ce03346c58205003e1d1435d86990d42096c1428de900ba2dd2142c0490772374212dccd11b1637ac50f883482fb14ac256417787220cc400f8d8b040a096c78e826102fa37946f783e311ba10d425e8d3102ee018a12dc33117320c4c6f48c4b04b6086461d89651f0230bc13882850bf6167433d855684b70c4c6f4805d0a560ed46258331003e2e646ee8e951fb60abc2c7828504b63a54407870686270ee4189439198ce086c1b0c0510ee50cc62cf88e110310c4e78e8de485ff0ef41dd8de5215237a217ec515041a2e1c1dd87d485eb3edc6f242ef9a621f2c85986c1076e3f346f442bf9e3a3342158c08b107d08f633d894e822b414c13a8ef3022a2dfc75782b0822b007c829885b12ae09d405880230162052477980af007e3f1c78e885b128206cc4a2808f129a0ffc33b8eaf018a3d9c2b18841047a15144a4868d07860452158c0b10483008c1ff423d816205240e88f67018a151434685f306723ab44c082ef05ea3bb20f9c66b094e3d440c441e5857e29946a041d58b62227a0d5c57302d3008c2034101871e3c7457d40f9808e07cc12040a79892029a054c4d909ae2a62053c7a10301008e01180a6810b20a482083911a81008e011805988fa0e3a011c023099e01b4042862d0b3219f413b856d0c760d7402c8c91004613c42678969015206040cf861f1d7e1f74667845d132d02a6042862d0cfa020c2b6859904ee25a43fe833b06b6208c2cf863b06ba01646488023099e2a342118ccf08ba007c1984085804613c42678277030e060c0cf81a1028e05240a280851f8e029c2cc856d0b3e3c740548629090a129c420872f012e088c15882fe815313c433e86410c2e1dc415d40a781061002042c0830ae61002041c059004613c433e84cf07fa09dc04181871df6060c78e819f034205248498085018e15c40548eaf0f3605a431482770bee200c05383fb0b0e162c2d888d320f60f92053c05d07ea0eac17e87ff1581021601184f1099e020c0c1819f030e0ff402c907f062a07441fd84770769020e1fe80591922008c267835d0c761f1c042819f028a020c2378b730c09020e3e3838f010502163e384f10302369c54686050107108422e829080b3008c27884cf0ac239c40c081831b4e3f5c75d835d09be0ff41f987c700da06ac23e8464804701642b08e7108fa13c42678023066a2c8c1ea8185001a0d74409812f102204c41148312804701642b08e7109e219f426783fd004614043e3835d030a280c2518fd6804701641f883ef07ce09dc2b08e711cfa11f4278867d099e0214123835d02621e7c0c2851d011e3f5c041803f09be186c25a80e1083e0cec4b4906d0046116c05d89db0fbe0d8402287450d661a1473c83a703aa2e8416f8b8a810b01641f983fd010a0db44cd408580b2158473882f280bf11940d540598cfa133c02c835d04ee017c01f80a70ae6100404280f908a604043d981698042280c1d683fa810b01641ae827700be04c4042825f0ae6100475784810cfa133c0b4865f0c82180411083e482d305a401f80f50f660bca042c0590d1e017e02c835d099e13c40c28145028e39a4240813104ee15cc51a80fb025e1e1c200805f134a0fec2f180210216079202fc57306ba100451a84cf09e206140d082770cfa017c1d683f5140602d411e405f84ee) (ReplayFast.packedGroup 6 0xa1c0728067186a08a4014829f2156248a033c2011ab6346c01b851b003e028c0e586bb0dfa1a0c00d817b050e039400c822109560116496845c8037006c61a817b04020a1c0728d5b166a140c02283b91abe23cc294821f0aa23fec5b14045803630d40bd8287008a03342008ca504be3abc46c4045803e08046ad80a31a36006c61a80370a36072c35d869902f62cd43b580671a3e0114024852b0eae357c60b87e2850f0bbc00d828720a605ec59a8503086214ac10f894e85df05ec1778083058a3292177c28705de08841008d5b02f635bc829801f166a0edc6af84130956119c2b2870d145211641ec42ef85de35bc051801f0402356c00c902b12850bbe6b782870146007c1008d5b186a08a4177428782f60a1c4a742ef877a250a051cd1b040a081c05142ed87de3eca143c17b01063294176801f02f621dc4e780cd050e30d44ca82171ef10bb60bd8201010632941768d5a81071004203808301610bb61ee85750ac23592162c401080e020c1b74201871e131c0bdc17b186a167c1008d1a82f705ec6af8fb7058905ee00c8a0f04ee2cd4176853502f50bb600d9010858b346c6ad801b1ade164c12dc0370a2a007c1038b851e7641da12cc51304260e8c73f9076840335bc00f859305fa00a46af85350b3209dc59a817b89c2104a051cc351ade006e00d8fb71ab5006e0518d1b0436347c28586b31cf208746a081ed0b3e048c0818be3003614a46af825904ca004a051c59f0206155a023c0391fc900a668f801f0052329407c8f1d1ab500a60148d1f0402007c5c286bb0d421acc73c80470a4203e46ad8e77157e00346b6817b0d5e03346918ea304ba357c6a78db1014635920bdcd1f003e145407c8d5b1cee00340148201170a1acc73c8521008e05ec1328f8904b503e628a83bd01f10abe1f78b2284b71abc69142498ac212347cc864f003a18cc40b41df950225a20a6ca19140e1542036c06d1f6e167c11185730b3209242b681cd0176210473b800f001639f433d849b029a02342f8414d8cf6015c15d406d838601b42b684cd0c5619ec2b9859f04ee16641ff833b011a04f6110855520f501b62b9905303861344266862b0c7e18e4254806d0ada19ec2b9827706760ffc226808d027a0da40a6856b106d04f612d81df003e04f415788fb09750abe6738ccd058a326a0efc301003e077a12dc30105da007c06b81df827a0cf45708ec712fd070e2cf81df0b2a070a11cc2770a6d077e2b99053039a02ec0e1867b03be1fcc098875c83bf15b40e680bb0b3e19ec42082170aaa14d40ed862d03be0866518827883bf15cc4c941c38b3e16640e1862d0c5218741108249156d070e2cc867b0b3e08a411081cd0aaa02ec3f9812f0eb901b62b981c302aa02c42688f1d00d9070e2b990530ae6070c05884d103a22a342b6867b0b3e09dc78e81df095e08642d3862d0c7614cc66784231da216b41114219843219ec2b980b109a2077c78e81c303a215b42cf827703060a240a4879b212600e475f82390e5e18a4423423989a211cc2f042198ae640320f7cb370795077e78e875d038703f40584113822611b20dac17d036a00fc057404f82fa013a0e0c9211136213a0d4c1a906e227fa0dac07d09f905e60bc844d16223f0a0bec155017607341b6875507c905de0e0812d0fbd055605d81cd025e39f40988096824f077c4cc40ed983e015602a8f8481b7050c584405582920da413b80ed026203d407d82f30e6a1ecc51786791e8a1afc06d805512ba049a076c481080e0ffc2c180ed0bfa0592076c369029212041ff80ed107e02fc0aa8fc706b63d320aac48107fe101c2c1815481db11fc240840702ee12041ff84070b0606e41b4814908f211fc0be883307f609dc0da87fb1d7e19fc2e980ec836b15242ea862082fb104c1fb883f101a05de1c7809682ab09dc3e28164823f1fbc0da40a189fe1cba04fcf4b0ec502465308351123102361b6856d04ee16645e987e713d616847578f670be61a344fc81db02aa1fac3f9863f0b663a12017c12b023e24fa009ca21112500060008dc1002600bc132826714463712017c0011b8202446338047011a167c6c5802f1bca142c3598e79006e146c0f7801f04b205ec6f4851d11e613ac2a84091811a362c0008dc1005e379428586b31cf21b2400981ef003e00e40408dc504ce09643a18de9147a37aa046cd8b000237040178de50a161acc73c801303de37c403a8c67007204e404082211b8a006413382591bd101d6290850b0d6a1a1c3598e790a3607bc00f83bd173a1df43b5402f9e3a004e0098cd1000237046c581ef005e379428d850b143e0f8435a8def0d0e13b47d4840707de164c2cf8de920ee37c2017c0131b16334401780011b8207bc00f8fb7157e39dc633838f1bde0034023843d07be37ac5e18fa515d634b46e240139b16334401780011b8207bc00f80130122379428d850b04721aec6e286a1013e096c03a808d131a3a72048c0131b1600bc0008dc103de007c7db8e7d157e319c1c78d311bde011c21e815d1bda25d4050837b01aa37c434e81c30b3e371415d825d16a5004e6c580011b8203346338fb71bca07bc00f86f7002604bc36040139b1600046e080cd18ce3edc6f2850b0d761a8428d81ef003e004c2848f3905e2371403a8deb0ac62f0c4c6808d1f32))) (q (ReplayFast.packedGroup 6 0x1961dc8ea480b305d4032801f10ee016461380910b3e353405a89b68123007c0bb40599f6e350c02c817500ca007c4db817d0b3e02846a683b71a8a18e400d859f0952007c42e8865060217a40af809113a105f600f8b2682ef3f8c4e7417580b204ee2768f04816b01641de8abf1a8501ce2cf8ac880b301640398bb11a9901ce0398fb7016a3c7464d8065003e309c06690a91a8e343441a869f179d02d678e8c9b003e35147db8c27019a3a8c686405980b201ce0398573011e01cc6a18065003e09dc829813b02ea167c6a683ff077a0edc6138d450032014c12a81c3053e196c30b80b50c36271c51483a9083505d603281928277019400f89b700e6350c050c0650b3e0ff46a6886502760edc6138d451f66312c27f84dd1fdd01ce03280a100e6101c20083830352178c7b381db213d01ce61380731a8504ee1de83b91a9a3514294909508ea2f8a039c065080206a475788b7077a01cc6a640a19a8601940508c2708020fbc6a283b9116d0286032801f04ee0e0c0d481ed1ef2076c10b8d0d0816425c1e140658142309c7db8d4300ca04ec6a583e107b6326c6a38fd71ba61a9c203413b8142309c7db813b018e18e4205413b80ca02846138fb701063adc3f24065811e15cc829856d0142309c7db8d430276352c38680470fca315403283fd09850196047806507fd011e047803902ea02c402382eb048104ee1f083db1936011c6a340a182763c740bb82630ac639dc0078c9b071e09dc0cd8d4b07be05f46a3897d067e17147f4872301420ab20cdc1770ae604ec1c784cd080d05f60bb857302763c7464d83df1a8e101c25a81ee82ef04ec78e8c9b071e113c2248d4b07be351c3db8eb70b42190209dc13b041e07e41098d331a3a1f3c6a64155811e167c218413b8276350c00f8d0d0e8a1aec34c815519361f9406683e1050a352c3348d4482ab007c68687450d661a140aa8d4b07b6351c2b08b23055e20441f38d45074635320aac061003e13b404185a10b3e04546a68229077a0c04252413b9a86055409d41599d5e0a1a0aac08f04be348400f8d0d0e8a1acc73c868502aa35141dc8049072234740ac8d471646289461b83e7074635342cf823e82b31b2400f874304ca0a1a0aac25f0eee0abc6a383db1a9624b42cf8d4d070a0a1a09dc01f1a8634343a286bb0d32326c13187e5019a0a143ad83ef1a89035e42a829500c5027e1198337033e027a065c23304c502ee2c28ff2812318e42b2408f8122023c05d81cd01961654047836b0f99032e23e8bb0811f023c0d3819b012204ec7db808e81230e3c047c3d501ae0244065808f0a7202ec0e6836906da088413a83e50ade168c12240d78272023c05d8539039a0dac135808f017614e40e6822313b60db40aa40cb811e14e44ed80bb039a0dac1b680cb01ae088c18f815588fe09fa06bc1390197035c04780bb03f614e40e6822101222dc45788b3f0032099c06540d7811e02ec0fd853913b607341b6830107960884048801907ca0a1c1db83d313fa2d2a065c22f00962e82048c08f0a7202ec0e6836d044e025c1f2408f93b60da41b680cb012205540bb808f160a0f745f688c904c5023e0bb8159011e05f406b8b31057a2e520bbc17707aa055404880cb13b60da41b682631192167c4968be882ef0f540ac80d713e62b920acc3d501962f0404889db15ea0f845ee8bbc82ab032c0aa8159178105560aa815986da22720aac3690cce02ec0e690ad0196066c0d0836d16fa007c1338991131e0c8c1a38b9500c62b1420c40918196055416f8b7d07aa2c141b6836911922fb45e0801f07b205dc5ad8b8d05e2056404843d98196055416f836d06d22df44648bed07aa2c1403c8bc113b602ec59889ed0d421aec2858b5a87ab023c1e5415582aa08ac06580bb06da24ac00f808f04c641420aac36d02aa06a2065c3d501960b7e1b6859f0351032e0be83d506da2274495808f13b602ec1b5836d07b2032c2cf888105be18fc5c743d98b3e0392065c92b13b60f840658bdd14d1032e065863f1721032e333865906d6126c00e8bc30c7e032a1eac3d5158a2e545ad8131056a2eb21eacb5b16620f546028b1f05822e521eacb5b05b22cc21e9c593017614844ed851306d6150c2f38304879705f449543c58afe129a127c461049d0f0e6a18d4b1a92109c37b43bf819a27ba1d6cbfb05090e665df866917710e46024852303f21aba0a2c14509323d047384385877a3c746a1437b86060a8c16d4329803e0ca44a142ef8cc20bba1b8c51320ed05b60be816c867f07145af42eb8cc20baa19ec38511e90cc604583d28627197c32842ff8cc6176a17ec36d067d0bd640d832e85df198c43a42bf84ee1e1214fc67b134d0a1e4c9857311590806181889683ff09dc0dc891482f707fc0318fb110b5057e23389ea8147057c2928cdb02b634f2039c5630b3e1da47bc40678e961bcc5444045803e222a014c039063a01ca00dc2011ab605ec00f8d1b01460a1c072801b1ade00a41de83b7186a357c00c82210956019c02286f680cf08046ad801b1ade00a41db8d5f02f60a1c07283bd186a006411090ab1aca0f6c4968d6c8053006c6b7817b04020a1c0728d411ab6346c01b851b003e028c0e586b50d0e00a46af88ad08020afc7b34029803e08046ad80a31a360f8c00d8d6f02f6) (q (ReplayFast.packedGroup 6 0x3e460340d588760922048c04b17e600dc56e80271cfa0e3c854801b084a2f941bb8049083240cc06a86888097116c5ea8e7d00362d8402083df18060b4c31f8bc4806f11940258423180e02445f98fb717aa2d8401b8815170201ec1e6871c88cb2c2c0488bf31f6e2f5422dc3dd0081108e294859f2132101c23a85508123012c027cdb107de021c045824b07fd012e5b08be51f6e2f5426d84d9009e301c2cf87ab16da012c29183a70e121af4285404f97ca3edc5ea83b71f9e1c1434287170dea3dec341804f17e6108c03d8b0b102a2e02027cfb717aa116c60183e10122013c585445b8e363ea422cc3f305bd10c61f58be48847146c2ad442189b6136402483b90741072e00f82050395106621e8bfc87db034c158c08705610fae00f803709b6136410280490772072c61183a083332c540cc43e98b3e1584200840707e60fc433e82b1070a2f0c30d823483df0984205406f84ee01c403781ee87b309dc1fb805303dd04a60c8861b02510f561d180491899036e13b80da849713c412543d396ca088a1e8d05304e2266a1d2c33b09350b061d283d100360b0400043d185861ee21e2c063035e06b4439408f811e0f12124c08f0491077e04781de8797023c21840db811e036a11cc08f04710536047814c805f023c01742b1811e0ac21e1c08f0d6107ce04781f28287023c0a143a9811e2ea21c2c08f10890e0e047854086e7023c3d4411f811e047a0ccc08f03310db6047860c86d7023c5144369811e1d821b2c08f16c50d1e0478976866f023c40442f5811e0bd2197c08f100d0c9e0478954864b023c1974323811e25ca094c08f02510c6e04787f885e7023c27042f1811e169a175c08f12d1092e047824a85c7023c17942df811e20fa12ac08f04a90ab60478672854f023c4c0429f811e12e214ec08f168d0a660478544852b023c2a5405b811e016a142c08f103909fe047870c84f7023c406426b811e2012134c08f1005093604785b6848b023c3ff4241811e1ff211fc08f0fed08d604787f0842f023c3f741d3811e17ea0d3c08f0c15068604787e88337023c3f14191811e19aa0c7c08f115d017e047805e812310d4048418d81e2170400d417d859e006a0b3c34b00b1050604785d9063605042b2824d011e0c6c2ec81410aca09dc30c85810e5d0506047827712ba176429581410a9e18642504141929e21ac4cd41359656150a05bc53d07a225aa046c08f101d0106046804102f90236120801f008202340d080b70336076c2cf9053026a0ff434089b71896023c3f98b470fde407a09ac08f0082007c4e889ad0342066c05b81db20a609dc4e6806d09c2271c0b389c8816f007c0208877135a06cc047801f008226dc0cd8f6720a609bc3ad8273033e02dc4e2823f133e09dc33d810107fe196c2b1802319be25a403189cb02822722080c26f02ca42b2020c573008103de006813480830104046810101c901062b9804101ed032e04784f88083066c0c683590eea20bc0658585015a023402080e4831b063451c88a3053615cc520418d831a08fc44c85730469063616e8241031e06341818932831f06b40d788a8831b0a8c1a5813f0336099400f8269032222a446785cf1e3241bc7d5818d031e1bbc37581cd0c96185437486e11ece0c9446286cb07d5064609f834b04d20a8c0cd8265003e064437786eb03621ba4370818f064a3acc193822b0d9619243258eaf05c2073473181a70536085a0d3c3eb15210646151813f069609a47b282450322041413581a7104e41bc55084771539069e0d081ed0336099452e8a571f5607347b38a5303a60d9433781a683a715e42bd829d0d86074a135c2a30c920b842b9819b039a3de2134c2a30336099400f86dd0db21b5c37486e30dd60c94759832704561b2c3218eaf06e6294c4548ec50ae6296a122cf1905c6297432290548483023418e81a0847f068418b808c846b287414d8a2c844f03143c442179d8a294a0fdc1d71eb208d43c840f79262293c429408d834203dc04681f98b3e08a2046c0f70342066c0fc8573011a09020fcc19b03f203141ff808f033607e40628335034201c439a80f70b3e0884134819f03b6161413b801f08fa15cc3f984e119be0a9c24441f9811e06840cd80f70b3e08840ed8f6f00e2161413b8ebf03f21a040fd878f046609743ff8ab683f7023c2b1827b107d07e607b81a1033615cc0fbc08d07fd07be04781b91075068e24083fe81ef03dc2004135803a164207bc135033605f40d08407011e3d9c0ec82771d5e08d407b8787046e03145b581bd08ee1fdc4f58c750bc6023c179810309de068c3e8828c826b131c0be81a1033604d477f8c2d0452087c0d581d703de07dc52d8a97148228b40fc893083ef07dc0fd8a1d1472247c15180f11a12349416789330c06006a0fdc29b1146214c44c81f9854603c41818d2483ef0a6446341ef811e20cc72f82ab0b622c3415481bd001e2c4473d81ef152a24a452a87e1145507be0fb876711520c0c44c413588020684038817d033609dc757858f046a1e740848135011e031462285f3038711dc20341a98f161e8a0d3c47714b106861c185731305066e0d4857310c9064e1f7886e804b023c230802482ef18a40bac62f0aa9057e0478842816b370c4ad40a1811e17fc2fa854d103a143a048c4330035) (ReplayFast.packedGroup 6 0x2aa41a684f100b5000e0498077002a084416180790336000c57c8b21009218cc0a6859901f20556226824d068e1114231848f032105361618003002a024c108819b00ee2be403c8b21125a012207cc04101260b0c00180150422066c03b8af900f22c8402484ed09aa007c0e384df15c101265e683df208e1c6438a868b0e0609dc0248bcb0852419a024c0f9178e136c26c814d1f9e0e841cf8ea917a2012428e8b670b3e154c10d8ace829b03e45e3814d03a603e45e384af0aba0554097824997a20eec56741d389b6136428e83a7009209220a6c2490a0e14041dd8bd10b3e0ea43e840f981c211047a984610a02141c28683af083a0fd41a2829509de120a001c19b08b6066c03c809300ee0054571800308662c0c0a68077002a024c0cd807915c6000c2198b0309da1354583812f15720ef400f89be800713540018b0309da113400f89dc8007135c26a83db0df20f6c28b84db09ae0e3400183c70e321cfc07c419b80f20b0c108809300ee005457f8bc9165209645eb826717d600c4276827703a62fbc17a83bd03350bd626c84d51d4e41e4541425984220054049807715fe0b0c5e4826717d61354276827703a62fbc1db8a75137e026c45f41d38b3e41fc6d983ca833704bc5694079858608440498077002a135c26a819b03a600b403c8bc9087209645eb82f517d61ce41f0837e85eb12a407784ed0c7e0e640ad801f09ae13544f289dd0992018a03cc01500ee024c10882c303a6066c28882f500f210dc5e6863f002a0b0c03b80930422066c28881d305ea0eb203cc1d300f2136c26b83c90e320de42ac82028793074c0cd851105ea1cfc1918bcd0c7e0eb616b8bb48647135c26a83df2069074e57c8aff03a61c6403d8aed0ac6080a0e9c73f087203e4581863f05ae2bda0cdc1d303362c1a0e9c32303a6066c5f7437f86fe1bea0cdc59f102241fc6d9855f03350c8e21c843717a22f340a6c59f029a17e483f8db30645074e0e9851701a9074e0e98bd086ff057484241d38b3e20446d9855f14da074c83e42f588720352161c21100ee39f41618b2915c601041ef8abf165d0b0e00a807704220e3c21284d709aa2afc84682d916a22d641ef908684cf135c26a873907c210cc37c421181261584101d053003e136c26c84d50aea168413b81c70c360bac4ea83fd13c5071e26d84d709aa275c1fe89e48127005403b8093038e42447db8e77071e10f410880cd001a2f0c59e84d909aa080c46b421180122b52101c3fd08de417425a861f1d5e22320e3c093002a01dc73e908f0126005473e81c716520b645a841c7812600541c78e7700823edc1ef81c700122b542218ad6838f01041ef8e7d071e10940e3843d157e2fd20e3c079048e136c26b90670e5a1ca435e871700f60de427a81c7161e081434a41c785ae0b645a2825d167503561ee90470e262b6a049c26704060eb4063809300820f841ee80d517562d045d28baf02a20edc3348ba281ab099c1d6804107ba0f841018093048e00541088c0117de2d740e386b30e4a419c06a8bf88423099c1d6804107ba0f8400a82110bd20dfc1678b5116b219a45a64267818e0bd400a4203875a031c049801504ce2e7c10182471692071c359872520ce0d645e582c31cbe2e22133c3ad018e005402083e104ce18fc5d582cf16b1099e2cf892d04ee01041ee83e10b3e2eac5f583e900420f2c56b852904ce2f7a1d6c01500ee031c57982cf15cd0dfe1db89131f9d0dde1db83bd17be0fb456b419985d6077c2498623091e14d40cc4093818e005403b809305eb2e7c1678b48849304bc567420385962ed20e3c51904061a52049c433038e2c0c0208433085a2fd404980e1084a0f745f58249053316642d082f484930f745f5824917be03945d58267025e2b5a133c20f019a0eb4210424988c2064a0e3c42d084a091c14c8b0109da09240208aff070e071c576807b0e3a1c5436787030e86099c57484ab15fa3f3c2108b0707922ae20e3c4d709b213540e3856306ed0a662168439084a0a6431f8041070e0f741bf8b7b04922de21bfc2770ac60dfc5968be714ee31541e6c3f305c50dfe2b184d709b213542768377880e3e3c5438a830b42123c1754299885a109414c863f1776092402083dd17710a66115834104c509661db837f04a33a647e741bf837e2b0c10a8b5c837f082c1048ad880ef01dc01b84d9080e10047578477111903e626b84d507b612fa04aceaf1335024e2198439165d02461db8fce80ef00dc26a801f00ee0ffc7578573127501de00f857307fa2c8c26d84d7016232444eb4037803e097c26a8037096e008c7994037803e288c849825f09b6135c058803707fa2c8c04989d6806f052400f84db09b213544ec89e3018a0a6200ac4db09ae135401b8add002a2c2c78e8bd5003e02442c9859f180e0ef412c8be5055e01dc12f90931e6626fc4de80938c4e223a048c0151616012c03bcb8116c20054585801f1e3a2f5401b8add0a3608141f5874517ca1acc157870100f62fca025c25f010500560208b6100962fcc01b8add037e00545c08fd1166e2f9403b8bd50122024c04a8ea3180e167c75b840704ba12d203bc04b17e600545c08fd117ca00dc56e851b07d5005603b8251037e012c5f9803715ba02445ea851b086200dc56e90ab1b620fbc5b680151dca)))) (q (q (ReplayFast.packedGroup 6 0x40cc393870309b6074c5e883a3159e04e402dcb9f059a2d22012c005084a0124012800308562f3431e8bb500b62e242d8800305921adc5cf405b800a000c2128049004a10ac5e6863d057a2ed2024c00508120e5c0038179009204c45cf82b516910126003803f0006135c26c84d517121b1c58e8c1f162a3e940118ab280632c6c5894025800e0e545904005800a109c21784250812009406c87270e0600c2012c397004a01e45974025800e000c26d84d709b200fc0bc8b9303921b1c06f8b1d03aa2c547d287b3154d001600286f50d0a1c948198030800b000c26b84d9004a40cc207840d000a13dc2d2838b076e0ee40248abd12222b62024c12f03a62cca012c7270e060094018c0910092000c018906b1d3604bc58940318842074c56c83b7010d009639387030842024c01281d315b1009604981d302722d741668bae800f02a427680d5004a016c07c800309ae13540ad83e1000e00c40ae84c10e7e1bec3e5804f03362f82018c02500be013c592400780b603e41f0802500be000c0ef800703362cca003c05b01f20f8401884db09ae136426a815d09821cec3a0873f0d0a1a9437d86cd09e60e9c00380f282b72d6402f8b2f00060b4c0ad40d581f2071c21a842f17ea08445ef80d518020edc7e787090d7a016c5e78b5881ab03e40e38435085e2fd406a8002838f017c07c805b165e0f842138b2d04222c940ef81c71665084600a802483bf03e4289805b00620edc1288388838f000c02f80f9165e109c59680d58b5e10945214025838e084402f805b01f2000c26b84d5004a2fac594815d086a130439f86fb0f96034c5f74025838e084402d8003208e1c6439f802501a603e402d80d50a26017c60083231665009605484f100b6071c10890470e021bd402f80f90006109410d8b2f084e2cb40ef8b330a261d3c2ad8abd076e009459241df838e02a40ef8002843710940e380a901f2000c21a842f17ea086c60081df83be11dc6ff421b815213c40e3821101f2000c289874f21662b5c1db8bdf004b11842da83f70049077e2d784ef0c06337c30d873d04d2118c2cd41c789da02a20aac42f206502a607c84d709aa02a4543821b09ae13540548aad0152135c26a84d908e62aca054c0410152055407c805b0006135404c88bf070e112c46840a989aa02a449780f9015213540aa8003124a0e1c225893482ab02a407c805b09aa055412581c7125e077c492424b80b603e426a88cb117e077e1f0821106ee167c60041c780b60264020415589aa055412381c700b602a456f41c79d6e08420aac0a901f2000c26c84d507fe05544978939124a1efc0318211070e0f3c1f881c7126a18bc19f81de82ab055402080f900b6000c1f0815b8c762efa0aac05f00b6056c0b08b2e8153017c03c81870c76000a02fc05f015201e410840a9849a092c054805f02aa3b047c7819f09b6135454780030b5e3d4c1fd4155849a092c24880a909aa136c54780030c6205541fc82e2849b092c02f80030c722d5a125c0a900be000c26b84d5049611541088a9e8497135c26a80a9155a03e4543821b870e2a7a054c0a900be000c276847717362d5a054c02300b611dc054421181f2016c1ee83e117d5080e011877e80bf000c22980030ac218bc10185af083e111c24b849904ee0bac1f8805e8407000c31780f9000608444f883f10436080c2b0862904ee0baa101c4d909aa080c541421b8ac2000c13b867d0c5206240c8421189da000c22a8495079a3ea2101c4d909aa2a6c1c38aaa83ab075460f41d38006036c301800281f3000c0a780f8838f158406d85ff0a1e18a411a40f9800603e45e8819b00b601e45e68bc907be010207cc07900b603e40e386b92111071e5e6868b0006114c21f8b2103762f2a07cc00300f22f3402d80f90c7618bc314827700820f7c5e485611d6e07cc1f88a7681f301e45e6805b00820f7c5e4856101f106ee21590328153135c26c89370152026446a414b898a052c0dd8180833718e4314862f04ee08d484b908313e20fc414f40f98ae6080a043cfcf00ee2b6202dc003010e2b8c02d845715f103662d480d90829016e020805b0006021c57186390c5218bc581827707b6109c57f8b010ac2425c5cd844705d6162c24c805f866a0b8a02dc003010e2b8c22984db09aa03e45cd85af08c618e4314862f00b62c0c0c8827707b6161c57f8335154a0cc4278805e80b703e40438ae300062e6c2308afd09ae135431c8b03025e12fc55c805b0e7503e60208003010e2b8c22980f915fe01e4314862f13e209dc1f881f281f3000c1ed86391605021e0438425000603e43459033087e2c0207cc6b915ce03e457c819b15fe158400180870406142c19f8ae88337021c001819b08962c0a0cdc0f915f205361ed804081f3021c2278002810f000c0438b0701a7180c06d408780f22c0c0438afd01162be421a80928117053c001408780f22c0c0018087085610d45808af90b5e118474b8e76810f021c55c80791606000c045814f15f1022e1de80f8810f01e458184d907262be421a80870f961bd4392903316021184549408787262be426d84d507b62bfc06983ef010e022c1258aa481f3136c5378a7907b60fbc57f4093876e094461840798c72000a03bc4db09b2399202dc6850841012626d84d91129005623083ef0762) (q (ReplayFast.packedGroup 6 0x15cc76d402b800a008c0fb8eda805304c401b802b0c7e065c022835d03720604014819f07a10116015835b06ba00dc09880050cf601b431f856d008a414c178404584ee198436f81b911b606040538327033e3afc4cb8fc508b900ae01b8131030e3b6c01b8131030e18cc31584d10056008c2b682770b32011201bc037156a020a01bc02b0262001413b80230cf615cc2b6806d006e00843169053008b0bac2414021800a01b41ca8573151a19ec245828900421cdc3e181650ad20dac75f8996806f00142b981d10b3e15b433d82770046132c3158eb920a609fc175833b008e0ffc34683d280570c74002c1ab000a00ac13b8275017a0c32015c1ab005600c64a78ebf04e900ae002802b02920b8a015c5630356001431282e280530d6c0144005800a0d6c0d58277129e09d4829823d0c5a0da417887bb09c614cc4584005837206ac4a7827520a608f420582bb023e085c0bf82890fe60014315858d063d00a62b183c30485001613b80050b860056314808e800b3c7400285990cfe00a4057803f006200dc00a84ed08ea13c423d818f08ba011200ac0370062001401480af007e16642cf81d11e3a007400a80cb0cfe0ffc08a80b50d5600ac0208329070e011201bc031000a00dc1ff80c504e900de0188005005202bc01f85990b3e074478e801d002a032c54680b10cfe13b423a847b05120c94189845d0e620c3a018c005003a3c742cf859903a20c7400a402b867211c448b40298b32167c00281d11e3a007400a807d00fe09ea00ac2530029007602f8fc6802b19fc114831b012d003e0e88b64800f165c04682770f3100160d1856f0cfe09dc2cf8381001e15bc33f82770b3e0e0400280c30052001a002c56f0cfe09dc2cf80050701003e2cc867f00b60fdc12f8eaf1e3a0a1c09b811f02621fb2003c25f1d5e3c741308219050d00162cc836d04f5000e0e98005000e003c0018f1d178d000e002800f002a000c0988b24800700140078b4d00060b4c31d8bb6802b00140078003002a18e45ef4015800a003c5d18b4d002a0b345924015800a003c0018015087e2e8c0708005001e2d3400382c717fe2eda00ac005001e2f8402483bd169a08340038bdb005601dc2138b2511ba00fc1238fe4801f007400a800f0092018400184db00f200c401b8c01175e2fe40df82cd084e2ccc229806917de0fbc8558225130901a60038baf059a2ccc01f80030f022e5c0768b1c806f00c403c801d002a003c0248061000e136c1de820d00f600ac5fa8077165e00fc0408229023201d45b4402b841a0ef401584d709b200dc21383750dea1bfc392869b00d2103a01bc037174d01ee1f790ab044a25e201bcbe707b61842018c079003a005402480070006136c26b84d916ba2d545ac83bd00ee109c587803f08a629e440f8a7d14fe0eac1f78352803b0054007804900c2136400e8b5d1682118425583bd042a00c200ec04900c2003c00e84ab03e1007600a800f0092018426c801d175e118425583bd006308944bd401d8006007421f824e803b038407582cd056a2c6200ac08b1692003c5cf82cd1642005406f82b517110056001808b1642114c0078b9f1692001c1638bff1769003e024800f01162f445a4807902622f345908015179606ec39686bd006d005603c80030b5e10fc230824f002a106c0748ec0801f000c26d84d900f204c40078c01166610d400e8bf9087e11841278aa301d20fdc13d401d96ba001c0aa868b0df6282c1ed82af17dd003e001813100f2181c024800f003a01dc59784270061007602483bd165a2d545fa843502a1003e0038003087e11841278483001e007401180ac8093135c26a804900f604e4561809100f204c456b8abd086a1be4415407b800a001c03d8acb00b62e8a03dc07b010e2b0a048c00515a201e456b800707b60abc5694087800e000c16682b5058e2af45638c1d159901ee002807b20ae001403d82cd169901ee02d80068093000c03d8fb9009101ee0038f1d159d016e02f805a80ef10bc81b837480b709dc01c810903ba008c1ec83fe806f007c5c340318006135c26c83750dea39e4392840f01b2034458c906d05ba0ba40184025804a09dc3c6402581b618a40d0400583a600dc04580770092000c01b8639000a0edc5f7814d18010016002803700b6009403bc077076e0ee456c40778116092202dc005000e000c21f8dd3028a11645914049825e04e402d8b20800b00dc045800517960edc0e98bf8806f022c002800700922f2c03b8be7006e074c5bd8bf900f61cac0484077800e01240028b5501162f2c28d83eb15aa017c13b8039072e13642b08b23006e044c75784e88093022c0248087159e01dc38486930e0a1c5c04580030b5e001c01b8b77072201ec5b38bc9038a3f5c841849702e9021e003803900be02b4001843f09ae136426a802315062a1c203841705323242024c007009200e402f8fc7035602b202fc07d00fe0b7a024c049000610fc2d785c90c0e180c5d7808715b21c24015869b037e3a82024c003087e16bc29c85130a3e02443428759009217242f386070a8e06fc5a08b4f1595012604886850eb214e400185af072e001c01c804904ee0dc42c984070802008c2c38281015901260f6836101690096001843f14e100160038f1d000a000c0128b2108a60122012c025000a) (ReplayFast.packedGroup 6 0xbf2049c52b17c5003607f800c811b17640d3400d8262003401d80570452087c295859f20a60a445fb808d00ae00ec114859f1382087c4cd81d70a56007c021800b0d4611dc38383b50f0500360068057007608a42cf8291043e024c2e086a28127414c046c7570119003601d8057043e08a42cf899b03ae024c02b859f1336414c008800d015e026c0e740af8b3e02ac1488539003e1a8c2e780fb0bd6018a019c5af051500b60198caf005a343a056ca631c09024e00f809310e102ae00f84b68153414c06540a7860e1d22050c0ab0a09026e0328f7501190266338866d1365024e4ce829b1341024600f806280fb18a403e408f8132026c031408b91862a2c14d8a50810f04ec27684070b3209dc2b6827f0dbe021c241806d00ad021e043862b09da3e3c046408784ee0054081408385960b2400d402590620092040c06302ba00d203fc23517c501e62b9805680ef0644196826a80b33c7455f8e770016016431a862d06e6119c60b82f080b339f40a7807900fe01dc0a78e7d00f201fc02c82d919ce01041ef90a91c4d01fe040807f195a01041ef90a91b39020665d804107be42a46dc407f85ae325c02083df2152344a03cc0791b42345c16b8dbc80f3127c03bc2d305aa006a037c53f008101960b7808c80bf081c28a8134806b00d402f8abf1a69017e685851b00be326403b8c25003e0104066806f07ba019469c804f1a6d017e0248077184a017c69f83bd04520a5a02fc59f006a12a4820840680970f840204035806a326469e8d0b009634fc5e786bb0dfa017c69a83e10e9e01e202fcd0b006a32640258d3f179e1acc3428d3d1cee010400683df00be34e2025c035193234f403b859f009639dc1c78041001a00441ef8d390ac22cf475b83d707e20fcc3d683850c36140429582350cba087c33e827c809701dc6128d0b006a32640258d3c80bf01dc61290a9167a429469b404b80be0f8469a40359e3a34d469e8077184a01041ed8d39055e2c8c69b83e7077200d469f859f0096056201ac077184a00d428983a30e121af40e58d0a80f3309403bc0791a7e01fc2c980770082015c7db8d351a16088412d8d37215634e41ee801d193101fe02080771f6e34d483f8083000a32641ee83e11a7234f4176863f1a6e34cc1db835480fb18bc0c8407780f201da03dc0f7131901e67db8d3504ee167c020840720820fa41ed8d3880ef15cc69f80770a0201e469b8fb71a6a0edc2008287044e0a5a03cc0770a6a088400c407780ee34dc0e18fca80ef34fc68582771f6e34d41db8151080e100427687f5050e163c14f879e80eb09dc27f812680bf007c69a820507c61bdc1dc8d370a522fdc29484250ece1fd423084ed001e017a038c32b0581015e4a7859f129e09d413b90530ada015c0b981e108d6040202bc057063e007c184894f20a60104024800504ea09dc194807105e627ac03a8ef503d215f40c5407593d6007c7b380b500e901c611e90530ada012400f800500c601c47b38101016a177c2988075928e05ec66b407192ca1554316861d0c5627e40518ffd1cfa14fa02bc94f04ea09dc82980570ada246c00a8a010f2a1404303861d02020ca46458bd9203d01be102820f1a1501a61498a1680bf3eec2308017064a182424140158f2e15b428080150cc9015e3cc808c80ab1e5413f404d8366171a024c573008b0014058403987e6013201bc2cd02f900c644d884c805300a4473834b12cd00a61a888e480430d444d7400f87ea0eba002c00f0356001431c863b037200840148031007e04740af40319df60a242029093006100a601081b9000a18ec31c800f035600a407e8f431df60a2477e84050072424c5574029800a00a402a8a2e80530084002863b0c72003c0d5909300520a240184029804206ac0da40218372001431d8639001e06ac73481851dbe051c5bf8030801f003c13b80050c7218bc314863b030e008433080fd03e50086002863b0c72061c314862f04ee00842e180570051008600286290c5e0644142863b0c7209dc257878d0a5e00da007c045000a18ec314862f0c7206ac13b800f0b86050418e80a1009204f407a80fb057d003e002863b0c7206ac0078317021a05b4024400f800a18ec31c81ab001e0124010859f0051012677e8efb051201ba010c0fd1671003e02280050c7618a43178639035609dc024800f0042015e0a18268801f18a4317800e80933d14002863b0c7206ac13b804903b2015c1448ebf062a09c202bc11d0f2501268168589034a1e4c1444045800a18ec3178639035609dc51190930ac628bc2d887af0706076c01bc0210441000e00186908057000c3a94029826200da010c223024204b4144806f044500160d5802b008a00a4205863f005600a400282770092017c33d84fb0b3e088411480510042015c0858368804300840c3405f8056266a02dc8390221012601580459336167c0028029006f04bc114402b8052001401581ab006e011402380f501f624f40ec804903fd01160d58037000a16140148ef30b3e3f1c1144037806e0112024c16b01ea03ec39a82e2806f06e4015827702923d141ad823b006e060c32b8786808b2d4c8298044808f06e40c08197033e01bc77f4045837200ac014800504ee1eec13881d9033e069405e879302e20604038815e806f1874610402b8056))) (q (q (ReplayFast.packedGroup 6 0x1ec0ed803b00e100de01381f90053009c29f802900220a5c2c98097215600da014c59f052d009e29f801b0a7e0fbc0148025004e011c19083e114be381a023c0290a7e0fcc1f8804713821ec414340478a7e158415883d70052101c3b2812f014600f6493885105362472014c59f0b2614fc1f78029006f00dc1f08cab19ae096c66e40379b26381c12d8e12805315cc0978cd51c02001c0238028804f006c1f983f11c02335420384f109de0ac40138169005304bc00f8080804f15841eb800704ee3354097803502960574018807b1ede3d5c0ed8337007602b200dc2b11679004629f8cd518d6009c00880970b3242ac066818b00364014143401b98d6380c1f383ef1bf6062c10983d4802331ac701840107de00440c58709058a1af41238b871b1d00461f383ef074637ea004cabf00223edc78e802100e60e3c73b843d007a006c0148009191e311c1058c6e803701cc0304011871e01cc0088fb71cfa010401084490036364c3af80548037008401b82d11b7a006c6df40378042346468b801b842a0152008c07300421d7c1c78fb70082008400d801100e608a200dc4490036008401b80731c2500de73e8036803739f4010806b071e1124027801a80d7083429c8fb700c3010401080558452004200dce15059a006a027c2d9059e00d2014c06b1429008600280950ae604c4014801f012a027403680d7063a0c0403189e1004226bc43c905b0ce227741fe89d3009e02e403080ce8053025413b856d013a01b4058859900fa0c74014801f0082018c25e80f100a900a6014801b01e20242014c0290b820df44e84055812a166413b859f194213b402a407d831201f204acab516a60254200409d80f22ad402b40938c3a0d2202ac5a107fe134c2b680550332120a02ac56d00a902361ac8762809f167c098830107fe008c2d08041003e11dc23e84810ae601241e28063009e0d544d589bb138626e42e6808c809f0e3c027863b0c5a090435682e50052035a027cfa9119a3ea44b18279009e0ec44318fd5090d023e047856718c9023e1dc83bd1bcd0096003812f080e009410e848100ee2864178840a810b0d4482d4031838200c442b4083910627dc14188a480ef149c5f1406b83ea082c1048c1a809b015c03b83171336015c03b81d720a609cc0d282f700d6279c4d9887d1eb6196c2e58f591ec202144f483110046020c539804d0b7e0062042c06b20b101de02b8077063a023c30e806b13ce26cc01180830109023e4f4806b13ce008c03189b3035e01dc18089a1054a26a483786ed0dd60a8c36d86e106ae3c6c0e6822b10f50216829806b13ce19f40c885cb0046018c0d78077060202a44f4847d011a277a03bc9a100d6279c4d980770616409a03bc06b13ce26cc03b8063035e11f423b848113be27a4519867d010a02362e085c6810b266c02b8341054a187430780190b560a342f281db044101de035802313cd01ae4d9806b06220c0c4f48141134101ae03580052096018a035ceb5000a020a00cc0870c8100061608001059e0062019c0770ef500460028057002202144b888690ae60a6c4c54011802212f4019847d10ce25bc14d8986806700cc23e896e806711f4433828f0ae62522008c08511e212044748011011a23b425888ef010a23c43d284a90b82001c1c784770cfa186c0478b570e7a01ac01983252136003c356408f871e11dc33e8193011e1f64356408f8fa6425c01d83f113e10236042847d11e10216272808c81070d441a7806280ef020c0f2402d867a00b2007c52d001d01d618b807480e32e0c5a9403d807a258201fc65b05fd00be01f802e807301c42054007800e015a00cc2b905a23422000c01b00020adc160400784ee04e404780190902101c2b78006803300647db87c904ee04bc09c808f007216842cc856f08160b0403b865b074900e620384ed08fa02141cd4019860a25b43e48277025e04e404781ef003213b42038f8f0b4215bc235882100ee102a00ccfb70b4604bc0478019105a00dc12e89591d5e2cf200cc0191f6e168c091812f0272023c0f383e5006e16844ac82770ac200e459e846b093a0b7a003c00711c5023e047862900a218bc15382771f6e015c0638a48811f015c2b984011ece0f92046c079080d010e1fe84828077091484140298b82023c43f809d10b1004645a801f0ae62542006c201114d002e098808d0126003401d8043007e004408680af00163a5478582fb082614cc2ee878f0aae0a5c45a8f9d0316310c17282b5062202dc43080cd18c9002e05780ff01f60234049800d0076010c01f8011001602d42ab829707ca0e6c45a8f9d0b8202ec58e8b171cbe00a422885070b72221c0ce8c1707ee0fbc3bb812b06760ccc31b8b56817708cc13187770c761142057c0b501260234006829707ca2824788803b00862c7423c8b1713d61f5c228408d807608a42cf821f0a5615442408011012600ec114821f0a56167c2a88f8f0119024e0988093015e02d62b9800c815f010c00680e50076002c14b80b503d205dc05740b5852e0f94021800d01ca00ec7b380b50eee09bc606818b0d2e0c1205ac3e51ece00ec021800d01ca268c14b80fb046609740148ab7016a0f044f540b594d609e2057cfeb12ca1142049c00b007608a410f852b03d60034008809306ca120405d409b846e) (ReplayFast.packedGroup 6 0x1f4c4af401b84ba3abc01d40198042006a004c96500d100160038b388003008401e8007003e013400480010032001403183c50156007c01b86a300ae08840429021039a075c00e80a71339002601286a3000a007c02680190002015c23e867d0522170400182210a76075c00487070126385c177860e804b1a8c002801f009a0064000805706be1874012847d0cfa0a4430785c10006088429d81d70e0e0bbc70b40258682007c00283c5009a0064000801d8156007c01b86a3003a3c24810401d80ae007c001822120b614ec0eb870701490066003899a8003015c2cf9053133600941e88b6f04e607640698019003a117c000401d804a015c2cf83d11336414c13981d90032034c5b7801f004e1c1c01c401980160014171808901ba006400e8156804b015c2cf899b033e030405e802510660014069800b1072087c40c81d7014100fe0108c531d2a34ac29a8ffb026500f6240802c8077001c2004035911204bc2de4033800e41fa016c007080d00ae00383e4804b001c012402984ee01f2013c27700c9007613b811a803709dc524401984ee054a00bc031142600a40788166802b023c6f18de107763182004c0070012387c20384ed002a38a40048e1f0096339200ac041000e011412f8401080e3abc001838708fa284a006c413076a14c43bc4007801a09dc01080070b06167c2d083fd0ada005403c806d002e120c1978239021e0bac14e846d0c3618b477c85bb0065001e00180191f6e167c2b98021000e04bc00e8fa900360884016802b0082009c4ac83ff000a007c0318035059e0a748404035803e167c1ce800d0b2600d4674851f00be0a74459403587be05746a9402b8b3e3ea400d801d1f6e0034020839d00560edc0f183dd19ed00ae1ce83e107b60edc67a40198ae600840fc8056802f008403a8a0c801b09dc0108059001a160c00b809700ba322c12a4017801a160c13b802100a6001c2cf806d04aa005464582390085003602c85730cf609dc0108c4b012e3f9c0298007003a0054097806d007e0ab4765819d0b6a18ac314812908c201bc22e81fc8007000c01d80788007000c045800d00e6286c45389c1050e139c00b8a4d110a1d243a3800500321b6c354803d146e418c0598a4b08e622ea00bc00d00060a1c4e08073114e022c011803d003206b401184e7143628dc40582a3027e0154523847701721c7c5254003800a0a5c00b800d005628dc01e813f114e06b40e6807314360d9c4e082870546026c7578479148e292c05c85d1020e000c173402b850e27047ab8696802f0a1c14b8f67009100364e08297050e005c00682330055003601a80611182005c14b828711420d0c02387b5112e00343a586ed0db6418c23c88bc808f00d4450822b008e225c006804f00c306dc0d788bf00462142027c2a3068600d4460874b0dd600143708f1b0079011e143801710d60a5a01ac017052e0a1c0d9829b00f601ac0278047045621ac1a18a2706060a8c0028021007a00d478d80f10dc222ec375847d00cd011e035804f053606cc00b8297050e3abc3da8a7b144e02e41818081144e0a8c09f807080571ed400c4017850e0a5c030802b053606cc0458311052e07b41438265144e011c0278343054641bc37686eb000a008436d86e1007a3eac8318f1b002e1b1411587771bb5011e4e08019050d00ae4e0828700e600ac00cc021185a0d6430e8195033e027c7988ab1003100ae0458073112e00ac188828711420d0c1518005004200f401a813f01e201540234073852e0a1c030c1d700c2087c0128f6e805703bc2738083010e0a6c3098897011a022c2e7829b0bde2704143836320aa1bb437586d5005601cc2bc88a11eae22e2043c5ef0116002c07789c1050e139c041829b112e021c15080df1ee21cd4119823104da00f40e690551f5e0d5a043c89709ce021c046c00510a1021e2f789c1050e415437686d500e60234450407386a206bc039837a8107139c04580ef13820a1c4608a270366021c041806b20de013c37682a30daa0b6c00280730079021e460800b13820a1c00b80df1ee2249c39a8f2e80f7002c4e08297050e01ec06f81a90cc2021c0358f70810f0c640fd407b852e0a1c03d81d705f101ee46082871382020c035804f144e0a8c03d813f0101020e1a08343013e28fa03dc07b01030014493407b918201ac0278a27060603bc0d98479150a418c38f86dd0192058a039c2a3027e0d44181829703da0a1c132808b0bde173c83781250dda1bac0d886db0dc20414170822f1e35005e150829b0aee289c2f7808b050e09dc755835120aa01ac376804f05560aa436d813f20c61404283801701c6015454283b308d901c638f8479150901ae14389c104660a5c0108f590eea18741ac8655011a039c00c4061862e0a5a001c6db000501567b38eaf039a08ac3728356809f28dc14d8a3e809300ec34b4047917611f4201403b803e09dc2cf8573000a01b402480631372008400a895300820dbc04384bd19b500de33a8099136900260a78008805f00140174029810627d441e80831475004629f8561004e09dc01480111022167c0d58407080219f41f883ef070a10444c48527046a0f84178861b18d611a40b08a45077d00460148027002208b412b4029805209dc29f8561006e101c200857507e20fcc33e828704e2)) (q (ReplayFast.packedGroup 3 0x19f4280800d1406091400184f100420064007905f00a21fea007c021001708840154009800a000423e8009096a15c401d858f00510026002867d001615c401d858f1ece17cc0048775007d002e002886d00750016000803d08fa19f401980051405000623e863b00460004001801b0902002a003c007002d003600387d08017001c0188a13031a224a001c131000e000c2768e7d005e0104008848108fa04bc006800b0c0218ec13c8f8505660052006c47d040613bc2408477001a0dcc316800e8017010423e802f1cfa120420081bd004613b400882030016045c11f80c5017e284c009805b00ee00d2007c3b5001e) (ReplayFast.packedGroup 1 0x2d09da001430e8001001211f40118003000d0016002800d0f820084004803d0cfa01fc2aa800a801b00040028009007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23859 : (runProg 6 (evenMask 217) (s23859,get4 s23859 0) p23859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h88 h90 h96 h100 h102 h104 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4480 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R Z5459 u96 96),Z980,Z980⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),Z6691,(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104)⟩,⟨(R u108 Z3109 108),Z7648,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4800 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1189 24),(R Z5771 u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6842,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u127 Z3298 127)⟩,⟨⟨Z503,(R Z5079 u102 102),Z503,Z503⟩,⟨Z1394,Z6079,Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z7023,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3642⟩,⟨⟨Z719,(R Z5282 u102 102),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6347,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7215 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4568 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5605 u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2134,Z6733,Z2134,Z2134⟩,⟨(R u127 Z3163 127),Z7696,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z271,(R (R Z4839 u72 72) u100 100),Z271,Z271⟩,⟨Z1235,(R Z5812 u102 102),Z1235,Z1235⟩,⟨Z2343,Z6897,Z2343,Z2343⟩,Z3378⟩,⟨⟨(R u76 Z599 76),(R Z5145 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1447,Z6131,Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z7071,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3680⟩,⟨⟨(R u79 Z749 79),Z5349,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,Z6458,Z1787,Z1787⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z7244 u82 82),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R Z5677 u102 102),Z1072,Z1072⟩,⟨(R u108 Z2166 108),(R Z6754 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3226 126),Z7758,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4865 u72 72) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),(R Z5962 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2370,Z6929,Z2370,Z2370⟩,Z3500⟩,⟨⟨(R u15 Z622 15),(R Z5197 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z6187 u82 82),Z1500,Z1500⟩,⟨Z2667,Z7117,Z2667,Z2667⟩,Z3749⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5379 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6522,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u26 Z2981 26),Z7331,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4176⟩⟩,⟨⟨⟨Z141,(R (R Z4773 u72 72) u96 96),Z141,Z141⟩,⟨(R u118 Z1122 118),(R Z5736 u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2217 108),Z6808,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z441 65),Z5058,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,Z6030,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6982,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589⟩,⟨⟨Z691,(R Z5238 u102 102),Z691,Z691⟩,⟨Z1553,(R Z6231 u82 82),Z1553,Z1553⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7146,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3828⟩,⟨⟨Z961,Z5401,Z961,Z961⟩,⟨Z1942,Z6591,Z1942,Z1942⟩,⟨(R u127 Z3062 127),Z7588,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4504,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R Z5464 u100 100) u102 102),Z984,Z984⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨(R u108 Z3114 108),Z7657,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4804 u72 72) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1193 24),(R Z5783 u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2318,Z6855,Z2318,Z2318⟩,Z3323⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5083,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1399,Z6098,Z1399,Z1399⟩,⟨(R u113 Z2535 113),(R Z7040 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3651⟩,⟨⟨Z723,Z5296,Z723,Z723⟩,⟨Z1735,Z6411,Z1735,Z1735⟩,⟨(R u127 Z2847 127),(R Z7224 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4596 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5615 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2142,Z6738,Z2142,Z2142⟩,⟨(R u126 (R u118 Z3208 118) 126),Z7727,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z290,(R (R (R Z4850 u72 72) u96 96) u102 102),Z290,Z290⟩,⟨(R Z1282 u90 90),Z5824,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2348,(R Z6902 u82 82),Z2348,Z2348⟩,Z3452⟩,⟨⟨(R u76 Z603 76),(R Z5158 u102 102),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1473,Z6139,Z1473,Z1473⟩,⟨(R u113 Z2623 113),Z7097,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3701⟩,⟨⟨(R u79 Z754 79),Z5360,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z6478,Z1808,Z1808⟩,⟨(R u49 Z2932 49),(R Z7249 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4751 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1077 24),(R (R Z5710 u96 96) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2173 108),(R Z6760 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3237 63),Z7772,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4870 u72 72) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1300 26),Z5982,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2381,Z6943,Z2381,Z2381⟩,Z3517⟩,⟨⟨(R u79 Z647 79),Z5201,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1505 26),(R Z6195 u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2678,Z7122,Z2678,Z2678⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5384 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,Z6539,Z1894,Z1894⟩,⟨(R (R Z3015 u90 90) u114 114),Z7435,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,Z4268⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4780 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,(R Z5747 u96 96),Z1167,Z1167⟩,⟨(R u108 Z2224 108),Z6818,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z450 65),(R Z5063 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z6039,Z1369,Z1369⟩,⟨(R Z2477 u44 44),Z6992,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3613⟩,⟨⟨Z702,Z5255,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6279,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),Z7162,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3860⟩,⟨⟨Z967,Z5415,Z967,Z967⟩,⟨(R Z1999 u40 40),Z6614,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3086,Z7604,Z3086,Z3086⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4528 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z988 24),Z5489,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2107,Z6719,Z2107,Z2107⟩,⟨Z3119,Z7677,Z3119,Z3119⟩⟩,⟨⟨Z249,(R Z4810 u72 72),Z249,Z249⟩,⟨(R u24 Z1197 24),(R Z5793 u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2328,Z6873,Z2328,Z2328⟩,Z3327⟩,⟨⟨(R u79 Z550 79),(R Z5091 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1407 26),Z6106,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2543 49),(R Z7044 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3660⟩,⟨⟨(R u15 Z737 15),(R Z5316 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6434,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2855,(R Z7229 u82 82),Z2855,Z2855⟩,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4612 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,Z5636,Z1048,Z1048⟩,⟨Z2146,Z6744,Z2146,Z2146⟩,⟨(R u126 Z3215 126),Z7735,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4855 u72 72) u96 96),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1287,Z5850,Z1287,Z1287⟩,⟨Z2353,(R Z6908 u82 82),Z2353,Z2353⟩,Z3465⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5162 u102 102),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1482,Z6158,Z1482,Z1482⟩,⟨(R u113 Z2634 113),Z7106,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3719⟩,⟨⟨(R u15 Z762 15),(R Z5369 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),Z6490,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2947 113),(R Z7256 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4758 u72 72) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1082,(R (R Z5715 u96 96) u100 100),Z1082,Z1082⟩,⟨(R u108 Z2177 108),Z6769,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3248 127),Z7807,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,(R Z4885 u72 72),Z406,Z406⟩,⟨(R u26 Z1304 26),Z5995,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u126 Z2393 126),Z6970,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3547⟩,⟨⟨(R u79 Z658 79),Z5206,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1512 26),(R Z6203 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2694 u100 100) u114 114),Z7128,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3764⟩,⟨⟨Z938,(R Z5388 u102 102),Z938,Z938⟩,⟨(R Z1918 u102 102),Z6559,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3037 63),Z7444,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4786 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1179 u88 88),(R (R Z5755 u100 100) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2271 108),Z6825,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u26 Z478 26),Z5069,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1381,Z6054,Z1381,Z1381⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6998,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3619⟩,⟨⟨Z708,(R Z5264 u96 96),Z708,Z708⟩,⟨(R u24 Z1624 24),Z6302,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u126 (R u118 Z2788 118) 126),(R Z7176 u82 82),(R u126 (R u118 Z2788 118) 126),(R u126 (R u118 Z2788 118) 126)⟩,Z3864⟩,⟨⟨Z972,Z5440,Z972,Z972⟩,⟨(R u104 Z2006 104),Z6626,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3096 u44 44),Z7631,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4544 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5506,Z1005,Z1005⟩,⟨Z2128,Z6727,Z2128,Z2128⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7688,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z262,(R (R Z4829 u72 72) u102 102),Z262,Z262⟩,⟨(R u24 Z1201 24),(R Z5802 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2339,Z6889,Z2339,Z2339⟩,Z3357⟩,⟨⟨(R u79 Z557 79),(R Z5129 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,Z6119,Z1429,Z1429⟩,⟨(R u49 Z2550 49),(R Z7050 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3666⟩,⟨⟨(R u79 Z744 79),Z5323,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,Z6446,Z1770,Z1770⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z7238 u82 82),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1057,(R (R Z5654 u96 96) u102 102),Z1057,Z1057⟩,⟨Z2156,(R Z6749 u82 82),Z2156,Z2156⟩,⟨(R u126 (R u118 Z3220 118) 126),Z7745,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4860 u72 72) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),Z5955,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2361,(R Z6914 u82 82),Z2361,Z2361⟩,Z3493⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5179,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1495,(R Z6174 u82 82),Z1495,Z1495⟩,⟨Z2647,Z7110,Z2647,Z2647⟩,Z3741⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5375 u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,Z6503,Z1822,Z1822⟩,⟨(R u113 Z2956 113),(R Z7271 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4766 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R (R Z5721 u96 96) u102 102),Z1093,Z1093⟩,⟨Z2187,Z6783,Z2187,Z2187⟩,⟨(R u127 Z3252 127),Z7839,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4891 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1308 26),Z6019,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6974,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3574⟩,⟨⟨Z671,Z5215,Z671,Z671⟩,⟨(R u126 Z1535 126),(R Z6219 u82 82),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2700,Z7134,Z2700,Z2700⟩,Z3793⟩,⟨⟨Z949,Z5393,Z949,Z949⟩,⟨Z1923,Z6578,Z1923,Z1923⟩,⟨(R u127 Z3051 127),Z7568,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4296⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4792 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1185 24),(R Z5761 u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6830,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z492,Z5075,Z492,Z492⟩,⟨Z1389,Z6063,Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z7006,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3635⟩,⟨⟨Z715,(R Z5269 u100 100),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6319,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R Z7192 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3880⟩,⟨⟨(R u24 Z976 24),(R (R Z5454 u96 96) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 Z2013 104),Z6663,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u108 Z3105 108),Z7642,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4436 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4484,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z981 24),(R Z5460 u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),Z6699,(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u108 Z3111 108),Z7649,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4801 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1190 24),(R Z5775 u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6844,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3317⟩,⟨⟨(R Z510 u90 90),Z5080,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1395 26),Z6087,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2532 113),Z7026,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3644⟩,⟨⟨Z720,(R Z5283 u102 102),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7216 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4572 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5606 u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2135,Z6735,Z2135,Z2135⟩,⟨(R u127 Z3164 127),Z7702,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z272,(R (R Z4840 u72 72) u102 102),Z272,Z272⟩,⟨(R u26 Z1236 26),Z5817,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2344,Z6898,Z2344,Z2344⟩,Z3397⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5148 u100 100) u102 102),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1452,Z6134,Z1452,Z1452⟩,⟨(R u49 Z2610 49),Z7081,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩,⟨⟨(R u79 Z750 79),Z5350,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,Z6459,Z1788,Z1788⟩,⟨(R u104 Z2902 104),(R Z7245 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,Z5688,Z1074,Z1074⟩,⟨Z2167,(R Z6755 u82 82),Z2167,Z2167⟩,⟨(R u63 Z3232 63),Z7763,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4866 u72 72) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),(R Z5963 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u126 Z2377 126),Z6935,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3501⟩,⟨⟨(R u15 Z634 15),(R Z5198 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),(R Z6190 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2669,Z7118,Z2669,Z2669⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5380 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6530,Z1871,Z1871⟩,⟨(R u126 Z2992 126),Z7340,(R u126 Z2992 126),(R u126 Z2992 126)⟩,Z4180⟩⟩,⟨⟨⟨Z160,(R (R Z4774 u72 72) u100 100),Z160,Z160⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5740 u96 96),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2218 108),Z6809,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z446 65),Z5060,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z6031,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6983,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3591⟩,⟨⟨Z692,Z5240,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6242,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7148,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3830⟩,⟨⟨Z964,Z5404,Z964,Z964⟩,⟨(R (R Z1948 u40 40) u54 54),Z6598,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u127 Z3063 127),Z7594,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4516 u96 96) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R Z5467 u100 100),Z985,Z985⟩,⟨Z2084,(R Z6714 u82 82),Z2084,Z2084⟩,⟨Z3115,Z7659,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z238 65),(R Z4806 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1194 24),(R Z5786 u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2319,Z6862,Z2319,Z2319⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5084,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,Z6099,Z1401,Z1401⟩,⟨(R u113 Z2537 113),(R Z7041 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3652⟩,⟨⟨(R u15 Z727 15),Z5307,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,Z6414,Z1736,Z1736⟩,⟨(R u127 Z2849 127),(R Z7226 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4600 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5618 u102 102),Z1023,Z1023⟩,⟨Z2143,Z6739,Z2143,Z2143⟩,⟨(R u126 (R u118 Z3211 118) 126),Z7729,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4852 u72 72) u96 96),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1283 u90 90),Z5839,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2349,(R Z6905 u82 82),Z2349,Z2349⟩,Z3456⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5159 u102 102),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1478,Z6146,Z1478,Z1478⟩,⟨(R u113 Z2624 113),Z7098,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3703⟩,⟨⟨(R u79 Z757 79),(R (R Z5363 u96 96) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z6479,Z1809,Z1809⟩,⟨(R u113 Z2940 113),(R Z7251 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4752 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1078 24),(R (R Z5711 u96 96) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2174 108),(R Z6761 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3238 63),Z7783,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4872 u72 72) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1301 26),Z5983,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u126 Z2384 126),Z6945,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩,⟨⟨(R u79 Z648 79),Z5202,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),(R Z6198 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2680,Z7124,Z2680,Z2680⟩,Z3761⟩,⟨⟨Z887,(R Z5385 u102 102),Z887,Z887⟩,⟨Z1896,Z6547,Z1896,Z1896⟩,⟨Z3018,Z7436,Z3018,Z3018⟩,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4781 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1168,(R Z5750 u96 96),Z1168,Z1168⟩,⟨Z2229,Z6819,Z2229,Z2229⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z452 65),(R Z5064 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,Z6042,Z1370,Z1370⟩,⟨(R (R Z2479 u40 40) u44 44),Z6993,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3614⟩,⟨⟨Z703,(R (R Z5258 u96 96) u100 100),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6290,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z7167,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3861⟩,⟨⟨Z969,(R Z5432 u96 96),Z969,Z969⟩,⟨(R Z2001 u40 40),Z6615,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3092 u44 44),Z7611,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4536 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z989 24),Z5491,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2108,Z6720,Z2108,Z2108⟩,⟨Z3124,Z7682,Z3124,Z3124⟩⟩,⟨⟨Z251,(R Z4811 u72 72),Z251,Z251⟩,⟨(R u24 Z1198 24),(R Z5796 u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2329,Z6880,Z2329,Z2329⟩,Z3328⟩,⟨⟨(R u79 Z551 79),Z5099,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1409 26),Z6107,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2544 49),(R Z7045 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3661⟩,⟨⟨(R u15 Z741 15),(R Z5317 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6435,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2859,(R Z7234 u82 82),Z2859,Z2859⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4624,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z5640,Z1051,Z1051⟩,⟨Z2153,Z6745,Z2153,Z2153⟩,⟨(R u126 (R u118 Z3217 118) 126),Z7737,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4856 u72 72) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u26 Z1289 26),Z5853,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2355,(R Z6909 u82 82),Z2355,Z2355⟩,Z3488⟩,⟨⟨(R u76 Z608 76),(R Z5163 u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1490,Z6159,Z1490,Z1490⟩,⟨(R u113 Z2635 113),Z7107,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3722⟩,⟨⟨(R u15 Z766 15),(R Z5370 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),Z6494,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2952 113),(R Z7262 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4759 u72 72) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1087 24),(R (R Z5717 u96 96) u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2178 108),Z6776,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3249 127),Z7812,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4886 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1305 26),Z5999,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2396 u102 102),Z6971,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3550⟩,⟨⟨(R u79 Z659 79),(R Z5211 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R Z6210 u82 82),Z1514,Z1514⟩,⟨(R (R Z2696 u100 100) u114 114),Z7129,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,Z3765⟩,⟨⟨Z940,Z5390,Z940,Z940⟩,⟨(R Z1919 u102 102),Z6566,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3045 127),Z7450,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4280 u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4788 u72 72) u96 96),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1180 u88 88),(R (R Z5756 u100 100) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6826,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z481 u12 12),Z5070,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1382,Z6055,Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z7000,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3620⟩,⟨⟨Z711,(R Z5265 u96 96),Z711,Z711⟩,⟨Z1629,Z6306,Z1629,Z1629⟩,⟨(R u126 (R u118 Z2794 118) 126),(R Z7177 u82 82),(R u126 (R u118 Z2794 118) 126),(R u126 (R u118 Z2794 118) 126)⟩,Z3866⟩,⟨⟨Z973,Z5441,Z973,Z973⟩,⟨(R u104 Z2007 104),Z6627,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3097 u44 44),Z7633,(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4556 u100 100) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R (R Z5598 u96 96) u100 100),Z1006,Z1006⟩,⟨Z2130,Z6728,Z2130,Z2130⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7689,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z263,(R Z4835 u72 72),Z263,Z263⟩,⟨(R u24 Z1202 24),(R Z5803 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2340,Z6890,Z2340,Z2340⟩,Z3359⟩,⟨⟨(R u76 Z593 76),Z5135,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),Z6122,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2551 49),(R Z7052 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3668⟩,⟨⟨(R u79 Z745 79),Z5324,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1773,Z6450,Z1773,Z1773⟩,⟨(R u104 Z2891 104),(R Z7239 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4660,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,(R Z5660 u96 96),Z1063,Z1063⟩,⟨(R u108 Z2163 108),(R Z6751 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 (R u118 Z3221 118) 126),Z7747,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4861 u72 72) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1293 26),Z5958,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2363,(R Z6916 u82 82),Z2363,Z2363⟩,Z3495⟩,⟨⟨(R u76 Z612 76),Z5193,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1496,(R Z6175 u82 82),Z1496,Z1496⟩,⟨Z2664,Z7112,Z2664,Z2664⟩,Z3742⟩,⟨⟨(R u79 Z788 79),(R Z5376 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,Z6511,Z1828,Z1828⟩,⟨(R u113 Z2958 113),(R Z7279 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4768 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1110,(R (R Z5722 u96 96) u102 102),Z1110,Z1110⟩,⟨Z2189,Z6784,Z2189,Z2189⟩,⟨(R u127 Z3253 127),Z7841,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4898 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1309 26),Z6026,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6978,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3575⟩,⟨⟨Z688,Z5218,Z688,Z688⟩,⟨(R u126 Z1536 126),(R Z6222 u82 82),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2719 49),Z7136,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3794⟩,⟨⟨Z950,Z5398,Z950,Z950⟩,⟨Z1929,Z6579,Z1929,Z1929⟩,⟨(R u127 Z3056 127),Z7569,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4298⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4795 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1186 24),(R Z5765 u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2280 108),Z6835,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u76 Z496 76),Z5076,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1390,Z6066,Z1390,Z1390⟩,⟨(R u49 Z2518 49),Z7010,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3637⟩,⟨⟨Z716,(R Z5271 u100 100),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6327,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2823 63),(R Z7193 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3881⟩,⟨⟨(R u24 Z977 24),(R (R Z5455 u96 96) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2029,Z6670,Z2029,Z2029⟩,⟨Z3106,Z7643,Z3106,Z3106⟩,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z982 24),(R Z5461 u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z6706,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨Z3112,Z7651,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4802 u72 72) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1191 24),(R Z5776 u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2295,Z6845,Z2295,Z2295⟩,Z3318⟩,⟨⟨(R u15 Z529 15),Z5081,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1396 26),Z6090,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2533 113),Z7031,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3645⟩,⟨⟨Z721,Z5285,Z721,Z721⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R Z7217 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z4580 u100 100),Z35,Z35⟩,⟨(R Z1020 u82 82),(R (R Z5608 u100 100) u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2136,Z6736,Z2136,Z2136⟩,⟨(R u127 Z3165 127),Z7706,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z273,(R Z4846 u72 72),Z273,Z273⟩,⟨Z1277,Z5819,Z1277,Z1277⟩,⟨Z2345,Z6900,Z2345,Z2345⟩,Z3420⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5153 u100 100),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1468,Z6135,Z1468,Z1468⟩,⟨(R u113 Z2621 113),Z7095,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),(R Z5352 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,Z6463,Z1789,Z1789⟩,⟨Z2912,(R Z7247 u82 82),Z2912,Z2912⟩,Z4122⟩⟩,⟨⟨⟨Z88,Z4700,Z88,Z88⟩,⟨Z1075,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1075,Z1075⟩,⟨Z2169,(R Z6756 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3233 63),Z7765,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4868 u72 72) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),Z5978,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2378,Z6936,Z2378,Z2378⟩,Z3505⟩,⟨⟨(R u79 Z645 79),(R Z5199 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R Z6191 u82 82),Z1502,Z1502⟩,⟨Z2670,Z7119,Z2670,Z2670⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5382 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z6531,Z1873,Z1873⟩,⟨(R u126 Z2997 126),Z7422,(R u126 Z2997 126),(R u126 Z2997 126)⟩,Z4254⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4775 u72 72) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,(R Z5741 u96 96),Z1129,Z1129⟩,⟨(R u108 Z2219 108),Z6815,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z447 65),Z5061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z6034 u82 82),Z1366,Z1366⟩,⟨Z2454,Z6989,Z2454,Z2454⟩,Z3593⟩,⟨⟨Z694,Z5245,Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6246,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z7151,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3854⟩,⟨⟨Z965,Z5408,Z965,Z965⟩,⟨(R (R Z1950 u40 40) u54 54),Z6599,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3068,Z7596,Z3068,Z3068⟩,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4520 u96 96) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R Z5470 u100 100),Z986,Z986⟩,⟨Z2104,Z6715,Z2104,Z2104⟩,⟨(R u108 Z3116 108),Z7663,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4807 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1195 24),(R Z5791 u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2326,Z6870,Z2326,Z2326⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5085,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,(R Z6102 u82 82),Z1403,Z1403⟩,⟨(R u113 Z2538 113),(R Z7042 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3654⟩,⟨⟨(R u15 Z731 15),Z5310,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,Z6418,Z1737,Z1737⟩,⟨(R u127 Z2850 127),(R Z7227 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4604 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z5622 u102 102),Z1025,Z1025⟩,⟨Z2144,Z6740,Z2144,Z2144⟩,⟨(R u126 (R u118 Z3212 118) 126),Z7731,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4853 u72 72) u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1285 u90 90),Z5843,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2350,(R Z6906 u82 82),Z2350,Z2350⟩,Z3458⟩,⟨⟨(R u76 Z605 76),(R Z5160 u102 102),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1480,Z6147,Z1480,Z1480⟩,⟨(R u113 Z2632 113),Z7101,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3706⟩,⟨⟨(R u15 Z760 15),(R (R Z5364 u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1810,Z6482,Z1810,Z1810⟩,⟨(R u113 Z2943 113),(R Z7253 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4753 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1079 24),(R (R Z5713 u96 96) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2175 108),(R Z6763 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3241 63),Z7795,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4873 u72 72) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1302 26),Z5987,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u126 Z2386 126),Z6960,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩,⟨⟨(R u79 Z656 79),Z5204,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z6199 u82 82),Z1508,Z1508⟩,⟨Z2682,Z7125,Z2682,Z2682⟩,Z3762⟩,⟨⟨Z917,(R Z5386 u102 102),Z917,Z917⟩,⟨Z1897,Z6555,Z1897,Z1897⟩,⟨(R u63 Z3024 63),Z7440,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4272 u96 96)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4782 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1176 u88 88),(R (R Z5753 u100 100) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,Z6820,Z2241,Z2241⟩,(R u63 Z3269 63)⟩,⟨⟨Z455,Z5066,Z455,Z455⟩,⟨Z1371,Z6043,Z1371,Z1371⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6995,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3616⟩,⟨⟨Z704,(R (R Z5259 u96 96) u102 102),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6291,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u126 (R u118 Z2781 118) 126),Z7169,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3862⟩,⟨⟨Z970,Z5436,Z970,Z970⟩,⟨(R Z2002 u40 40),Z6618,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3094 u44 44),Z7622,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4540 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z5496,Z990,Z990⟩,⟨Z2109,Z6721,Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z7684,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z257,(R (R Z4827 u72 72) u96 96),Z257,Z257⟩,⟨(R u24 Z1199 24),(R Z5798 u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2330,Z6882,Z2330,Z2330⟩,Z3351⟩,⟨⟨(R u79 Z555 79),(R Z5127 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,Z6110,Z1412,Z1412⟩,⟨(R u49 Z2545 49),(R Z7047 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3663⟩,⟨⟨(R u79 Z742 79),(R Z5318 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6438,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7235 u82 82),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4628,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,Z5650,Z1052,Z1052⟩,⟨Z2154,Z6747,Z2154,Z2154⟩,⟨(R u126 (R u118 Z3218 118) 126),Z7740,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4857 u72 72) u96 96),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u26 Z1290 26),Z5860,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2357,(R Z6911 u82 82),Z2357,Z2357⟩,Z3489⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z5174,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1492,Z6166,Z1492,Z1492⟩,⟨(R u113 Z2636 113),Z7108,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩,⟨⟨(R u15 Z767 15),(R Z5371 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),Z6495,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2953 113),(R Z7264 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4761 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1088 24),(R (R Z5718 u96 96) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2181,Z6778,Z2181,Z2181⟩,⟨(R u127 Z3250 127),Z7814,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4889 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),Z6007,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6972,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3566⟩,⟨⟨(R u79 Z660 79),(R Z5212 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1517 26),(R Z6211 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2697 u100 100) u114 114),Z7131,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,Z3773⟩,⟨⟨Z941,Z5391,Z941,Z941⟩,⟨(R Z1920 u102 102),Z6567,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3049 127),Z7458,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4284⟩⟩,⟨⟨⟨Z194,(R (R Z4789 u72 72) u100 100),Z194,Z194⟩,⟨(R u24 Z1183 24),(R (R Z5757 u100 100) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2274 108),Z6828,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z486 76),Z5071,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1387,Z6058,Z1387,Z1387⟩,⟨(R u49 Z2510 49),Z7001,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3632⟩,⟨⟨Z712,(R Z5266 u96 96),Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),(R Z7185 u82 82),(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,Z3868⟩,⟨⟨Z974,(R Z5443 u96 96),Z974,Z974⟩,⟨(R u104 Z2009 104),Z6659,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3099,Z7634,Z3099,Z3099⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4560 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,(R (R Z5599 u96 96) u102 102),Z1016,Z1016⟩,⟨Z2131,(R Z6731 u82 82),Z2131,Z2131⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7693,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z267,(R Z4836 u72 72),Z267,Z267⟩,⟨(R u24 Z1204 24),(R Z5805 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2341,Z6891,Z2341,Z2341⟩,Z3372⟩,⟨⟨(R u76 Z594 76),(R (R Z5138 u96 96) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1440 76),Z6126,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2594,Z7057,Z2594,Z2594⟩,Z3670⟩,⟨⟨(R u79 Z747 79),(R Z5341 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1785,Z6454,Z1785,Z1785⟩,⟨(R u118 Z2896 118),(R Z7240 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4664,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5663 u100 100) u102 102),Z1070,Z1070⟩,⟨(R u108 Z2164 108),(R Z6752 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3222 126),Z7755,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4862 u72 72) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),Z5959,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2366,Z6920,Z2366,Z2366⟩,Z3496⟩,⟨⟨Z618,Z5195,Z618,Z618⟩,⟨Z1497,(R Z6182 u82 82),Z1497,Z1497⟩,⟨Z2665,Z7114,Z2665,Z2665⟩,Z3745⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5377 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1834,Z6518,Z1834,Z1834⟩,⟨Z2961,(R Z7289 u82 82),Z2961,Z2961⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4769 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1111 118),(R (R Z5723 u96 96) u102 102),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R Z2212 u44 44),Z6790,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3254 127),Z7850,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4901 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6027,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6979,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3578⟩,⟨⟨Z689,Z5219,Z689,Z689⟩,⟨(R u126 Z1546 126),(R Z6223 u82 82),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7142,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3799⟩,⟨⟨Z951,Z5399,Z951,Z951⟩,⟨Z1931,Z6586,Z1931,Z1931⟩,⟨(R u127 Z3057 127),Z7577,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4796 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1187 24),(R Z5768 u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6836,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u76 Z498 76),(R Z5077 u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1392,Z6067,Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z7013,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩,⟨⟨Z717,(R Z5274 u100 100),Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6338,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7199 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3885⟩,⟨⟨Z978,(R Z5457 u96 96),Z978,Z978⟩,⟨(R u104 Z2064 104),Z6671,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u108 Z3107 108),Z7644,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z983 24),(R Z5462 u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104),Z6707,(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104)⟩,⟨(R u108 Z3113 108),Z7656,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4803 u72 72) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1192 24),(R Z5779 u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2300,Z6847,Z2300,Z2300⟩,Z3320⟩,⟨⟨(R u15 Z531 15),Z5082,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1398 26),Z6091,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2534 113),Z7033,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3649⟩,⟨⟨Z722,Z5295,Z722,Z722⟩,⟨Z1723,Z6410,Z1723,Z1723⟩,⟨(R u127 Z2846 127),(R Z7218 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4592 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1021 u88 88),(R Z5614 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2141,Z6737,Z2141,Z2141⟩,⟨(R u127 Z3166 127),Z7711,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z281,(R (R (R Z4849 u72 72) u96 96) u100 100),Z281,Z281⟩,⟨Z1280,Z5823,Z1280,Z1280⟩,⟨Z2347,(R Z6901 u82 82),Z2347,Z2347⟩,Z3451⟩,⟨⟨(R u76 Z602 76),(R Z5154 u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1470,Z6138,Z1470,Z1470⟩,⟨(R u113 Z2622 113),Z7096,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3699⟩,⟨⟨(R u79 Z752 79),(R Z5354 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,Z6471,Z1791,Z1791⟩,⟨(R u49 Z2920 49),(R Z7248 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4724,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,(R (R Z5709 u96 96) u100 100),Z1076,Z1076⟩,⟨Z2172,(R Z6758 u82 82),Z2172,Z2172⟩,⟨(R u63 Z3234 63),Z7767,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4869 u72 72) u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1299 26),Z5979,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u126 Z2380 126),Z6937,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩,⟨⟨(R u79 Z646 79),Z5200,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R Z6194 u82 82),Z1503,Z1503⟩,⟨Z2671,Z7120,Z2671,Z2671⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5383 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1893,Z6535,Z1893,Z1893⟩,⟨(R u126 Z3003 126),Z7434,(R u126 Z3003 126),(R u126 Z3003 126)⟩,Z4256⟩⟩,⟨⟨⟨Z164,(R Z4777 u72 72),Z164,Z164⟩,⟨(R u24 Z1130 24),(R Z5744 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2223 108),Z6817,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z449 65),(R Z5062 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1367,(R Z6035 u82 82),Z1367,Z1367⟩,⟨(R (R Z2475 u40 40) u44 44),Z6991,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3596⟩,⟨⟨Z695,(R Z5247 u96 96),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6255,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),Z7159,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3858⟩,⟨⟨Z966,Z5412,Z966,Z966⟩,⟨Z1977,Z6607,Z1977,Z1977⟩,⟨Z3071,Z7602,Z3071,Z3071⟩,(R Z4328 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z987 24),(R Z5478 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2105,Z6716,Z2105,Z2105⟩,⟨(R u108 Z3117 108),Z7675,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z247,(R Z4809 u72 72),Z247,Z247⟩,⟨(R u24 Z1196 24),(R Z5792 u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2327,Z6871,Z2327,Z2327⟩,Z3326⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5086,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1405 26),(R Z6103 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7043 u82 82),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3656⟩,⟨⟨(R u15 Z735 15),Z5315,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6426,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u127 Z2852 127),(R Z7228 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4608 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5623 u102 102),Z1046,Z1046⟩,⟨Z2145,Z6742,Z2145,Z2145⟩,⟨(R u126 (R u118 Z3214 118) 126),Z7733,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4854 u72 72) u96 96),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1286 u90 90),Z5847,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2352,(R Z6907 u82 82),Z2352,Z2352⟩,Z3463⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5161 u102 102),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1481,Z6155,Z1481,Z1481⟩,⟨(R u113 Z2633 113),Z7104,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3718⟩,⟨⟨(R u15 Z761 15),(R Z5366 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),Z6483,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2946 113),(R Z7254 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4757 u72 72) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,(R (R Z5714 u96 96) u100 100),Z1081,Z1081⟩,⟨(R u108 Z2176 108),Z6767,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3247 63),Z7804,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4874 u72 72) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1303 26),Z5991,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u126 Z2390 126),Z6967,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3525⟩,⟨⟨(R u79 Z657 79),Z5205,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1511 26),(R Z6202 u82 82),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2691,Z7127,Z2691,Z2691⟩,Z3763⟩,⟨⟨Z927,(R Z5387 u102 102),Z927,Z927⟩,⟨Z1911,Z6558,Z1911,Z1911⟩,⟨(R u63 Z3025 63),Z7441,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4274 u100 100)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4784 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1177 u88 88),(R (R Z5754 u100 100) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2269 108),Z6823,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u63 Z3270 63)⟩,⟨⟨Z459,Z5068,Z459,Z459⟩,⟨Z1376,Z6050,Z1376,Z1376⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6997,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3618⟩,⟨⟨Z705,(R Z5261 u96 96),Z705,Z705⟩,⟨(R u24 Z1617 24),Z6298,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u118 Z2783 118),Z7171,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3863⟩,⟨⟨(R u24 Z971 24),Z5437,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 Z2004 104),Z6619,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3095 u44 44),Z7629,(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4542 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z5503,Z1004,Z1004⟩,⟨Z2122,Z6722,Z2122,Z2122⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7686,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z261,(R (R Z4828 u72 72) u100 100),Z261,Z261⟩,⟨(R u24 Z1200 24),(R Z5799 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2338,(R Z6884 u82 82),Z2338,Z2338⟩,Z3352⟩,⟨⟨(R u79 Z556 79),(R Z5128 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1428 76),Z6118,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2549 49),(R Z7049 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3665⟩,⟨⟨(R u79 Z743 79),Z5320,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6439,Z1765,Z1765⟩,⟨(R u118 Z2886 118),(R Z7237 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4636,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,(R (R Z5653 u96 96) u100 100),Z1053,Z1053⟩,⟨Z2155,(R Z6748 u82 82),Z2155,Z2155⟩,⟨(R u126 Z3219 126),Z7744,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z300,(R (R (R Z4859 u72 72) u100 100) u102 102),Z300,Z300⟩,⟨(R u26 Z1291 26),Z5883,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2359,(R Z6913 u82 82),Z2359,Z2359⟩,Z3491⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5178,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1494,(R Z6170 u82 82),Z1494,Z1494⟩,⟨Z2645,Z7109,Z2645,Z2645⟩,Z3735⟩,⟨⟨(R u15 Z768 15),(R (R Z5373 u100 100) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,Z6499,Z1821,Z1821⟩,⟨(R u113 Z2955 113),(R Z7268 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4765 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1090 24),(R (R Z5719 u96 96) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2182,Z6782,Z2182,Z2182⟩,⟨(R u127 Z3251 127),Z7837,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4890 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1307 26),Z6015,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6973,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572⟩,⟨⟨Z669,(R Z5213 u102 102),Z669,Z669⟩,⟨Z1534,(R Z6218 u82 82),Z1534,Z1534⟩,⟨(R (R Z2699 u100 100) u114 114),Z7133,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,Z3774⟩,⟨⟨Z948,Z5392,Z948,Z948⟩,⟨(R Z1922 u102 102),Z6571,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3050 127),Z7567,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4790 u72 72) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1184 24),(R (R Z5758 u100 100) u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6829,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u76 Z489 76),Z5073,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1388,Z6059,Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z7005,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3633⟩,⟨⟨Z714,(R (R Z5268 u100 100) u102 102),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6311,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R Z7191 u82 82),Z2806,Z2806⟩,Z3875⟩,⟨⟨(R u24 Z975 24),Z5451,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 Z2010 104),Z6662,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u108 Z3100 108),Z7639,(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4562 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5601 u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2133,Z6732,Z2133,Z2133⟩,⟨(R u127 Z3162 127),Z7694,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z270,(R (R Z4838 u72 72) u96 96),Z270,Z270⟩,⟨(R u24 Z1205 24),(R Z5807 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2342,Z6895,Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5139 u96 96) u102 102),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6130,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3672⟩,⟨⟨(R u79 Z748 79),(R Z5343 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,Z6455,Z1786,Z1786⟩,⟨(R u118 (R u104 Z2897 104) 118),(R Z7242 u82 82),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4676,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1071,(R Z5669 u100 100),Z1071,Z1071⟩,⟨(R u108 Z2165 108),(R Z6753 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z7756,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4864 u72 72) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1295 26),Z5960,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2369 u62 62),Z6921,(R Z2369 u62 62),(R Z2369 u62 62)⟩,Z3498⟩,⟨⟨(R u15 Z621 15),Z5196,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R Z6186 u82 82),Z1499,Z1499⟩,⟨Z2666,Z7115,Z2666,Z2666⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5378 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6519,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2965,(R Z7291 u82 82),Z2965,Z2965⟩,Z4174⟩⟩,⟨⟨⟨Z139,(R Z4771 u72 72),Z139,Z139⟩,⟨(R u118 Z1112 118),(R Z5735 u96 96),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2214 u44 44),Z6792,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z440 65),Z5057,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6028,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6981,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3579⟩,⟨⟨Z690,(R Z5236 u96 96),Z690,Z690⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6230 u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7144,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3823⟩,⟨⟨Z952,Z5400,Z952,Z952⟩,⟨Z1933,Z6587,Z1933,Z1933⟩,⟨(R u127 Z3061 127),Z7587,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4797 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1188 24),(R Z5769 u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6838,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z500 76),(R Z5078 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1393,Z6071,Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z7015,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3641⟩,⟨⟨Z718,(R Z5275 u100 100),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6346,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7201 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3886⟩,⟨⟨Z979,(R Z5458 u96 96),Z979,Z979⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104),Z6690,(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104)⟩,⟨Z3108,Z7646,Z3108,Z3108⟩,(R Z4476 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23859 ok23859)
