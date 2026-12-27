import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31024 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963859940119330832) (lf 9002893906963499352106) (lf 90117)) (node (lf 131403384971431) (lf 6715371533333206204444) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 1117024657037197396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 1004423677276291154) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887652997286160605188) (lf 1008913530458210348) (lf 1098993765584617528) (lf 9887652997286160605188)) (node (lf 135801968418983) (lf 6862972514117985091624) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 122607492284436) (lf 1843297) (lf 1843297)) (node (lf 1056893) (lf 103361072824332) (lf 1056893) (lf 1056893))) (node (node (lf 51131384569877) (lf 981897981551394894) (lf 1098989367538286666) (lf 51131384569877)) (node (lf 581699) (lf 8855256905078282829868) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 1004410480183771174) (lf 7584161833) (lf 7584161833)) (node (lf 3359031) (lf 936852081955274772) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 7600833256674315042832) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 1116994970222805044) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 105015977803836) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 8117414159328276348964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 837759151358033948) (lf 846774593460338738) (lf 1335431)) (node (lf 7583670289) (lf 9297933718055750565916) (lf 7583670289) (lf 7583670289)) (node (lf 121510733439179) (lf 9298276037806919712880) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 14966161512) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 1008913530592428078) (lf 7674755365147364638780) (lf 1187857)) (node (lf 11584825526706189451290) (lf 819747496795750440) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 876611) (lf 120952655151124) (lf 876611) (lf 876611)) (node (lf 3195139) (lf 990907372917112844) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 138551552344148) (lf 1098999263142936668) (lf 221207)) (node (lf 6912925767) (lf 819750793317351470) (lf 6912925767) (lf 6912925767)) (node (lf 68727060930667) (lf 882798991828877354) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 108858631045140) (lf 3178821) (lf 3178821))) (node (node (lf 11342766245) (lf 9150368766067990708240) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 1117012562409111604) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 122608700686404) (lf 68727329169461) (lf 68727329169461)) (node (lf 3457393) (lf 7748569349845961801764) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221798021) (lf 878296496611885096) (lf 990895278289027128) (lf 13221798021)) (node (lf 837769598262853778) (lf 8855274910680699322396) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555816989) (lf 105015977410572) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606779068) (lf 765702099425329164) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 46732801122323) (lf 136350381572148) (lf 891820485607211076) (lf 46732801122323)) (node (lf 4094124077) (lf 1116985074618368040) (lf 4094124077) (lf 4094124077)) (node (lf 1597603) (lf 105014366765092) (lf 1597603) (lf 1597603)) (node (lf 3227925) (lf 990882084149297172) (lf 3227925) (lf 3227925))) (node (node (lf 794657) (lf 1080987068958376032) (lf 794657) (lf 794657)) (node (lf 12175328519692063694914) (lf 8855274920576303972398) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 1004411580500721714) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 7248609300) (lf 3490127) (lf 3490127))) (node (node (lf 8633913991695816810658) (lf 9150404794865009737744) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16174948497) (lf 9298167919530025418806) (lf 16174948497) (lf 16174948497)) (node (lf 8121147507) (lf 108858631249990) (lf 8121147507) (lf 8121147507)) (node (lf 3375485) (lf 891803990382542886) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138699) (lf 1080971124227833896) (lf 108858899480632) (lf 1138699)) (node (lf 64325524332597) (lf 9150666010240467468316) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832853149) (lf 12818645004) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 936846584397053964) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 909835983359918150) (lf 6107144219)) (node (lf 139100906021021) (lf 6715398563727063498796) (lf 139100906021021) (lf 139100906021021)) (node (lf 134155788124324) (lf 990896932388569124) (lf 134155788124324) (lf 134155788124324)) (node (lf 3260709) (lf 936846584397053972) (lf 3260709) (lf 3260709))) (node (node (lf 125905692598437) (lf 6346436645261274316816) (lf 125905692598437) (lf 125905692598437)) (node (lf 120960239354052) (lf 8855401021365870575662) (lf 120960239354052) (lf 120960239354052)) (node (lf 7584194641) (lf 108864469516344) (lf 7584194641) (lf 7584194641)) (node (lf 3359067) (lf 8117369123332002562084) (lf 3359067) (lf 3359067))) (node (node (lf 7315365933) (lf 1116971880478834704) (lf 7315365933) (lf 7315365933)) (node (lf 1089988771729391762) (lf 8265105228598277226574) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 111063493083210) (lf 2039929) (lf 2039929)) (node (lf 878287698908119056) (lf 1098969576329019430) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 155655) (lf 1008895936393117712) (lf 936842187961401386) (lf 155655)) (node (lf 1071961176664260774) (lf 8043537106642709839900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650887) (lf 9150566962934502342742) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 122609640243282) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 1116987276527599660) (lf 7248609336) (lf 5301739535)) (node (lf 1107989974220161190) (lf 8264925063722461151272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106390194929471084095471648) (lf 122608163454996) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 107759119400972) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663780156267462668) (lf 1080977173353726030) (lf 945870278205522000) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 8265069181109560524844) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1004423674323501094) (lf 7449976939) (lf 7449976939)) (node (lf 3277113) (lf 103361341259796) (lf 3277113) (lf 3277113))) (node (node (lf 8486322024707295297670) (lf 8855211853688846254096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 1117005965339246644) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 1004411581708681284) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 7305793448880598712356) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597579) (lf 89620667334684) (lf 7674737345251296985138) (lf 1597579)) (node (lf 925713) (lf 8855220867485170778140) (lf 925713) (lf 925713)) (node (lf 121510733373595) (lf 120959097626716) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 134153237332076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10035389081661512728588) (lf 107214597963828) (lf 936852083566051388) (lf 10035389081661512728588)) (node (lf 103916399648939) (lf 8264979106917989695528) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 14966128660) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 1098999263142838284) (lf 3285391) (lf 3285391))) (node (node (lf 10551960966120767406094) (lf 1008923977362178134) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 963883583311200390) (lf 1008901980485484590) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144620) (lf 990885382885965866) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342661) (lf 945870276460675092) (lf 3342661) (lf 3342661))) (node (node (lf 90067113590792198824411146) (lf 927820693310439440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223377) (lf 1135030259721961524) (lf 6510223377) (lf 6510223377)) (node (lf 112434528969722038816768052) (lf 1098986074036666436) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3277173) (lf 9002947946860493013028) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1171591) (lf 819747502097350696) (lf 891820483057057848) (lf 1171591)) (node (lf 8929061901273685835922) (lf 8855364982673246896156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 108864469516300) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 891802890870751244) (lf 1056887) (lf 1056887))) (node (node (lf 10182981046450943836164) (lf 138551552344116) (lf 8117504248913009967172) (lf 10182981046450943836164)) (node (lf 68723570860085) (lf 9150548923247225389096) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 882795693293994020) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 91263223513108) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 7896134300734210031662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 6936723459416915230756) (lf 3162451) (lf 3162451))) (node (node (lf 1417261) (lf 8855274904083629555728) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 1008908577555513402) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 1098987168514957382) (lf 7986798647) (lf 7986798647)) (node (lf 3473789) (lf 91266713321510) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2885804043) (lf 783720904101576748) (lf 990902974870536248) (lf 2885804043)) (node (lf 33538661720085) (lf 6715389554328785485864) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218653) (lf 7248535564) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 108856349229068) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 936857581392625734) (lf 12550643867)) (node (lf 138551150198940) (lf 7895990184446622285868) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 90166933577764) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 107756703383572) (lf 3211559) (lf 3211559))) (node (node (lf 1026915284114751620) (lf 6862945479326081286160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14765654212) (lf 9150593962542034059310) (lf 14765654212) (lf 14765654212)) (node (lf 17181843694) (lf 12818645048) (lf 17181843694) (lf 17181843694)) (node (lf 3539291) (lf 846766893926121508) (lf 3539291) (lf 3539291))) (node (node (lf 59926403915789) (lf 8855401004873196158992) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 8265123242996786741326) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 1099000918181838922) (lf 66528306077753) (lf 66528306077753)) (node (lf 783715955024183312) (lf 891806189405798442) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999919636250640) (lf 846774590507515954) (lf 77978150488493595035746308)) (node (lf 385069) (lf 9297915703657241051164) (lf 385069) (lf 385069)) (node (lf 2040023) (lf 9298167937122211463254) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 122610311299164) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 107214061076526) (lf 7674728343549600366652) (lf 11745239183)) (node (lf 8120639543) (lf 819747494782468136) (lf 8120639543) (lf 8120639543)) (node (lf 17248821457) (lf 108858027065364) (lf 17248821457) (lf 17248821457)) (node (lf 17249050865) (lf 108858899480588) (lf 17249050865) (lf 17249050865))) (node (node (lf 14765236378) (lf 117653516222531) (lf 9003002014245277368400) (lf 14765236378)) (node (lf 6778691653) (lf 1080958476085788716) (lf 6778691653) (lf 6778691653)) (node (lf 7449960523) (lf 1098983323579875366) (lf 7449960523) (lf 7449960523)) (node (lf 3522875) (lf 936856480001851412) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241189) (lf 6715398548333900709904) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 131948912214068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867123) (lf 936856481008582724) (lf 68727597867123) (lf 68727597867123)) (node (lf 3178861) (lf 882795693897973796) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1409392645) (lf 981874339434151964) (lf 936846586007912498) (lf 1409392645)) (node (lf 63225878470707) (lf 85767544537116) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 105014366601228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 3758260236) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422724115) (lf 117660831105076) (lf 990895279094595644) (lf 3422724115)) (node (lf 102816351084699) (lf 8265069178910537269288) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 134153237331988) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 747687700647411732) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 1135024764781297750) (lf 1564815) (lf 1564815)) (node (lf 5436399685) (lf 7600878309163263246382) (lf 5436399685) (lf 5436399685)) (node (lf 1957999) (lf 1098971775352168490) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 1098992666072973332) (lf 3162443) (lf 3162443))) (node (node (lf 102816082665643) (lf 1008885487811067920) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 8265069186607118663734) (lf 15101206735) (lf 15101206735)) (node (lf 139104933028069) (lf 909835982755938374) (lf 139104933028069) (lf 139104933028069)) (node (lf 3408249) (lf 9003001990056021557284) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13355835527) (lf 927848736896958504) (lf 990899676335603768) (lf 13355835527)) (node (lf 64325255864371) (lf 1080949679992766492) (lf 64325255864371) (lf 64325255864371)) (node (lf 12839492374438441861204) (lf 111057050353676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 90167201529868) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645553156100) (lf 100066497560630) (lf 8117513256112264724548) (lf 10182981059645553156100)) (node (lf 8389107765) (lf 9150566937645734903848) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 1004411579561197604) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 91266444738580) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 6420169578360718196752) (lf 1466531) (lf 1466531)) (node (lf 14698504331) (lf 9150512897748741242926) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 105015306715186) (lf 16040714415) (lf 16040714415)) (node (lf 3391829) (lf 9002758795676143108132) (lf 3391829) (lf 3391829))) (node (node (lf 7315234859) (lf 8265069165716397735952) (lf 7315234859) (lf 7315234859)) (node (lf 102158438002440724053245970) (lf 8265123232001670463546) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 945866978798223434) (lf 16712130775) (lf 16712130775)) (node (lf 3408255) (lf 7674728331454972461094) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11476885643) (lf 819749701120606252) (lf 945870276460675128) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 7895981175048344272936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794719) (lf 105014366601236) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 120952453529612) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 9002956972751445442630) (lf 12550627467)) (node (lf 1564855) (lf 9297942734051098345516) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1098968476817285156) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 115454224302100) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120685952419553314) (lf 8043537100045640073232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 9298276001523035996206) (lf 61028197556295) (lf 61028197556295)) (node (lf 17181843664) (lf 134148203995192) (lf 17181843664) (lf 17181843664)) (node (lf 3293533) (lf 936838887815708708) (lf 3293533) (lf 3293533))) (node (node (lf 103365704237220) (lf 8855446040869469945872) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327135158293) (lf 1008923970718318676) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872496543863466164280) (lf 1004423677142073424) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 819744752043212816) (lf 93465468141610) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1335429) (lf 878297595318222876) (lf 990889780730855474) (lf 1335429)) (node (lf 7583686673) (lf 6862963500321660567580) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278219) (lf 9298167939321234718810) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 1098999263142862940) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 107214061338670) (lf 7674737350748855124028) (lf 11745222791)) (node (lf 8120639529) (lf 1008898681950601256) (lf 8120639529) (lf 8120639529)) (node (lf 942181) (lf 114355585286164) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 990906273405468684) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 123158389325908) (lf 990907373722501202) (lf 270363)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1004400584847409194) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 1098986069003108372) (lf 3440961) (lf 3440961))) (node (node (lf 3825541157) (lf 7895990169053459496976) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 1117010363385823284) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 990899676537126980) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309933) (lf 891802893152731172) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630683653) (lf 1116999920441557020) (lf 882808885621522488) (lf 4630683653)) (node (lf 102816619585683) (lf 7600878299267658596380) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 105015306240012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 115454224007180) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013756563) (lf 131952334995508) (lf 1098981670956892220) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 963862685006069800) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1004393987374891044) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 882795691481792532) (lf 3326221) (lf 3326221))) (node (node (lf 270365) (lf 1080983770423492698) (lf 270365) (lf 270365)) (node (lf 180326886932550) (lf 9297978763947629002798) (lf 180326886932550) (lf 180326886932550)) (node (lf 7449927759) (lf 1004406082942500914) (lf 7449927759) (lf 7449927759)) (node (lf 3342667) (lf 1098993765584617492) (lf 3342667) (lf 3342667))) (node (node (lf 129205167038635) (lf 819734302656217104) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573265) (lf 1116992771199762486) (lf 123709085573265) (lf 123709085573265)) (node (lf 136355885498596) (lf 1004418178912763974) (lf 136355885498596) (lf 136355885498596)) (node (lf 3506553) (lf 801732000116785190) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1187973) (lf 963877533915988008) (lf 936857579513495608) (lf 1187973)) (node (lf 64324987412517) (lf 8855419025868775440412) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101305051) (lf 122609640030220) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 846770192460890124) (lf 909407) (lf 909407))) (node (node (lf 5838659591) (lf 1008913531129298998) (lf 9003002007648207601732) (lf 5838659591)) (node (lf 68723570810909) (lf 9150666016837537234984) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 936838888822538276) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 97860293378068) (lf 3522847) (lf 3522847))) (node (node (lf 88255274378863047984037892) (lf 8264843985735028801552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027415749) (lf 1080959575597416494) (lf 14027415749) (lf 14027415749)) (node (lf 7584211049) (lf 1098976173398679602) (lf 7584211049) (lf 7584211049)) (node (lf 3424599) (lf 6936777502612443775012) (lf 3424599) (lf 3424599))) (node (node (lf 4094009381) (lf 963849490866536464) (lf 4094009381) (lf 4094009381)) (node (lf 133605092909203) (lf 1080977167783460942) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 1004423676739420234) (lf 16577781975) (lf 16577781975)) (node (lf 3539327) (lf 891803992664358950) (lf 3539327) (lf 3539327)))) (node (node (node (lf 24740957921293) (lf 963877534184423468) (lf 1098992666072973368) (lf 24740957921293)) (node (lf 65424767508531) (lf 9150359772062875484200) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843423) (lf 122606686879764) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 882808885621522444) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 113260637093966) (lf 1098987168515063878) (lf 1286173)) (node (lf 1056825) (lf 1080958476085526572) (lf 1056825) (lf 1056825)) (node (lf 8121032807) (lf 105014500982822) (lf 8121032807) (lf 8121032807)) (node (lf 3162419) (lf 134148203675668) (lf 3162419) (lf 3162419))) (node (node (lf 96218610196615) (lf 9297915697060171284496) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 1116992771199516724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 909830485197799484) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 90167201693732) (lf 3408225) (lf 3408225))) (node (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1135026961187029076) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018101) (lf 114356457824336) (lf 17249018101) (lf 17249018101)) (node (lf 927831143100301328) (lf 9002857878166480322602) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 155653) (lf 963877532305375248) (lf 7674737340853250474026) (lf 155653)) (node (lf 131403384971407) (lf 6862945485923151052828) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248573974) (lf 1135039055815114836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332443) (lf 115455701016658) (lf 8255332443) (lf 8255332443))) (node (node (lf 1171471) (lf 1080958476085461027) (lf 120953259130936) (lf 1171471)) (node (lf 104465887019174) (lf 7600842277067709333544) (lf 104465887019174) (lf 104465887019174)) (node (lf 12987084341976450695248) (lf 12818251796) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034801) (lf 103361341259788) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 1008919577168183374) (lf 1098989367538319434) (lf 51131384569869)) (node (lf 614467) (lf 9150404810258172526636) (lf 614467) (lf 614467)) (node (lf 8121032745) (lf 1004411579695415334) (lf 8121032745) (lf 8121032745)) (node (lf 3408183) (lf 945859281344233492) (lf 3408183) (lf 3408183))) (node (node (lf 6715398561535624495238) (lf 774698306382430224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858267791) (lf 1135009369000722484) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 103361341546556) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 846766896878944292) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597575) (lf 878304192388087836) (lf 9002857882564526833714) (lf 1597575)) (node (lf 335889) (lf 783712100559470620) (lf 335889) (lf 335889)) (node (lf 138003542139091) (lf 12818571284) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 134153237332072) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140973581) (lf 1080971124630487086) (lf 909830485801779260) (lf 1140973581)) (node (lf 11585104750433446281258) (lf 8264961092519480180776) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 106994141370981130044981282) (lf 122610311200788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1098993765584617484) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 981902377450422358) (lf 1098999263142969436) (lf 778267)) (node (lf 98531217821735768159698950) (lf 927837185984856110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930605) (lf 1004410480452206634) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 1098987168514752532) (lf 3227973) (lf 3227973))) (node (node (lf 11342758052) (lf 9297942718657935556624) (lf 11342758052) (lf 11342758052)) (node (lf 53331750412305) (lf 1135026961187029044) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 107764958199876) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3482023) (lf 8117504231320823922724) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 783718705078321192) (lf 103361072824376) (lf 1105927)) (node (lf 1089973376620322978) (lf 9297996768450533867548) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 107764957872140) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 90163711868940) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 46731190509573) (lf 136347495456820) (lf 9002902928456405270596) (lf 46731190509573)) (node (lf 4094124061) (lf 1134999473396285480) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 122606552809508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 90166933094420) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 1117015865977405536) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 9150422825756193669166) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 909832140035276850) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 134148204068884) (lf 3539279) (lf 3539279))) (node (node (lf 8633859947400709554314) (lf 9297978747454954586128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353681) (lf 9150666024534118629430) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 122608834904134) (lf 8121147495) (lf 8121147495)) (node (lf 3391869) (lf 936839987327336486) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006739467) (lf 1116985074618007587) (lf 1098987168514752568) (lf 1006739467)) (node (lf 31339638464533) (lf 9298239962830412316700) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766813) (lf 6980100108) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 1098976173398310924) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 102265520816186) (lf 7748569368537659473990) (lf 6107389979)) (node (lf 139100905906333) (lf 6862972516317008347180) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 990882084351082532) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 97863514603540) (lf 3309861) (lf 3309861))) (node (node (lf 774711505958748292) (lf 6420223621556246741008) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13960298692) (lf 9150548926545760272430) (lf 13960298692) (lf 13960298692)) (node (lf 7584161873) (lf 122608834625592) (lf 7584161873) (lf 7584161873)) (node (lf 3391835) (lf 801730900605157412) (lf 3391835) (lf 3391835))) (node (node (lf 7315234829) (lf 1134986279256752144) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970752647314) (lf 8855401038958056620110) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 111057922941002) (lf 66528440393833) (lf 66528440393833)) (node (lf 878294295977984016) (lf 9002812842170206535722) (lf 878294295977984016) (lf 878294295977984016))))) (node (node (node (node (lf 155659) (lf 1008913528579162128) (lf 93465736970282) (lf 155659)) (node (lf 1071961176664260750) (lf 8264898035527627112476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 9298140915524447191126) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 1098993765584724050) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 1116999921515298860) (lf 134148204068920) (lf 5301985295)) (node (lf 3825655861) (lf 8855220874082240544808) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450596896) (lf 107764957872148) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056881) (lf 107759387836428) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 1117005970372755534) (lf 9002956978249003581520) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 8855364991469339918380) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 105014501376038) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 1098981670956531732) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 9150359758868735950864) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 1135020364117164084) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 909834889686761540) (lf 16309182643) (lf 16309182643)) (node (lf 3342691) (lf 7674728330355460833316) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1335443) (lf 107212853379100) (lf 9002902918560800620594) (lf 1335443)) (node (lf 11216124825265393434640) (lf 9150368772665060474908) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 138003542139035) (lf 12817956876) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 134148204101727) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14026940559) (lf 107214866432052) (lf 936852083834486844) (lf 14026940559)) (node (lf 103916399648923) (lf 8855274917277769089064) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 12818677780) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 7248609292) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 1080981569252753494) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1080959575597154350) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314407980) (lf 1004423674591936554) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162439) (lf 990906273405468692) (lf 3162439) (lf 3162439))) (node (node (lf 90068884532267570048622626) (lf 79170474770448) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583965201) (lf 1117024657037197364) (lf 7583965201) (lf 7583965201)) (node (lf 112434676543674628493180980) (lf 1098986069003329604) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3309941) (lf 8117513238520078680100) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1368199) (lf 878301994170105896) (lf 909834881834975288) (lf 1368199)) (node (lf 33538930286643) (lf 963856087936303132) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555767837) (lf 108858027065356) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 936838887815544844) (lf 1056879) (lf 1056879))) (node (node (lf 10182981059645553156114) (lf 837769597188259894) (lf 936856481612562500) (lf 10182981059645553156114)) (node (lf 68723570860061) (lf 9298122875837170237480) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 1004410480049553444) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 846767993437601812) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 8043708253324154880046) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 105015306682418) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 7231871364596804927524) (lf 3227987) (lf 3227987))) (node (node (lf 3020251173) (lf 9150422809263519252496) (lf 3020251173) (lf 3020251173)) (node (lf 63228026200147) (lf 1080966172667183162) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986667575) (lf 1099000917913403462) (lf 7986667575) (lf 7986667575)) (node (lf 3539325) (lf 1098969576328593446) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5033517067) (lf 878297596391964716) (lf 111057654333496) (lf 5033517067)) (node (lf 64325524299813) (lf 6862963506918730334248) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353181) (lf 134153237331980) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 111055640920076) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 981886984287633466) (lf 9002947965552190685254) (lf 14698127515)) (node (lf 1135011022429847708) (lf 8264925065921484406828) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6912794663) (lf 105014367191076) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 108856349229076) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 7600815242275805528080) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (node (lf 16175186128) (lf 6980100152) (lf 16175186128) (lf 16175186128)) (node (lf 3178845) (lf 882795691481956388) (lf 3178845) (lf 3178845))) (node (node (lf 59927477723149) (lf 9298122862643030704144) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 8855446074954330406990) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621024313) (lf 945870277333106768) (lf 70926621024313) (lf 70926621024313)) (node (lf 878297594512916496) (lf 909820588183715882) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1106053) (lf 1134996725959720976) (lf 882803388063350834) (lf 1106053)) (node (lf 385065) (lf 6420241642551826022428) (lf 385065) (lf 385065)) (node (lf 2040033) (lf 9150666042126304673878) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 120959097733212) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892722831) (lf 878301994572759086) (lf 882808888037507132) (lf 13892722831)) (node (lf 3825639465) (lf 927833887449972776) (lf 3825639465) (lf 3825639465)) (node (lf 1153045214564942032) (lf 122608834625556) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050849) (lf 1098987168514752524) (lf 17249050849) (lf 17249050849))) (node (node (lf 120958896808090) (lf 117660831105108) (lf 114356457898064) (lf 120958896808090)) (node (lf 11953940565910645915652) (lf 1116987273641623596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1098969576328912934) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 945863679390810132) (lf 3350935) (lf 3350935))) (node (node (lf 3825541159) (lf 6862972500923845558288) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297806) (lf 138546787287092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159669) (lf 945863686705791044) (lf 66528306159669) (lf 66528306159669)) (node (lf 3195245) (lf 882795694166409252) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483134469) (lf 981891931620196380) (lf 9002947954557074407474) (lf 2483134469)) (node (lf 92484965266054652776169490) (lf 1080949679992504348) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191345281055680184474) (lf 122606552645644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 103358119706636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 119859854393396) (lf 990895279363031100) (lf 5570207763)) (node (lf 138001260109995) (lf 8855364989270316662824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 134148203995156) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 801730896981164052) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 1135024766928781398) (lf 1826959) (lf 1826959)) (node (lf 7047012421) (lf 8264961095818015064110) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 1099000916034355242) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 990907372917112852) (lf 3244363) (lf 3244363))) (node (node (lf 96218878664843) (lf 1080943082922737680) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174948559) (lf 981884780365381686) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863588) (lf 1004413780866187334) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3424633) (lf 90167202086948) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13356032135) (lf 92369916166184) (lf 107759119401016) (lf 13356032135)) (node (lf 33538661834773) (lf 1134992876326518812) (lf 33538661834773) (lf 33538661834773)) (node (lf 12839366271999406669852) (lf 114355585286156) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007711) (lf 1098968476816801804) (lf 1007711) (lf 1007711))) (node (node (lf 3691175955) (lf 107214598209590) (lf 945863680867319876) (lf 3691175955)) (node (lf 4094009373) (lf 8855446054063609479208) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 909832139095752740) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1098969576328445972) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 702640710196887568) (lf 1351717) (lf 1351717)) (node (lf 15772246155) (lf 9298086850338686091310) (lf 15772246155) (lf 15772246155)) (node (lf 8855513644349823500462) (lf 97863783407666) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424597) (lf 765702100364902436) (lf 3424597) (lf 3424597))) (node (node (lf 24741897609229) (lf 8855364976076177129488) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 963883575726997582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 1004418179181199434) (lf 16712130743) (lf 16712130743)) (node (lf 3441023) (lf 7748515307749944885286) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13624369291) (lf 878304193461829676) (lf 990906273405468728) (lf 13624369291)) (node (lf 1499191) (lf 8043555127638289121320) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 90166329114644) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 6979780620) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 1116999922454822970) (lf 990900776652734534) (lf 14698111115)) (node (lf 1564847) (lf 819749693805723692) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1099000915631702052) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 120952453529620) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 8264898028930557345808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556239) (lf 100061195714612) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 134155384815672) (lf 1990771) (lf 1990771)) (node (lf 3342685) (lf 945846087204667428) (lf 3342685) (lf 3342685))) (node (node (lf 11611226276) (lf 9150593946049359642640) (lf 11611226276) (lf 11611226276)) (node (lf 64327672045637) (lf 1080981565829988436) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259417144) (lf 114356189388880) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 878301992559493136) (lf 93465736577066) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1597573) (lf 107212853116956) (lf 97863514652722) (lf 1597573)) (node (lf 368681) (lf 8264916049926136627228) (lf 368681) (lf 368681)) (node (lf 67626206978123) (lf 9150666044325327929434) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 1099000919389798492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 963877534318641198) (lf 891816087292264508) (lf 13892706439)) (node (lf 11511308765289750364200) (lf 1080956277062271016) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 876647) (lf 122609505796116) (lf 876647) (lf 876647)) (node (lf 1157563659344281824) (lf 114356189265932) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 270359) (lf 131948912214051) (lf 9003002015344788996178) (lf 270359)) (node (lf 5839118407) (lf 9150666019036560490540) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 105014769418282) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 936857579513495572) (lf 3506497) (lf 3506497))) (node (node (lf 7046766629) (lf 8043564121643404345360) (lf 7046766629) (lf 7046766629)) (node (lf 6510223439) (lf 1135024762163740724) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867061) (lf 1004423676336767044) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342701) (lf 891802893421166628) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630814725) (lf 1134996726765027356) (lf 891816085010481208) (lf 4630814725)) (node (lf 133603213631667) (lf 819740899725983772) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 122607492284428) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 120952453234700) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161240211) (lf 131948912074804) (lf 1098981670956924988) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 981877083783987240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 860280998322323492) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 891802890870751252) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 1117012567442522202) (lf 6509830173) (lf 6509830173)) (node (lf 180326886932548) (lf 7600896323561772761134) (lf 180326886932548) (lf 180326886932548)) (node (lf 7449927727) (lf 882810542271004722) (lf 7449927727) (lf 7449927727)) (node (lf 3359055) (lf 120953259130900) (lf 3359055) (lf 3359055))) (node (node (lf 102816082649227) (lf 7896026197850478526480) (lf 102816082649227) (lf 102816082649227)) (node (lf 132505178595473) (lf 8265105215404137693238) (lf 132505178595473) (lf 132505178595473)) (node (lf 138554908754148) (lf 990900776048754758) (lf 138554908754148) (lf 138554908754148)) (node (lf 3539321) (lf 9002812839971183280166) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1384581) (lf 981891932425502760) (lf 945864778902454328) (lf 1384581)) (node (lf 64324987412501) (lf 9298140883638609985564) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218715) (lf 120959097602060) (lf 139103322218715) (lf 139103322218715)) (node (lf 14093889000144529899614) (lf 93465468026892) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 107759388131396) (lf 5838921751)) (node (lf 68723570745373) (lf 9298239969427482083368) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 945860936114782244) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 846774590507466772) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414891845003001860) (lf 8855139796094808195088) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14832771275) (lf 1116988373153251374) (lf 14832771275) (lf 14832771275)) (node (lf 62129722695761) (lf 122608163455032) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473751) (lf 7231925407792333471780) (lf 3473751) (lf 3473751))) (node (node (lf 3020201997) (lf 981863889644453904) (lf 3020201997) (lf 3020201997)) (node (lf 133605361344659) (lf 1117005965339295822) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 111063493050442) (lf 16577781943) (lf 16577781943)) (node (lf 13086916643) (lf 936839988938145830) (lf 13086916643) (lf 13086916643)))) (node (node (node (lf 9887652990688889487364) (lf 981879287706239020) (lf 990907372917112888) (lf 9887652990688889487364)) (node (lf 11437233557518980268054) (lf 9297933724652820332584) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1827035) (lf 122606955347988) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 891816085010481164) (lf 8658067577) (lf 8658067577))) (node (node (lf 18143888187405) (lf 113262784577614) (lf 936859780147445834) (lf 18143888187405)) (node (lf 1441222253529727008) (lf 1116987273641361452) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047274537) (lf 122606687027238) (lf 7047274537) (lf 7047274537)) (node (lf 3195187) (lf 882808885621522452) (lf 3195187) (lf 3195187))) (node (node (lf 127005338443943) (lf 6420241635954756255760) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 1135007169977434164) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 990895278490615868) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 1098968476816965668) (lf 3440993) (lf 3440993))) (node (node (lf 3154468903) (lf 9298275985030361579536) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509879316) (lf 1080987063388209236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140754200477940) (lf 1098992666073096272) (lf 140754200477940) (lf 140754200477940)) (node (lf 927848735286345744) (lf 7453367404769078444074) (lf 927848735286345744) (lf 927848735286345744)))))) (node (node (node (node (node (lf 286725) (lf 981874338628845584) (lf 891806191956049962) (lf 286725)) (node (lf 131403384938639) (lf 756690504942682140) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 8265123247394833252438) (lf 14430134471) (lf 14430134471)) (node (lf 8255266875) (lf 122609640210514) (lf 8255266875) (lf 8255266875))) (node (node (lf 1140973575) (lf 1080958476085649452) (lf 120953527566392) (lf 1140973575)) (node (lf 135252682399922) (lf 783718699776720936) (lf 135252682399922) (lf 135252682399922)) (node (lf 12986944728738600452128) (lf 14965735444) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034785) (lf 1098981670956531724) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 8117513262709334491216) (lf 85837127663781805736280084)) (node (lf 680003) (lf 8855274919476792344620) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 1004418176765280294) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 990895278289027092) (lf 3424567) (lf 3424567))) (node (node (lf 8486285992611741450374) (lf 7895981161854204739600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967695) (lf 1008919572671742004) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 1099000917242314812) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 846766897147379748) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1204363) (lf 927831143905607708) (lf 7674728338052042227762) (lf 1204363)) (node (lf 925737) (lf 6715398554930970476572) (lf 925737) (lf 925737)) (node (lf 121510733439131) (lf 107764958093380) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 134148204068959) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214731789) (lf 1116999921649516590) (lf 9002920938456868274236) (lf 2214731789)) (node (lf 11585104750433446281242) (lf 8855256902879259574312) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 12818645012) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 120953259130892) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 981902379597906006) (lf 134148204101736) (lf 188431)) (node (lf 127008023109831) (lf 95663149187118) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 891817740988891178) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 945866977925742612) (lf 3260741) (lf 3260741))) (node (node (lf 1400875) (lf 819734300642934800) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 1080987063388209204) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389300) (lf 107759388057668) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3506545) (lf 936838889426518052) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4765048839) (lf 878297596123529256) (lf 103361341259832) (lf 4765048839)) (node (lf 1089971177395601554) (lf 7896134290838605381660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 107758515421196) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609204125884) (lf 846766893925957644) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 46732801187861) (lf 136352529055796) (lf 9002920942854914785348) (lf 46732801187861)) (node (lf 8389107771) (lf 8265105207707556298792) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 1004406082002976804) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 90167201529876) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 9297996778346138517550) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 936853737799548978) (lf 16175194319) (lf 16175194319)) (node (lf 3260753) (lf 134148204101652) (lf 3260753) (lf 3260753))) (node (node (lf 8633913990596238000266) (lf 7896044212248988041232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 8043708259921224646714) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147479) (lf 108864469827654) (lf 8121147479) (lf 8121147479)) (node (lf 3416479) (lf 945847186716295206) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2885787659) (lf 1116985077504344104) (lf 936859778536783928) (lf 2885787659)) (node (lf 64325255864357) (lf 6420241649148895789096) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980386013) (lf 14966128652) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 103358120001548) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 107214866645050) (lf 8117504250012521594950) (lf 10537361555)) (node (lf 103916332482716) (lf 7600842279266732589100) (lf 103916332482716) (lf 103916332482716)) (node (lf 7449944167) (lf 1004423674189283364) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 97863783038996) (lf 3326245) (lf 3326245))) (node (node (lf 8412490009117514285188) (lf 756683905725431824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14765654218) (lf 9298122879135705120814) (lf 14765654218) (lf 14765654218)) (node (lf 111225898279995991999184976) (lf 122609505796152) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3440987) (lf 801730900873592868) (lf 3440987) (lf 3440987))) (node (node (lf 33538124849165) (lf 8043744265628499492880) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 9150548944137946316878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 1098989372571549770) (lf 66528440295481) (lf 66528440295481)) (node (lf 774708755769425936) (lf 846770192461004842) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 548875) (lf 1080953530431176720) (lf 1098971775352242218) (lf 548875)) (node (lf 1071961176664227982) (lf 8855193845887406506012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950551) (lf 8855446079352376918102) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 1135001675037114412) (lf 134148204101688) (lf 9731956875)) (node (lf 66524279136309) (lf 9150368779262130241576) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305041) (lf 107758515421204) (lf 15101305041) (lf 15101305041)) (node (lf 1056865) (lf 1098986069003108364) (lf 1056865) (lf 1056865))) (node (node (lf 121508719730843) (lf 1135020368882270286) (lf 990906274210873424) (lf 121508719730843)) (node (lf 1728707) (lf 9298086849239174463532) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 122606687420454) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 891820483057057812) (lf 3391803) (lf 3391803))) (node (node (lf 2751782949) (lf 9297933711458680799248) (lf 2751782949) (lf 2751782949)) (node (lf 131405532684431) (lf 119852807913524) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 909834883244310596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211625) (lf 7748515306650433257508) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597587) (lf 963859940924637212) (lf 9002920932959310135346) (lf 1597587)) (node (lf 1466419) (lf 9297942725255005323292) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 6375505932) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 134155384815724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13959831694) (lf 13086916660) (lf 945859282820808764) (lf 13959831694)) (node (lf 103916399583387) (lf 9150422822457658785832) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 7248535572) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 134148204068876) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 1080981571400237142) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 1116988373152989230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 105014769811498) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3457353) (lf 114356189265940) (lf 3457353) (lf 3457353))) (node (node (lf 90068884478223274941366282) (lf 963849490866274320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 1135039055815114804) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187076642734132) (lf 1099000917779185732) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3252619) (lf 945846088681275428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 878304193193394216) (lf 936856480001851448) (lf 1630343)) (node (lf 31339638579237) (lf 981870486714220572) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057693) (lf 122608834625548) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 990882084149297164) (lf 1056863) (lf 1056863))) (node (node (lf 10182981059645083369476) (lf 927841589735833654) (lf 936856481880997956) (lf 10182981059645083369476)) (node (lf 4094074925) (lf 8265123222106065813544) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 891817740586237988) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 882796790993436692) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 6198808649475800924176) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 8265069182209072152622) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 97863514972210) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 7674593222366639472676) (lf 3277139) (lf 3277139))) (node (node (lf 4094009387) (lf 9297996761853464100880) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020456222141603906) (lf 1135009369000935482) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 936859785985917002) (lf 16712130803) (lf 16712130803)) (node (lf 3359103) (lf 846767996390572070) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11476787339) (lf 94568939159596) (lf 111057922768952) (lf 11476787339)) (node (lf 64325524299797) (lf 7600833269868454576168) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135030266232520860) (lf 134148203995148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 114354578456588) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 8117513257211776352326) (lf 12550627475)) (node (lf 138551150084252) (lf 8855220876281263800364) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040911047) (lf 90167202013220) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 111055640920084) (lf 3162411) (lf 3162411))) (node (node (lf 30239724216359) (lf 756683907872915472) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 9150666020136072118318) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541456) (lf 12818677816) (lf 140753663541456) (lf 140753663541456)) (node (lf 3244381) (lf 891802890870915108) (lf 3244381) (lf 3244381))) (node (node (lf 103915460059301) (lf 8265123208911926280208) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327135158341) (lf 9298167932724164952142) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515496) (lf 1004418179583852624) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 89619861766160) (lf 936842186350592042) (lf 89619861766160) (lf 89619861766160))))) (node (node (node (node (lf 1138821) (lf 1135014318145765392) (lf 909824986230226994) (lf 1138821)) (node (lf 385041) (lf 774704901304713244) (lf 385041) (lf 385041)) (node (lf 16644833494) (lf 8855446081551400173658) (lf 16644833494) (lf 16644833494)) (node (lf 16846250203) (lf 120953527591004) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 878304193596047406) (lf 882808888305942588) (lf 11745222795)) (node (lf 8120639541) (lf 92364614303784) (lf 8120639541) (lf 8120639541)) (node (lf 843877) (lf 111057050353684) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 936859778536783884) (lf 17249018097) (lf 17249018097))) (node (node (lf 120958896808090) (lf 119859854393428) (lf 1098992666073170000) (lf 120958896808090)) (node (lf 15369543813) (lf 1135001672419541036) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 1099000915765919782) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 990899676335603732) (lf 3375425) (lf 3375425))) (node (node (lf 7046766631) (lf 7600842263873569800208) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125265038) (lf 1008923970718318644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415253) (lf 945863680263340100) (lf 68727329415253) (lf 68727329415253)) (node (lf 3244397) (lf 9002893903664964468772) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 1098976173398753330) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 1116978477548339228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675162) (lf 122606686879756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 107756703088652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422773267) (lf 123158389325876) (lf 9003002003250161090620) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 9150512894450206359592) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 134155384815636) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 90163711868948) (lf 3260685) (lf 3260685))) (node (node (lf 122058542629006) (lf 1008926174237950042) (lf 122058542629006) (lf 122058542629006)) (node (lf 7047094343) (lf 8855256906177794457646) (lf 7047094343) (lf 7047094343)) (node (lf 7584210991) (lf 105015306289202) (lf 7584210991) (lf 7584210991)) (node (lf 3260747) (lf 115455700910100) (lf 3260747) (lf 3260747))) (node (node (lf 129204361732267) (lf 1116971880478572560) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448465) (lf 1008906378532257846) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863588) (lf 936857580520210502) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3449251) (lf 1098968476817358884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 92364614426664) (lf 107759387836472) (lf 1187975)) (node (lf 64325524299827) (lf 8265105201110486532124) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441861148) (lf 115461539381260) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974959) (lf 91266713174028) (lf 974959) (lf 974959))) (node (node (lf 5838659603) (lf 981884785264377910) (lf 9002956971651933814852) (lf 5838659603)) (node (lf 8389107757) (lf 9150593959243499175976) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 909817291058266148) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 846770192460890132) (lf 3473695) (lf 3473695))) (node (node (lf 88253503491431971867082756) (lf 6715317483540607893520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314800843) (lf 963865983540953134) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 122607492759602) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 765702103854563364) (lf 3359063) (lf 3359063))) (node (node (lf 59926403964965) (lf 9150512881256066826256) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222074355730) (lf 981897974504915022) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 990902981514461258) (lf 16577880279) (lf 16577880279)) (node (lf 3473791) (lf 882796793409601574) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13624500363) (lf 94568939421740) (lf 114356189265976) (lf 13624500363)) (node (lf 31339772796967) (lf 8264916056523206393896) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 122606552645652) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 7248216076) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 9003002008747719229510) (lf 14698373275)) (node (lf 499769) (lf 837764092583641132) (lf 499769) (lf 499769)) (node (lf 15503777959) (lf 860285396503117862) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 6979780628) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100948774286038799349235726) (lf 963870381587218484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679251) (lf 882810542942093372) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 990882084149461028) (lf 3318163) (lf 3318163))) (node (node (lf 12617883818) (lf 9298167898639304491024) (lf 12617883818) (lf 12617883818)) (node (lf 51132995510293) (lf 1008926169741606996) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710125199416) (lf 122609505992784) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 837759150552727568) (lf 1098971775351849002) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1138823) (lf 819744752848519196) (lf 97863783088178) (lf 1138823)) (node (lf 368657) (lf 8855211860285916020764) (lf 368657) (lf 368657)) (node (lf 104576584825608357357961242) (lf 9298239996915272777818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 12818677864) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 1008901980485435427) (lf 891816087560699964) (lf 13892968591)) (node (lf 1531963) (lf 1116985074618105896) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 115455096930324) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 114356457701388) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 131954482479188) (lf 1098993765584797778) (lf 270351)) (node (lf 6912860231) (lf 9298239971626505338924) (lf 6912860231) (lf 6912860231)) (node (lf 15772246187) (lf 122606955462698) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 945864778902454292) (lf 3522881) (lf 3522881))) (node (node (lf 57728185999397) (lf 8264925050528321617936) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965263) (lf 1008926169741606964) (lf 7583965263) (lf 7583965263)) (node (lf 66528306045013) (lf 107764958167108) (lf 66528306045013) (lf 66528306045013)) (node (lf 3244399) (lf 9002902910864219226148) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1351813) (lf 1135014318951071772) (lf 909830483788398648) (lf 1351813)) (node (lf 133602945163411) (lf 7896026204447548293148) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817045) (lf 12818251788) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975708) (lf 7247921164) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 131954482479156) (lf 7748524331441874059332) (lf 14161436819)) (node (lf 1548349) (lf 1008898681950863400) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1004396186398179364) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 936838887815544852) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 1135026965952036954) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 7896044228741662457902) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1004410480989077554) (lf 7449731119) (lf 7449731119)) (node (lf 3440975) (lf 120953527566356) (lf 3440975) (lf 3440975))) (node (node (lf 129205167055019) (lf 8264961079325340647440) (lf 129205167055019) (lf 129205167055019)) (node (lf 16175079633) (lf 8855401025763917086774) (lf 16175079633) (lf 16175079633)) (node (lf 138555110105316) (lf 1004423676470984774) (lf 138555110105316) (lf 138555110105316)) (node (lf 3187075) (lf 846767993437749286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384593) (lf 1008913530189774888) (lf 990900775847247928) (lf 1384593)) (node (lf 33538930286629) (lf 8855446047466539712540) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709890977949) (lf 120952655151116) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 93465736462348) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1098986069003403332) (lf 1269787)) (node (lf 103916399599773) (lf 9298275998224501112872) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547813) (lf 945846088077295652) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 882803388063301652) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044026257412) (lf 9150287701274697891856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832722117) (lf 1135002771931168814) (lf 14832722117) (lf 14832722117)) (node (lf 7584194665) (lf 107758515421240) (lf 7584194665) (lf 7584194665)) (node (lf 3490135) (lf 7305712384087305895972) (lf 3490135) (lf 3490135))) (node (node (lf 7315234853) (lf 1008885487811330064) (lf 7315234853) (lf 7315234853)) (node (lf 1089990970954113218) (lf 1135020364117213262) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 111057654505546) (lf 16577650871) (lf 16577650871)) (node (lf 136352529055779) (lf 9002956955159259398182) (lf 136352529055779) (lf 136352529055779)))) (node (node (node (lf 9887652997286160605194) (lf 981891932693938220) (lf 115455700910136) (lf 9887652997286160605194)) (node (lf 11437512781245968695318) (lf 783718697629237288) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827031) (lf 105015306240020) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 936852081955274764) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 963883583041880142) (lf 9002947967751213940810) (lf 33537050976269)) (node (lf 1597507) (lf 1135001672419278892) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 882810541465698342) (lf 8121032805) (lf 8121032805)) (node (lf 3326259) (lf 891816085010481172) (lf 3326259) (lf 3326259))) (node (node (lf 100616656707719) (lf 774698304234946576) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 102260219002932) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 105015977771068) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 7305757420083579682852) (lf 3473761) (lf 3473761))) (node (node (lf 11142328842320922066958) (lf 6346436651858344083484) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761367) (lf 1117015860944044116) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1099000918584492112) (lf 2056315) (lf 2056315)) (node (lf 89619862028304) (lf 7674728333653995716650) (lf 89619862028304) (lf 89619862028304)))))) (node (node (node (node (node (lf 90119) (lf 981891930814890000) (lf 9002902914162754109482) (lf 90119)) (node (lf 855780147877691534) (lf 7895963154052764991516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650899) (lf 8855419057754612645974) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 115455969452114) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 1080971124496269356) (lf 1098999263142838328) (lf 3154255887)) (node (lf 135252682399910) (lf 7895990182247599030312) (lf 135252682399910) (lf 135252682399910)) (node (lf 12987084341976450695200) (lf 103360468844564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056889) (lf 936856480001851404) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 945870277937086544) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 9297996777246626889772) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 990883183862710310) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 103361072824340) (lf 3522871) (lf 3522871))) (node (node (lf 8486322021408760414342) (lf 8264916043329066860560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 1080977167783411764) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 891820484734795844) (lf 16846315731) (lf 16846315731)) (node (lf 3228003) (lf 9002857874867945439268) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1335435) (lf 927848736091652124) (lf 9002893911361545863218) (lf 1335435)) (node (lf 7583637521) (lf 8264925057125391384604) (lf 7583637521) (lf 7583637521)) (node (lf 138003542139083) (lf 115461539487826) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 134155384815720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5435957261) (lf 1135014320159031342) (lf 7748569363040101335100) (lf 5435957261)) (node (lf 11585104750433446215706) (lf 9150404808059149271080) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 6980100116) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 120953527566348) (lf 3252619) (lf 3252619))) (node (node (lf 778263) (lf 1008923975214694486) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 963865983540690990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 110016824881924623630630956) (lf 936853737262678058) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293509) (lf 1098989367538040852) (lf 3293509) (lf 3293509))) (node (node (lf 32438747488267) (lf 837748699420852240) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096337) (lf 1117015860944044084) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582258228) (lf 122608700719172) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3178869) (lf 936838889694953508) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9666409167489918418951) (lf 107213658423336) (lf 1098981670956531768) (lf 9666409167489918418951)) (node (lf 1089973376418857106) (lf 8265069172313467502620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 122608700391436) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 882795691481792524) (lf 1056891) (lf 1056891))) (node (node (lf 10182836931262867980292) (lf 138549404860468) (lf 7748569367438147846212) (lf 10182836931262867980292)) (node (lf 33539064504349) (lf 8855401018067335692328) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 882810541331480612) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 1098968476816801812) (lf 3326229) (lf 3326229))) (node (node (lf 352291) (lf 1117024662070427760) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 927837186387722286) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 990889780932476978) (lf 16175194287) (lf 16175194287)) (node (lf 3293521) (lf 747687701855387684) (lf 3293521) (lf 3293521))) (node (node (lf 8633913991695749628042) (lf 8264979093723850162192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 8265069188806141919290) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 108858899685446) (lf 8121147447) (lf 8121147447)) (node (lf 3441021) (lf 91266444886054) (lf 3441021) (lf 3441021)))) (node (node (node (lf 5033271307) (lf 1116985074618228776) (lf 945866977925742648) (lf 5033271307)) (node (lf 64325255864341) (lf 774711498374479912) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101304989) (lf 12818677772) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 107756703383564) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 963872585778118714) (lf 936857581124190278) (lf 10537361547)) (node (lf 138551150198956) (lf 783720898799976492) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047274567) (lf 105014367158308) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 103358120001556) (lf 3162407) (lf 3162407))) (node (node (lf 1026913085091496068) (lf 6715371526736136437776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14765605060) (lf 8855446057362144362542) (lf 14765605060) (lf 14765605060)) (node (lf 140753663541456) (lf 122609640030264) (lf 140753663541456) (lf 140753663541456)) (node (lf 3490139) (lf 9002812838871671652388) (lf 3490139) (lf 3490139))) (node (node (lf 59927477723173) (lf 8265105194513416765456) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995625029) (lf 9298122896727891165262) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621122665) (lf 1098989367538212938) (lf 70926621122665) (lf 70926621122665)) (node (lf 878296495001272336) (lf 882798990016839722) (lf 878296495001272336) (lf 878296495001272336))))) (node (node (node (node (lf 286739) (lf 1080971122617221136) (lf 1098971775352274986) (lf 286739)) (node (lf 8781505959233624260750) (lf 9150341751067296202780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843415) (lf 9150593984532266614870) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 120953259155548) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 1135014320024813612) (lf 7305793462074738245692) (lf 9731956871)) (node (lf 3825655849) (lf 9297942731852075089960) (lf 3825655849) (lf 3825655849)) (node (lf 17248821469) (lf 122608700391444) (lf 17248821469) (lf 17248821469)) (node (lf 17249050873) (lf 936857579513495564) (lf 17249050873) (lf 17249050873))) (node (node (lf 12617752730) (lf 117658683621460) (lf 990906274479308880) (lf 12617752730)) (node (lf 1613893) (lf 1008900880974118956) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 105014501408806) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 909834881834975252) (lf 3506491) (lf 3506491))) (node (node (lf 31338833174565) (lf 783705503489703952) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 123151745450036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 1004413780731969604) (lf 2007157) (lf 2007157)) (node (lf 3309929) (lf 8117450188125295378468) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 963877533110681628) (lf 8117504239017405317170) (lf 7158066364012550996100)) (node (lf 32439284441139) (lf 837755296490618908) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 14965440524) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 90162369560588) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1204243) (lf 117658683621428) (lf 9002956967253887303740) (lf 1204243)) (node (lf 138001394393259) (lf 927833887852838952) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 14966161428) (lf 1925351) (lf 1925351)) (node (lf 3457287) (lf 134148204101644) (lf 3457287) (lf 3457287))) (node (node (lf 1826971) (lf 1117010368419266646) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1135002771930906670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 105014769844266) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490121) (lf 114356457701396) (lf 3490121) (lf 3490121))) (node (node (lf 90068884532266470469812234) (lf 981863889644191760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716473473078771728) (lf 1135043453861691444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028083) (lf 909835989198389318) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375481) (lf 9002956954059747770404) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208351879) (lf 927833893154439208) (lf 945863679390810168) (lf 11208351879)) (node (lf 31339638579221) (lf 1008892084881096732) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718556701) (lf 111063492804620) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 90166933094412) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840616371454885892) (lf 927848737836482614) (lf 9002947964452679057476) (lf 83418980840616371454885892)) (node (lf 4094074909) (lf 8855419032465845207080) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 891802892548751396) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 945847186716147732) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 6346382602065745772560) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 8855364992568851546158) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 122607492726834) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 747687705076613156) (lf 3342675) (lf 3342675))) (node (node (lf 3020251149) (lf 927820693713305616) (lf 3020251149) (lf 3020251149)) (node (lf 102157552558725185994768402) (lf 8265105217603160948794) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 936859779543466058) (lf 16712130791) (lf 16712130791)) (node (lf 3383707) (lf 846767996659007526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624270987) (lf 107213926858796) (lf 1098989367538040888) (lf 13624270987)) (node (lf 64324987297813) (lf 774711500521963560) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 134155384815628) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 115454224302092) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 945864780378947654) (lf 14698111123)) (node (lf 1564859) (lf 9150368781461153497132) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 122606553235492) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 114354578456596) (lf 3195179) (lf 3195179))) (node (node (lf 30239724199943) (lf 7895963147455695224848) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028331806795) (lf 9298239972726016966702) (lf 61028331806795) (lf 61028331806795)) (node (lf 140753663541456) (lf 14966161464) (lf 140753663541456) (lf 140753663541456)) (node (lf 3277149) (lf 909817289648832548) (lf 3277149) (lf 3277149))) (node (node (lf 103365704237220) (lf 9298140877041540218896) (lf 103365704237220) (lf 103365704237220)) (node (lf 46734814781461) (lf 981902372551442516) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 990906273606893648) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 107212047810576) (lf 945849385739550762) (lf 107212047810576) (lf 107212047810576))))) (node (node (node (node (lf 1204357) (lf 878296495806578716) (lf 936846584397103154) (lf 1204357)) (node (lf 925743) (lf 6715389547731715719196) (lf 925743) (lf 925743)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 122610311331932) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 927848737299611694) (lf 9002893916859104002108) (lf 13892706443)) (node (lf 66524279119913) (lf 963862685005807656) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 122609103093780) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 945870276460675084) (lf 17249018081) (lf 17249018081))) (node (node (lf 14765490333) (lf 123156241842260) (lf 1098992666073202768) (lf 14765490333)) (node (lf 125357547602052) (lf 8855401020266358947884) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 860285396771553322) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 107759119400980) (lf 3408193) (lf 3408193))) (node (node (lf 57728185999399) (lf 783705505637187600) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1080981565829988404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 1004418178778546244) (lf 68727597867109) (lf 68727597867109)) (node (lf 3260781) (lf 7674737337554715590692) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2483200005) (lf 1080971123422527516) (lf 1098976173398786098) (lf 2483200005)) (node (lf 92487031319405306755432466) (lf 1134992876326256668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029609626) (lf 105014769303564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 114354578161676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 131948911951907) (lf 103361341620284) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 9298086847040151207976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 860278799299035172) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 846766893925957652) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 1008926176385433690) (lf 2214830097) (lf 2214830097)) (node (lf 7047094341) (lf 9150404811357684154414) (lf 7047094341) (lf 7047094341)) (node (lf 7449960527) (lf 122607492333618) (lf 7449960527) (lf 7449960527)) (node (lf 3293515) (lf 115455969345556) (lf 3293515) (lf 3293515))) (node (node (lf 102815948431499) (lf 1134986279256490000) (lf 102815948431499) (lf 102815948431499)) (node (lf 132506252353743) (lf 1080963973643927606) (lf 132506252353743) (lf 132506252353743)) (node (lf 138555110105330) (lf 1004417079401119814) (lf 138555110105330) (lf 138555110105330)) (node (lf 3473785) (lf 1098968476817391652) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1384583) (lf 107213658685480) (lf 1098986069003108408) (lf 1384583)) (node (lf 29140480991253) (lf 8265123215508996046876) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839492374438441811996) (lf 115455096930316) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974943) (lf 93462246801420) (lf 974943) (lf 974943))) (node (node (lf 3691175943) (lf 981891933365026870) (lf 990899677141106756) (lf 3691175943)) (node (lf 8389107741) (lf 9298167911833444024360) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 936853736860024868) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1098971775351734292) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044227608610) (lf 702640712344371216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8634058124478159274122) (lf 1008901980485746734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211053) (lf 1098983324385181746) (lf 7584211053) (lf 7584211053)) (node (lf 3408215) (lf 801730897383931940) (lf 3408215) (lf 3408215))) (node (node (lf 59926403964941) (lf 9298086833846011674640) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 1008919572671791182) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 990902975072010314) (lf 16577880247) (lf 16577880247)) (node (lf 3506559) (lf 9002893904764476096550) (lf 3506559) (lf 3506559)))) (node (node (node (lf 15944059559941) (lf 107213927120940) (lf 114356457701432) (lf 15944059559941)) (node (lf 31339772796951) (lf 8855211866882985787432) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 105014500835348) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 134148203675660) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 1135014320964337722) (lf 1098987168515031110) (lf 8043618171440365453450)) (node (lf 466977) (lf 94563637559340) (lf 466977) (lf 466977)) (node (lf 1108016365720617126) (lf 1004400584578973734) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326257) (lf 7248216084) (lf 3326257) (lf 3326257))) (node (node (lf 100617059377319) (lf 9150341744470226436112) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 1080963973643681844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 882808887433527356) (lf 7852679219) (lf 7852679219)) (node (lf 3375457) (lf 90166933258276) (lf 3375457) (lf 3375457))) (node (node (lf 12617883812) (lf 9150666003643397701648) (lf 12617883812) (lf 12617883812)) (node (lf 64327672045589) (lf 1080983764853276756) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130805) (lf 114362027966544) (lf 16712130805) (lf 16712130805)) (node (lf 878304191582781456) (lf 846770195682263082) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1204359) (lf 878301993364799516) (lf 1098976173398360114) (lf 1204359)) (node (lf 925741) (lf 9150359765465805717532) (lf 925741) (lf 925741)) (node (lf 104576584825608357357895706) (lf 9298240000213807661152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 7248609375) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7600842263877932630150) (lf 1008901980485607470) (lf 9002902924058358759484) (lf 7600842263877932630150)) (node (lf 33539064487963) (lf 1134999473396023336) (lf 33539064487963) (lf 33539064487963)) (node (lf 942187) (lf 122609640030228) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 1098992666072973324) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 136352529055828) (lf 1098993765584830546) (lf 778273)) (node (lf 5302181895) (lf 9298276000423524368428) (lf 5302181895) (lf 5302181895)) (node (lf 1126030764498567338) (lf 882810541734133802) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 990900775847247892) (lf 3547567) (lf 3547567))) (node (node (lf 7046897705) (lf 8855220860888101011472) (lf 7046897705) (lf 7046897705)) (node (lf 5436465169) (lf 1080983764853276724) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 107759119622212) (lf 66528305913909) (lf 66528305913909)) (node (lf 3285391) (lf 7674755351953225105444) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 774711505823563816) (lf 936852081955274808) (lf 1613957)) (node (lf 133603213598867) (lf 8855256896282189807644) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 14965735436) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 134148203380748) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 115460667555987) (lf 136347495333923) (lf 891820485338775620) (lf 115460667555987)) (node (lf 4094124085) (lf 1080956277062533160) (lf 4094124085) (lf 4094124085)) (node (lf 1990819) (lf 1004400584444756004) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 945846087204503572) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 1080987066810892384) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 8264979110216524578862) (lf 58829979639883) (lf 58829979639883)) (node (lf 110620845065368920025317422) (lf 891817741525762098) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3457359) (lf 1098999263142838292) (lf 3457359) (lf 3457359))) (node (node (lf 6862972516324592599178) (lf 8855256889685120040976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206673) (lf 9298122883533751631926) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 108864469794886) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 882796790993584166) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92368641507460) (lf 1080956280485314600) (lf 108858631045176) (lf 92368641507460)) (node (lf 33538930286613) (lf 9298167905236374257692) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353243) (lf 122610311200780) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 97860293378060) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 1098986069003436100) (lf 3959660571)) (node (lf 139100906021037) (lf 783720896652492844) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369543845) (lf 1004418176631062564) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 891810587452260372) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 9297861653864642740240) (lf 95119098552453) (lf 95119098552453)) (node (lf 14832771269) (lf 8265105211006091182126) (lf 14832771269) (lf 14832771269)) (node (lf 8657969261) (lf 122608700391480) (lf 8657969261) (lf 8657969261)) (node (lf 3539287) (lf 7674647265562168016932) (lf 3539287) (lf 3539287))) (node (node (lf 4094009357) (lf 1080943082922999824) (lf 4094009357) (lf 4094009357)) (node (lf 981902380672499858) (lf 8043744299713359953998) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 122609103339594) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 138551552344099) (lf 1098969576328986662) (lf 138551552344099) (lf 138551552344099)))) (node (node (node (lf 9887652997285959254020) (lf 1008900885470511148) (lf 115455969345592) (lf 9887652997285959254020)) (node (lf 11437512781245968597014) (lf 6715398561528040243240) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827023) (lf 97862910623764) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 945859281344233484) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 981897979403911246) (lf 9003002010946742485066) (lf 51129237020685)) (node (lf 565315) (lf 819749695819005996) (lf 565315) (lf 565315)) (node (lf 8121098345) (lf 882796792805621798) (lf 8121098345) (lf 8121098345)) (node (lf 3424565) (lf 909830483788398612) (lf 3424565) (lf 3424565))) (node (node (lf 127005875314855) (lf 6715389541134645952528) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300559) (lf 1080966172666970164) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 122608163815484) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 7674692301558441803812) (lf 3490145) (lf 3490145))) (node (node (lf 96218744414351) (lf 6420223628153316507676) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 1135030259721961556) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 990907373118521426) (lf 8389615707) (lf 8389615707)) (node (lf 107212048072720) (lf 882798992701292586) (lf 107212048072720) (lf 107212048072720)))))))
set_option maxRecDepth 524288 in
private def p31024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aae3698128808f1abc02340118d560042352c6a500211a8635080108d3b1a7400846cb827611c424487790f8a1b2c06f81050f86180431487770f9e1c2c12d82a4a4330d5c1bd8368883b11cc20e43ff88ea0ffa200c4750801100e23a840286eb11dc1ba437988ee0de21a1c30306850d1e181834686830c0c1a043d3860a0f4a909c471090d120e2388482890b11c42424ecf82823b3a8eec2ef23b90c5e18383168a5711ec29551e98cd247a28f3c14d23cd47be0a791eea3bf0bbc8ef43e58b160f928aec2ff22b945de2699176a2ff01348bf452f85e614ba104c2f30411083e179820e82cf052c0b341638296058a1cbc47f072d06fe0a781be8387053c0e141c1829e0702218c47b08610d5e1858356872311fc1c8438f88fe0e3a1cac47f07290a1e178828685130bc414443dd861a0f7215dc2ef05750ad617782b4830f05340c34189829a06220e2c14f038909060a88240848b054412243df861a0f7a0c1c14d03050cb6184832c881711f4205428585e20a122dec0950b7909260a8824884870544121424782a2091a0e3c14f038d0cbe184832e86570c24195432786120c9a194c30906510f8e18683e2887311ec21c443588f610d2219c47b086510de23d8436892711e424951ed8612484a8f2c30d23c947460a791d0898313048f651c38296470a8c7c151231d459e17891668417060c0c384ef0415485e25885b48ebb1e043ae47058f6a1c127ebc5470ad13b367668fd6a42b1b143d5521380a613d4197521181320254017520f803612ac0b2520d8966008c0c24fd385e2174c1424ecf88e21a3424343e1861a0f82766cecd1d9e0fe47e94ecd87e20fb4766520b85e60244297520982720b0c06f8104a40f0fc486850d387f20fc4869520581e6023409a52038d0a11d48fe83c90ec21d8c3e787c50eee1d5c243811b08014806342844b23ea47fe09d8783020a1b4638f86d0a3fb038c30383c90839477630782b49f1f47747c68eb907d63e3a245c47109150c5e01f8316a3f711f423c8414a3f3150c2a084c285070bc414151f78ef61ece3da87b2a3eb11c409d844b090d446e79f90d907de446a8f9c65f0cce18f21f0c58b07c13f76348863e9faf3b4c7ee83ef1fad42be65a8e0d07de36b284bcf0b215e0fbc84b43e1817a0f828f8c6912322478c26151ef8616147426151ed8966008c0c342b785de0ada8f5d1e323cd47a63308640a3cf012c0c351e588f611f41ee51e389e613bc33c51e183620ad211ac1490469477e30782b6a3bb477475f83e71d8147761fa83ef1f5546463489190a3b70c341f051d9a18643141b690cea3af0b8423591d285730bbc15c51d585de183c15c51d381d204528e8c51d00ea071272cc67b0b3618a2106c2f3041905a60a584dd02d107360e68e5903a23a0a0e6c1e1039a397289cc1df227106a60a380650351473e10491cd8a9e152c26141af828e01940d751cb86ae0df41b451c98f7e1ac28e3c035238b134418947278eea1c9a8e1c4df0082059a8e0c4dd0b6946fe059803704de0fc48ac91bda2aa0332362c7750d8946ee31d85b68d8f1c4c36351b9895e12c430d513d89ea44f28dbc0c5020946d604880aca3671a0417d51b18f7e1b6a8d7d19d0d1e19e28d6c30908fe11f419751ab80d606b237cc7bd0df146a626b84d321bd469e7c984cf1f290f9605e83e4a34b0c24028809d065d08f6017823d0509468e23e802f01ca04d28d0c779233f1f14365519d8c161824261519b8a2a154a0b2c14b02c906160a68184a27b053489e519981c2107a1c9c47f013a0e4a8cbc71b0eff1e043bf51958c0e038c152519385de185c8c8c5410cf1463e2c580bd048946362bd84c30b9e16e28bdc4a322f614b28c5c4cd02b5462603884b5096612bc0e380ed005d461e2a3856ca30b183c33c5183a2de1b7a8c0c60d0c791e56310852c8d4f1a9c3ca8528a2ff12ac252832aa2fb128c8bdc7910f7a1e128b1d1630dbd45e631083f70b5545de0a1803303d205728bac1e922e7156c361c50d0a511aa639286a90d8603228b8c72322df1eb43ca516d8c4616aa8b5c19b02b145a635487a90b55459e2ee8284a2cb12b425482a9048d1cc639887bd0e41458e353879522c31574294515f8e621ef436d515d89aa00e41fc8312a2b70fc405980cea2b3135c137815ca2af033c8aac6e122a71e7c36151518e621ef4358514f81fe02028a6c3b30ae315142b6452f8a8e0832295c60d0869125e29784970a5515ae2b586610ae1452e286852c872715441c9514385e6082a322c47f0aa20e5a321c6430cba19127fdc47f07251bb68a186ec8e571ef4398469f8d3e1caa3dfc7bd0dd9001600280010a1e06b23c6c50f0a1a3fea3a6c6a90e991a8e351878c8df7137c89f46e98dd21efc37d51498d5a1bc28a3c52d228b1cc48a1c7bd0f211cde3df86e8840f0bcc10346ad8d5a1cda373c7bd0dcd45061838316a27f052c0b446bb8f461aea89ec053030d16f633286610366082a2dbc5bd095216da553c29505160a4c553513b83ba076c0e58e5c9ca73edc0f18e52a273078c0e78ff6a26f158c2b09088a26b198c330830906160e5a0acc14302b144ce0a684b104760622896d12d114608544075131842e08a44c9512f8ac2158c85b512d842e08a43f5512b809e04d2894c21704522682893c14105f5) (ReplayFast.packedGroup 6 0x107e9358bab083e4a661cc856aa52f06e415c5295a3e2484a922c60d24894a4e04680aca4cf129c25b85b8974f06dc5d3441fa4ce107a948c7590ef5498e3b18778a457041c4dac6cf0e35107e4da841f045248aa927c693249d2ebe3aa877709152e9e11c802e9733012c0174afb81be2bea596c0e501ce00ba20fd267083d2bee1658b989187015401748bf8cbe199c320470f8d721e6a20fc9b5118626d409e88bf174e498c10e821515f62cb42a3841f03ea06940d8870f175e2e0634885688e1f2e0420f82c50e1e045a947c6930c1e1902946c73b06ed4a2e2c28678a5131a8c36e52878e361dfc245525381d2494a942c03500fd4a0e306845b0c814a060d8925d02564752939c13724c214ee165853aa4c3113451ac67f091122fe45f8a34a45f06c432e8661057204ac92e48bf936a22fc461c3bd118522fe5d389b524c622fc9178bae918708a45d548bf8d1a04dc20f88c3117e0b5c226822909122eac10e821515f614ec5968b810a8e06c492e812b057219747eb52538362497433482b89733180415348c18d32124a20fc41f11812e2626d9140883f49cc1e0841e918b11f409a441fa4e6498420f8399118a2e9c5bcc69923d52316929841fa4e6498420f869911892a763d48716918b47ac1de9272883f107c460472d8e5a1df2460c56b24e5107e20f89b5174e087457d8215165a04fc939868d07662e24245877b0eb249cc7eb82f324c22a7446288c10cbe16f45d08b7924da2e64088812b00b6015c8d1441fa4c226d45d3821d15f60b8c5d782dd1702180410a868d027e0af421d84890eee1de43b087a90c56453c20f4ba182ee0a1a20fc43b24c22bec1718baf05ba2e0430092730aaa0af445f84610e1e2e8428780e3083e14a43768780a4ff1d64201527d81d6491293dc69308ca489293cc3c10ad549de103820d0a960712934c12b0a5549869309268a4eb0ef48c352518d224942930d26124e648be3488215245d49ce9358baaa4e3022c1bc5263a4c62eaa930d26105d949be30c8438a4c3499c9358bab146a2ebc93082e90ad626d45d3844d0cfe04ec1cc84890ef608543ac8b2d0a8e497404e8b89153a06c4104817716f204ac0bd804f065649b45cc8fd70cbe1974916d22d081549b618d85c98b96036c201453b8c02037c226867f027611c43bb87790e16467c3d482a7054a0414083862b0c52453c032850f0aee02c429487910f7e1be436c81ad046a172429d8784a4d708a4934c9b524cf017454e5261a4c22eac932c3bd0ad549869309263845226d2930c3bf015a024410b8b2ca4bf184c076823f057549760d89142a45b463c15d47cb86ae0d8a368c6d10f952a7654e8223245a26d292dc0e3083d496611c8282a4af071c0f9470f88761c3a92ac04b03091c3e300867f08c22e8407182a70e1e1dfc9095253875226d2928c3bd2499493e2348492a49b1194249524b81d610da924c0e1088e491e2ff841ea48b0d2c21b524389a607a48bb9241a30614b291bd23706ed48fe15381a5228548f604980aca47702448a15239807a059a91bc33d06cd48d68d08106a45b2a741128bab078248b2919c091243948c68cb8488a45f3f5c596522d953a0894915c56b175548a6299922786360de2912c3bf0925488e18d8338a397472c02f522181c217fc1e4841ca43f11641ee521d8a8e450a90dc55122851b36048805e8d771aec36652058e9a1c92901c5ff083947f63bd8759080147c63d48778a3d7119c24951e18e4e1b528e7c7850eed472e0248134a38b004436a51bf82521e228d5c5450729466601e8162a32319fc2269212a317151c10451798e221e0a8acc0bd0b16091a8a7c629099e18aa3ecc14d23e11f5e18591ca847b0bc411e420b829a082a3eac5c524051f4e17991ce8fa305348f544878d0a121a3e7c031229d1f3626791788f2b133c3ca47c588f648123e1c47323f91ef630591908f6b0bcc8f047ad828646fa3d1c2ff23891e0628991aa8eeb11cc8cc4767806e456238fc143231508ce0a4823282ab050c0aa41ab828e06aa0d6c14703590d261818348891311c42444175828a05d20b8c14502e105ce0a28172868b0c0c1a2415b8286056a0abc14302ad05760a1815c846f052411b431385fe0c4a1e8c30507a10c8e1808322879b0c141e643d5860a0f521e7c305079d107e239841e86ef11dc1bb46af8e3e1aba38ec71f0e391c4638f87108e0f1c7c38341298f0204a2367c7810d9d1d063c087408e5f1e043b346bd8f021af2389c7810e5d1bde38986f68dcb1c4c37246b98e261ae237ec7130df900463ba80108ee31dd43b847478eea1d1a35bc7750d6d011e3d180468f431e8c3d0473f8f461cfa396c7a30e591bce3d186f28ea71ed43a946ff8f6a1bfa3acc7b50eb11ea63e287c28ec71f143b147518f8a1d42386c7c50e191e163e787848d571f3c35547618f9e1d823aac7cf0ea91cee3e7873a8e171f3c38547018f9e1c023cfc79f0f511dbe3cf876e8e131e7c384453f8f5a14fa3b6c7ad0ed91cce3d687328deb1eb437a46b38f5a1aca36cc7bd0db11a763de869c8e931ef43a4465b8faa196a3cec7d90cb51e2e3e8865a8f131f5c32d47878fa6196a3c2c7cd0cb514fe3ce853e89471e1c25146d98f0a128a36bc78b09451b563c484a282531b5c09446d38daa04a2357c6d90251)) (q (ReplayFast.packedGroup 6 0x33ac6668cbb19ae13340cd81590dc61adc19a8df706b20d7c6f08e1300ce01fc07f8caa99d732ec63b8ceb03924d7469a81cb186d34d60ed8cba99d7333465d8cd7099a31dc675815903164caa675ccbb19ae133463b93610dbe45bc67583331ac209346e28cd322c64db2675c6df22de33aa666cccd1a5f32ec0ee8d2e999b34d463b8cd719761334995818b199a055a69accbb1a6a31da666ccbb0066335c36f916f199a319a675ccbb19ae13346d191610a1e14349c54ce188260f1266bcce11c3a335c65d84d319d631dc995818b02ae1b7c8b7852d0c3a0bc4179804b0312138c0a193611b7e0c0436d86d9096212949b98d4b0aee16ec7114ceb98ee35a465d824d2709338663b8cbb0392072c9ae8d2c99af143c2868d2d26d6376a65dcc7727060bc4179804b031232ec6188035198e129418b4ccd99a6143c2868cd69977333465d4cd7986e4dac6274cd3898e31dc2ae8529039207440f1935d186d33369c18c76997719dc33282f319ce30c467584c7199a32ec28781d703e615a42ae8aed0a5208549ca8798999b339c2ae938f198e339c63b9361199a4d740e4936b19a6143419a8cd706be338403384c70a521e6435b807f01fe31c29cac6b726dd4e3e63b93612706339c1998ccc9a5f31dc0e4935d039634ba69ad373271e320c12b8d34a71f098c9c753938afe476a9c8c4b7038d4e3e126937318f94e3603280672717347c9b58d8aa71309940ad538792fa085456f5385a6e6352a9aec2ef05e20bcc0e0935d037d4e0e0d0932aa7034e0426684cb198d4e066ce84d919cd4dfe10a8a64a6fb1a8c282537b88420f729bcc5fb26ef17a420f5375896e16d2944d2890a094db69b6850f26d634929b9c2ef05e20bcc12182410962007c0c4537185de0bc46d493451a754dbe032807aa6db4d841998daea2c7143401d916302b94dae17782f326d3147403a81c68f9b4cc43e653678a1e1b62289c51306894d9634e86db02b504a623b808b02514556058825722a94d8e2bc86d8a6c30bc4179935f89ea014c0c4535d895e00740c4535b8db61b8c36f872b0d6e45bc1a2807b074a14a29acc06726994d5e2ad8528a6ab10149a9c04d06594d46033807ea69f1c9c189534d8dc61adc03f45a58dc21e7c2d2534b8afe16ca90ac0bd0b160922687c0411a17137c8a04cf98082450267ac291196f033490a85a898ef31dc65b8cf519f132de68786770cca0bcc65b8d0b0ad215749a4c215165532de6878cb70cee199468585690aba4d1e02e89b29a23131c8b04cf585de0bc412782671a2233d49a2c58104852e0e1618b828a4f1e4429353438e1e01fa9a0c06500fd1ace35986dea67f28bc1628a36846308c436c526b89fe49aa99dc6dd0d461b7c8b784cd03ba157499d5155819a455438f533d8aba055c36f86dd22de1a8c99dc5290936141299cc03726694cde0a981a2a66b46f40ad53318f3e1b828fec61d01f20ba265bccb705e20bcc8fe532d85de0bc412182410952005c0b351fda65a2a441098b2099fb136c18b4cb7a662199433985fb265a33e499a8cb7266231dc20884131a16067454b8a951532172c06d933723fa2e2467e51fd87ea0fbc8fe8ecea66f0bcc53e8059042a259299ad32f26624cce33286730bf54cc6996841f052233e2996d32d19ea31dc1278cf8a65f00f426e8166a65b0bbc1788243048212a42c0801718ee059c688826f196d4cae17882f30307012c0c151ab877646aa994c2d123654c9e3008784a64b04ac087532389620cac1ec5321829e053410443d987b2102a945c6950ad116262c4928a8c571804315531f9dde41e41378f70a55700bc90892aaa63b450c10681b502f6130a98dc5c50bd94c6632f93178cde15a298ac43f0bfe19fc09d926105b24b12967c06f06c51d6e09f8089259e122a325c0890eb61d5439f877706f2192c984531381ea186421a52c78cfe4b1a047c08d011e00ba988c0e701ca230e02c88c2a49b1a4c92651d585be4752987c4650d260b7c320530d8cfe10fc244530b8d1a4c2609f83a909154c1e2e580db04fd4c162268106a6071b9436b5301889a2b0a316d1f10c594bfe223844517fd29261d3839b149148d609d80e1088248d490952fd83c6077472752fb83c6077472152f99cea076c7bc52f79f66076c75552f583c207647d94bc58c0217fc5e252f389fe2b72978ce5303ba076485d52ef8b8a17ba976c0bb02694bae17792e981d204d2973c0e905714b962a8809d07294aee06d92baa5c70ea41cd89d4a5c311ac32052d785c64b5a96fc0e923bd4b7614589c0a5b716042dc52d986ae0d9a96bc46b022d4b5604c818104194b4696880ef04814af62a892bca5a3463c96882428a37146c0e252d38bfe18aa968c58908694b3e1bb877d8e7e1df2966c2dd23a54b2e14185d7048d4b26003807ea58f484c962d1f10c514b0e044808716a14b06908820ca57f0c341858432a57b027410652bb8b9609f295cc39323a2486a95bc25123294ac61a592b0a56b16840628f3ea4ff49fc39e47438d5e1d0a959c0ef02694ac632e8661086e4abe0958ffaa55b197c5d046cb889a1b2a955c1b322854aa638582a5045a0a12953c0e108394a960958436a54705dc10492a18cde0a1a94fc4f500a60cb294ec17705114a6e0d8921b813a486a5d5c6b90e511a961a387330d49) (ReplayFast.packedGroup 6 0x11fc19384e31b87370c6e5c50d195d1d0e3a183769b8710641818c670e6a1ab43a686d5001e0f4a6d0c47d08fe13a42738d0123da36226bfc47d08fe34548f68dca9a9f4e9c6de4cf988ae4dac6518c97193e353c657836703d2136c67c8c749a9f32bc263850d18ce1cac3c89160986313646184ca989ba319601e913e9757075c525d34117561e8a3c3c5ed0f661e1a488c7310f45115e6548dc31b4224447088a4b1c0a0f9c22b8ddf1c42143401c87a30e421cac9d54a4b922238447108dc31b4211f423d830d07ca353c654803907ea02c43d187290d8e292c0644be3809a46b2488cdc31b422f8c23c847b122211b407c8dc31b42319401a8e2108fa1e8c39486c719524e6c0648e05015e0f7a488cdc31b42319401a84571bbe3884268850d0c3a244431d8e271afe1e8c391916f03c614b26bfc3f91951244630e8dc31b4200d422b8ddf00ce3884268850d122219ac3318d7f0c7e07ac9b5852d1c0a1e443cc872b0e4e0d1c1e487a29b874eb41af8df52752381448893a50792115c6ef847908fe4ebc6e18bd6a75f19d433185671bea4ea47028911274a0f2422b8ddf275e370e1b693a71b854ebe23f83a717b14e969d693a91c0a33f471393a507e232a29d2c35f08fe11ec5ea847917ea19d43318df50ace4e929d6d3a91c0a33f47138e2108ae377c335866308f6384431e83e9083218845fc53ab98ce31929d4c47d08f60f7c8f28017095245029d3c47d08fe4d829d2c3a117ed4e8e2fd91faa74302cc13380cc98ef075c63b445788fa11ec22b8e0508fe4e841ab802507bd349e6938728a743115c70284b723c9115e22b8c6494a711e423d8a5317f211045ff445788ae32a29cfc47b08fe4e7603a851d06ad4e0e31d846c8d83160412344579c4200c405993832736368467e8e2707e20324360876d06ba389c33a8663025e11fc70881110c42115c1ac8df50ace29229cdc03101660c141f786a9238d4e0e07f8e1106ba0d6c6d08df527060cc46e153998f6617ca9cbc2a905cd4e5623e847b26c94e0e23e847b08fe0c9c19484af003a0d5a9b6c2a905c934fe01d8d3e949703fc63249119222292c7088ca907ee0fd47138cfd1b41292e5258da112222f8e9c18ca8949719d4331835f1bea159c5f1936c9223292c4888da1149611f423c8bf10cea198c1af8df5074e159c5f94a4b9c2211f423d8bef08f22fc42208a4b271f04bc088491188fa11e45f886750cc624446ef835b1bea159c5f1491188fa24449c28bf31c4231948e380350e521ae411481e318b54e2e1e0856ea70b19d43318568a7070fe41f78e2726d638129b9c2e30c814dc608d848aa6db11e423e847f17c20e746064be3874e11f423f839b17c52a760a0868d0bfe10fc1689329153a18a29b5c57f23c94d9618683e4989b09bc0ad4c35989a47b461a5361809a0ca29adca53149b10fc526534f8c3203d415c52258a1a350e2688d4296f30ef45bc5217829a052c0d1448788e211242cc8487237b47dc2f751858d2246128b6d2ed23b5458e34b9224a28f01140b94e2983d21d9a709c70d054937de24f83d28da7019c286935a808f011c3694de5a2ae45da6f0c66f0acd375613581e502b934be306843098d712c40c34c5b80ce01ea62ac0eb08710d16033850d06891eae1368d2f01fa1eac362915a835f143c0eb81ae8d431cdc3504c4f83d21eb2624d1bd22ed30de2ee840a986300ec0ae4c2b80ce14348a38344893b48141894349831a0562119c2751879069e34382fb02df1bf42f740438086310a0b6cd1f03f61a9a021cc3119ea1a9c01d84d9187230ac12b80b102da30dc61e8275031e056c36d86e70df208d424e85730af205d462a8043008a312417782f3080a0cb48ed84af004a071a0b6c0b104ae05bc35382ef05e20bcc5b98b7d02da2c920b7c0b104ae136401d83ef07ea0fe462a8c5b18d615fc61e86a704ea063c0ad86db0dce1be439582350466127c24e817102ea069c02180451892101419483dd06d6105c2108349189d05b60d384d900760bfc0a2816d02de4d926e6c0b1018d2bd657a82c314293336666815c9b8b143c29646fd8e3a1eea36bc2370dfa1b5a6d7c25b1b5d36fe06791530e4a0c4a6d7c4d5007236bc39483129b5f02c4693c6c7019933d669a8c6b05de0bc41208243096e0bcc01281c70ae602bc69386a7187a30ac6218c3703f60fe401c826705e20bcc67a8b209a4f349c26a84cf1b45349e17782f11a4e13449a28e289ac3143c2944d45831a1a9a6a1c31322e214a269fcccd02b134d617782f1268934be1f8857522d9349e116937099af0fbc1894ccda69e1b8a65dc1e902b131de28787948d4f31dc9b986a698cf019c20c83468d4f319c66b8c7726c234fc35383331a751a9e69a8c671a4e333465d8cd7099a34bc1ac81591aa2350c36f855d0a1a1a9a69acc67197600cc61c4d2589620622666cc6718ee4d8466693731a7d33ae0ab8cd3a30614a2666ccd7066a31dc63393731a89319e6978ccd1976335c2668c7726c2319c693815919d61b7c8b78cd30a1e1434692936b1b5d349e66b819b197533ae66b8c671a5e333465d84cd02b21b7c8b7833519a6157499d850f0a1a125c2f08ceb1a4e4dac6e64ceb8c3a33ac63b82f105e60d641af8dd5009618840c48de51957129490b4c6798ce31dc9b08dc51a5e))) (q (q (ReplayFast.packedGroup 6 0x192a3adc3a30eb54bde97e92f6a60b04ec98252b5889e4ad2365c2c90d951f4699587d09b9704ec6e54ccd89b2333265dc0331975324e01b8c92a30b0bbc8c24e29828638a29b3c03506254c3e268914aa2e7131c8b952ff88824bfa929c2dd24a548a61ce9228a443111491052b383ae4aca1ecc5d507b149f6307930ea4c304ec930524588be49128e3c46124f946ae17f91c68f03051c3c0476782861d9a893c68d224d369e1d88da69a1b024c8d54be397c634329adc12b01593e2619a83371f114d3e1088213107d4cd6173933185da03a415d532389b20fd466652b380ca143c0d6523f8b8e09f28f6c2dd03624d3a8f2c4890efa0de28eac50309fe217a8b8c01f26452fae8b891d5073e0eac5f551d5a2e227441ce89f0a35b14541ab517187520e9c1cd89d2a2d711841f1516189da0caa8abc051026945560be8286a15f122c1cd92130892273a713c3f307f23cea710c333066e3e5a708ce1106660cc488a4e11a1ee0cdc8754e0d89d205ca704ce0904ae09bc8194e099e6209647704df79bee096412b8f229bef3b7c137902a9bdb37b481a826f1dc537b612c82571e8537a62c482469ba711fc04981349b9711049094db78eda1d2a607c47108ea303a6d9c5490985369e22c92b10925178e1a2850d06d6178c2944ccd807633326d0c6610cd218f26bfc7c51186345623d92b29a0b0374095923e9a071f0c93184849a0304fc1d1930c99f7087c114898699ef1a149774cb98e920f422dac5810b691be601b915702b516a637c8cfd197233dc66584cd185e09dc01b936b1b2e02cc2d4933499ef38145f14cb997c6381465c4cd1a6b6293a65cc6f919fa066c6654c978eaa1eba649c26302b5319e0d0805e97c7011c7138be298b310646fb8c66986b198c23c847d0ce217ec20a4be386663402004c009019116a613782631ae6098c67e8d5e87cb06c48ea427784ee0f945f185a904c6357c9b583ef1acd16a6023833307ca00dc266827708f211f46af819d02b616a499d8da697c70f9413b86f91b5a09bc6d686630ce217ec9bb8d5e8df30ccc02345a98bc210521f2c2770b521be41f28ccb07f233ca1f2c47d0ce211ec5f18d0107ca365a5f1c47d0ce211ec1fc90af1a2a0f9618683e523ca0a142588e208df316a413b804726d60ccc6cb45a984ee0fbc1f88ccb1a0238146d64277862e12a426d84df23ca09dc67983f119bd09de02383170952479426d827706ba0d7c2d483f11bd231bc71681e9197116a62668c591ba637b4704836d192e45d213bc2771c360fc4700427787ee0fac7064047a74e011c66882771b6e16a40508c3503b633e437186b7083600c43e78c5b1b7a0d6c6d945a9a74e09dc6db847908fe4e141e24047a74e011a13bcdcb274e09dc6818e0519a2198c1cc86750ade38442b1847908fe2e1c1cd8ba4818f1b8c36280c684ef4e9c6e5804719a235fc331867104de4de467d42358a0616a2023cd03008e12940d09238808f198c3388be31a0633ec0238cd1185e38146bf85fb01f7099c9bb4047808e38446e5404797c6011c7138d88808f33ec0ce84cd0076056c3718727007613340238cf7272a341418983ef192502161f885a8808f2f8c681804b0cea04cc2378671029208b467d8285030e06240c581a119a2450c266824d273e36cc1818da11afe372c058803702b61b6c37186f90d6e4dac6828579046a08dc13b8c3503b6019c34e807f00f6037c07d8085008d368667d86630ce2163c9bc4c7995a60e6c55945a389c62f8c63c84e909ce36846818e110b4638146bf826719f538461318cfa9c0b06849974cf788fa11fc67b40cd81660fc40664dfda662056a6a0d16f0a4933de6a091ed19ed341623e847f1a0a47b46dc4da19bfa4e5427393a71b7231e46d08e110166125406691530e4a3814713c6630ce233f49d14da189ce13a41f783f11b4233f46bf4e1189d2139c6178031186937f627484e709c619c41428c791c22340c6fe80370b4638860d091e69c23138c5f14e05862636826fecc790ce20a1427384e909c6198c9d38d031a82479c0c581a10b4645548fd85fb26d633f46dc83ef1b41372e20d8c3499f711f423f8d6323da33ea61ac47d08fe30d22d1c47d08fe168a657c19b08ad323e0a384c726cd31ee12282ba983b30745314c2f985e106e20d84571c0a372c63a841b273e31ec6578ca31c2232d46fe8d0f191d384622b8c9319fa323a702c35d1926323a6fec2ff07e631dc8b891c69beb167c6014c93a74e0ccc6494c1d983a110460f4ddf892e460c8bb4dcb88ae33e436f916f03b6133420d939f18f632bc28791609b871b9467cc033099a076c8b54cb9898e37f46bf917319370db464bc79119031cac1a24a4581f2187423645e7899a05622d1c4e909ce32e48f68cd08837106c2d185e7191e0ccc22b45e786be115c19a8c9a8bc715541e245a3a74e324a20dc45719f2328c64b8dc3196a328c64783f3099200d418987210e56019c09781110836372c1a3441b98f20fcc264803506261c943cf8721060611f4237847b0832106c64f830d07ca32040a485770b46178c2f386d90a220cfc3c4875d148a0ccc1ff4a4588f211f423f8be10882291263cc47d08fe13a42738c7923da324a2d1c5770b4618846574dc3996a115c26493a9193e15d41f48ddf1926139c6e14ddf88fa) (ReplayFast.packedGroup 6 0x49dc9a382030cee19d409a5347a75a087c9a3540998020a445db52f78c06500c7aa86610cde466497b9409236a4ebc7cd84db0bf6394c2f48e50a8230a44552540f833e064c7a7540d851626fa9d6d3ad1cea073c7f9540b9cee078c8465409a5f63de29d6c1e303a2395a89bc21f27593e1689b90770aba41d2728c21b1f0939067208e50a7ab4f540564f5d9f3a3aec12d8f5c9f373e6c97b83331f92078c7234f9b9c92078c7cd540788be18f2a01c21f2805501607a82baa807086c1088a8aa803014c0c252e99d8615747624f55843e4ba2728cf55039e3942720c1e303a239029ffcfa703c6392a9fdc2fb0dfa17ca8dec59b237a122a6fac59b1be9121e2e38486a4ef04ac93b8206a7e30aac12353df843a26ca9d6c21d0422267a974c21d043625d2441c55d21991af644186bc9e8319a433093de910b3c5c7138f429107158c2b08f408d7b3cbc2ae8f2c8c072c7c9d693f1057a4ba49fd8b1b0d0e220c44284c50a62068c02e8989042a04f4576855102ee2c2c5808477073e0a442e38f791eee0bec38d87150d7a1d043018784a7f71294330866f0bf6068c57c84db00964f047bb8f6b06663db4208832ca5d329dc111821313122bb404892e916360a6458d8a770a063dda974c6770cea198433785fb0b620b9c97482eca7ef19ec2cd85eea7e32c7c9d693f096070a541458b029f933ecc7e48f9aa7e34fec9f8805d27ea4f642a893f7052a4ff620993c2a7f74fc411293cb27d2024433a86610cde299c14a93c70bf616c417392eb05d94fe63a087b8a7ef2fac1e293f70aba3e929fbcbeb078a3e9a9fac05d27454fce3109398a7e33de42ae8f76a7a30894911d3d114d91cb6911827f8e5a122a08dc7af0f761c0438e827f02360bea93bc2ad00e249da9ebc2ad03894f4618d8a70a75b4f5c9d684dd0cc219bc57c85fb16360a549e8908aa7af4eb49eb805d23314fbe38e82faa7db089453453d789ba19bc33085fb27864f6414a93d721154fae18d8402a7d3085c1128a64a7c7089453353ada75a137426f86610cde15742fd8b1b27c62be402e855d052a262410a8aed0aa24f4482b805722c24f9e1999062a7cb171c2f753e389ba19bc33085fb16364f862818a76a7bf119431e53db82824f4a301c50b011202a41bb837900ce139c29487910e561b643018346a75b1374330866f275a17ec84493db16364f7614a8af8a7b7422426e866f0cc217ec892919927b6099c7a053db883e085c1488adf17422bca9ebc59f27ad4f66114897ca7af08a44c153ada75a137433786610bf62c6c57c829527a242329eac0930aa5465e7679197224d4f4e3469287224d4f462cf8b10a75b19bc26e86610bf64eb402e84ff278f089453c53ad89ba19bc33085fb0ac619a49d1855127864eb49e3863d279312341e253c7a7864e64114897d052a166c84653c38452262a9d6d0770bd2445a8e7c607239d2c5657b8b150b362c4a9d1c217045225ea9ccc22913192e6611493c8963f2e649d193c717324e8c58f8f8305ea3dda58fc6610cd219bc26e863f0bf62c7c58e8b1b273213749d64b1f89ba19bc33085fb163e4f0c17a8afd211609b477a53c38cc2137433785fb163e4e6631182f521152c7e8219399163e0a5457e539989ba158426f8229278502062e385f280fb171c9cc40018102000403e51e1a3c245729e7c22514f54f361d18b0aa79708a41128960a3ef47dc24553c992fa16844c153c783c6078474053c581d20ada9e1d0b921263c1c854862100724574858872906b61ae47408c5b21454e8e5cc90b705ea42229bbc091040d3fe656f82d115e12e665cc93a326ee2e647fc93a2a76708040d14ff98cde19842fd855d1ff24ecc9a3c21d268e0a5402e89f69ff319bc33085fb03a207842ae93b3033e2b6414885e9154a3fe49c28286a76707840f18e64a74715749d984dd27864e8c7b453c389ba067c53b81a315f24f061458b0100ba05dc9dfc989276f085457653b38aba1984334866f0c7e17ec58e8b1b276e0bd431193b31ef54ede2ae93ad95f249ae2cd8295208d2e665cc926b26ef1374722526b97321984334863f24d6087c9db526b8cde19842fd90bb208a17a420f82671e113e1610f8ad897332e647c282f51ef13f261998f92973319bc33084dd0bf619a431f8b991f924ecc93582d109fe2c7a583c2d1057e2c1a7e4d0bb208a17a458d841f042e0a2c5778ba116052e66337866109ba17ec334863f277e4ddc5cc8fc9275a29da7e4c195033e3f225ccc66909564e1415c80f101da00f45cc5377a6ee089453d82c514d54efe85d90450bd2067c53c53bd8b42167c58f53bb866639ea9d5c04d06554e8e9d186690cc24eac32053b9817209129dbc2d5059a2eb29dac55122c14eae23593aaa76719a433084dd0c7e4e8a1c0c38122c1391672281e103be3942722ce4503c63e129d8ce0d008a42749d7c38122fd4e1625384a527094eb627f8a78a7572be41678a1ca753033c005807ea74b088c4c453a3963a0b4457c53858402061400e81c2a6f301c40e15377963a0b14582535781ca02fa675c4d319d537960198de4989300cc624516da6d645b2955d32125554c768e6931c8faf14543eb423d897a08f2681c43d1a0545d6269917499af00e466b44878cf6121a3d5c4cf0f554cee2639356a5fb066c99d464b873e)) (q (ReplayFast.packedGroup 6 0x193c72c53a380da070a9c2c213232e29d29bfc08b1d17036c745533d8c521b4408253378b42107a973c59b0b322a5294ac2d527b54a3694a862a9d170c6c2e58e8aa4ff0b448cb524b94f2084c5775059a0ea4164199904ca46f415c9f3908a9c23384486e8335218544ee56f821314cd3d360cd81951e99390689d8e40a46308444ce51ffa5c2253a8d8c0eb08c210da87bc4632495438610a8ae4a19f08545784aeb842a2baa802c647054d09ee380827a8547009400f809e84f71c2c13d81fb05453ffe7fb8fff2007086c109897a9fff3fdc4b0821112c53fde111821d26fd3fce06d84008c5b113493082d90c593fb68ff84889ea705dc0d14e57a79a26226f6d1a12425180e6f686031fda3ed2704ce091f523af412d8f5e83973d4c72181cb1cad3d4e0ed81cf1ea53fb612d826f1ec53d761988f909d2319fc22492129d1749fc1bc4e89824a4faa736caed1f49388622682d7232d37de1d38aeb0aa20e745844b999c22433a576ce211f151ec621b843101de476a3d2c2cd27b51d0e3469231224d1cfe3d487b08e271a2424546039bda3b0a2e0cdf71eb9157e2cf85ee89430b3c9ed433b824a0de218ed13727464efa0abc15728064fa41098aec83570e6c9ed4119856204d2002c4ad000a017408c41a9817204d2069c2cf232d00362758322800b180c08c800d0aa244dc2a88005277d0036301811902a6129c2528553001a4ecc89d400d8c060464002898916160e7c04484a7094a154c0a984c501a600341e281a3031607e47fb84770a6208040bb8b01035232ec36f916f092e14a4340850d0a160ddc39f865b0b8e172c58d840d162d06a60c58e571cb64f04148933c801b180c08c80d3000a2624585839f266e12949d584a70aa607e40c584c5040205dc58081a919761b6c36e87bf0dce1a8c959800d1fda06ac80141a98cc219bc7478e9b1cda0ccc74384db0bf63a7c2f48b1a81a700144c48b0b073e129c252855302a64eac0d181f903161314298820102ee2c040d4803302b21b6c36e80d30d463fcc805900503570a4427385048353198433781a91cea136c14885fb1635035e1d38986801b129c2528553275607e487392b3201208047e78fda800b087c06b84a5274615449d5818b098a001426d800d067632ec36d86df0dce45bc26d855d27461544748923503f2062c25081ab1fbe3f6c1e28b990639128687390f706b20d7c87090f30a1a1e5219dc55d274615447488e9b1d5a0f141af8f4127e63a92006c55d274607e40c586610cde05dc10085fb1cba4f0c00691b1052239ca006c2911fe1001606b8153034613140c5855d001a001436d400d82b232ec01d8e88800b157400693a303f21efc9598004801b4e8c0bb8e5d040215447488ff120120f142098291278500169d182010aba157c2a88e91246a07e40c58143098a14c472d8e9b0a1e00141e2800d27f90c767a0939881af035c18784db2746154474886610a6219bc2fd93c30d0613fc2b2833b0e261e9206bc153098a035c0d141ab863e0c740b941a99d3a4ebc03440d7a7461544748923503f2062c298804b02ee08048b08e5d00d200cc0ac80d701a61b6a06bd00b1ffe0ccc80240d38f7e00cc0ac86e30d6e11dc0a1878100ca06a49a0915f035a037c09b808909421d0c06980d70d3901a675593a51d1500363df84770f0206b40d5800d00d218041bb873f0cb617042e186d8a36332ec8d892b2a46b08a44c0452d93660e7c5c340058a1e0014296514785c219027fbc50f0a5200163c8879b0f7e1b9400281589f9f13ac8a34e9187560e744c04e5d845225fa72ac77f0e82120c245843b023a48da396c0b927e104663018119031a4ed4301811903364d1c112821315da15440488a7316321a340a08b0b073601548b08e550e5a2c5a08cd3470c06055c2a880910232077453b8a6d0aba29cc53a83a102821a2405693af1caa1cb45384e55895612a433b86750cde35fc20592ed07c5055ea0193e914ed04669a386030aa2024408c913b03b607649c29277043e055c539c3bf0159055e559867718f23a749d78e9106362314563411994e64d1c3018a770232055c4fe81390122131433b8675015a0efc53a8e55270a49dc09a4e558aa229b41ce868b014214c472e803302b21b8c35b848b00f61ddc03180672519055e04885510142131433b80f9000202b472e93af270a3a4493b88c527a1046653b81f9098a055c4fe93e30066056436d86e725ce04649d890b682af15445368a77012207e405084c501f200040568e831f9e4ebc9c28e911caa0c7c27581730dce1b6c0ab82d1057e4f3c8eb8a6a94e74d1c0508603098a072c53b8ff713fa457c9f182bd0d1615445368091095619dc1ce8e9d077e29d491a8d7f14e54f8e4fe8e8325cf0b3c9f1515f80661acc9b74ff7812212ac33b8675262204d27e7c66925ce29ac74182bf27c5000601980010d671acc0ac41199fee4e147e7410ba2be0d1a084c1090232042a9eac03702b14f2e21d8640a76315742b193b121554ed60ee913b03b64e1472a53a586663a42900c0c5240107660ec81dd03b63a0a666c26f07f233329a3cf5527964e9453b46cb8cfe1b2a97bc32b0132081a58fd40100a64ed2301d2f700ba180c58f92f7268e39049d99136a68f01749a353ada36a4f529a3c66f0cc213742fd81a1226e) (ReplayFast.packedGroup 6 0x17474493b494cb104c58c486d87360c6c245877d24e1022e045839b1d15205e0408a65102e01745cc48178102205c9da93790a8a4e1c2cf840f10da0a54574486da76a2e6440b808126f24e1c2cf82950cde0a148aa828701024e1c0028661077a124c74491330b022c1c234886d22752ba63438b0d0b8e17bc3dc875d23fe438410a8df715d147fe4c08df71309384609c82cf05f52e6640b93b501024ec47ff4ae59c222e6240bc81701022996577805d2495205e9da8081102e49e45754817a76a020440b9279270d205e14a8a13276a4edc2cf881724fe299457292790d0a0204334866115ea0af458685c70bde1ee43bf93cb1d9d2c36570821512fd2bd694c93da95cb062c2a28081161a433c8ff81aa94cb4ed42a18541000a19bc1428a6524f23a242c08af494cb16dc9e0823b160d284e9da808115c9205e9da93b701020014509881700ba4e1a50bc58f0c7d205e14a859f0d0a19a4330927f102e4e1450b8a210b8e17bc3dc87bb0efe1c74767912708760af43204817a4fe167c2a185410cde0a1c142923122aa29949c28817098621b42c0913322770b948234a6585da16dc51082cf208d284e040913b01020a5453293850426284a9c2c44b01a529964fe8a6508960b3c9c253b7810249e49bc53b5a76a02040ab93b700ba262293fc44924fd034e14a80d2a7b304e416b91b30dfa2c2a9e8cc6503454f3e25884b70aa53a262a185410102001474493cf042a21a29e7c5430a8202040028e8923f221ae10a886aa6f32b9c10a8982a19f433c4c646d1820a1b4472c5223a2c2102a57ac46b1b4121b64368a1994322bd2436c2bd0a861504334937910da488c9e3c2cf102d488e33b86690cea19bc8fc87d92445286616782bf14312c1e1738b07208d4de611d82b526f20ada9e0c88d111e130a99ec44f26793fde33d8ff6a77f050424553b5810215549fa81569fef04ec7fb53af81be0b1c8db53a5812648d61da80aca4630534911c15105113fde16c844d0b364e949094e5d8f8218a26d9c475244217fc3c5c7630f15220627f85f28dd315346d9412582820492040c881010104963468291091633ec3bd40818a8e02044c481250dd12c2e33d85990bdd049604081250aa2151c58580890a6219bc5d0840f16022c5c72bc39f1d151ba609280810dd2151c2a88b191cae2c2c4c480890a6219bc5d08411277e2c02374c5510a8e2c6472b898916222c6c09f868509161dec3d9866f17422c0414885c70bde167c57c40818dd2104c092805d0dd204942a8866f27862e849ec8e5d0b8e1a0c27f9235052a02043dc875d045237dc20789849bef036c9f54cfb8f663fdc2c792ee90db21bc43684c28dd30494374805d19f5128614584a08dd31ba4440c05d02491ba62a881f91bee0494337822902821c4c3bd87590dd22e8420888808dd307e46fb81410e261dec3d98689024a19bc9e184ff279e2e8472e42378dd208da445c2bf27b522260a8830d0b16130a440c98112fe49b44c2487f9112222c261483f90fe220426141258a8e00149a3883f024a2c6491184131635488e2a88547107e2c2c9a38005024a2c642078b170636153c1938a7724620a6482f4125a15e151c44391cd0aa22c2c33085310cde0e6c346814124462c5c18d848b0ef61ddc3ac873b24da0de4580812527d617149e88b1aa447050434685510a8e2c2c1cd8a7708222c6c14c848b0ef61ecc58893af15f120fe112854f0aa2151c41f840f064e104c9118a6d073a4d1c9e39231276920fe112883e94e31d04914483f83f237dc41f85510cc219bc53a8a6d02824f042088a710e261dec3ac926d27da4f467e985810bf54f0653a81410d1607e46fb883f0a8e4d1c9e392310e261dec3d993cf27da4f0420a53cf8522020241fc005044a20fa9e6c45908614f069e08c370b16459a9e0c54b0a9e15443378b1f06564ddc144801d047607127fbc5cb01b619a433787590e0a3fda9dfce8b162d4ed61df90e6a75f48c42cf85f0a46313fc9f050af829e05349bb4ff788024aec1e3822d0b1917d62bf85b88be317d432485f09d131f9c3f284c2907f20fc42091cc95cb49e47ff4005800a49e4744821d15ca00142a3926524613a26002927915ca00142a3926515d52bbe4c5821515dd2bae575898695cb001494c800524f22b94108821d02821a347fb80050a8a151c33085310cde26544d085fb131e163c2d88411059a268c4cb90af133211243bd831b258e1d648f2864f1d112bc6149932895cb001493c81410d1a3fdc00285450a8e1984298866f15ca08544c58981011617ec2d88411131a260c9d7898495cb1984298866f15de2b944bd80890bf616c42088af115ce2ba49d7c4491ff30c6c8f24ff7800a49e47fc8211043a3fdc0028547131d400e07581109ff3001493c8ff7000a3fe410a897c9ff3151c56f4ff79ff200142a3818b1fee4ebc8014ff9a75e3fe28ffc2d100ba29ea7fccff9042200147fc9299052a4ed43348661042a4f6c15e82cf23fd4ed614a8215131a4ece16893da9ff33fe40029299052a1e927fcc0050a8e299402e80050a8e1514572897b07463fe42a2854715ca25ec1d182950cd219849ed82bd059e19042358a129ff30a540a08ff927a54ec61e1856a87f7168406283faa75f49e40024ac38b3e166c56153a58ef61de43d987a90bde)))) (q (q (q (ReplayFast.packedGroup 6 0x51e4a27941385be07dc0fa815f02c206dca09947b8cd2198431f8581056e03b402b802ea89f017489482c726922e9ca2793f2a8ef08ec9bc82a927c6057c0fb544f842a08a414a8ff714512e9e114944e858f01749f9811d174e51dca1292e100ba51c4a14912928ea037c1639201289551de02e93f3225251c4300942905920504a39944a974f0174a1493f3023a2e9ca12947728f303a416e810ea8ef44a49f98ae928e92e9e02e866122521a14896811d26f219a433782df0c7e19040fb81f50b1e10ec0af814124261dec3d99373050a45545d35373a2524b742f785c7137d4b7e334866105be18fc96f858126e551d6a20895a967b0c6c59e54738b3211249635471a26227228f8c39b135139668f88e58a8df0854590546d842a2242a35c16103ed1bf637e93f696a3171c4aa41ef829e052c0f749d593aa08545a846bb8d7627ea9fcc5310cde102c18c85ef27f249c2a34d159186d05d60228174a8cf25744fd92e324c1519610a8b6a9673085459c5463a6d207ca970c2e30cd219849704e139c261c0aa16c22d01ba0ada4dfd42d137d51864ce89d1284649c2a2fc80b042a2282a2ec2151651516e04480871699516610a8b32a84f509c4f954578ac6158489253cf8cc219a49268465076218f49e793710b7151562cd867b027a0a5499486fd25dd514e88b848d2245514610c8b56a89b08a4a26544f842a2dbaa26c21516b1512e4ef8217132d512609f821527a628b45118e21165d5116773901104ae3da2943c141250e05049e99445136e0b144d3495f8282257aa23c2d127a551169e99329057e27324afc95f27a550b6114942c968708549ed82bf1685510e44589caa863068c02b818896e350c440846bb842a2dc2054c6bb0151510610b8950a87f02f41f1543d88b618f26fbc41f1362263c4d489ad0d0a37daa1dd24d0b6d50e610a9437852a0a445905435842a2cde1458b36a5bb4b7414a829113494b7696e841ea8573944205400d808a00324dfd42b137d50ce2cd859f13c528ae10a841f284e4b8c51584a1166d257e4af82d105ae254a4afc95f059e26daa18c215114950be404880b23f150b610a8b34a857085c4c85429a852263a9a4c229269150a610b89b2a84b268c10b89f8a7db04e49f649e9a85227a44cc53f3a84a4fcaa14c215285150961149424a85308a45b053f3a7e627c24f4c21713d1509e10a8b68a84b08545b35129a84a44a410a8b6ca84b44a44fb542393a20c6c4f3542193620b3c4ac53ed859e4fb29f9c217133908f6337823d050a4fcc8fc541f8cde102aa0ec30b060e0f041b1541b84720ba2a0cc0bd186d4a36226928ca82f19dc33a81a8a82b08bc80f53738cd2198417193fc88d319a4330846926e5504e334866127fb16e431f43b981260ee405653e983420a1a19cc07127d109fe13f8338a7f71a1c17d53f58b7218f29f9c02d048d4fc6855855d21514f8e5d393e327d14fbe0498390a7db1a1c9fd53eb87de48925dec5c50b8e2ef29f4c517038d4f9e00a815f24ad4f8e0128246a7c313b41935371894a4dc29e5c253203d4f068238ee704b640429dbc05322c108f68aa823c94870afc16782d114854ed60f981f705ba071a9d8c16109c14de60a7814b03e54dc62538552a60b171c5dd4b758b8a2dd2935c2d124d548ae09c82cf2456384297dd24b14660b0c5bf524b859e0afc5204a6394c6085c516c2cf05a228b2531c2cf05a2298a7a0c6770cd219d43308f40a1b34364890833321e947fe2e2873c9eab16048e04df7828221b239ec31b06f21cf439d87590eee4dc49f54ae9889a034a08ecae9023a02046fb85471ea9473e4b9839b12d53946028832a9bef04747ff8ae9823a02045748547012239440568005215e02042a38817239a1a1c10f821b0aa22acc048854b0a9e01640b28531073237dc56383bf15a60504245877b0eee1d6439d833a9bef205c02a91610cee19bc46291710816230c444807103960a14a08433b8b8a0c6c19d840295d3047493c81569427024453949d38122055a4cac071026904764ca8081043e017410e89f70cde44dc5d089bf0aa237dc0028ae9142647342e382910d0e274c33085311366103c16689e9023a33ec1cc87191c2247ac4ad4df78102265402e91370cde2e842a8821d043e27dc4df89b313a63e6c14892f8823b3a2c6fb811d27de1d7a7a0d1e30311265604080050cde15142a385430a8247fc97d9139081e0c9c8e79231050a0874108924b132a2664261831b047616044c782cd052a418c81d8f4105cd473e20785470a8a087410891cf0d0e26444ca89990b8e37dc3aa87af25de3d044d18b0b132d3d062c78f40a5f74ec48ffc5470a8a020402e9139042247fc10e898f132a0b3414a81aaa5f30e6c3d2524b843a1faa8ffc21d1339473e10e829113211b4609c80c50da144ee886833321c944e6108821d134144ce18c840a9b9711c48e78dca8da317fc22380e10da137b62268ded2609438609f84869cb7074472d50cf8a2e07027cdc21d13e13a267cd81db00d12e6609d80df0e2645e415041cda2720732586d2fb25f12c1e33486610c7d2ba610f821d1019284e10f821d101d205e10f821b10c1020604088171426104c574805d15d52ba640b8a130cde19842fd808115d216042d7805d1fa6433c9bc938724fe0a2c5864ae99426) (ReplayFast.packedGroup 6 0x19a433a853116e2509c97189d5258605bc3ec85810c7a10ec09f82150d1a3fe45b142a5823a049409485170d76049c2a093e70cde0a148aa82870cc2017433b86690cea0a94163945f1362271c4ac942102de1f6434382950272160417d863d0e3610ec36793af13b90b1e15281270a2e04742af82c7052a2bd22afc05d0252145c09385450cde0a1c142915904f614c46fb4517825219bc1428125024e047433482df047651ac2dc8fdc854b04a4337828522aa0a1c09281270a8a1504330805d023a19dc334867516e2509c20f92e3054a1a340a093e70d76272c4ae816f0fb2160431e843b09121de48cf93af13c105be9bc84a902c24f8c0f94129825205bc2da851728ba157ca2c46bb85c64dca2afc28d0b8e085409e8687167e0afc17d87190f66157c5ab4517823a04a40b785b528720ea428b45b582de04a4093854500ba509c97185b5083d1abe06d86af0ebe49b22dad435168505be094805d25ba05bc2da899d137a26c44e386870b8e08bc15f89dd0b3e17bc2e386870f5e046c380870b03f648fc09082a08b6b017496e8129024e047494c85178282121e9e982c7857a4dca0b7c05d25ba04a40938545284e107c971944282530494093811d26f2017416f946b03ee07d40af81b70252517ca3d91f88253049c094811d024a0b7ca3592df02de1a1409f86610cd20b7c320843b1fba163c10a9439253212243bd87830f661c741638e1127ca2892163c6850cd20b7c7ee858f27ca2c820b7c129024a047416f812728d64b7c2a2805d145504a60928127023a19a416f8fdd0b1e51ac96f854500ba4b74094816f13a226744de89b1285e25643438b390b8e15fc70893f90e3233ec4f3416f82de0174330811d024a049c16f946b25be0504094868525ba19a4320843b1fba163c59c84890ef61ecc0698b510bdd05be094868500ba4b740928127023a19a416f8fdd0b1e51ac2a29379135226944c787ef0b8e47e42bf91f127f20b1a094c05d023a049409382df28d64b7c2a29427083e270497184a112b9049608e866f024a05bc9f4812884e316849634129825201741388517284d09c60928129024e09c410a94392532121c9d9888b1689121ea1c8215027e2c842438b2e84e3049c2a2805d04e1049609481270a8a017408e866f024a0a1c1429155054a0c345b8946d04f60854453945511350a9611d93790f39049609482a5024a145ea32945d28b2171c146813d06731bf49944125854a04a4093811d024a0854a1c83a906724ecc09f8b21090f121c5924339827e1a142a28b2f16a6022419c8a2d27b50ce633485310cde0b748e980e9056e10ec8c7913323c90aae2e3828d0d0a46f2092c129075204a41529439023a4de40938125276650e42a2946d0e2247e4a2482dd28d504961d482152872049445391f923ee51aa152c129024e151402e942704e34b8c35d841f286a4eca0b7c33903e504a60b7812904e109ee33793b7081509c63378e13023905be02e812902de049c2a285310d0e09c44e889f5137a26c44e3847705a2145a138c05d025205bc96e812725321a1c943416fa5ba509c35d89a1083e0b444e589c1224e180411787150e160a9413d4129824e150c2a0811d26f20174334866f16ca04a4142823b02de0b7415482ab03e60584a1784c3111215ac18588150fde1f8421c83990b364c54403416fa8d6130c2da881524d61fba094c12900ba4b745b28127023a09c44fa899d253226f42e389b10b3615144e8868727f2463c36882dd12b205bc70846d185a219a415b80e901ea25644f686d113b909c602e92dd024e09c415e8af484e301740938b6525ba04a40a082710a8a4a640a08687288e19a44d189c313ae171ca1993f9231e4f144af4271936e269424389aa8253017496e8b65024e151408e85310d0e37dc4dd812905ba2564708871b16721d04a30412980ba26ec4f389bd01b614c4093854516ca37dc4fa82d10b3626744e892dd023a19a433a946b03ee07d40a981b7025204e44ac92eb01d2027c15b805125b6508c84f412985a24ca438c871b0dfe04a4a168270937714c402e81270a8a2d946fb92dd167226ea8fbc2bd27b52ce694c81269377050459c89eb1376121c4ec4b39828250cc59c4b65824e151408e937900ba19bc5b88b6525ba0a1411d91550f3b51dc3ce91f896cb107c35d82d1284e19fc0a091270e364b8c3bf946709120b7421d91d296731a148fb8cf6824b085459c812516c91c4610a8b2716462c841d181248a2f180438842c7883e26c44d681251349049e16393cf024e01748948ba7058e4d24207945513d111a61c2809e824f0b1c02e811d0a6219bca14851728e2504c2349425059218040938e138672492a093d1290d0e50a496e89bf045e1c4409381231c2648faa09c517058e4f3c08e82e926e70ce40fa451780ba44b408e937926e6504c28b53738cde0a148aa947724974fa40f9451780ba44a4a14811d28f251d434392dd1c2244a4a1494250b361a1c38c87b326e50b1e02e9129023a0b1ca27851725c2017489482c7289e4fcc9a482150452492c5a08a2901be48045ac479d82c207ca28bd3f3269251f45d343398cee19d428b81c7067201b409a47118b8e0a34117879d0e0e1c44a3fd23f054b0484152547d827e085411482d116821804a398b58a89f0174896811d26f2)) (q (ReplayFast.packedGroup 6 0x37240269353080a382c05983af0e9a0f3c1ea83eb093e386499d835d0f2232046f343af88ee11c4370874502b20ebc0c580a100bd0f3e239847501660f3aa0ac72b0ed5504e05383aea8231a642b8504988d6412237dc50d068d0d2626c83488083010437d54018d1212229ffd23927f3129492a474382821d0a633c03d0096319a9f3c5af0b621ba29f1c2f10ba619e2029c05327c54f962e885faa25744ac0c44f5b9eb609bc12c8edca7c713d4195451b855e146a7adceb904b63d6a9e2c5470a5e4f1410453df8b12090a9e9d3d31242252c2cf88c8a7a74cdc48f859b11594cde2cc93368b07161c2c18678a79f1ef40e253c5812a07129dcc3bd0add0b6e2be857b0cf1041e09b82db00f2041a9dbc4dd0b75189e2ff84430c4d4b1633f84490b4218049628482a767173c2e684c2a6e7174c5d052df8d124b7a982c68f0c794b7e09f83ad09154b0e1ed8438a4e34c14545821512e9039e20780e6a26b5134a254aa589e219e2073c46716f2104c9b98a73226a2a9434981170222039c07582e324964b0c1ab8367007e4d1c02b921716592a962338aa526e611e497582e7022d2b0e56192de954b49c423392cd154a044407393b328c60d9a9d9c03f2282129c92b5271a26a119c01e8d0b022203ac07393b324e248e29d9c46726e6044401e814b14e62a945bc8057225a2cb2927c28d137d44d69b984670762124c3308395009a0ec49b98467092619847fd834f226a0e5419684b502220394017834d154a03a40e38117249e369c1739219008207ca9b9c467269304ac0885315a69250a2982c229042e258a973c3b125c94b0e25384b70c164fd27a7cf4f083d4a1e1148810a3d74c84017921100960832552c46716f2045c088812b01d203ac07380e5258647ac1d88413081e4a1c17192e7228606d41ab8aa4a5cf46b455252e3945a434c44252df883e2b042d08adca23b25dc55dc22915b12a962db936107be4de49258367007e0c5c01784a909be015c025872d05062aec5538603154a066c0ca8f46954b2a9c2db911d09fe2b0c555941515492aee2db841f15763d3e28184ff15352aee55d8fc71e9e064c7bb4abb953e4b9c55d4fc7831a06647e3528781ce03a40959287023a450a961c467022204ac07380eb01d2198410692c322854b668e88366a58719842078491250e4a7c0da839506ae0d92107c14d041d4a1e8e881c5094e0c5c1b3511d883e4a1c2e0452d8a5a0eac1ce89a8957744747a1910122420fac55d528795920c6c55a5271894e4b62935c4a522814406880912108324472930c3c9063643b2925c30b060e0d9a920c3b10725384e7098f2c818f00dc063815aa45712c42dc51ff8eba1d0419d51f786160c1c1b051f1894a426e84d838ea38b15fc1ee51bd852a2e428afd15f0452087458851798d161a1c8b8c9f7043a2c6a8afc9df043e260a440c5c5110128b651690dca26744cc8aac21f27bd44ce4be822915f143de2588e50a13f017c024804d0729426e19680511ff5417e026805ea0b32b0427f8abea0930b8c3214feb8cd219742b445a98b52115a7d5c6950add034626c83ef01664ce2065c0d10006032a7c6cb91045226aa799c50d03ba344278dc9ff042e2832709cf1106663c6a5a2c3091689289e60a8c1f088e297237fca270dfd37de0c9819f1f99145e82c851720a60cc482f4cfb8326067c7ed4cbb842e2a323d5c0310f551f5621e87d4913b136444e4b718a7a49c22eac5d522e12d962698cba96c7183487b4b538bba0a1a5a8c4f528011b5e0a486d6969b39cc73483331ccd2c7e2778b1e968b13b42614b43a0ea3f0c0c88f70967f3f6c0c78fa496733f2c0c88f7a964f24b449c83c912392c8e026916096430cc419b909a95eb13b41c393aa9113012c4444a4188a21db63b68722945b44741f78f428fb328b43ec8ec6945b0fb41fc8ebe9457084c1128b58944f084c1128b66944b14342878fea93af29e41488a6893ab101405f45138a061404600406b80d6144a4e5c045238927067d58ec107e23ec24ddca85042e2afa4afc4d51f6925767748ef907da3bc244fc4cd2249227626884cb1f65222e26684d309b2436a444c4ef03091f863f083f907de42023f0d05707e2413a3ecc3ef1f5d1e762ba85aa8e233e3475c83f11f291bfe569821715111bf637e82250426228a37ec861042e2112368c40b08291aeea088ad88d5707a492046a58b1650fa302c4d302b516d69ff81dd1d3a076c9ff455f9c82020228bd059066e0cd482444879d0207a47c143778cee19d4163d2ed07bd05be0b78a1d05822902152cf3307da3c5213dc5c5260908f61a5839082df0b4c1618b048253074c8af412783620b7c0f841258bfe0384223841c81b349848bc8afa81ab0ae49dc82b480ef049c93281270a8a150408e93790cc219a4337812502520a1c14291550a2e4f9c35d915904f60a94163816f047a018401286c11fba18f415e843b090e5174a2d85310cde085409e8687052a2cfc44e889f169a289c5af8e1108ee037c38d871525521aac91587410c0a181c06a80d9014e01dc3528376890f19bc1428545050e456413d848682df12ac0b74487842a0ea409f85450a62157c14a84868abf1a145918b27011247fa163c2a50cde04a414381270a8a0a1428b915904f60474092854127ce4554330805d0cee) (ReplayFast.packedGroup 6 0x8f400c847308e20d2c5fa400f870e08f400c84710732003c23189170a921ba41a583ae8a93003c1a5800309b60e641b14463861a0c2c1848614801f08f42398019001d0e1e11e847508e200645f8423d881e006423984751b4e2fba00cc3990032124c11e846500310d5614893d8847b000c11e85e10b6d006611e85e1000616dc239847108ea006460280030732117c239847108ea3014306834b0f6215fc3c7423d8032000c2c7865308e611bc091811f0c9a11d4238823d180a24a44938c0f070e29545ca80c508c60af499e8c110c1a4f9c2d785b10c761ec41aa8c23231a19e2231c23d08ea0064238838714aa2e5406282cf190d0e1e00c823d08e211d40018473180a118c1c385490b7615f42388475047a006423991c718091526001847508e20e6426d8549286630342b085739c0e0fbc6d2438788e611c423a8c0501d6303c001846f073215fc1f085bb1fa6129ca198c0d070e186415b82bb25d60b7404e93a288c703ac23181108a9311d42388399286630342b08cac870f11d42388bcf172a2eec121822f1a9a156c6a9423d9b4e00642398475180d006611e8019081e11cc238809313da0eac8a68c14847b00640959245082216dc001401980320e646b58019047a1014001839908220e1c3c7845f0b6d08f61cc823c80330e642b980191ff60e442078549000611cc2388399126a2d1426d8362803315cc1cc8c1b000600643a5840517bd1d2e207874a98371534192839497bf2f7c19b83351b0d1d2e2b98411000611cc2388399182e333c1ca8325003211c42398399199e159c60a84ff1b3e380c1f78ca68ae715cc001874b0afe11bc6678c2305b51d2e001857f08de333c16d8c2707de0fac612835d185115ce1cc83931ff61514239847117ce30542068c1b000615fc2c085730e95306e5f384731836140c03b8ace97cf000c2bf85810ae6158c3a5c47308ea37746a68e03016e0f543a587332741006618584db228200645f34dc181de00ba6b5c34b1ff5302e09583890871301e2098c08936b26d417d4be7869a130a5f2c47508e22e525e9c38f072219a4952478f886210cc33492ae8da71b4c8bb40f581ea49ba3a3c45f08611d16239800f88e22fd2001c3990006003c18b8362875f0e3c7fd8405064a04ac1d784388c2b507c1c743af8c221854261400f88ee11d4007878f06961d1c1d78be508e22f843a28c0717ce16645e943af88ea11c423b841317c1003e3c7834b0e8e003c3a2840f08ee11c41d78bd6980f1a4c8c0478f8e8e1e3c2078747001e1d142398471075e2fd25efcdc10662367a4f2c09307290ebe1d78e0e8f1f11cc23a8471073230143c788c1180d1e3e23a847307321d143c78c0917de11cc2388475180a16649268c0a8f1f11cc2388475180a458c1d589e48e8f11dc239847508e20e643a3878f17be30142478d6b1b87301c1d583b913c935ae239847508ee15c45ef478f88ee11d4238845906962f823a3c78f06ba1d1c207847708e611c45f48c450732029c91e89ec8f1f103c3a3874508e611c45fa83f907da1e3c2028c9c8f1f003c3c74ccf8cde0e1c205478f866237023b8c40f17e91d3e23b847317a91d1e3a2847708e2116422f834b17ae2fb42d08b848d5b1a442b6400f8d5a0cdc62286ad0ee21d143a783370ab6132423b8471001e35742f4819f0a0a1d1c3c74bfd815e4ce23a3c74728251e9e0e480408ee30cdc0018335062e361a3a7c6ad066e369236ac76f08a51ab6001831689f710146d844e383f24d7a007c04d09c60cb49aa8bfc80071d142528d6b0006387c19a8dc726aa381c26f8ced1c3e13140078e1506ba31a46f18c81046b370c39c400f8aea0fa46ca874f0e921b943d382351959000e26f800319d2003c1ae8c631c1e509c37187711b6e0ebe1fb8ca6801f37741a087390dca509c631400389be131419a855b075e333c0018cd518a2313c64a40038aea0c1423984750a1a0d0429287390e6a1ab4372874d1b2a0f541f885a1001e000c36a84fb0c0a31ca667c4df094a333c6ef941506821cac3c8917526aa312aa0ad3551b6114962868341228a14926efcdd106821cac3c8917518ad33761a094151b6d0ebe19a83af094a137c667835d1bbd333e667935519b9377e2ad942d189636ec0f486212846377aa16d353285a18842ad840518ae07a424b879b0dca1d9c64e542d880a37fa1d7c55b066a137c25684ab098a129423984750aea0c54228835d18ba338c6dd81e9006601349d583af069e1d34a16802e846b00dc11a543388ee11d42388be1181e50be2a28faaa85b02bc1ea542987123942a13ce29194d4e260ce9388a84330ac2d091769ad735ac3a24c8188ee11cc64053a18682387a6dbc47308e250826cac47308ea15d41e64d6b894a365419b83311b824d4c2028e0308ea15d423983ed079a1d3c3638ca71ad600e49d04d95894a367c19a8d8726a610145fecbfd1b2908d613782350e3d2ff62388411081e32346ae83f10bd22ff2228c47308ea15d41f484511b6e0f32228c47308e218841f48450a40b11cc23a83ed0aea48143d1542384de3242a10c62108a1481690283cc868311dc239850d0681342e0ce8c92996733e46364c8180ce0d0a3a2c7451b560cdc712474598da32cc01f8e2b08ee11cc23a80312282342c71284a5098a33c419a855b03d2))) (q (q (ReplayFast.packedGroup 6 0xd8c22f83569b87370c20883b526c1331e0398356996f32dca078cc69bab10449a94dc3a47a10449b04c798a8a2c8a39bcf5b0e6d2d3e37f839b074e2d3c1098c789b8348e40f94dbd90be085c4214da99536085c53e4d8b9b16055a6d1c2151505367610a8a8e9b37259410a8a7c9b2702e40174d8ba68e047462f4d75a57a2d4c1978d6b89e20a1a6a9c97d0446299a6a7ca95044626aa695cd4f1a5626ca6a7c225045225926a6c46d06d135264bb821b131534ee90c86330c7219e244ec4a726e91e064ad821514511bb66b086ed0f01222e445889d1f26131c7c848838b5e16c426145618ac2158c4414561a196158486d4d2b84462a6a4fbd11d044a088c4fb4d1fa2e2087c9e14d0993be088c55f4cf5a25e4fc20e8c63b276d001e0e881fb0a1e383400381ac99cb084c11189968ddf12dc3774ccf844a084c111899e998f32dc7a381951eed32de0cd8fc6995f06547e14ca38a8e01da645c29112cd321e32f8de080d701ac8a4878098bf024410643bb812615141dd8ffa8efb0224914877d25bd31263488fd6988702042b449178bba0a2239bc9171f291bbe0da87d282e306542ae84e9098e2f9c0fd86ef0e6e1a8c0b882910a0930a60fc92b2984f0dec0294c2584de3122611c5d3050d306ea349166981f129c25b85ba981b005401e92569817290c99f4c098cda19943204c0787e64d9a5f3c1fb25652f7e17782e8979f00e46934bbb845e40425d7cbaf24d92d161eb840a960b0e64056456d8d324ee21e1c699078615b2573c575016632da570c4d71ba91d463a8877895bf183c3499146932b129425885ba8eaf0b243ab41bf837e01b44ca442388460f72511cef707de4152350c4d30d4125763f0895c93971a9461b48898cde2224143495fa126424419a908e926b0e742998e8a924f07ac721491782a63d6c81382571e31230626c84cd20a51eee26884cb09aa4492369c4cb12bd1a8601981e90da5083e0a7820e83530bc40d48fd28a0f2cb40874231a3f215a20e0c3b7118105ce350817282db070467a8d3b046205b46d182ef0cee199417882f31b3a15a42ae8b41166a08bc59541c18462347c6d1816d25661efc3c8850f0382072448b42318382368c62182310f76331c0f685071ae91eee621892705e60bbc9b48d8b1b4614340e081c9126a1eaa283c5071a760af4621812d05e6322c08782530f75249e35381951b3908c610982f305de4da46c58da318864e3428681c1039208c410c87ab198e07b46ba89270f321adc645803101fa01fa493cda30382072417982ef26d2362c28689179a2236723d5c4d319a62d92283c2ef05e2485469a8d931b521eac645423184620bcc17793691b16368c621850d03820724645803118b61ae43cd82170a5108c66d184c71b390706493821705de0bcc48b81c1096e0bc40df8025049234ec6d18c4303c647446c583030a0e1a9c0a286770cca36742b484e91a22131c5808b0504621e4249ac55d1b39249e1798da3122e310c0f182f115c20bbc0e084b7037e00941248d3b124e2b8a48bcda31a3e05b40e882f105e62b841778ae31916245c69d8927845e2b7a48bc2ef05e20bcc90a8d351b2636a41f88ae68f7703f4511478f8a7a4dfa13bc45704ee0cd46a742779be209dc48b8d9a828f051c032869c84ef115c70b83591bb2143462f8067060609dc67285a3098e30bc3c78031274e36f467e8e1b0f76249c68481a12385249e0a289ca922f115c1998d4e84ef32bc62f89351b3609dc6ec8e1716ca1b7c8b7939f1a56143c269891706b214a42b08df084ef249c62f8067274e36f41808033122e050c0ac86e308361e3c008804504ee2d145dd8e1a84ef09dc22b4bbb8f1e09bc99c4b458dc64e9c6de830108361e3c00880450b5124d662f8033122e13640ac86e30e4e0c4c49a8e1b26d638041f7841a926b0fe4651492789a6385a3cec4d71bfa1e7248bc1dd1c2d1e3e05980b10f1d1eee2bb85750f1f35249ca8e0087a702cc1f8857507a51d8e07780be8eaf0a3411785c70c021d5c3d793f68eaf1c04385947e8e972d4404e80528c93113409d92c68a93110c3e1446f888a4a9a231c6490c8e0f24200841d001f1d8c3ab40038732003c001841328750e1e0798dc0801f11d42388477001e2f842318405070e2414481847317d2000c9d584b108de199400c85f917d616cc6bf845f24d111be007846308e211dc9d584b1164611d45f08409080a0e1c2398be9000611bc2a485b30c1a117c33c812d0a551526007847108ee11d42088be088c711c40078477070e11d45f0800308c610442dc446388e211dc23a8be10afe15ec20543af9af635dc1fa8c86870f000c26d84a5001e4eac5ef423d94ba0eac4ac40198d2a1a442d9400f8032003c00183990bf24ac431a85b6803308f4238847300320e1c14a8b9c870f08f4007847308e20e1c1d78c190d22158460a43af803215243dd871d047a11cc08f8471075d0e1e00c8549047a003c239811f08e2118c1c38c1488c71a442318c188a93000c2c786570c9a17ba231c7bb0e3a0ebe9948b9c870f006427f8e1e847b003c23984750d32103c6e14019801e08f42078018847b11cc23a8471180a1a5c6044019801e000c23984710bf2305a007c00308e20e6400c823d070e003c2be857f075e18543a28c0b1ff615145f38bfa875f) (ReplayFast.packedGroup 6 0x236a40fc309061a17142e3881e91af249461b88d6a2e30a2c99448a1a2e222828e3c93701ea23b28c3c5330a6a241468288a0a30322848689171842e25028b5c8e901ea2492458c5ff0d0218a2454c8a9186e22c28b1c28f11251bb6265855d0dd9031e05980c6821311d423983d48153042409b80a8a11f050c269850d2606057269fc4d91a7d302e9e3886e9487302c52147b5812206c43da908f040d458642c831b10a1452626c8158a28f14d4299890b1a0a22920bac4eb02e944ee46e8c37126544760eb853aa1e70c1c2358368a1a30ecc561c30906162b0a864c3b527dd42fe226813b0cfe488493192129a5f0c241858545076e0e3a1e1c54707851cde2e087370666180a22dc45b1a5d049e04884bd005a12ac00d81b105be049c10391dd02ce423e0bb8244a0230c1c1858fc788d60d9a7e1c84d01ea216a7d6c8d9186e24a27c9c5bf0f093d861cc91869eb71fcc61b88029e8f1a142414f3b860e0c2418690f3217e0f9c8774f1fa276432278acf1512861a244a34f158d061a144a0481f903e30dc4174e5d9f623d841288f749a5f0c2c1868d2e9c433884227844d1231388641584491069386e0d881f49c2f0f141b14e0d86120c343684e038d3249d2700c3bd23ed37f606285a1267937c625e84ab060e0c342dc92e290d70c1c185836288bb1174435474786160c3430687469bc311844354d058aa234126bac31b0c9649b2682c309061602741cb4cbb9976088c10987ea99771f8c10a884499170c1c18490d9060e0c345a790d107e23c525a7c309061a2d3c19990ed07de3c7a5a7d11907de3cea561c545071d29b633386d090d703ac95f47e790d61f9c10887ea90d7087443549d786120c2c2988533072e23ea110c91d044221da043c3090616021c04489d68c8b027432249fd91a630dc48949d791f6191444c49178d82456405c852a885b12942588230838317fc910867b0b321d8472e41ab838210b458f81c1122e10b463c8de11a764c840268309035602449058cbb227906ae0e081ab122f13c45a793ab227a4af20d5c04d00be005448b81c1085a31e46f08ac305e64e9c4fe81ab230a4f3a0d5c961274e31e40268d3b14f606ac2078a74835737849858c8b02561d2c04e8a6d035635d44eb4c8b8eee1c2c179852f118a44f46458a6b02320a12645c2c50c0234124fec42d1b16245c9d381c1085a31e4561804d1a760cac02984af278a461420789fd043a25ac4b9897907364a524fec91713fa01340e08d75043a322a4fec21d12ed06ae0d58e21057a043c4fe4d9394f20a545334917885a364c0e0842d009a482c48b4de1a3161d2c8a14c0b85ae302a5c1cb831f5a067c7b94b838336066483e4a439816290c5c14dd98766014a6d1c2c528e52b0e2168ac31b27014c6c5c3b30ad52b0e0e0842d163e013495e8c0d2416462c195812b00be06c425284b1002e00fc01e8fd70d321a446c58cb71aea16cc1248d9301f2043c15e856b0732376439b8aa71586368c8408ef9273639da6ecc41f15222a6414893da9b472a9c561908c9b271a444b8918a9b1710b40e092bd241601341958c0d231606c47eb869100be00f400b84b1025607dc174916b022134ee94f92bd26c12c7e34a8fd6885b070421682f3274e013458f92bd181a4d8419591610256024425284b10412472c00b8d3b0362091c6958411081e0f145f585b91c1134ee02681c1181a02449a34b1f838210b4026874b163e44f46c5805f002a005c01f8d931a7649749a34d3b80a60d2c90d851d06f62d3c94f82f3274e4ae42078da31a7607da6d1c2851bd2104434d4d93838210b46c5804d00be2c7c3a593a71b2536767ca905704c63c626c9c03f05e64d1c92e813506ce07dc0868d9308be0ba26c9c017002a043407b4d8ba53e44f45a781c100a6486c3a5814d009a0c2465dc2f300b223140388d930509303695e9161041910b601e905f012248e4252923527550a2633c842d05112dc608c8fd294ff3bd482983ef20f925c60d883b985d207da0e0c3b916a20704026891780be00f465b41c187720704938856f8d2a31e42b441c187720704250ca8d042a25da0e0c3b903823ffa144c58307c5070602683b900be00f40e082890ade25c40fb81f305be0aa46ce8c0d0d0a0ee49388b5106320ea498487770e7615ac1d993611b46245c5b88a7f13fe128453e4c0d929a2ba44b249718772013402f803d24e200fc0f98c0d26d212bc1b183b3275515be4b3897285130ee46c5927083830ee4938804d00be00f4a3c81f7057a0b8c6ce8289022203ac2b781c1197515be2b7897312e210fc6f0456f9bb2259a144c3b924e22d4421d8de1051215bc4b3c215151115be63c8699091a15ba144cc79009a017c00b93a712e625944b486990eae259c1788b4f1bd20a226f0cdd912ca377e14a91969bb3085453e83a91b870a549ed4d9d9b3a25e26e0cb4f050d362e63c856c969f13c42ee935287732d3c1dc8cbb881e4d825a7cdc30632362c6ec86ff02821a345a78dc11976122c13f877709fe1cec5458b71274a2aca5a7c399247a2d3a6eccc79271518ae162862a997732ec56c4dc18d1a0504112821316da140c13f4d8ba4f2370c5a88d8b0cca01646ec80ab076a01349b0832b22fe23148c48dc09bb349e46e1869b009a02b4049808d06561294257831706d2)) (q (ReplayFast.packedGroup 6 0x15221e5c309061a1e2a071c08700fa0414184830d124220f40718c371266039c4a287d51bc224f2071c07d010e20f443f87dd00fa2374043883d0862041489d892108e21a14443893d01c610f430a87770ec21e1492d841d07962434682853487970f2c288843d0c2a1dec3d987df05fa0c1c184853906e20b0414892150b3a0fb48bd90c08fbb01f4043883d1bc21f72443c07d010e378441e47dd80fa021c41e87dd10ff039c4a247dd80fa24f446e8105124210f430a87830e3a0a4489345358a6a229a30ac6851586120a218c30b061a17f43038c551279021e043807d020a18544a2813b0d0a248421892130ef2467c9d788c88f1730dc20a45358a7a14d448690d112911856082807d010e1e2c34386148f170c2c18685fd0c0e4f3449e4615820a01f40438921086244ec184830b061a1f744868d0521a20ec46d388a71292185490c893d0a6a1e2c49947dd820a01f40438921086244ec3ee89491c02116449e887f1c06229a43fc4770a7a1e24397887e8fbb11dc082807d010e2484218913b0a661e2439787dd102a47dc22c893d10ff1f0c20789328fbb11dc082807d010e44ec29987890e8202242079229126510c689d830906160c3421d8445089624f44a284311b4e47dc70086670bfa243440a8949081611dc29983a50d0624cc8ff8788810f03e4082830906160c34300867b0fba10ec7108447089e47dc70089150eea1ffc48e92bf0862369c095866711f6021c4eb840b08ee1e2453889128fbb0b2c082867b0c0201f43ee877527a622b431487c70f660a542f747dd897a12ac03e85b3020a0b2c2cc80f9053a0c1c186874785d2425a03ec74700f91b261f88d0080fb01f43ee927b077a1b2441cc7ff045224723c5c78b0f851b2603e86c91072119422284bd095616e4645483990721f7403e810508ca0ef443f80e7105620dc41784ff06363cea43fc40f00f920e63ee807d10720ec4413c0e7104d20e63ee86c900fa0414183883911f6111423283bd121213fc5a790d690731f741d8807c90230f2447e47dd86c201f23bac10506120c3440846c980fa0d8408286c91272245403e84650762240427f8f3b0636103c49246c980fa0ef41b0c307061611941b0407d80fa1a44184830d262e1b4203ec10506120c3478a807d123a250449c87d5087a24b461b88db0d92120c3bd87b30b8e0a448cb85ef05820b0c2c78887209220da364c30906160c341cc8615254d01f678a807d122a24dc80888330276112c8fa8779233e4ebc459407d8c0e01f42398f15020a24648c3859f116915661e48ff280fb3c5408282290eea4324364853311f61f5421e88cf05223b3c3bd855900f91b2678a810506120c3436487dd102317142e389fc8fbb372c808882a8d933c5411487750fba0e843038473087a120c36487768fbb43243038473020a23ec3ea843d119e171c3c28dcb0eee209c241839921e51dd63038473020a0c24185830d0ffe1f5421e88031eb6171c3ba87850eee3d1c1cc83a10c2a1fea3bac5330a6a1fec68287ea8c8f14cc29e88a288df0c2418685c50b8e235a082c92f128611c43238777020a3c544a3914708de1b263c285bf1c1911be0828947250e1b24237893b0c0e23cc2ff894b020a251c25e84ab097212cc10f812710fd1b2608288a5128d191e4978943123e11bc49d843d020a3c544a392df090620441d090c9121511be2378de1107111be48f892f12861d1c4a5830d061603d44798601020a251c8a38f1508e20c2423791f4820b24bc4a1891f0fba0bf4185830d0aaa041407a874711e6252c300867f0c8e118441c813b23ea0b2c06f8777251a37f46f6870b223a2bea323c92f020a0c34185830914da10c2237c6d11f261dda082d24b127612f42558a1308d616e441c80e1125e250c09d891f087a4344485841f018a0414364919f0ec21de48fa84850c8e11bc3ba836d1e3904163488309061a041415e8a6d0c7d284e497893b097a12ac2d9894b08da50745094d01860e0c3486383f92215284e2ff892f1286247c21e90d11216204409f8d010eee1d84509841d01ba34bc96382bd021d34be99b891e94274344485892f128634043bb85ff0cfe4344485892f128611c448f830706120c2c1868a1307e20fbc86290c306e21e142df86d09427247c868890b125e250c238830706120c2c1868f1d0da216fc3c283711e1e0fb4793492f9426380423284591276103c697892e9e3b0c1c1848f2307da3c32697ca13123e12f425585b3077a34bc485830706120c341e48f1d063643c41fc90bc9e3b0c24185830d1e4a3ca41b68f1c94274ac44a38a13114b085c45252b1902208a44a352af8bde17c42e391dca54f0e6c1d38908a54b1a4494acca30ad144ee184830d0b8a44ea561cac3074e252293ac7830e3a49be1688295224d49a61cc830706122b92931c30b061a1e1499385ff238d495e185830d0c0217fc45580f5116522a6184830d0b8a171c454486f85a20b544374ddf897a12ac25c84b3107e21bc6ef887ea47b21b486887fa95870e641cd8ac3121921b629e886c8dfb0c246828d0d0df9461e7d69187246b13fc3c34fad86120c342e285c71f59486623a8473124947de1df91f6a1930c2418590c8919f0c2418688cf186e23f27adc309061a3d6a90ac68506120c342f78cf72277171c89d51dd89fe) (q (ReplayFast.packedGroup 6 0x1fca17ec22105432c7c03e4221824e01f489682210fd61044209889b28be0ea498587770e76434444b808906360de4298928a8443049c89682f905ee01f410a84110826200c91e880a824f0be417b807d00ba1bf409384110826088442c885110ba21b4422422180ba049c906807d1846084c8b1412780fa104c0488b0500ba01f411084bd005a12ac150923b26ee19bc3308081098217ec7e98247024e16ea150c05d0dfa01f4208822101220bcc17c82f705ea069417e833b10b2214442e8857109a122c681877b0eee216c3ac870b08f649b44258fd3045a04d406e82a0867700a425c81c500ba0bd4183830b061a067c112833b03da3a048569093214642dc01a93eb1e0d0cee03e84bd005a32dc26082471fa50bf6185830d01ea06c443e920f108221dc43c83c91705088604882f300fa00a425c81c9102e1a54905923302d613040e285d316e216a42fd410591b625045d7892c81534a4493640878d2a17ea03ec33b067e088408280a900fa0dc40438940820b0d8486480a9020a0dc448482fd024e085c44b41058736041434280a906c2183c110830706120c341b882fd024e0b7c32384150da2395461b85bf0cbe1ee431f858f255e0f0c2f642fd86e20d841108309061a1b4432f82fd087602a43078221097a12ac2dc863f057a377c02e881685fb02a430782fc86e30884184830d07820dc433786d086e31ab40544361844201f408288e511da208c22580d311550cfe80880a88677088420a8221015212f4255802909720c24185830d186e102c32f866f0cce0cec43583c51a0a0e5c29a812b067e070c16f93fc867f12f40168c7a86770c24186931908150bf625e84ab27e9088620780a906c2088417e80a908b6041418683b108ca0ef447d88271202242422284ff22310bf611080a908b60ec447d881112010886054845b00fa0bf493d8465077a2c9c19d88e50ffe49f4110433b820a13fc6f842fd815201f408282fd0636244c2ce88e924fa49ec23283bd10f2200c56f892d105e13fc22280791d490bf61868309091a43b4054845b020a0ef407390ef09fe247449c8445106d02a603e810506120c2c18680a905fa0cfc1b888f7128a03d449e83cb12660f2419d83bd129213fc18d90ee87970dc419f840f12890dc6054807d06e20f2c227845d08620dc41e580a9089e039c4194431820a12f425585b3086202a42cc8371088611bca29437188de02a408285990cf60cfc17e8477097a12ac2d9807d06120c2c18688ed1f5a03d449b862721f21f049318371220511be19f80a900fa0c2c18683cb0886471c1e5843b0152110c30f844f020a166433d82fd08ee01f4700845d08de24e4299923488bb0c2c18680f508ba208a20cc30b061a201c07a87f68797106425e84ab0b6610c405481050b3215242cb840f0c2a17fc1e5461585fa01f418d859d86160c348b543cb8a9212f425585b3086202a4082859907960bf42cb83710cf611dc31487c10f0a02a421884bd095616cc0828307061a039c454881f223603142468f308b2f0c242c8d0f5091a43aa2a4c0a9020a166433d833f00fa0c2c18688ed1f5a03d449b85ff0c521f1c3d98b0b052a22d220cc419067e0b4445a441985a20b5c073881a867f152420c8105086202a419f84491e8e1de43d493d30d0a01f445592570c520af470d886e8a931064082843101520cfc2248f470eee1a1417e84770a92495c448853d0f09152645481048833041421880a9067e112493a8f46851b171c1468b0a867f4f4c054843100fa0414185830d11ee03d449e843d1e8e1dec3d99215052a232217ec0a9020a0bf42cc854912190bf617e833f1a0a460419f82fd015210c408286850a9211247a3877b0f66434420c45499a0a229c86490d1102a08644a4453580fa23c444a82190fed10660828309061a1b4420a85bf186e17b458583c38522477219fc2fd015210c403e810506160c3448688e1120a03d42248f4712021dec3bb87590f661d8419f88cf0b8a0f241b9c4010242480a19fc5c705222c2a17ec2fd067702a421884bd095616cc183830915ca1b2470942fd815212f425585b300fa0414185830d077a0ec4484890d11c213fc2cc80f51202123488040a9815223ec68290c921a222643ff8219123902a6218830b0a92167425e84ab0b6602a49e990fc815318542188105124219ec186830b00fa239407a89150bfe15242ce84730eea1f6c25e84ab0b660bf4184833f0e8e165c2c887b521c61064872846710560cec29985390a7a0dcc48e86d90a6a22641e187210ffe4d9c16b80a886770c34185807d11ca03d448a85ff08e6041433d87750f121d743a0833b0f0d1ed618d8787881e244a3a3c30921d60dc419987868c2b0c2c2a4859d097a12ac2d9830706124f4c8ec459d877a0efc41c454992420c34185807d11ca03d448a81050862246421f8f470f061c7493788ac8a6b165c2c891e088634f4c25e84ab0b6649a21e5c30b21fa123487f40e38b8e0a442f74087897a12ac25c84b311da021c10f883e810f183c25e802d05be08a411288a110161ed442e407d80fa039c1e5407d81c60414043882b0b3212f4255807d0b660a74183830d10360b243a343cb8862038c08285350796234c3ab88ac8a6b041407185118c0205046d1443181c604141e588d90eae22d220ec559001e) (ReplayFast.packedGroup 6 0x1ba2369c01b1afd1b2600d88c28cfb006c988465580364aaa047c01b011d192e00d931c8c8f006c8e6462d803647e2315c01b0fa5189e00d91ae8c3f006c8d1461580364632303c01b233900be00d802e8987006c26145978b2e394a2d5c621092d157e10081f30abd16763e786210d6a1ae43cf879b0b56127c3ca459783b6077475745878b42112431445599dea064475a433b86760d8a2a4c6a719ce065c66042b385ae0aca29ec6810c5514d616f92808a671a0c44044d9899a4e221a4c03b0691130601d9148897f1a349df44238b0e108a25ec03315c112ee26a8c068973136436944b3899a342a255c1a127fd11be07792c288d3000c64c44638006364222ec0031be5116e0018dee8863000c66c441d8006314a20cc0031bf10ffe0018dce8797000c6f543c3800637ea1e0c0031b690eee00d81f9004248421d1c39b0e790e8609d8fec86f30a549f643718cfe18b21b0cf8915d90cfe2bf916c86770da423083568127024c7fd430d8d264a0a185c215004107be0f78211842200820f8c2bf05162eea0f7c1f103de008402e82150fc90c26183802103f236f2183c2130041086e01a934083e3052c0a781f1269e008610d814d029e4ddc010402b85062122013cec5049e3d92010c21b004e00840158309078900ae10d830b060e42bc015830d07460c2440643078616086c183814d029e42bc990918b0cde2034918833b043e1f9219dc7f106761fb414593da86770af40f74307860e086c1148309242e217a186c027029a053c8c589068617008410d8309127e42bc1148808861305340a7918a860f086c0a6814f2316086c01390af060e0bf4015880d0746241a183c21b215e008449f822710110bf617e814b029a2d0c0a5814d167d0bf60a5814d1e9900ae010821b004e0bf4015880885fb008410d8027075a0e94481420f9ebe3dc41278ebc80570e843fc4027813a1544107402181ce086c990814f029a081c0958669257a12fc0158027097600841ab8459086a103c8ed4021843642bc990814d257a053c8c58207010619bc918812b0cd212fc0158021060e10dc1f182fd06121fe440687f1126a2002184c21b264219840a7814d040e0c1c2498021257a19a40958381086e020c337923102a20aec298830908ea0c2c09b830d119a23e446f88ff0b96036c06f84450c0e118c8df430d897e00ac1f18e5711aa23442229260801f003c3e1430b904a395c40e430984364c840a692bd029e081c18386690256008425f802b086e0f8c17e821b029a053c8c5822912550c1e10d90af2642053495e814f2316081c337923102a204ac33482bb0a6212fc0158021091a493422c83e305fa0c1c40987f10fea20143fe830910010c1e183830b103a20844188829061220ea185c30b11d6232c47188ef11ea172c33e8db28617052c0a78e4126f221ec446887110ea0c262e5841c860f243c49888e7105a24ac49185ff059619f406f81371bfa22ba17ec66f2445086e9bc8869043a086c3f4805d10850ace22388b08543006c94988c284ff101494f42218bee17e433c410587ea0fbc83d40a98a8e2222045c5cf09ed01f601f805e805b1114227844b183100a6667927080473424114822512d9006e014801b044a008c02e88468053008c00d82290fdd008e011821f0035008e435807d0826008c48c80a900fa12f4255830706120c2c1868029018a20d420889290fc216ec5b18937079209fa014c0a9060e0c247758ee906663bd2011c01b0aaa008c1e28d052259008e1cc801b01524f6c10b82bd05a20b3c15f80230052229c41e88f70122494a014d24b08d607d440c81b11045008e605888f23ae21ca00dc02300ba006a011c07d06160c342088413004622f417e894101ea088415f88f0804701f420980a9060e0c2428b82a128be0e6403e8411005202a4346814127b6122c3bd875900461fbc3f988030ffe0afc2e585590831008e10a80291126226c6ba80230a8a225a011d28b00f9006e014802d004612cc0c384ab0036059c65b402d804600a4259818710c2212c04587e300fa1044082885910ba35d401688508117482c42283091a1a214429e807d0822104c42c808b10b9049e29e808a805b0c2c68283bb197500a6093807d184600a490684130ba63f4c0b580230036017c04885471a0a02a425e802d060e0c3412382b324ba2574054891911f621dc97c88ac856712f425585a9230a16ea014c05d00fa174c9b9833b27d202a4184830700fa145c1cc85d31fa6308c209937328be4f6c15e816b010e16a434a81f100fa174c1788023005212e40e382b3023211a433c433b80ba1f9a093c309061a30dc09382fd81520c1c184830d164e09fe82d904f066641f2093c07d1fa612f4016830b061a049a110c0a906120c2c9ed919707324a9c21d8bd2824f03d412341218b961562054c127015204843f1827f044a203a090c0a90442341417c82f700fa0bd4185830d044621442088413073e02248b0885910ba215c3258d750916212c3bb85d30e760de432a865108060ffc09083c925523f0a13fc07d0d2a049c05482211a0a0be417b87e30ff61044209819f1006202c18d8f6104fd02a60548105882601f2054c2211a0a049c17c82f700fa0bf45f580a9045224242089373020902a66828beb00fa1fec405880f08224dcc38988030152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a067c0b301fe00c43fc86bf019d17ce0fb81f305d20abc20d863d17bd14e629c8263049a3b8229cceef04ae405a1a8c351086514de056935b017e023a27ec0f101da00ba25fd1cf073e0ea4558429f95322a548708a9084fb0e9c25f40b58b8a1a1c74586af24da0a4406d85390a6e1d7c3aa87070e3a1ebc13e93fb25de17cc2bb80b5053e13f436b45bd85e204d22b6c2230452085410e8a9f175a2cbc57e87f71946107c2b6868717520ea4984877b0eb21ff43ff82bd05e6231c5d08b7b0ad615a41d9922f0b7a2e2c521926d173607dc0af9325041a05e430f47ff8cbe3f5a3fed3db05222dec3fdd2ad1fad1fde1148215175a2c7c59747f5a6620ad23f9c2f3118a016c39e47eb812204d23e8c7d1074e0e744b989e515611f4656989750736279455947bda3de0d8a375c2a922b11abe23b86ae8d3b013c09a42a5854a1a7479c83f31e251a761f383e91e310a961528f3e823315141d98ffb07264e8a07bc0ab1fa604d436981a9023219f403880f68cf301c409a42cb8c020b2c3244675954e2a44338c291083d0046008915682430044090422180220882335c01127bd0a2600882888233004408c41bf802206fa0d4c01103510b1e00882c68cc700446f445838022160a16dc01105b5189e008912a8b5300448e545a380224f8a2c4c0110b11149e00892ea88ff0044976447d80221ef223dc01123c511e600887d088af004431344418022464a20dc0110cf104d60088134865f04e416189b5241104be00891570655011e01980311d69004623f847d26c2004402386630ce230bc22b8039066647ec2fd936b1b720fbc0598d27025d0c1616b87428023004461a4277a3061b0a008ccfd188e33f413b841b0062004213bc06700ca1fca008d36b19fa365c05993a71b1216a40228d5f08ae065c0a2816b060a1a7400886db0dd612cc0ba8ccb04ea137469e85810ffe16e2099d16f1e6504be2658cd6808f011c0978d730266356c1368c2e8267011c23d847d08f234dc9b28d67025e35cc22b8133065e330c61783f1187e149c68e8d6f008e04bc6b985a308f611f423c8d3726ca359c2ba8305088209dc64781d70a1e1c843c8933b235635941af8d5e8a4f07b49cb432f808e04bc1978d728267011c0978d730cd6011c23d847d08f234dc9b28d67025e35cc2938d5f07da35bc09984570b4615d41828c3f23561c846478d1d03da0aa489f8015002e071425b82468a4f011c6b7861d025e35cc22b84c90b4611ec23e84791a6e4d946b38575060a1fac1378cc3008207240f68d1d0aba323c2878526826704bc0238d7308f234dc099866b99860cbe1378c84826735bc25384570b4611ec23e93651ace15d41828c2f09be357c8ae8721191e34740f682a922ca00940e2412f808e11e469b844104ee11f4338847f0b02115c2d4816b050e091400f812f0fea18ec09984a509b60cbc3fb8d5e826716042dd412f808e11e469b85810ce216a40b58287048a005c642824302a2137489f81330cea11f4338847f025e130c9b084f6825f19ac097929688f311e41298c2e88f3011c6ad8c2f008e096c6b98257198604ce0238c3f0062110413b936b1ace137431d847908f611b407c803d19fa44fc6af81c903da35bc1f78a4b1a39011e3fd86750266115c617826704be1ff42d48be3008e361440081ed228612aa400c041066636b23fec7fb08ae30bc13387fd04be361440086710cc617ec0b582870cea04cc1068aa700ba15a418e480183da31bc69981711c591ff63fd8c2f049e097c26e845702d61ff43ff8d39187631940f68d1902e235523ffc44104ee13743388287029619d4335812f0b024edc12282430c76005c15c913f0372006c9d3808a8ffb110413b91bb0b72160469c47fb8ff616a4338816b050e1fd422082770ff618ec9b5847908f611b461780f904c6093c6198cdf197e00c42c085bb0486136c67782a9199632f41f78baa8ff71fec679826718e91fee131826519691fe6395874918b11fd63fa87f9190a097464447f984c609a46ad47f5998631d412f8cc48fe7363c9cf8d228fe313fc2808a0e8fdf132c01c83128fdb2f3c8ae44418fe216a40b58671050e11043f987f505161fba220c7f50fda11e423d8a3b176611045da47f388ae1fcc6af93a70fef0ccc6b147f58fea0fac61747f58fe24dac3f98d9707ea327a3f9ccfd0fe31fc421d866b0cc618f23f8c7ed0fe61fc452947f388f211ec01687f3087a110c52f47f388f611e40168a5b0892295a3f8c7ed08f211ec3f88a4d149d1fc623c847b089a111c5fa47ef8fda11e423d8b8f171a110451847ed88764e3a3f5c41b187d1fa60a085c506711f9e00e805e8807078c2b242378b964aec3f284030af208dc7e745499a8a15223f2c5cb1fe51f8e16291968fbf08541118a888fbb05440a682828fb70d148a286c28fab09bc76c430b8c1a501a015c151029a00aa108d379061608443f247d388c2400a3e7c73d02211f1e03a851d0385026e04d802e8f8704fca3947b585224fea3cacb510726014a3c4c04d00f91e1e60d805316a51dd633786610bf504862768aa4801f003c0904339852a0ce200dc01b110510b600d842c8ec3006c96046ef80361bba118c01b04610e1e00d83868a0f006c2834747803647aa39ec01b16591c4e00d93b28dfb006c9f346e98036) (ReplayFast.packedGroup 6 0x20ee0f7801b0c7d20ce20893e0905710f452d41e59d3a3e9c0f290aa904b392c0f38e7c88530d5c2148368900f01cc1c383568feb43a4866833322251fb625391408f9715dc7d447c783ca39d23d8c1e703d239923d3ca97152229f454c812715251d1e1fa90de8ceb19d439fc299083d189e415880704ca3cc230cc61904a2099c77046199e62093c819429f853e2a7a1b0c07127ad0d3e07382ec855b11643e541e386c60da422c939c839f0fe43f641c58a3e130a0dfc071038901a660e844d087e2962010c66706c10016010800503923ffc010800524f2500a010c619000a01a40e4883f039e39040f185690cbe068c0df82a9055a0a14010813483c7150486793a31065073e30c856b039200f40f181cf076645fc89f41e380ba18642b581c900d2001402b883f037e0ab409a806d0766027a0e7c05d0c3200f40e481691072001489c81e300820d3c2f481ce8c3300140e4805d06390d8628f884286ab1864a0241cf86aa0d841998ead039e40321b0d001039e3a321aace93039e401a1a7c849108e0ccc73481cf1fd10bae1b08e6d1eba3e62170c58323b50abe1a78ffa851b0b6c8e041e383c6396c75541e3839e078c805420d85b616e425285de8377171c1aa411d8c662162010d35d004102663d883dc80434e8c2578626800b0264002918b2466319c7204005837602640fc802100d207249a3923b26ee1984334800508f2191c08e820c843b210c20d420d85ce08ec3fa420985e608248a1804f055d077600e821c82cb3dec7ab825b1d690046008832881330b841758547037607e401081c9041a482c04c8165035601f474481e303ba0a32175c1ff00961cfc0dd82e11fae1a441798069039201f409a82ad23a20bac08683668e7f49e4170454f9ef21e9c77b42e1839206ec9a381f900421cfc170846b0cfa0442170c06905c20724172411d8a9e047239fc1c903764d1c03482e705c3024442042af88f6061a146c2af1c8d077e1fa82a4839b0a941fc911a837706ec0e481cd1c8106ee0dd8c4903bd0876009874683bf06ec2a381f9004201a40e481df007a068458f8761241649dc17392590ad63f5c34c821d07324b7414641df80d2072417682e703be068a157ce490666393a146c06903920bb415e81110876118410e93db136227d44f989bd13da27742cf828d0e7e22c210fc5d50829080e4f08291137106ee0e488250376073601e81a10412001489f411d83f2008408e854b0387006c3ba41bb904a01a40e480410376070c17091d11f8d070e0dd805d03922094020806905ce087c1548203257a00f40e1913f094a13740e687c727920d8c230939c8407068441241bb80ba45540e48825008207e4010806905ca0bb415481bb055a0abc439803d0386015c89f802f0406137495e82f3039202fc41d8857052a4e7468f868f061521ce0ff806903922104172487188ca117c9ce8e1690df10849ce483b9076502a435d39d10d3117c1b4486188ca0f1241dc83b04b640740f18e5e838700f40d081c3227d215e03483670c72106c2c1885690bb160c42dc47f23b5216631c841a90af101c18583dc907738c40f18ef68f8f07248af81c9257a1f1c2098d1f0b32436441d81e31c7e0fd4746483ba1be20ec89247c78f8e0f145f584491e3d2146972939c843f087410f89f8909b21341fa83f720ad213682883f9210d212e1f98ef29093399c0e78fe6908f3fc40e78e728657048419548459de6421c1f8907a9087176c2eb84c290830bcc419c2ad0269209672081a302f207fc0fc802105e601a40e4805b026a0ab439e82e48a33146420d47c7843e3e6a3d3c25720391b361e28ae483c33dac7bb83331ed9077e0ff852683b319ac05f41cd82560eec4ea91a480d307640e480692331059601e8165000a1d84106801f0d99070e002820c80d3076401e80690392073489f84a7038620cc17a8841003a4e8c3e383b50f4d01a603481c903b20104421803d034244fc95e84a527562114199882503c642da034c1df03c207240ec8041108e4af401e913f094a4eac034484783420762422d09d03c639ea421d09503c639e2420c057226e15ac1d981cd0f4e2086036809e8f4f07643d381cd1086078c6c090b7212a210441048439882210441247c783b21e9c0e481cd0f8e0d8a420d3ab231204d241fc6650cee15a241ec95f164242a4199909890770ccc87c85e920c120964128e808e271c4c2fd48398eea4a2a41bc5d30bf520d63488569000a047431685af0ee920ce41981e103be39d2419ce6503c64112418c68f0c7d20be846908507ee3bda3a3c01f0e8d20b6333865d0bf520ae4038ebc905301340298c0c904f411c1378ee6904b4eec73c423f847e130a0ecc1d91c89208e19a8f7c90430ccc84e481f8ad60c7240ec2671f0d206e23d818890331cf409a48178c0e18f240acb030ce22bca409c97f0522262a404c8090dc520461c38434901f082418e480d826202b2405c1b90a3d202601886c50d6e4ea2403c26304ce3ea2402d34d02a915b62b689b69007084c4ce480183e60ab40fb46b389ae00dc62641db83b61aca3fecb65230616aa359c0a700661acc3fcc03318b51fde0f4850d0f55042e286810a828f4dbc0a386b08b131624122439b873a0e6c60f46d7873a291a217c42f0d7f14641ab461f8a1a0c0c267857522fa)) (q (ReplayFast.packedGroup 6 0x201a4fec097072927ee4fd89b307522e924fdc3ab074e26c24fcc1b313750abe0178097055d13b6276935293eb06ac59192bd00ed00466e9801093cf171c5ba49e58b42275e5d3942492e3486c4b849c78c56497c4dd497192e2014c25292f6937b2cc459d8b4b001e2d22028c06d00a2027a439c8730b110f6631583d913770eec1034201840219524dac13b091517be34285ee9317308411489fa88cf298c98a411588ce04548e9888c930708a45d2494192822afa452c16b0d4e053c0ff8179036622924bfd3db171d25c690d80530c5643dc103455387520e9c4ba409b8aa6106a04bc097013525b65de8bc30b96304a34ec3250bb10e3633585d5071a1a722a9c47b0aa5257e4f182d712ad252e865910707da44524a4ca510756255a4a3c0fd1d49251625c91a8928710341944941845225b249fd2f315b524f65c9843f17190afe16882bf179910f621e8449174516262c48abc9277271c4de89ed001e279a49cca5f0886295a49bc60f0cd524ce5008a071412003c501473f8e7e364a498ca2d21a63cd41f68f16925f293c03c89dc925b08544ff4927924e0a541458bb89257113c50549298d0a17b2493c41f05222dca491c92304ce094476d492392463c2a492c41f052251ba491c24f2045248657f8291162519e60368678923f350436f490786d2241c1b14407880e0a222a1c6310441070e93c82110a82150c0e147e392e625e43f18968909b4f6c4b9484b909a3ba44258ef884b7096c809491d806a350a48cc50f1a85245630782e4922709541368ed8921f288c83f415d89a6334c0ae45838b060f720dcc1b90985243610a8a8c920f0d2c23647b180a61ec20f8c00514d2299c0f88a6a8f8f2a841458a948a7714ec1a847b196a635ac19345ad86a607122d3c5a7120e1f1c7bc4249913609222d3c9070f62249a24cc5ad0932169a485d08d1ef209bc77b4827904e3da2484c89b048d241e7328f6903d24112415c02d089220aa412d029204a0ccc81847d9890e42da213c36906c6109c35f47118fb21c420f2c1e5104a07a40f58f7e8f971f2c7af490589ae4492481c3e10549240646b815c90d721ac1b145678ace0d8a21cc10d02690e1e1c38438886f10dc1f148ffa4f2055c0408c5e91fb0bc444d8282804319bc01048a5913600ba23ec54309ed0a9623e82a507ee2292472c8e51b5123ee77a8f7704ae406a47cc97103e523de317860d0d7e0d9a475c20b26ed0ac63968247056207d2472c22511d5232e34785fa910b07cc0fb82df26d1146644288e51195145628a851891eb03fc96448f3894e48e2478c0812476055a477c6bf235a168a2cec3f70b3923b60cf81991f490cc61988f2091d7084c59548dd874e237222bc5b108ad0aee15d8f7091d3228c36048e7842e2a0246bc03b11ad23964428e2707ea4482471c68f0e250876178821c82ab30c446b8154919b23341128f1a91c30fe46d748df85624e4412448dd958e2acc569886d1515236e09a81ff18451ef625784a70f79236651589ba8fa30e643e84859806a216246bc033006e38d246ac04d0701163633786690b1a1ba2437c36310de0da2156c2ad06d11b5e52486d714b91fc63f88a610a062832469ca0f15aa2b7406c8aac91a340ec82183332071233e96a8654919b3c6c1098a28919743741fb90d684174cac02581830122082a421c843050d232698c828680d3120403443fb889e0fea2c3c67f0b0d1bb600286ec8a0f07bc28342c18582286243ec2cd10f90b0616682c081c71a1c0714761a6421d82463c00518851bbe25386ee8fd70014688464b9186192a315c8c30c5508ae002822a86a304ec8c840f381e60d42308c2f30fd50d26002834888df184423748c3a15e084223dc16b08f505ce0a28172917b0b646fe48b587e22b9a459d2792759070622281c08f5707a43d542c985924b12040c005010122be5378223130509ae134826b1df108fe076823e838b49e410881c49157339445547bd896e1ef2456c627263d22ae4b68215150922a68268eef07f241e2214c42906c51f9e00a87e69107160444148a783e6228c0e348a587d6077c86a48a383e60aa40fb48a1a47207da15dc19b20e90ae60db82ba847f07bc11f82b8913702e409a489998b61c3c361476388421d8a44bcab9155e2a840938a84912b00940788c7a912719d49ed875691233ef40ca9042911f32bc83a478f86623f623abcaa315ae2a6456a87571551175612085d504850ade5e08bed16d61e3c608423f837208fc15b41c58c5a0712446c071038d11f688d81cd240e0a92216d2170d2220fc98c842d107211f400d4889815604d2443c695085921fe43f8afc8d3b505c12041858d3a1fac0c248838afe02fa440c0050d2a310a39fc2930e7d21fe16b8a1490fb0b441678a2090ef21dc7b48f49032e3e0a43bc877033a063c7e6487b88fe0f8a43cc0ed0d9116f62de80730d9121d617788748ae32d446e0447b8d4e11ea181c303211d159e2b38571235921de7de8191208521d627e8134819f0fac0674589a6022812215c4b110ea10ac01780ed23710b5616682d5146d0b0616082d3145d0ad615c80ed0b120ad243ac0f301e2186a422c3f7108921ce22584491421216601c8e2e8bb3176427b48579f7e3dac0c890529093065c0ce8f4a908f063c7ef484187b614aa33acaa70ce9) (ReplayFast.packedGroup 6 0x3c056808d00b2017493c82a1037e0c1c93d831f146e08e429c8156863f145c35d839d042e2a0a183d279014210543e881870cde2d120dfc05d0355051e015927900ba03dc00780ad011a01640e480a119fa343c18b84a5094e12a425693711ca2229c3e88a370a6e103c93d88d90cea0f7422c85bd105e3bd4739908b2106180c2ce402ba4f2017400781ab037e051c0a6815110ca00ac41291d50a2e09d47ed414781ee01740079279015a06ac02c81bf028e0a84183927b063e28dc11c8539148620f218fd27900ba003c0df81ab0cea145a183c00f01ee0a8402e80ad011a10540478a49030e0f5c33a8878830f35341b1888511e60d5a0a3d279039202840c3885310aa28145578e9b1e5a439c86582a101fa00c418f8d3f015e20f40a38fa503da40220dfccfd1a1e22b447241b3957a2abc5428ab902821a34436400f80b201540d984130822017407b800f05e60efc0df82cba6664cbc2a441bfa666163c1da82ef05e602ac93c8307037e117c1dc41bf8dfe23340df81410d1a0b2c51643b985e6144a183c0ab0a264e0c0d4d32f03ed003e0d980ab01ee003c46186d300b2015402e887508260ee418381a91fa61f14467430791860ed447581b5273a17ca007c00f060e02ac02c80550366017443a85710366104405586d3058e017400780f724f2060c1df8cb7265e0c2649888d8801f017493c8309036602ac02c805500ba21d400786c911d6450c0d48fd30f8b1b043ba46c9801e02ac369805900aa017443a83b50366104c07b81b5273a0ee42f9c36708da17cc99781ed0cdb20b441845f383ee18ec27088e2877333f4687835f105a4c141dc400f8366104405586d3058e016402a805d10ea04d406e841301ee003c2b8cfd3184649542588908801f0ed40558399112e003c0a083bf0ae210ec49984850ef21e9c8cf82cf236d15c644b82a50a274cbc33643bf876a343c1af85f2837f239c55541b3876a0efc20a81b305e229243d89167186e05344e580bd0f8a1b220d9c05d01ee0ed41df84150366144c0c18cb71a1e052c0df41b385e6024446186d31052272c47581b30d9211fc205865f0cce19bc23c8c5e8a270efc20a805d0156144c13982f10ae200ac36989ca8a2703dc02e805500b21fc49bc835f0a2606fe05592790cea4cbc91c84a911b2233447280c512ba320c0df451380ba03dc1df92790732144c0fb47f181561fc40a58875073249e41df8d0f06ce4da40fa8513857a19d428947f181560ed42f9866da6f20d9c0f9887526d117ce93c8cfd10020c5c0f984a726e2223444486730cca19b431e85f28f2b183c418474b86520c9c009926a8b7b061c3f8893f256a3d3a289d3db0dfd13ce27f85f081ef017493c89d301ee02b20c3c51320b1023e02e8059029a061c048808f0e96060ca0c8a36830f0174995814d00aa1b4c2de8187227a12c427981bf081516f602e932b029a459c4e5889b0b7a1e5243cceef209a0fbc83841bf8da621ea07bc0ab00ba016402a887911fe05349958875037e03dc93c88f090f302ac539805d10f24cac47f4879876a017420a88ff111202ac0a6805310f21b4c0df89cb9396459a490c9211331282e99b93bd15f91116106841a801f2b145058aa3159a2aa4222800e949741440828ef2922b18f448a864294932d4c6118414912f225c55e487d894a48aa1d0c44b07411eee184867c89931eec26490dd099e436a264c4c70992437a169c87d05a528ee1458295178519c63388b7690ff08e40abc15703ea07dc47981c685a70b4c43f4a3785060a1427992548a730544a0d808e841f14e41074a319c4632944708d4a945f063c7ea4a2d956e2a3c4368aca920b24147d984cf1f69241626684c9098e3eda2cec4cf0b3918460f58e4e8c0b056c302890480e304d444d807084170bb445182e8837f01740c191e70416184425781be87370e6c55b487981e221e2400c2ef1002222249cc0bf012d237e49c88de945719fc2454a23800a2bba16ac17725790b4e16982d49433020418e82f30835284e2e48c9719ed2786002938693334f6c587492b87d6413a476c47108ea11dc5f042bb91da0aea439c87312562b5a3abc675232e1d5a11fc025047e071a49ec213133124e61118d9a91bf2594109898e887b07fc41043a597b627841d28c00885724f421e8ba908862e720efc4b50855001e0ca800680e301c446f41cd839a10ec0ef484181de210234ec54d0d39221e25a88868ddf230c377442f80e610ba45cc21124f222e242fc21124f2217a11bc0db046d083632f820c885712bc21548919bee224241dc68f1075073618781cc83bf0c3c0ef482b99a220ac49c493d927a2e3a508d399163924c64ae8931032e3b320d6ce3b1d520fc4750406580ca4d048e481ac900b00cc40248278452253a407c081101d20764c38229163109b60bb8b5283034b540c092a084d709ac508826d103a3ada136c26104be3b1a135c82704d63dec1368eb49423098c12e82651e15282620f892392464f02503c6830ac9280e44d8240826304c433b8ffa9387270c1fb83e91e5101f6025807c93df277c1ce89ce93d727ac01880371c9527ae75e80331c6d27364e1910507e23caa4e1cf3122160fac8884945939a27ac4e1800f13dd08060bc82008cab05e432a4331866e0cc225cc9450972469a500c12b072a))) (q (q (ReplayFast.packedGroup 6 0xd6c32246bb86b23c9c1a3c50d00ce051c07b834706be111c79f46ab849a011233ec6992529196e0d1847b286101a60348a268c2b51445fd45f3924a4b722f5c65f0cce19bc1ed45e5800200a22ecce230c4638722dec83f005116d60008a188b4b1a9c0b581a28b3b022c261458991be49e46d44575974a49e44d84571898605fe0bf88428a930fd401c8dbe8a171b0c0339342854334ec972412f81d204bc1778134825f142c000812f0542027418e412f854204bca1742a181d2044420980010a922fac097850b08d615c4967833b094e303c63282a08a9304bc28584610a9215c62b5841300022fac687800119fa0a822a4c695259e159a285c2dd264904be2a483b3000203a4087812f05ba0c72097c5490a1610440974549a8f2104c0008881078914de42488568a1703a41ad811086933ddc2ad8f7084ef08944f841fd95ee166457e40858aea02120e7d1770dc61adc36d872b006614340338347248601fc20b8a44823344a4927931480c7099c0e7404580020464022903500c640cc19b8335204e40ac0d187888253000482f407b89a6001413b834880c740d40228fbb02323d9c0c68063204e0d6481b8e63205a15743fb4063808a0464199902b034606aa022d0350a6e40dc0318045205a143408c8f67206a066c3d58e62808b01141ac9033014e398a031c1191ece40d40cd84cd000a409c26086df22de1b0c199902d205640d419b8c272065011681a903702d604647b38d59203e398c2ae819b099a00140198cf90252126c3d586e30dbe17ac2f285090a161adc37a865b00f60114379806303f904ce09986de8a73012c02f45138ba6232a08cc513023240dc0f68fe30a1e398c80f903502e21fac7dd879109561efc61441199cc640d402090270a26407c6ab8c652332068425284a7206e3eec0b88fe3066e0d84199903320564eac95e837b1112046418e45378aba40da289d02305ea407a24dcb650f561b7424d937c895b0c5c2528dd480e701cc09a44578d224d1a222d159186e17521edc41b0442499c30a43bf8c1a08821dcc067261e1c3c942439d92264f2c77c439b9dda405412b8f6e86e712bc2539267102d07662c181d8863f0ec49ce43098eda0c4a10dc70f04350c1e416863c85fb1ec461b414780664d640a3415b89ae09942d2815a85c739c475482651c990b2e8c7931325a105360b586a7029a115a150c8ad2265016602c8a1b0542287434c808127710aee3dc875d0e5e0dca02cc48100b200044a7813f0576288451587830e3a0a8450e8a211102287c9378a1485770a8450e8691118d0a86000882680b3016450d41bf8b6e18c4222405980b20ea493c894e836f109c1b1919b083506ce46b8858830f0f6c408418583e607dc0db82e8830721cc2c44173a4f206144b78173082225da0b9d279030649e44b2927924ca25cc2b58399109a1e940b98960830b15ac1de9279030a25dc4b98685036625e434885691fae15140c38962836749e44b9818512ee1fa44b24185a4f21a542b48fd712c606144bc841312e619fc93c8545030f25ac0a0886c830b1a540e1856883070a544b24173a4f205cc4bc82d112c905ce93c869112ca15a416792e11299055e00e801500bf000402f414780660562097cd3b0c8902b600b801f00bd0246024809e811f10142ec408d825624e202ec68f160e24dc4184059874e287202ac9c3139901162ae822a80870c040fd804502e5003e18586bf0c79000602a812d001e043c02a805d0d4e05ac47f800f00aa04b4088805d05e203e405081c90fa6016467e932f237605b40218411059647149c08001198231c466d83ef0f8d016600780e705c6015409681110876017415e8059001e039c02a82ef0cca0bc4339880d0a920e642fd889280b30b8c15e86a705de199417886731a1e4cb42fd816d146206543ab405580aa0c5c252805d001e12b433e818501ce129c67e8d0f028e49e405080ad274a22cc65b8c5f011a04bc3e893b5115a16d4533405580aa051c056805d011d01560078147015a0244046805500b2141c02e82e302ae4cbc60793b482af016402e8147015a003c02a850705c6024493c81ab11b2239428b8ae504ce16841328e1305d612ac35e81bf15b5051e00780ab00ba49e43dd813481ef134c3558b64811f49e44e9402b82420cb2008c4d31209003e00791b5101a03dc007805d26b602b46e9808d0056023c2088413002206cc0c38869028e06fc056805924aa060c2528a370a7222820a3c2bb0956051a047c02b001e02b4046935b1ba6016402e927902ae023c207927b002206cc17e8a370a7221fc0a882a085fb060c0dfc517033e064c3c78fd48367343c18b93f9196d023e93c805d01ee003c056808d00b210540478cb70296343c150818707ae21a429b8f550611055e02e800f00b202b415d82fd0542055c93d81b3146e08e429c8a43095622420d9c183028d055e0078415011e051e67d888e805703dc00780ad011a4d6c6e9805d24f202840158411082600440a387d10dae4dc409c8317030e21a41cd868111ba1bfa0a3c0f7001e017402c935b1ba602b4046802b028e104c0c388690822004493c8157146e308c29c84ab03ed055e0d987a71c26031446641478826104467e8d0f062e22b425388a71fa61e9a015c05d0056051c42f839d109d051e0a3802b01ee) (ReplayFast.packedGroup 6 0x493407083ab18050386101813703ae104c00080e1024a300433d82d705f6008ca0482d5020d04961d5820281c3080c0eb80e10756080c5fb8da7020f0e7c5ec40e18e2e1ea438d872f0d9e1c541cc84130002000c07085ff088e491c0928107067a0e4c1d2867b0756246c5ec82d705660dbc96987850b86187a101c001073208cc4ed924d13c6039c4ab81d713de490419e92490ed21c7400089e312ae257c10142338002369c4f74203800204e420991b30046080c16a89ee83af000489a418d9c0650445a3416d80022faa096c05700b613f2042c6e10f3e0212065c0ff0195045600082f30b7a16946878001025a0bcc17793690cee199408a856902da0d9c21d836307324c5417889bf066612349f98141090a1dec3ac87b30b9227a42089135023244a42cf85c70bdd04b6000883f05e64c5417889bf022a05b4353812d023209d49998d35226a35441198d1718fa03142ae81d6825b001408a816d1a3630f46b68c83006a15740eb80c5123104560b6818d025a34b463082f305de4da46ed80050cee199470e856909a2045430e8c0918560dac000886106c504560c682ef1afa290c0b6818d025a34b470e86770cca15a417982ef26d2376c63080671afa001407c928507721ac42ec872b181e0d1408a836b06c61bc600083c4825b069435381fb000a0634177812d05e607d40878ae300b20b0c6be421b80ae016c01741d789a2075c10d8d6084671a9c1198c388233000408c418d8d4e1bc4673818d194a05ac179875f1c4634d46a58257034616223afc16d0de2339c652800519991bc60b68c61006a001435382ef0ebe07b470e8d2d09a22f9c37887bf0d6e1e449a091fd1b891d7e00282f11ad232a499988148ebb000496e4101820201623abc405272515662ac8ec88eab3c1478183e71a7d1c3e0f6851e8723025c1c8410182023c2471e81031e791c1e000896489cb1394284917a82031c1c08080fd1d4d1c1e74180ff21651b5e36b90b48deb1bd408080ff1d011bd64a390b08de70da41b383b327391b7636e89510426253236ec22312591b5e08080fd1d511b36000841f082627ea35dc03f0a7119ce18b84a526a9181e0008c66896b181c32044ad87da249a21ec01f002e017a106c66f0419042e269810a864b134436142b98d260c920d9c30f036503c607882b8809f013c21e4237846e4c1a203c40705c10ad617782b4856302e415843bf85e6236a106c67304190e3e00d9304864b1834a1e41ad835a0c9401d83eb1d450c961f483f71c710a964e082a51d8e0fac7d742a587d20fdc75f4255800a22ba0e6ca2f1f2104c636b8344812715340498393103e15340498393026215ac01441318ad615341c7832501260e4c098841313d24c5489484f109ea0c6414389bf226a17242cf87550f5e038a098c54d071e0c940498393026213d42788287063227a49f99129137e046498a81cd01b617243af87070e3a48fc12a9126839b27a49f99129137e046450941318a9a0e3c27a8093072612d425784a50346210c0af84ad026226fc1459314826315341c7831901260e4c19289e9095e129427a8ffb096a210c4df85c90ebe1c1c89a9315025604c425892bb045a24e41ee82a511c627940e642a5877e4eda0e6d05711520cdc845414f9eee0cd47b6403b80763cc40a786cd1e3100ee71f81cd1d8e053c78c8f4509a200ec79f86dd02163c9c01d8f45039a3b1c0f48f43029e3c6469f8333054a3c8c266c40506f64d8201dc48d00760d6c793403b9e8a073476381e9029e3c6401d8f4309a21aec36b834506d60f14050855d11310f561bd93aa868f00044bd414f9c7e00041a38f31029e3c9c7a181cd1d8e133438781da829f3d140a7835d1e7d053e7a181cd1d8e066c7a183471e62156c0e68ec703d200fc5b283350f561b6c36f8f23093e143c3a4916f009a3b5c24b814f00ea00bc0578317094a4d4c9aa83fd1e720f5422183d0868f1bcc0e68ec71e8a1bd45b286db0e5607a47a184cd068d1bd6000870e8217019c5b286f502151c3e0e68ec71e86062c0c8807d1da51bd628681e9028e111c07b46d7899a1ce439586e50f22179c28086c28d7707347638f430d76012c7698191009a3c8c36b85551e8a1bd42b546bb8ad61aec79186d71e8a00fc02f818b039a3b1c2aa86f58dea1eac71f46f59e8a1434379c3591e4d1aee36e8f43039a3b1c26680050de638fc78c8cf90db61cac2b586bb1e891bce37986cd1e611bce0d58dd9039a068a36ecf43039a066c76346d79e320ccc7a146cd866e3d0a35fc03f00bd073636b8f431a1e3c641998f2318f215a434881ab107219f47f58f4524f2319c0268dc10d9a3be436e8f31007a052c1d993612756023c49381cd06b61afc1c381ed0a0e11b236ed2990daf3d0c36b83371a1e3c6236bc03d0dae1b340b08f310dba3d0c0008c670de63be402b8ed3029632c46878f1906663c8c6e08383137e04d413a84fd1406011236ec0011e860f1420793610db91bce00092bd078a103c69d86dd9e460ccc8a08f188daf3d0c0d58f230666470c78c46cda3321b5c7a181a11df2000436680051a3e13fc9ee46cd8002104c208831d1a1e4af469d86cc8daf3be493c8c67000a4c6441c86d3850e2052364c1dd00bd1afe71f8f430aba131c0028ed71ac21e443df92b317ce07e42558ed28d7b)) (q (ReplayFast.packedGroup 6 0x3fc656448b86b2375a1e1c42502690eee39280ff0da90ede20e83ff08c613541fc831486ef11cc23884bb07e6290218acc810e624d9a125c6e50ee504c61f983f9194101d67158c6d1c4a131c125813119e2052c1e18477007a013402f81a11ae2344c002855d02e234c418a8dab064a379c1bd835b00ea14749b083570f6238644038405086a382c4168feb07ce5022192c345228a0c9218ac3c308ee0d643ed8de6849704c46788dc91c4a0ccc6878daa826300047128c6d078604c46d5835f06b238646f3810b0316064403e8d12826331b401981e9078611dc1258e1906b604c46f3424b98da32cc3718727049646aa185c06f00e50bbe29385c2857f0afc5be82c51725095e1bb82a307bd08ae2f4928909b10766000821100b6015c17741ad800208441c1804d05dd008e0008022831b06340ec8b58831b06342098b570d1a00044cb83a908224c245aa877725161cec2988545168e0224913418d8002265c0c68b47073e2d6c0d68b570d0a04fc24587830e3a075c1118a8519462e045ae926f164906b60009265226906360eb83b3031a2d5c000899716b60ea40d68dc3164906b62a286ad035906360ec8b59076e0dac0c641d9800208a44cb41ad964a0b445ae4165972237d4600411b8102450c18e406d80da0c5a052c71f0c09028e0b280a30076095c02240a384b21f52036d27b094e136c26f84650d2618f430792650c86039c172861f0caa0d941d8806d057a36848f9830b062a08ac6958f8d0566103c2c181ad24f634ac34984131742107c0ec81a313ce03740b580a3135a26944d9868725ba046c29940a3814a028c1148b97170e1abc5bb422b894e136c23286930c7a183c30f806d1b4247cc1858315045604ac0ff83bb081e0a1c0ec422b88ca1a4c26d863d0c3e195425384a909be183c932806d0c260c5426285c30c06170427383010d26039c232863d0c1e07e432182e5039217f415e8da123e649ec30e86c903162e84209840f0cc60e6c485855d0d8625b4292879b0f261bdc351822b0a0a04f49fd8687034e1c542cf85930f0a246c272466385164b7414a8229178501b60e3888d00da04d232ac4650d26136c31e86430c3e183c07382e50616137c442939d0c264b9a30fc46509b6190c349863d0c1e039c17284df03e5184e2078d3a8a6f1bfc4b3817284930e2409a41cd90ae14dc0e64115822a09222f5c1150bd501ce08a80728bdf045433c41d9822a07620dfc115037d0f6e08a83da80bb045402e402b822a00aa2ecc1151405026e08a809a871b04541c64407822a101a2a1c1150a85160e08a858285c3045417045c3822a24222dec115113510e608a84388b53045442d4515822a145208ec11502390a3608a828c8657045419545a5822a2312090c1150241088608a82208aeb04543354289822a0a22163c115058d154e08a866285b7045416d4549822a16a2277c1151a290cfe08a833e88ff045423f441b822a106a274c11510b9130634c83bd08b2124a09ac115026912b602781a2805b20ac97f802d17f211345fa424b87ea092a242c0c50b3e00ea1dcc24d04c63b8c76e83331dbd0e9612682631dc50e4e01292670b7221041ab436f84ca00ea0dbc1b7119507c62a9897307562b4a0dbc1150b621a3c17f81b70102106c2a1860f268a02ec9e881f0836f06dc000814d06da05ec9a3436d80020c720dbc1150b5e104c2d8868f05fe0004108866909de1bf432383c51036004c00e9141036d0bfe1b685d3010e0bfa1b6c081022a08847f582fe860b0bb409782e685ff00049a3937306390bce1a5864485e3088c112898d24f22c7216ad45d0ae9005600a82d485df045440c42d5804a27e2159c6550ec10ac62268304846708e4142419f8162093c2a44195807e04a20c9d36903e9051600088de8177062c65b91c3022a32dc01e80bb03164cbc91c91990952017c024814520a6422c09a8ef50562238480d4145822a02ec0c98fd51fbe04d476882b111c23ee205dc195033e062c0d58cb71f820ccc8e18fbe80f70bd4848407180024c5200ccf0700e23adc00c8efb00023c2403d8f010ab602ec1ae8eff1c6614348ba87ab0f22062c395878904660d1205dcf051c663c2403d8f010ab601c475b84d300323bec01981e90176062c0ac86df22de16ac67e803a817701ec78080191df600043c483351df901ee0388eb700323bec0008f0906b20d7c7198eff1e0a042c0c5819100fa3b2a038c0191a1e3bea00ccf0700320cdc7804019800200646338eb71e0e006478480050aba066c19984c11dfa1b7c27a83d522de0c9477f40199d963c240028f07032a15741998efd00323adc03d8eff066e3c0457a837b07aa0d6c9b0808f0ea9001e3df86e7000d00667848ecb00e23b540fd8f070dda3bfc1998efd066e00641bd8f0080e304547658f0706663bf401e804d09d23c242ae8005028a134417f81ef00324af419b8f0106f60e0c6e086791dfe04d4038802f0a1a0c9405d8edb0f224d8c78140199e0e0ccc77e8ee700020cdc9d587b116464d8478084a509621044207808f078a3c0c2b484ad003200ea11fc1ef0986071c309823e84bb275c98a85a1226907560ea8d6084970fcc01d423386da3bf206bc0d71311080e12e824b04be3aca092c1b1138d038693280e0820f000445540e181ce00044a482030732) (q (ReplayFast.packedGroup 6 0x194c091811f0c9a04245f6933d089e0d0e1f78dfe82134c4c23b8471001a187424b8b85122e1e440628c7f0e92042464e422f80660c3c14e847702620ecc2388065148e01d493c89d100f22c2408188ed09ca0ebc1a18bed05be2e148ac8bc7018a31fc117916717610d0e23b847100ca291c3298123023e19341a1429d80020a72081c07501fa040c6504289851201d214ec13104320d2c1e24289995a03fc70a421980660c3c1b34065868a04c41d980f900660c3c239847508e201941ad846108d6301460a8c1917ea03941f780e91c3e15cc19984051b8d03a603a8033006a148c0d78ddd1ba207ac27d40e580ea00cc01a8c95195a148c0d7406580660c3c1b3847302620d141da8471069627b41d98c15053a0dec1bf837d022e0af407c8075006600d4006858f0006196432b8653024619342d280e501d22f441448c1709fe17b43d787b70e161e841538a070432100c2878064851317442fc828908150dde019830f001a32b42b983d70eae371c1998e1e868b0d14239847108ee2fa4098835b20050d16239847108ee2fa4019830f08c20d9a1a1c8bd17090c260298c36853b11cc23a847111da0d2c602413188d201d4019803508e611c420c813108b60fd41dd87a2826311740f583c1001a04c41e580330afe0c3c202937b06c507ae1998032826301d401983ef079e1d3439291ab083100ce0068cfd1b3e0a746cc80751b4a00cc6bb862503d604c43b787970aba125a019cda500ea003401986e106862d940ce8d5c80671dbc6d2829d1b3201d400683091b0e00cc1a1ccc9195238140f68d5d19fe05c469040339aba139c23b8475006607a40ce85e70db61b8c34f86b7064623d4646434187d60f3a184c29d1b32118c03a800d1b4a04c46bb834107aa0c24318863702410d0614e83668613118c006899507a90a766d2807508ee0c246c683450a1a1cac3c8829c86130d6c231429d8fd6367a125c477068a1cac3c887390dca1ae426981e916ca1fe411386c2835f32048a89350826311cc23881030c4a115203ac075185904262bc80b7021101d66318075189604c41998c44826333f40064075883a01d462e800d08ea11c467e8c4507ea1fbc3908749079e315c202936107622fc203ac41d00ea0d7c622407580ea0fbc62b8c63083a123400683331896235420284230442105203ac075188a00e420e835b18a208d4634407586be1072006c00d026206bc03a835f18b901d60068c2d18d206bc098807507ee33741ac8c50835f00346228075035e003462e83f3049600e4616424b80ea13540068c6918ba0c246db423592220d020d7c131001a01d41ad8c69188a31441a0872b0e4245746164131883a003603a800d083204c422d862106ee118c0d781e908d20fdc07f8e2904de2022098c00d00ea10641258431046a118c0988468846b0d7411a83fe8497003403a8419049604c46878462826304c41e5847308ea11c418783f9076e10843b88bee84970034234423588ee0d1439c86e51c5211a2098c13108c608d41ff845106ba116a11ac13108c611dc1a287350e9a36541a181af9a1e10c2098c0352409003603a8235099e04c41258035240a0c4c18a87250ede36dc0068dd106b637fa006c131049601d411a84cf062a0fb4006835b1929003601a84cf06261c943b78db70e521b94390869f0f7e0c546eb800d22ee12f412c8d7b1a8e4564375829d035e34a21f6c075046a04c41258035099e0c4c392876f1b6e1ca437287210d3e0c5471483ed001a375a1f6c075046a04c412583ed0c4600d426783130e521b94714831506b633546bc8459091a1d1222cc47108b211842728a4f07660ed425d89dd09b22c3a1f6c035099e0c4c39486e51c521c943b78db70e421a7c1f6800d899a0d6c6dd8ce3001a181c68343ed806a133c18987250ede36dc18a847308e2375c2468bf508be2ffa125c131046a01d424583ed06b20d7c6878cd51bae32546db824b1c510fb62458d8d026208d403a847707da36643108db70ede1e5c63b8d210a0a0c7c15c834b17b914163a2834b09cb11dc2388bd687db0fb4245c13100ea08d426784770a1a0d1439c872b0d721b943c8848b09ca33240f487f916ca089c29444e5826201d411a8477068a1cd43b78db70916366423b847309ca11641d88bd489cb11dc239847117ae2fd41d983b508be2fec4ee8bff0a46188c5878d7709b307b424ed21b0c29122e1af8477068a1cd43b78db70916343c671448b88ee0d1439c86e51c5232821f6c35b1b190d0e1a287390dca133c0f49420826301d411a84cf07da122c098849d08ee0d6c1a18d8c893b122c0988075046a133c23b83f906b60d0c64a400d88ee11d4006413187da1274098807489170fb424e8075091604c60988d988917122c03a44bb8a4601e44f8448b8916104499b448b891a16845f243ed893a08d403a8d0f07da16841af847719c645dc36d872b068a122a1f6c23500ea133c24e8d0f08ee0d7c1ac8ce307da375a24ec07507e60fdc11a80750c42133c64683591a1e11dc6398c9507db07a46154343800a30aa11ac47708e60fb46d28d0f19da0d646f18e1f00ce08d41a143ed806a01d426a84bb1c0e0fb424e8d94897701d426a84bb1c2a123426c83f9195913662398471062a2fd42108de2897701d4239847109760fcc392876f08a6) (ReplayFast.packedGroup 6 0xf4002855d06663bac02688d501420d6c1bd83d51de60ca404783fd1de20f9c18591ab1a8600bc390849f015e32e2050c0e51dd23bd477b80350aba06841998eeb11aa013400284c71dda0d9c1929225113212341b580a1078a4eac1948b812516023c655895c81cb3bdc1ac835f1dda3bcc14c818b0216039214ccef706be3bcc1ac8eed000201f405d810b23863ad212ac03f04aa062c29c80ba84ab3bd47778563000215ac12a835d1de638c405383351dd633f43398ef1043a277a12ace311dda3bdc2638eef03b603966878eb480f30004072807901024a2c9a34079800a0a6453d825506464d1c03c800514f2258409e83411d210a661919347000a01e41a1829905e20954002927f1aa501e61de807885e300141784343844635221a0c7830e3a49bc6a943238ad64d1a18ac7df100625ca188cc9b22e50b6e59c908a854f065c7a8429d8d7a0f12147c551164501de2af8076840f07b4103428983a23b041338fb084b3047407e424b827a069a124c6670ba200aa11cc049072d08d63778842845f134c3598621123d040600281f7022e0402113c6e1093e45a20f2d0ab1efe39f40f281cf2141086601b8218843b0fa41f5803a84331acc37186c50db61d24137879d07a6111c8ad41eb86fe02420e8c26306dd06be10a89f282a30ecc1b4413184525102090c2231219026e98a81b1226501be0128239038d008600080210b0218ec1b383690136129c0379345048a0b2c16f82a9004a04841ab406f813616c4010863b06d20d9c2c0872d00de49141d8837b0d4a1e2a037c09b094e008431d83670b021cb431b8151047204c4203852b06ae01bc09a41318c7600841b3813102a318ec31b8581048e245c0e8413185be020204dc0210c760d9c31b86310b02054409881af25b6174c2d185150c8e18b404d8c228263008431d83670b0218dc3188151048a0b2c01287d707b504861bf83b3023500862c080210242091a010c0210243005c5c440218262160426d815100421ba410c8120804304842c082450552136c0a88020826304842c082450552136c0a8862d004304241ac8020824318ec2c0824506ca048416f84db0e5a07ac098852b05fe17d20f5c63b0b02091426d86370c6205442d183730439048626d85810c7618dc3188151024211ec14084c3021211043748219044d048616f86370c6207ac09085db010213da0f5c58109b618ec0a884c303d6089e1a9836483d705442c0863109b60aa40f584c306a6147c374821980da0f120f5c5ad09850746012835711de129c1c941af8dd20d3410e41318b0205443eb91ad09b61ba2091d279042218b2001c003264d047e0018784821318dc318841a81d303a42358103822204ac0ec40fd8d1e0c1a06bc0d707520eac58c40758e7e01d417f8293051629a2074d2d7000203969a38457118d01e64c3822314e901d6533873f051e0bfc5794065a10e3dd412c9018806741cc842855b2105003632e869126690026124809280070194098835b00f201d4019847308e20034004800301fe114c3b5876f0e921c941a091ab00ca04c46e384cd1c0d000e0018c90801307ac6538075006600d423b847308ea11c407f84530ed61dcc3b7869f0d8e1c949b3849500120c8a006c0790066000c6dd83331c1d000e098800309220194006837b009a0e048bf894306560b6c3a7860d0b6501e601980e507ea0fbc6ff80791b7607ac70740e5806632841f38c9d01ca01e603284cd0261019610c8131091a000e098803300ea003423b847308e201940018be914ae03a418883b513da01e40818109270611b430e811f01fa32546158cac823f11dc6c18c2b1af1042610c8103800611cc23880e900ca295c23b8be9026200341bf835b020604242bf847f07c5040e001847308e200cc098847717d20dec6488333194d03a6239847100062fd2072cc9103d6329a001c13100ea00342c7865308ee048c3268471020610ec1ad845f000603d407280e917ae2ffc1178bc9076a0ecc07e89dd0c521f0438582a7034a1272074c10302620d6c03a80e9192a32b4640850d0e561e443f58ca681d30394081845f001a11d423880c50b6e10445ca40e58006040c22f813106b6019403a8033006a11dc23a847114aa291c5278a5f06ee0ecc52e852301ca06bc1f78dd08007040c22f813106b6019423b847508e20f1c0018a55148e293c52f8377076603a452e4003801a15fc081845f02620d6c21d806500ea00cc01a858f00061964329864d08e2047c2728bff076a0ecc4ee892f17f6089c69f822f01fa18a43e487a103a208d418a84cb0ac907460068d7903a23352117c075006600d464a82351959047e081800d0afe117c098835b00ea047c64a8cad04964edc639411f820604c41ad803300ea11dc238811f11da0ddc00089d1078a01e42aa8325080a37741998db0823f00cc0628311020600342bf845f02620d6c1448005045e047a144d3b7001908be212813100660c3c03a89010db61cac6408ddd03d636c41c18134823f01d4019847719aa33b4192855d19d10426019807501fe0d0a081c29d24f215540328131006601d423b847308ea11c41d98a4713a201e4144822f020646ac48e8721093e1d241e68c9d01fe37fa081c22f08ee11c4032829d02620ecc523807524f2274403c828902061554019800d0b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c72051c0a3076a099412843d58366248a1e9c0c50069001e28787eb000e1e421e7c5c504950f3609780e905cd0f2e8b38414873f0b441cf43c18a4e17621ded2e506750ede9658286873f0b145bf439d842a06321a2c02f02f21d8216dc0390d520c4a166c2cf059a01620f3c1e7090d07ae30b880a815702ac0f541d589a60752130c7dd0ae106ce130839c817f06cc05f42a7a4f20d12021c4eb008507360028aea833b088c49e4197833a065c1fc81cc84a309441338eb2833b0b6c1cf819d054d065e01a83b7033a065c75843b79d86063c76843b58076011412780a286930d247bc439f908e3ed2090c3b702422b541cf8b79141d0e7e07c83bd024304840028a788243048456e839f155a18041e08a0f01be072433f813b10ce218c1db855524f225dc56088bd253249ca1cfc39f076e49e4250439f82422b740d883b7073e4872090c3b515760f045078ac1089601e493c897702763b3c3bc919f083e4ebc55681210a8e14d21e0c079077649e44bb8121078203a456e8ac1079a494c1e543c1878249e41d38ad8877b0ef456a43c1875225da1decac1141e0ef4260924d15a22b742078ac924420f243b2875307f6107a1cfc3cd24f225dc04e8ab5073e01e430e8e03078206940d888d2879b2de456a80e915ba49e44bb809d156a0e7c560807928f20f2e55682c9083d0f0693c80792316319c0f943bb800227da1dbcad904520ed60008976875f099c1328ec4829b05344654391a86e2cdc20f4381947619c21bec697106d0dee2a38b8111f10dde0008d2a86e7313c838436fa7de08441c84047806a011c01b8e4286a70b4c17680a0817f235c72380311d71019605f806480e74b3c03943458a8e1514151425b84b6415a1a0c0011a3d0c0e002881c84931a3c94f8249029a4f920fec005142107962cd84f2822f282c58a41018002035a061c4d309350286000803f2282129468780a11baa030c84e90b7066a42ac1af8100818700fc8a084a5014233f46ea8d0f0032178408b80c306ba0d7c68781e51f06208c7bf41e599fa0d7c687826b03fa079474090a30d4242a20fece65207e1a8481e41e5807e0d7c2f08019228212a42628d0f033a02140fe81e5214e103490f41fd8ab60cd424d83411cf5030e00c8d0f19fa09ac050882d007e450425384a51076178408b81fd216241040618f8083fb18841fb8b92822f42ec82390b91f0e030e97e84b2814333f4687826b083e030c08b807d10ee028208bcd0f19fa09ac20f80c3031602860fb80a081874bc42d385e90fb10286687826b00322bdc1a281fd15fa3a1485d8f870186028402c90a506ba045a061c0c3089e0c0a1a2cd0f0c862c1c036835f06ba079435680d6860742ec36b90b91f0e0d7427c84ff19d6429424f8302868333f474286731cfe0064042c0850d650c962fc863526950c8600c944504c6093c7ac4307a5ea1f620f3c1e70c2108e6026823885e716dc99b803a817f02fc72e426184c2097c01d4291831601e20b5c41317d504165258105125502d617983c4803704e40d3400386422be40018bad01d228cc00089b3027a0d045bb834502d6006c98380b50e061c042a8921b0e1a1c5429a81a516fe4bec06f900505f5006e0bd83fd06822ddc57c88b9064a486c0da8291083e000c5d6868f00364a7c150864506b60c1a192c34116ee2e1c1488324868b4af405ac00113662e1c044813d11760e7c05a8325864a107a1a0caf9117205dc3778340868705dc37788c30683210c0b08f52864b00044d9937316ee104c5d28d75064310445cb40038006104c5d240038c3a4dcc5bb80011366000c5198411172e00148998d75064606c490d8b868007178436680e9175a04bc5bf82c50c024dcc5bb81f901ce2e943468001136604fc192877b0eee1de43ac87a9068214f4314914f1722165400089b3117622dc2088b970b9635d42e483210006142429f84a28683039c5d2844917210c960738a2b17490c8e5d688b716fe22ec29d42f183ee01e212ac7cd0d6508667388e6f1cee0864721415d8a8a427a085c21d223e0fdc79b40bf84ca1aaa00bc017017e4d5c27e82e881cb10448ed40a189a607a40a3400b807e002c5c480a08017163c00581c900822c32005c359014200d40058e7520da00c41af908501fe4d4435b86e30ece343c7bc400b86be028401a800b1ce241a4018850d1a1e3dd4137815d0aba420a005c10b1cd6002c35c879b01c9002e07f803107ee01fc0058d0f1ede09bc6f2410b8c42133c8a587990f361adc3728767021603fc01893508217343c72140e58b56157483540a1806a0d7c843908d06b239dc845906f006203fc286800526a21ae43cd87ea811f1aec05d4035811e0954777803506be3ba201ace3104aa3bbc01a810b1de9023e718808f04aa0394777408f9dd23bd4718808f04aa3bbc050810b83560ccc775408f800a3bd40858ee906663bac047836682173ad477a819b1c623bcc12a8eef1dee042c1ac8eec811f3ad412a8eef011e309c2ac8d3e811f309c04742998002084212ac2991dd20e6412a417f8002084425284af02fd0a6619b8ef4806b062c0728ee9006a3bdc77a80a11d6a07a42f383330dbe3bac8b78299184e3ccc77642998142068a047c8d5009a0d6c1bd83d51de60ca404783e71de102860728ee9006a3bdc77a814b0342) (ReplayFast.packedGroup 6 0x7745db8d750b922f6418c839d053a0a820eec00101ce10549b9913483b7039c5fd80e903ba076c8018bf683bb039c0c741db980600044ef813f261a10fc3bb87790f061c2c3d4871d000a2c449668b91057e2f2c99492b71161074e070818f831e2fea0cccbfb0332000498489de8393066400089df027a104c3498493081e0e645f9806d0762069c1b38bd905f60cf4044831b0e361d041ba41a7a37a30020ccc68d0d0e2fec2098c00831f00041d489de82eb290c0504149828605247af416f809a00aa0aec2c10c1e0b4a0aac61d05e5052e02b805b0a0d051e16f91de826f00044fd41318e661bea08dc3331f39044e2dc857f01c903d62bf93b681d717bc10d40d781ae15d2069cabf01a628340738ad301d62b3c000897501ea2b6c2ff811302421f0c1688a9a822703d456d80d3141a04bc555800101ce2b4c55f81f105922a6a07ac0d3026103ae0698a0d01d603d4230811281eb2afc0698a0d01ce2b4c00080e915b611244ba813f057a01e401491ed15562a6c300827081a7034c56380f50242171455f800112ea04dc54d859f059e0a540d340f59536046c55f80d3158e104c569800112ea052c56d867f05b242fc2d08147159e19241e380f50ca20cf41a5875b1565052e08d8abf08262b4c225800112ea04dc7678005059e1de453b919f005246dc06e83e482372afc2098ad308962aac54d80c50235034e2078abf15a6112c54d841101a604820a3c3510ea20fea09cc2cf1b8504c60748a0c823748248d08ece80c7018c08d92e50ad60db208dc56b0236018c1b6411b8002046c17585170262018c899413184c604c208dc11b027200043de886b10de078c1b18beb06161fd4214833b084e051c0d88a4303da20f20a3c03d0422020401d915f068a252c26e8883044216ca08dc00100c6046c303880e82370014098851705d6098c03181390316000405b81550dc21c240a385e108220a6c08d82290106260449a8984828f02dc95182291025018e03181398a2e04c40a382eb04c604e20a3c03d0002152402f87e70ad600a497281dd0a9610a209cc0010ad634aa098ce130662384c78683351e2d042e098878081b744c45a082151391018e28b80db028e04e4085806315c9051e0d180db06c6042c0f9830b25ca06d40ff84290269036e1b1836901b6117c0f98851110904e61b183690616036c0f981f70f7a18ec08583bd11f1042e1b1830b02162b942db8995181e036c2fb9431114e0a12085c0010ad6097206dc001042200f402b8363061600bc2b581610c0e145c06d8ae500c6042c1a6884304ba238c08c410b80ae15ac10880910b7a11fc277939d03ea005c926931517d61862031c001042200f402b8363061600bc05783690ad6058430381c925ca1bbc092835706760ab422f8beb1c26099c0318561174a0c8c51940db8002084401e805706c60c2c017836902c2181c2f5828701b64b94377812506ae4d143b140db8c0e000410881610bd60a1c2b5851702320004108803d00ae0d8c185802f0c0e17e4209851501b604d40ec880714021bf448340db842204ac04888830716167206bc241054e1762068c4b70476071a067c6690cba0a3201dc55d003b001405b401380263edc303803d003a00ec067918b0a5e31240f681b1009242ec2838a42819f004c7db860700764c641438839211a0004035d2dd042a0e4201dc0131f6e181c01e803b003a423400091251fc2052c067802900ae058498a825f217607b4757900f03f6035c8918d0f21be0cdc0008005222e03441e2836b06b601ac88140d7887603fc3e781311451034601d80012282514c3a39134819f004c7db8607224a4af4063840f1a1e34ec86f833321f1031e00083c502da445a00ec001000a449400e80b7063a515c27f92bd222e338468f401d81024234002928b26321b4a009c0d7224a031c88b8013066a43e2009c01d01ae031c88b8eaf002600fc02f818b019e448c1ae8138819f0074339911f007602cc7578013007e017c0c5810b01fe1be40e8908c818f00741ac91031d5e007401f835f2246004c02f818b02a600ec07f8597028d007686f803b211a074400e80d1223e449419b8333222e43e49aa840509624d841c185a8803b066484640138076012c7f0804d21f201240098eaf0002015c846818f03a2033c0ae801d01fe035c0638359223e445c18b80db0952103c2d440cfa11a07440c7803b02a612e486f8c9301a21b6c88f86e702ea09cc13a918f0089007601d8eaf02ba03fc21d801f003a054c8818067019e201488f81c925e2074c18b900f094e12a428d8361086d0576891835f06ba445c06b813983b6440a06dc39903e2057425f40d789a6227a05bc36d00f202dc0bb828301ae2c640008989027a2e8433385bf25464ab457c80db16360a5419c8b1d01ce0b349b68a170495036e06b8a64816f2c0412880d7163200044c48215046e016409c8b010522103c2098b11162e2c6c4b6917903762c7434980db034e167c05b40db863a01e415e816f0c1e286431f857b0bbe05ec02d8169034502de06d813905f6069c38c87590e0a100405b83e907e20cba11bc0d701ce2c6206bc23701ae0bfc580825185162be211bcb1b27ba035e06b8b1108961124128805881af000406b8af8816f4aec3f280b7046d035e24080d70e860b34168825181d2)) (q (ReplayFast.packedGroup 6 0x31e0238675050a1ffc51b4055808e499402a80c7079619d2063c047000a031c03ad47900e9031e02a9279015a49948ac8241076e15ac1d98309082901560799279015a1a548a6812f0fce031c99786c100aa043458f80910269011e07c92790aaa00143f380ad01de045c23584610262050c34a812f0ade02942b3835b018e4cbc36080471116153c1cd850b1699031e05680c70eea154a0a1d279015a49942db8415018e1a9417e8245078212c42c2942a818f028c1ea803d018d04c693c846b01de02b493285450766427c01f803d06c6050c135813108720b7404e8ffe82873eac2db41318a8a09ac05184390aa645641c4865f0d2a1b4208bc56b01de49e405687e700160ecc03c947925ae04448018367085e1f5c1ab84a7096e48e412380a304422272077c117026215ac005884b01dd04c62b5926501de118421d811700f24b5ca3c9279015a002c1d9895d07be0f8c2088787096212a420f91e72472065c14f87e2822f01e496b85b701e72c7c0a240efa4f2353a076c0790346039603c8c6509be12943039319050e32a4076800524f2084440a80e526aa20d408b923681cb181c98c828701da0014632881509be15ac7f58ca901de3f740a582d301ca2342077c005102a25742b5839924ca0af449040ed995220e2072c3b322fd031e08685488187212c9c9810481733a1c67e8e870172343c72540b99d3e3a6c74e80b9007638dc3598e8704de1b843cf86df22de3ccc74a835d1d32188412a8499093e13fc11740b99c6e3a1c1fb8e991d3a00ec359835d02663a52046d29f1ad60cb2042c0ed0269019620d840902dd01561908203006a09a41298f5680672e6c1458bbe805b00b4209800106b20f14019805519fa04c202ac411014a0004108803f062e33f404684a904a100b601f8033014a104c18780010bc200b48a08d0f1712129426284a900ca1dd42088085003e0cb402a816b00760524886907322223e8c872902f1e56443c359830109ce15dc01b86db04561b64290815a80ab000484d834b07ba27ec02a408588221dd4052830f000208442f080e500aa02e40b5405580760212016c033014a104c8a08b89094a12a407e877508220154061909b06960f749ab802c8187007c0128b891a1e00cc0528413000205ac704842b09de03bc04f8111039101562089141095212945c48d0f014a000407280c302d6382402a8f8c8187000410880b9a6a627f2019ccfd08220f8468780c7014a104c00085e1007e0c5c07e84a5105a4d4c11c80b90a9210d40c5802d028627ec171828912163dd48418033018502e63ba8d0f014a104c18780010422178409580b9072a05ac01d8143030600b4079821a84730c5c254823902560bba11cc0a50221050e45680859e5644447d1910509ae0212063ccfd018e000420983c502630d6420883170eea12941cb82390659031e00080a508260f1404e812b06b210441f084332692343c67e800b01fa00b41449314814b33f42088775014a0c5c1af835d23e102963ba8d0f08220c3c00085e10e960d7c7d5816b007622b44f5831706ba13140528e371d363a747258e8f1d3e3a5435988b509ce050c180850d0db63a5c36c83e10aee3982052c317095213141ae835f1a1e00043ba8fab02d627ac45684110e9617840528fa51d7a3e9c7cb8fa91f3e139c45a830100ce14347d083e107ba05243e584170262128a052c317095213141ae841306be343c00087751f5605ac4f588ad105a10442f080a51e5e031c45a910907c20f748ed85a908be46c415181c986a607240ba40a59a1e0c3c45689eb007602941ae84130bc2073c97e90fa84a320b404c415f85ba386a007c4650d26057c0b0800f06ae0c340f6825102f20e4c017425193762104315424d82c205dc11a424ba4ba06c40958971245908ee00083d5262908de00085e2839f07a40e741ff894e13749da41fb85d2290c00c41b985be1e520b8c3c307c5034627f8501024100ee0c5808f007501ee06881b9048d00ee2b5856102e2018c4b88d3b03564134147826d00f6068c026817b03fe0bd484881fb0076018c4b8804d036234ec00082110fe60ba20fdc249070101ee01d81ed00f641320d5c1ab00c505c60b88f8b000200ec1b181f326d2228c8129315049a41320b8c1fb212205c482641fb80024c54826825f1e2105c601d84ab03da3f4486690cb1d0e05c47fe41f1800244ca01dd0cd219615ac01d41e39f8a41f483f80071fdd0776521812508cd046e7da811b1f29076e236835b070d064e317860f0c62064c1b3417585d205d2013c0271ef1074e131824d1dc907260d88354820b041401a41a783a21c420ccc9cb0829063e37e810882cb008c0b2818d000208544ef416582ca069c9b98bb705162e420b2c1dd1802076c38d877f0332077460081db0e321ecc343818f17e6074c52892ef172205941678465039107760e98a5117220b3c00089df08262fec1d493da831f104460081db0e36103c60086870efe2fec0e98a51031e26d20edc68703a629447088b9083a700044ef81d301d2300c09e868101ce076c5fd843b09121e0c38e81dd26522e420eec1dd0822069a0eec00113be04f40748c030d02039c5fd81d303b610ec24487830e3a07740698af1172107760738bfb17e600044ef813d01d2300c34081d303b610ec244877b0eb2) (ReplayFast.packedGroup 6 0x123495e835b1492010c08c810b262a0f4c89a404382c21a3c021882d0cda1c4c3ba870e80871a3c95e81930dfa0f6a019c02902c2003c68780570c0e00cc16f863b0c6618e4031800104223704032802b065610141c6858c806700a40b0800f1a1e015c01e86070002084422f846506c601cc0fa8a49043614749ce92bd047e071c2a6869d2312051c30784150442017200ac02900ce00a4072856b1fd64994018800f1a1e015c01e80010422006c41c80f503b5003e014803d001e03940338d0f000e015c019400f808600f400082110052015c3e78005001e01648af80c52265003e0148057007a181c000805f257a01841e284130dde00541088161046a049495e87cf1a1e0da41b383c500a20d5c00782cb03ba0ba42db8a090032234427f838080bf0004021803d042200a402b87cf02164c5406291348087343c01e8001042200a402b87cf0c0e0da402f80e51fd64c64003836702c211f4185821b008602ac04281fb00cf10b495240438086462a02fc369000a00f4303800100be0c7405b92bd078a104c8af8d1f09fe05a428c405f86d200f400082110052015c3e7860702c2017c95e8125002a1bbc1e281fb0826003c1b3405f80520da401a803d0002084402b87cf0c0e0d9c18580ab043623f404284ef02324da40fd87d703ea150c07e40298c0e02ec01e816709524cbc0b180010a92037402f8049015a181c0338245005200c4932852f1072162429b86dd024206cc90088aa805334ac014820707a9019e464818100510186687836880a30ca420783c4808f4a7c0d1404585260a5409040398c4e00841074019a086028484990b7003200e4740804521620fd43d187290d8e032c02290b1216e0284849801900720fd43d187290d8e134437a819f2042011c7408267217213742c0939b019242b40578112808b3a0485b80190142424c01c8045091a0d6c851806700a21e8c39087290e461cac363916f0df6105c03080c901f211b430e8005261d018605980b1215a1a948104051800a006405090931d0201141ad90a3091a42dc01c80510d724d4406280470032028484983f9217213741f790ad064a15fc022800103de08c430393c9257a4c52028c4d10e721e6c11b40479d0242dc0509093003201147c181e704c64c8c858848d06b6073c8514045808a0c1c2b581f719ea02da022cd0f035600142b58cf5016e07d4002856b19ea02dc0d08161208642a400081ef1d021ef402280a710865032022d0a9000233d4053856b1365006e2b583b3000e016c02b803124f2084400d81a303ee07cc027804501d5006e2b5803306b610ec1d993191fd60e64018926524f21554303816127d211f42db8047002a17bc0fa81c5057a0ba4078858b081601ac3a182d5056e006c5b48b5f28aa267200dc1af042a166c13d801b12b1011e98c860708fa4fa40b0927924ca084401780470dde087c2614047a4f200c404f85bd010a0ba452183d50be62342019c56b07664c647f5803124f208441b3830b005e00cc303816108fa010c8c581f5013e011604282e880870d9c93c82110de6061c8f740338ad60ecc93c81a303e6013c27786f2800f001c6c587b0800f15ac1d9917f008a4eac27884b126c2014c63c805b00ae00c493c8b811fd6068c6328033000e290c02180d4800f014c82190451f7a001c0218fe4808b0ecc9d584f109624d84029856f18f2016c02b8005006249e440a8b8103463fac01981f500873fac0298c79275613c49b0805b00860acc297824b025617544ea404380b6015c93c8051231204d2019c21105d207b427e824b112a027c09a4031806615bc006c047001a00cc021856b00ae49e4108805b0e7a001440a805500a64d849d5917f021e169425880450c5600c202ac05b0359010e019804700b61ec40d6856a80670034023805724f2084402d873d000a4994019810f079a20543e78461033100ce93280471b16003402b92790422016c39e856b25ae141c3e7947907324c6415e843b08c204d4041804503e6181c9f4918b00624a2c04384110a62163c019818d042a27644ee89cf024e26e2019c033128a24ec33f84830ef21ea4314864f0c022f141d189c480670bdc17c8215137a01548f28043063600ca02acb2905162cca021d2c723ca180459e4031a4f201aa006c56b008e015c93c821100b61cf408782bd0766002c1cc8035000a03e493287cf08d600342b780530f624d842db85a5099210144ae897f133251e402285d503c6096c05982da801b011c02b92790422016c3e7846b06b6118439e810f0766002c01a800501f24c645a68031026a003402281f30086181c9458b1f0822095c04881e300c202cc03f86b50d72454c3cd80c914fe243c1f7878d0fd5011693c81ed0959010e02383b300ae49e4108805b0e7a043c3e7846108d64c64005818b001a51e49328415088a16dc9d884c9026a00d45a68031057a0e6400280f903e6181c1ec809100c201fc35a86b922a61ca4021897f083e15b46e685990089010e12d831307f203047fa906300863f2a006c04700ae49e4108805b0e7a04d493282e701da231c097804f001a1a943684047808e49e400280ad018e01d41209279015a031c054805524ca0edc03e841502a21e1a054c695025e035c0548552818f015406380e90d2a0444801914d107233f46078cc706cd))) (q (q (ReplayFast.packedGroup 6 0x8c41c8023082603f4052868f0bf6173428980ab006600f40628067051600d2033c023003e003406393b1013a192a01ec22902c900ce01980e90156020c15e80230822007c03380fd0152042c9ed93731a760a2c51e8125007a0a84078403381d200cc00f822900ce2972055c01f004603f4055842d010604742e8808900e24a7c09280a500c502ae0118774810719b4011c0f519fa008c11080830d5a0ecc47b830b06cd020e01185f70a86020c0db40238b6216bc055812319fa008a07ac0a50b5e16c407a81230156008e2098833004503d6317822081e328fc3be8a3881df042412c40c993060242040c01f0775010613782548073134c8bb822724850066274812705c1003603c80e5001a02240bd82ff01020064074868f029a199c01c82bd058220ec0de82b4807300340408079011203940bd8019029a199c0bc8249251607c400280b70826040406480ef1f0a018c020803881df04943788111069a1912064c8bf024a33d200cc00d01024a2c0f88005016e0c1409580ef00b20b4c89780190aba104c09683710b420322077c00d00f20c140a5400d81de0034077800500f203943fd881518920b4c176800706a62342077c00501de03a402c80f1025a00141a081f1020204e2078c0f101de0d040f880e9000a02dc07280790d2603242cf808909fe05dc00c881502ba422c07a85b481e303bc1a081f101d2001405b80e500f20b9430780f10d2603242da859f011213fc0bb8815211603d6207820c81e30af40968005068207c40808dc281df07c407785b7001209aa077c34f025a04ac0788005016e0af408083410d12120c3bd87b30b3613fc077864f125103c621d8079000a1134081805881df39647a340e581020db4945800d06da01e4002805901024a2c33e80f50ad60e64078813901dd02a607283a701510486114809e823301c406e859b0159041e1f0871081db028c09b40a98752010a045c1d11b3a099c75c40898012068a041c00903ed014600482f1028a014410980510446179403c808305ba2de408c80e9003e01ac054805d0a220632041c0510446014404180890116007c02e829700d6166c33d8e110e321ecc97780ed081e3fdc032408b80a2007c02e8297057a01e416f80a90d0e384406f87190f66041c2cf920125de019420780ec8113084c028408380a2084c03e40518112007c0908079011603a416e80e700a2020c08c8511020d022e4ff8215011502262f28107018a02249288107003e05540284089820e007c090938502310146547821500a1020e54082150105007e044801f0bc9050e0a480d2803f007c044807902a24af490d81b50362104c0ad86670afa104494f82a1016a186c0a181a882b705442a88221003d05460448150813b02740a8401f8112007c95e8151882610440168d3b00471bc4031401f803e0024044837d06ee028c208802d1a76008c0928062803f1dd4416808900f2007c0d8921b04121a5c01686f10355007e89e808906ee1dd44168079003e0f5405191c303da018c90d82090d2e1bc200fc2410486007c63540239206008a0a4c229011502260a4808902e5052605d8887163e4952044c089042a1a5458f856903862a3a044c413027a085434084110d2a2c7c2b4856b02322a1c0c685310a8a0e642248a8301123fe20a3c51101410436111810c82870a640c74001800214b209ac299049901ee14c807a81b7000406d40eb853203aa098c299043504b60008302825700040fe412780020a8a00bc299002d0496000829c816b000405a409b8002026a08cc0010629045e000894082270a6425a411185320e3a085c0010215043e14c87ce821b000413b40f580020732079c299102d03c60008a2281df00044f0404f8002013a076c00103390396000823c81bb00044eb40d780023e3206ac0011315033e0008820819700042b640c98002457a063c001137d030600089e8816300049f940ad800244a2055c2990dd102a60008992814f00044d540a18002269a04fc001136d025e00089a4812700044d64091800226c2017c299005d022e000894c810f00044be4083800225a203fc001133501f6000895080eb00044c840738002263a035c00113450196000899c80c300044d4405f800226ca02ec00113410156000895280a300044bc40438002256a01ec00112a900ce0008958805700044cf4029800226ba013d06b0ab641b200ac54f03a6009a007c3670a2a0ec41ab4009807a181c00082110052015c0078d0f002a00cc004802b07324f241ad92bd063a275c9f98161262a010c0288385012e0154a3c91350592036a02ad3f313ae0c74108810b02821b2c06d925903d626fc1559129011611b423784c280a30004108813503b204b408586cb01b5010e0008399042201541c1810b026a1b2c09680da805700f40148057001e343c0198009002a181c0318dc100561044202869b13ea0194067804312ba04643038029001e343c031802b082227d40198015007a015c004869b00ca4af46068095084d010e0b289271f0900ae0148d0f00c600cc00a8057007a00041088d3b06520cb427684a50962024c15785bb071211fc2de801704750026207848d091e018c194802b065a077c0044033802a003c68786070066000418e880f257a21c2019c02901d200540078d0f0c0e000410880332792) (ReplayFast.packedGroup 6 0x1c4018815f006203a4013841f017a01b40a3809e804f007c01892d700da027c01b8073007202f401d8027028250043bc87a90eee1c2c344803d057a0b743a180a10a7a18042ab811f00c246543e9802880c316fc1168279253a025a01ec14b006300c401e803a807302f42248031007600e401ec22900a900e601d80e9024100c6018803783f201c2018c03b004e03e40028037012a01b4043803d00620ba401c81a503e900c6018841f26e6025c00280872536018420880bd027600ec013844b28021dec3ac926d0125025601880ab083d00de01d822900e500c601e8031006e02f401d802700da025c03882f502ee4a8c14181a5013608b45cc80a080db08a401d403180760014018804b8452021a018c0bd027600ec013844b28021e0c38e804b27f608a4018404b8076009c05e82b1019500de05e85e1027600ec013844b28021e0c38e877b0f66038c3da8229019200dc018c0310586028201dc0c7000a02dc0018071007a012c01d806701d2001405b803101524f6c05e403185be00c201dc005016e00ec15e803101d500ee01e80710006001405b80bd00761d0c025c34301b900ee22480b88007001400f800300e100c604d81f4804f035434183ab018e003c04f80270126000427f8da7005203842e285e1266e110c1e482bb2635009e20780c6801f1194013800f249a01b418681f5063e0d9a013c00f0106493434986430c8247a4947887d0226136c07283b125b2450c04a88f6801f003c209840f00da009c04480bb0cea035c21e80c2804f0a0c143802123e5006601180fc801f003c00c80fd00da00ec0bd80e700610066036804b0d26003c00c863108f60624011809d0316103c94f80d1040a0cfc00281050012009a04ec02300320374114875c801f0064349800f0c6211e2007d1f3001d00ee34980e701e64ec448a401980320a1401086930c7a18243058009001e098403684e0801f0ae4926869302ae1aec007401981ce16fc2e98281003203dc01e803b06f20236281809c803319bc2ee817702fa04048f984db09ba0314140808d00320ee40384019a49a1a4c0588f8f07620062062c17701ce00d40588071018a033a080d1f30ba6175c2dc40ff818a0e8207bc081014a05dc14140f59d86099c7da40d18c6e06fa04ec0d101a5006e00d809c81e3006c08c402d803600b2000c01b0001036e00d80da81db006c0b240d38036034a00ec01b003903ae00d839e816f006c05b40dd80360e02001c01b0005036600d8124816b006c05a409b8036026a06bc01b022d035600d86cc819f006c08540cd80360432064c01b03e1031e00d81368183006c06e40bd8036032205cc01b01ad020600d80808167006c06340b18036075a038c01b00e102be00d80c0815b006c05840a980364bea052c01b0159026600d8a328123006c5bb408f80362e1a042c01b16c1017e00d805e80df006c5cb406980362db2015c01b0055019e00d8bac80b3006c5b3404f803628a2026c01b1669012600d8b6e8087006c5cf404180361bc201ec01b06ed00ee01d801b044a088c021403b8036050a01bc01b266e03542cf80ca8063006c08581d7015a1214038402f83a20ebc7db401b803600c40178009006d00e604f809100aa0364050403786f60142017c01b00f1009e0038d3f03c1006e00d8c49001200c447c800c803700342b58027170200240f9805700360d7c07581030766033c04281748037009c9458b810035009e004802703e607dc2a09319050a0aa403786c11072328a013c6611fd6196a009c1f70019001e003800920a63dac0cd90550aba004c2b580d303460014460806304fe011c01a83fd27aa1b7c8b786db0e9200d482780b320aa15747b580050fd6125c97e849f0c3a17841e885b712b9004e82990550aba3dac0cd8005118200d49ea86df22de3ccc24b81d525fa412c30e8fe70bc20d6c1858e6720a2004c06981a3004e0ec418f804f09de04c2013c6f106fe0d2c0ec8068802703fc932803100b2006c0c140078012004c00580068023062c04740078022009c0038f7106ba00d401d90730c42010424f80f70171001e01380071eee0d747399083006a18841378038800f009c00381950d76156c19a814f06ba3f040c88048800f156c1858cfd007e062c19a835d00920134339803d021e00bc01a8037015e08646128007015203fc7ba4049829e39a482e81e90ff900f667e8673006e0382013ccfd007e422c83c833506ba418c73b9087025219cc0038103006a420407f821d01c202a2008c01119fa3dec83790791cee1434845855b03d21eac188818b032a418a008c035007a004401d90751ee2419409986b280230c5c254867319fa00fc00880270ad605b41b780bd01d9009e249840f0cba0262008c673029e00d413780270092062c35986df22de33f400880a500ce2ff499b8b0d092d009e2ad80270d4239ca033c317095219cc67e8011007e03ac1b791db144a072c20785290aaa05b2024c317095210f435f804902e100f601a803f06ca029401e806706923dcc1f880e102ca1054643840b000e04a2033c26f00ce419c3508e6e80cf2c343d6403d81720dcc7b84037908a00d2009c00b20ee422467e8013006e065419a9060806f3de401a826f006e062c35986e30d8a00f48308673019a41fa01ec335211100e61fb80388067)) (q (ReplayFast.packedGroup 5 0x56436f916f000a125c30e85b6804b00ac010c02f0042054c019889d001a23a445181f3004a10f49a28f53038d00ce2c0872d0042082c182812f03e64d141df85bb0bde07fa017c0050002003c0a984b903a2009c01a8007001a09bc9ea86e30e4e228c73b91590fc246aa015c00f0bc200140a98001002a134c05f815925fa00a60a983a511f5008e08a88a51a49004690d8971005d003e0c58011001e0004149803504d202040d580cd0732370a007c153001e039c0c5807911f200f200ec02900020074345802b001e008c14a80c1019e384438c87b303c9008e01180a48057008c015803916d100ae0008029052a007434580cf1c221c6c3bf827d015900a601180e7005203a40208b6a8053039c01180290159008e024802301d2012a011c0490066010c011804d005601ac226807c809b01240198043004600741d3814100a250043c1871d005601ac000917100ea174c119802300b9010e00e800504520d1a011c023037100ce00e8049074e1a2c06d8043010600cc15e807d01be000407f818c809704bc0214049803a08a42098064805708a400ec001031a0074024800f00b200ac025804f270a00cc034404b803a03a4024401d8c3a0074020805901ce013c16b804100b201a40158001081e03c414a83cf010900760288055009a187400e84130096174c02c804304660176004818502610156015813d00aa01a42e3833900010156209861d0096013c015805907520ac41458000809704bc07380590087010c024822900d5010e06d8043005600040c683a70591010e06d818d058a04fc30083a9089228d43bc87a90b0e000201cc069045200e2020c039005208a4024403980ba00040158683052a00e403e8e110e361dfc13e4039805203a4035402980520174000859b052a2a7403f87d31fee01f2014c029045201a2014c0290c3a0ea400080391b8500a696f877b0f6613fc1d680410cfe187407880510bda17c42e385c5016602bc8b380010206052c3e991bb0d4a02c40048029034d01060208229009d01060008ae9014900f60c58050807707e49b4403985a2012201bc1d101e900c62f0808c805f0104031402980120c3c67e800706be189a013c02f1215000e0518001805208a4001841f0062034c013800f00ce039c04c82d7006e05fc207806f0072000404783270636003c2db80ed266e113c2c84039804e039c04c800f00ce369c02181c101d900de013800f00ce039c04c841f012206ec0764031844600a60148413004d00a60648029014e107c013800f00aa017c04f82250376085c383809700e604d447c402981ce009e013806d014d009e01d80050096) (q (ReplayFast.packedGroup 4 0x7cc04480030bde010c3f68040800b0224007807703ee0014031836306d2011c27a9429237610240018439023a082a002c00103e607dc002800b06be33f40138003006e1bac2ae804d01d900160fb8089001e00148dd8367184e0044015801305be16da009c001001e07cc01d804b268a007406e400580020224007807703e64ec400188a3002600440028037011603ec00a40138bde13d402983830b7a154c12080590051003e007801e8023002401e400f8012003c02d8057011200e42098411008e00b403180110036014402a80490026008c1638019002e07da007c00903ee009401a84a5062e00d42e78057011200bc07784b1094a138c000800f0b761cda012c02d1fa6003e20880310066003a00ac33300290076027855d049e0092008c0110039006e00d801c800b001408d405983f201ea02ac0d90039014605a801c809f0014974404d800a0a92025cf5300390126100801c8087229400e404183f2229a01ec00503c100e69b9801c806b07e4a18403183f202c2017c1f91e8100ae0028fc880534ab400e4025800a3d8a010c0051eed00560028eba802706c400e400f800a041c001400780620202002c00502a6004a002c00500020c3c0038cfd03a10016010800102a6005401280290aba054c000801509a6028c002800f017e) (ReplayFast.packedGroup 0 0x34001800f0002011400280090041001600380038012001467e8005007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31024 : (runProg 6 (evenMask 217) (s31024,get4 s31024 0) p31024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31024 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4026,Z7452,(R u1 Z4 1)⟩,⟨Z1168,Z5060,Z1168,Z1168⟩,⟨(R Z2212 u44 44),(R Z5850 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),Z6660,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4300,(R Z7677 u92 92),(R Z273 u38 38)⟩,⟨Z1382,Z5210,Z1382,Z1382⟩,⟨Z2454,(R Z6120 u74 74),Z2454,Z2454⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6989 u70 70) u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z690,Z4632,(R Z7816 u116 116),Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5349,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2666 36),Z6256,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3572,(R Z7121 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z960,Z4791,Z960,Z960⟩,⟨Z2009,(R Z5530 u90 90),Z2009,Z2009⟩,⟨(R u113 Z2947 113),(R Z6526 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,Z7244,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4142,(R Z7585 u116 116),(R u65 Z26 65)⟩,⟨(R u24 Z1198 24),Z5087,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨Z3194,(R (R Z6704 u116 116) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z353,Z4356,Z7705,Z353⟩,⟨(R Z1468 u31 31),(R Z5240 u106 106),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2519 49),(R Z6155 u74 74),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3319,(R Z7023 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),(R Z4672 u106 106),(R Z7850 u116 116),(R u15 Z731 15)⟩,⟨(R u36 Z1773 36),(R Z5418 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2755,Z6311,Z2755,Z2755⟩,⟨Z3632,(R (R Z7142 u74 74) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u68 Z999 68),Z4811,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2038,(R Z5579 u90 90),Z2038,Z2038⟩,⟨Z2984,(R Z6560 u116 116),Z2984,Z2984⟩,⟨Z3829,Z7272,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4192,(R Z7639 u92 92),(R u65 Z71 65)⟩,⟨(R Z1282 u90 90),Z5135,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2352,(R Z6058 u70 70),Z2352,Z2352⟩,⟨(R Z3227 u118 118),(R Z6902 u70 70),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z469,(R Z4414 u90 90),(R Z7739 u118 118),Z469⟩,⟨(R u32 Z1502 32),(R Z5296 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2539 113),(R Z6186 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3415,(R Z7049 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4712,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1892 u38 38),Z5451,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),Z6416,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R (R (R Z7170 u74 74) u116 116) u118 118),Z3686,Z3686⟩⟩,⟨⟨Z1071,Z4836,Z1071,Z1071⟩,⟨(R u102 Z2072 102),Z5649,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3019 63),(R Z6591 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3873,(R Z7334 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z194,Z4244,(R (R Z7658 u92 92) u118 118),Z194⟩,⟨Z1301,Z5190,Z1301,Z1301⟩,⟨(R u102 Z2383 102),(R (R Z6090 u70 70) u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R Z6964 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R Z7773 u116 116),(R u15 Z622 15)⟩,⟨Z1536,Z5314,Z1536,Z1536⟩,⟨(R (R Z2593 u116 116) u118 118),Z6218,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3493,(R Z7100 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z903,Z4768,Z903,Z903⟩,⟨(R (R u102 Z1971 102) u118 118),Z5496,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u24 Z2875 24),(R Z6458 u92 92),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3733,Z7223,Z3733,Z3733⟩⟩,⟨⟨(R u24 Z1091 24),(R Z4887 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2133 u106 106),Z5824,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,(R Z6622 u118 118),Z3071,Z3071⟩,⟨Z3980,(R Z7397 u118 118),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R Z7471 u116 116),(R u1 Z9 1)⟩,⟨(R Z1177 u88 88),Z5068,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2223 108),Z5855,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),(R Z6668 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4306,(R (R (R Z7685 u92 92) u116 116) u118 118),(R u15 Z309 15)⟩,⟨(R Z1393 u75 75),Z5218,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2478,(R Z6128 u74 74),Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R (R Z6998 u70 70) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z696,Z4640,(R Z7821 u118 118),Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5393,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6280,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3585,(R (R Z7126 u74 74) u118 118),Z3585,Z3585⟩⟩,⟨⟨Z969,Z4796,Z969,Z969⟩,⟨Z2016,(R Z5564 u90 90),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6536,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,Z7248,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4162 u106 106),Z7598,(R u65 Z30 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5099,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2330,Z5939,Z2330,Z2330⟩,⟨Z3200,(R Z6710 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R Z375 u4 4),(R Z4372 u90 90),(R Z7715 u116 116),(R Z375 u4 4)⟩,⟨Z1478,Z5254,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R (R Z6160 u74 74) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z7033 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4680,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1813 u100 100),(R Z5427 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u38 38),Z6335,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3641,(R Z7152 u74 74),Z3641,Z3641⟩⟩,⟨⟨Z1044,(R Z4818 u90 90),Z1044,Z1044⟩,⟨(R u36 Z2048 36),(R Z5583 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2989,Z6566,Z2989,Z2989⟩,⟨Z3847,Z7277,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4202,(R Z7643 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1287,Z5169,Z1287,Z1287⟩,⟨Z2360,(R Z6066 u70 70),Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R Z6908 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4420 u90 90),Z7750,(R Z481 u12 12)⟩,⟨Z1507,Z5301,Z1507,Z1507⟩,⟨(R u49 Z2543 49),Z6195,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R (R Z7056 u74 74) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4728,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5482,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,Z7177,Z3697,Z3697⟩⟩,⟨⟨Z1076,Z4846,Z1076,Z1076⟩,⟨Z2084,(R Z5689 u106 106),Z2084,Z2084⟩,⟨(R u63 Z3036 63),Z6599,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3877,(R (R Z7341 u92 92) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4254,(R Z7663 u92 92),(R u1 Z206 1)⟩,⟨Z1305,Z5195,Z1305,Z1305⟩,⟨Z2390,(R (R Z6095 u70 70) u118 118),Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R (R Z6973 u70 70) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4492,(R Z7780 u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5321,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6223 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7108 u74 74) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z915 u90 90),Z4772,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5504,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6482 u92 92) u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3741,(R Z7227 u92 92),Z3741,Z3741⟩⟩,⟨⟨Z1095,Z4891,Z1095,Z1095⟩,⟨Z2142,Z5828,Z2142,Z2142⟩,⟨Z3086,Z6628,Z3086,Z3086⟩,⟨Z3990,(R Z7425 u92 92),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4044,(R Z7567 u92 92),(R u1 Z18 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5072,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5859,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3162 127),(R Z6692 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4316 u90 90),Z7690,(R u79 Z334 79)⟩,⟨(R u32 Z1401 32),(R Z5222 u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u108 Z2497 108),(R Z6135 u74 74),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3292 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),(R Z4651 u106 106),Z7829,(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨(R u36 Z1726 36),(R Z5400 u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2712 49),Z6290,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3596,(R Z7130 u74 74),Z3596,Z3596⟩⟩,⟨⟨Z974,Z4800,Z974,Z974⟩,⟨Z2025,(R (R Z5569 u90 90) u106 106),Z2025,Z2025⟩,⟨Z2966,Z6543,Z2966,Z2966⟩,⟨Z3810,(R Z7254 u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4170,(R Z7615 u116 116),(R u1 Z40 1)⟩,⟨Z1248,(R (R Z5108 u90 90) u106 106),Z1248,Z1248⟩,⟨Z2342,(R Z6034 u70 70),Z2342,Z2342⟩,⟨Z3210,(R (R (R Z6889 u70 70) u74 74) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z414 1),(R Z4400 u90 90),(R Z7727 u116 116),(R u1 Z414 1)⟩,⟨Z1490,Z5288,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6166 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7037 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),Z4690,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1819 36),Z5435,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2806,Z6347,Z2806,Z2806⟩,⟨Z3661,(R Z7157 u74 74),Z3661,Z3661⟩⟩,⟨⟨Z1051,(R Z4822 u90 90),Z1051,Z1051⟩,⟨(R u102 Z2058 102),Z5628,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3002,Z6571,Z3002,Z3002⟩,⟨Z3859,Z7289,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4224,(R Z7648 u92 92),(R u65 Z127 65)⟩,⟨Z1292,(R Z5175 u106 106),Z1292,Z1292⟩,⟨(R Z2369 u38 38),(R Z6071 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),(R (R Z6915 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4442 u106 106),Z7755,(R Z485 u12 12)⟩,⟨(R u32 Z1513 32),Z5305,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2547 49),Z6200,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R (R Z7065 u74 74) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4753,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1906 102),Z5486,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R Z6442 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3708,Z7187,Z3708,Z3708⟩⟩,⟨⟨(R u24 Z1080 24),Z4879,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2107,Z5698,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z6607,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3882,Z7355,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4262,(R Z7667 u92 92),(R u65 Z237 65)⟩,⟨Z1310,Z5202,Z1310,Z1310⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6102 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z6978 u70 70) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4504,Z7786,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5326,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6231,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R (R Z7112 u74 74) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z939,Z4779,Z939,Z939⟩,⟨Z1989,Z5508,Z1989,Z1989⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6491 u92 92),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3747,(R Z7231 u92 92),Z3747,Z3747⟩⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z4898,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2146,(R Z5839 u106 106),Z2146,Z2146⟩,⟨(R Z3095 u44 44),Z6640,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z3998,(R (R Z7431 u92 92) u116 116),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R Z7574 u92 92),(R u65 Z22 65)⟩,⟨(R u24 Z1192 24),Z5076,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2300,Z5865,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6699,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4344 u106 106),Z7698,(R u79 Z343 79)⟩,⟨(R u32 Z1412 32),(R Z5231 u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2511 49),(R Z6143 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R Z7018 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4660 u106 106),(R Z7837 u116 116),(R u15 Z726 15)⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6300,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z7136 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R u24 Z981 24),Z4807,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2030,(R Z5575 u90 90),Z2030,Z2030⟩,⟨Z2977,Z6555,Z2977,Z2977⟩,⟨Z3816,(R Z7262 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4184,(R Z7633 u92 92),(R u1 Z44 1)⟩,⟨Z1273,Z5119,Z1273,Z1273⟩,⟨Z2347,(R Z6050 u70 70),Z2347,Z2347⟩,⟨Z3219,(R (R Z6895 u70 70) u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z449 65),(R Z4410 u90 90),(R Z7731 u116 116),(R u65 Z449 65)⟩,⟨Z1497,(R Z5292 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6172,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R Z7043 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4700,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z5442,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u63 Z2823 63),Z6408,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3670,(R Z7162 u74 74),Z3670,Z3670⟩⟩,⟨⟨Z1058,(R Z4831 u106 106),Z1058,Z1058⟩,⟨Z2065,(R Z5636 u106 106),Z2065,Z2065⟩,⟨(R (R Z3015 u90 90) u106 106),Z6580,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3863,(R Z7329 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4232,(R Z7653 u92 92),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1297,Z5184,Z1297,Z1297⟩,⟨(R u102 Z2376 102),(R Z6080 u70 70),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3244 63),(R Z6935 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4456,Z7765,(R u15 Z530 15)⟩,⟨Z1519,Z5310,Z1519,Z1519⟩,⟨(R u49 Z2551 49),Z6207,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R (R Z7095 u74 74) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z887,Z4764,Z887,Z887⟩,⟨(R u102 Z1951 102),(R Z5491 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2866 24),Z6447,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3719,Z7216,Z3719,Z3719⟩⟩,⟨⟨(R u24 Z1087 24),(R Z4883 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2125,(R Z5820 u106 106),Z2125,Z2125⟩,⟨(R u127 Z3061 127),Z6616,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3886,(R Z7367 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z261,Z4292,(R Z7672 u92 92),Z261⟩,⟨Z1345,Z5206,Z1345,Z1345⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6108 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6982 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R Z4622 u106 106),(R Z7796 u118 118),Z671⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5337 u90 90),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u36 Z2655 36),(R Z6246 u92 92),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3553,(R (R Z7117 u74 74) u92 92),Z3553,Z3553⟩⟩,⟨⟨Z949,Z4783,Z949,Z949⟩,⟨Z2002,(R Z5519 u90 90),Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z6503,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,(R (R Z7236 u92 92) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z2156,(R Z5846 u106 106),Z2156,Z2156⟩,⟨(R u108 Z3109 108),(R Z6647 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩,⟨Z4018,Z7443,Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4028,Z7454,(R u1 Z5 1)⟩,⟨Z1171,Z5061,Z1171,Z1171⟩,⟨(R Z2214 u44 44),(R Z5851 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3136 63),(R Z6663 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z300,Z4301,(R (R Z7682 u92 92) u116 116),Z300⟩,⟨(R (R Z1388 u75 75) u92 92),Z5214,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2475 u44 44),(R (R Z6122 u74 74) u92 92),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3269 63),(R (R Z6990 u70 70) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,Z4634,(R Z7817 u118 118),Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5350,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2667 36),Z6260,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3574,(R Z7122 u74 74),Z3574,Z3574⟩⟩,⟨⟨Z964,(R Z4792 u106 106),Z964,Z964⟩,⟨Z2010,(R Z5531 u90 90),Z2010,Z2010⟩,⟨(R u113 Z2952 113),(R Z6527 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,(R Z7245 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4144,Z7587,(R u65 Z27 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5088 u90 90),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2327,(R Z5883 u74 74),Z2327,Z2327⟩,⟨Z3195,(R Z6706 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z356 24),Z4360,(R Z7709 u116 116),(R u24 Z356 24)⟩,⟨(R Z1469 u31 31),Z5243,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2524 49),(R Z6156 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7026 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),Z4674,(R Z7851 u118 118),(R u15 Z734 15)⟩,⟨Z1791,(R Z5423 u90 90),Z1791,Z1791⟩,⟨Z2768,Z6312,Z2768,Z2768⟩,⟨Z3635,(R Z7144 u74 74),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4812,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2039,(R Z5580 u90 90),Z2039,Z2039⟩,⟨Z2986,(R Z6562 u118 118),Z2986,Z2986⟩,⟨Z3830,Z7274,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,Z4194,(R (R Z7640 u92 92) u116 116),Z88⟩,⟨(R Z1283 u90 90),Z5137,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,(R Z6062 u70 70),Z2354,Z2354⟩,⟨(R Z3228 u118 118),(R (R Z6905 u70 70) u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z477,(R Z4415 u90 90),Z7740,Z477⟩,⟨(R u32 Z1503 32),(R Z5297 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2540 113),(R Z6188 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R Z7050 u74 74) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4716,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z5452,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),Z6418,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R (R Z7171 u74 74) u116 116),Z3688,Z3688⟩⟩,⟨⟨Z1072,Z4837,Z1072,Z1072⟩,⟨Z2076,Z5650,Z2076,Z2076⟩,⟨(R u63 Z3023 63),(R Z6592 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3874,(R Z7336 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4245,(R Z7659 u92 92),(R u1 Z195 1)⟩,⟨Z1302,Z5191,Z1302,Z1302⟩,⟨Z2384,(R (R Z6091 u70 70) u116 116),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z6970 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4486 u106 106),Z7776,(R u15 Z634 15)⟩,⟨Z1546,Z5315,Z1546,Z1546⟩,⟨Z2594,Z6219,Z2594,Z2594⟩,⟨Z3495,(R (R Z7104 u74 74) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z911 u90 90),Z4769,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5497,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u24 Z2878 24),(R Z6460 u92 92),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3735,(R Z7224 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u24 Z1092 24),(R Z4888 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2134 u106 106),Z5825,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,(R Z6623 u118 118),Z3073,Z3073⟩,⟨Z3984,Z7422,Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4036,(R (R Z7486 u116 116) u118 118),(R u1 Z12 1)⟩,⟨(R Z1179 u88 88),Z5069,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2241 u75 75),Z5856,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u127 Z3152 127),Z6671,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4308,(R (R Z7686 u92 92) u116 116),(R u15 Z320 15)⟩,⟨(R u32 Z1395 32),Z5219,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2479 u44 44),(R Z6130 u74 74),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6999 u70 70) u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z697,Z4644,Z7822,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5394,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6282 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,(R Z7127 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z970,Z4797,Z970,Z970⟩,⟨Z2019,(R Z5565 u90 90),Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z6538,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3774,Z7250,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4164 u106 106),Z7604,(R u65 Z31 65)⟩,⟨(R u24 Z1205 24),Z5100,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2331,(R (R Z6030 u70 70) u74 74),Z2331,Z2331⟩,⟨Z3201,(R Z6711 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u68 Z386 68),(R Z4376 u90 90),(R Z7716 u118 118),(R u68 Z386 68)⟩,⟨Z1479,Z5255,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R (R Z6162 u74 74) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4682,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z5428 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u38 38),Z6336,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3642,(R Z7154 u74 74),Z3642,Z3642⟩⟩,⟨⟨Z1045,(R (R Z4819 u90 90) u106 106),Z1045,Z1045⟩,⟨(R u36 Z2049 36),(R Z5584 u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2990,Z6567,Z2990,Z2990⟩,⟨Z3848,Z7279,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4204,(R Z7644 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1289,(R Z5172 u106 106),Z1289,Z1289⟩,⟨Z2361,(R Z6067 u70 70),Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R Z6910 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4422,(R Z7751 u116 116),(R Z482 u12 12)⟩,⟨Z1510,Z5302,Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6196,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z7057 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4732,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),Z5483,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),(R Z6438 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,Z7178,Z3701,Z3701⟩⟩,⟨⟨(R u24 Z1077 24),Z4847,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2089,(R Z5690 u106 106),Z2089,Z2089⟩,⟨(R u63 Z3037 63),Z6600,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3879,(R Z7342 u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4256,(R (R Z7664 u92 92) u116 116),(R u1 Z213 1)⟩,⟨Z1306,Z5196,Z1306,Z1306⟩,⟨(R u102 Z2394 102),(R Z6098 u70 70),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),(R (R Z6974 u70 70) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4494,Z7781,(R u79 Z648 79)⟩,⟨(R Z1550 u96 96),Z5323,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2610 49),(R Z6226 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R (R Z7109 u74 74) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z917,Z4776,Z917,Z917⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z6483 u92 92) u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3742,(R Z7228 u92 92),Z3742,Z3742⟩⟩,⟨⟨Z1096,Z4893,Z1096,Z1096⟩,⟨Z2143,Z5832,Z2143,Z2143⟩,⟨Z3089,Z6631,Z3089,Z3089⟩,⟨Z3992,(R Z7426 u92 92),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R Z7568 u92 92),(R u65 Z19 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5073,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5860,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3163 127),(R Z6694 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4320,(R Z7694 u116 116),(R u79 Z335 79)⟩,⟨(R u32 Z1405 32),(R Z5227 u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2504 u80 80),(R Z6136 u74 74),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3293 127),(R Z7008 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4652 u106 106),(R (R Z7830 u116 116) u118 118),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1737 u38 38),(R Z5401 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),Z6291,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7131 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u24 Z975 24),Z4801,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2027,(R (R Z5571 u90 90) u106 106),Z2027,Z2027⟩,⟨Z2969,Z6546,Z2969,Z2969⟩,⟨Z3811,(R Z7255 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4172,Z7617,(R u1 Z41 1)⟩,⟨Z1256,(R Z5112 u90 90),Z1256,Z1256⟩,⟨Z2343,(R Z6036 u70 70),Z2343,Z2343⟩,⟨Z3213,(R (R Z6890 u70 70) u74 74),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),(R Z4404 u90 90),(R Z7728 u118 118),(R u1 Z415 1)⟩,⟨Z1491,Z5289,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z6167 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z7040 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),Z4692,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1821 36),Z5439,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),Z6348,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,(R Z7159 u74 74),Z3665,Z3665⟩⟩,⟨⟨Z1052,(R Z4823 u90 90),Z1052,Z1052⟩,⟨(R u102 Z2059 102),(R Z5633 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3012 u106 106),Z6572,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3860,(R (R Z7290 u116 116) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4226 u106 106),(R (R Z7649 u92 92) u116 116),(R u65 Z130 65)⟩,⟨Z1294,(R Z5177 u106 106),Z1294,Z1294⟩,⟨(R Z2370 u38 38),(R Z6075 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3239 63),(R Z6916 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4444 u106 106),(R Z7756 u116 116),(R u15 Z524 15)⟩,⟨(R u32 Z1514 32),Z5307,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2548 49),Z6202,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R Z7067 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z864,(R Z4754 u90 90),Z864,Z864⟩,⟨(R u102 Z1907 102),Z5487,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2855,(R Z6443 u118 118),Z2855,Z2855⟩,⟨Z3710,(R Z7190 u92 92),Z3710,Z3710⟩⟩,⟨⟨Z1082,Z4880,Z1082,Z1082⟩,⟨Z2108,(R Z5817 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z6608,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3883,Z7356,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4268,(R Z7669 u92 92),(R u65 Z238 65)⟩,⟨Z1341,Z5203,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6103 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R (R Z6979 u70 70) u92 92) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4508,(R Z7791 u116 116),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5327 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6232,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R (R Z7114 u74 74) u92 92),Z3540,Z3540⟩⟩,⟨⟨Z940,Z4780,Z940,Z940⟩,⟨Z1993,(R (R Z5514 u90 90) u106 106),Z1993,Z1993⟩,⟨Z2912,(R Z6492 u92 92),Z2912,Z2912⟩,⟨Z3749,(R Z7232 u92 92),Z3749,Z3749⟩⟩,⟨⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z4899,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2153,(R Z5840 u106 106),Z2153,Z2153⟩,⟨(R Z3096 u44 44),(R Z6643 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z4000,(R (R Z7432 u92 92) u118 118),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4136 u90 90),(R (R Z7575 u92 92) u116 116),(R u65 Z23 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5084,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2303,Z5866,Z2303,Z2303⟩,⟨Z3175,Z6700,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),Z4348,(R Z7702 u116 116),(R u79 Z344 79)⟩,⟨(R Z1418 u12 12),(R Z5232 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2514 49),(R Z6144 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u96 96),(R (R Z7019 u70 70) u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4661 u106 106),Z7839,(R u15 Z727 15)⟩,⟨(R u36 Z1770 36),Z5415,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),(R Z6302 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7138 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R u24 Z983 24),Z4808,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u36 Z2035 36),(R Z5576 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2978,Z6556,Z2978,Z2978⟩,⟨Z3817,(R Z7263 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4186,(R Z7634 u92 92),(R u1 Z45 1)⟩,⟨Z1274,(R Z5120 u106 106),Z1274,Z1274⟩,⟨Z2348,(R Z6052 u70 70),Z2348,Z2348⟩,⟨Z3222,(R (R Z6897 u70 70) u74 74),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z450 65),(R Z4411 u90 90),(R Z7732 u118 118),(R u65 Z450 65)⟩,⟨Z1499,(R Z5293 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6174,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R Z7044 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),Z4704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),Z5446,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R u63 Z2824 63),Z6410,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3680,(R (R Z7167 u74 74) u116 116),Z3680,Z3680⟩⟩,⟨⟨Z1063,Z4832,Z1063,Z1063⟩,⟨Z2066,Z5639,Z2066,Z2066⟩,⟨(R (R Z3016 u90 90) u106 106),Z6587,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3864,Z7331,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4236,(R Z7654 u92 92),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1298,Z5186,Z1298,Z1298⟩,⟨Z2377,(R Z6086 u70 70),Z2377,Z2377⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6943 u70 70) u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R (R Z7766 u116 116) u118 118),(R u15 Z531 15)⟩,⟨Z1520,Z5311,Z1520,Z1520⟩,⟨(R u113 Z2575 113),Z6210,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z7096 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z888,Z4765,Z888,Z888⟩,⟨(R u102 Z1952 102),(R Z5492 u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2871,(R Z6452 u92 92),Z2871,Z2871⟩,⟨Z3721,Z7217,Z3721,Z3721⟩⟩,⟨⟨(R u24 Z1088 24),(R Z4884 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2128,(R Z5821 u106 106),Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R Z6618 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3946 u106 106),(R Z7380 u116 116),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4294,(R Z7674 u92 92),(R Z270 u38 38)⟩,⟨(R Z1362 u31 31),Z5207,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6112 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6983 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z682,(R Z4624 u106 106),(R Z7800 u116 116),Z682⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5338 u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u36 Z2657 36),(R Z6248 u92 92),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3555,(R Z7118 u74 74),Z3555,Z3555⟩⟩,⟨⟨Z950,Z4784,Z950,Z950⟩,⟨Z2004,(R Z5520 u90 90),Z2004,Z2004⟩,⟨(R u113 Z2940 113),Z6519,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,(R Z7237 u92 92),Z3760,Z3760⟩⟩,⟨⟨(R u24 Z1130 24),Z4903,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2159 u44 44),(R Z5847 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6651,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨Z4020,Z7445,Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R Z7459 u118 118),(R u1 Z6 1)⟩,⟨Z1174,(R Z5066 u106 106),Z1174,Z1174⟩,⟨(R u108 Z2217 108),Z5853,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3139 63),(R Z6664 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4303,(R (R Z7683 u92 92) u118 118),(R u15 Z305 15)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5215 u106 106),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2476 u44 44),(R (R Z6124 u74 74) u92 92),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3270 63),(R Z6991 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,Z4636,Z7819,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5360,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,Z6272,Z2669,Z2669⟩,⟨Z3575,(R Z7124 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z966,Z4793,Z966,Z966⟩,⟨Z2013,(R Z5562 u90 90),Z2013,Z2013⟩,⟨(R u113 Z2953 113),Z6532,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R Z7246 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4158,Z7590,(R u65 Z28 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5089,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2328,Z5915,Z2328,Z2328⟩,⟨Z3197,(R Z6707 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u24 Z367 24),Z4364,Z7711,(R u24 Z367 24)⟩,⟨(R Z1470 u31 31),Z5244,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z6158 u74 74) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R (R Z7031 u70 70) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4676,(R (R Z7852 u116 116) u118 118),(R u15 Z735 15)⟩,⟨Z1808,(R (R Z5424 u90 90) u106 106),Z1808,Z1808⟩,⟨(R Z2774 u38 38),Z6314,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3637,(R Z7146 u74 74),Z3637,Z3637⟩⟩,⟨⟨Z1023,(R Z4813 u90 90),Z1023,Z1023⟩,⟨Z2040,(R Z5581 u90 90),Z2040,Z2040⟩,⟨Z2987,(R Z6563 u118 118),Z2987,Z2987⟩,⟨Z3831,(R Z7275 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4196,(R (R Z7641 u92 92) u118 118),(R u1 Z104 1)⟩,⟨(R Z1285 u90 90),Z5166,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,(R Z6063 u70 70),Z2355,Z2355⟩,⟨(R Z3229 u118 118),(R Z6906 u70 70),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z478,(R Z4416 u90 90),Z7747,Z478⟩,⟨(R u32 Z1504 32),Z5299,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2541,Z6192,Z2541,Z2541⟩,⟨Z3418,(R (R Z7051 u74 74) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5453,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),Z6422,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3692,(R (R Z7172 u74 74) u118 118),Z3692,Z3692⟩⟩,⟨⟨Z1074,Z4843,Z1074,Z1074⟩,⟨(R Z2081 u100 100),Z5682,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3024 63),(R Z6594 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3875,(R Z7337 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4246,(R Z7660 u92 92),(R u1 Z200 1)⟩,⟨Z1303,Z5193,Z1303,Z1303⟩,⟨(R u102 Z2388 102),(R (R Z6092 u70 70) u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3252 127),(R (R Z6971 u70 70) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4488 u106 106),Z7778,(R u79 Z645 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5319,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2595 49),Z6220,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,(R (R Z7105 u74 74) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z913,(R Z4770 u90 90),Z913,Z913⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5498,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨Z2880,(R Z6468 u92 92),Z2880,Z2880⟩,⟨Z3737,(R Z7225 u118 118),Z3737,Z3737⟩⟩,⟨⟨Z1093,Z4889,Z1093,Z1093⟩,⟨Z2135,Z5826,Z2135,Z2135⟩,⟨Z3080,Z6626,Z3080,Z3080⟩,⟨Z3986,(R Z7423 u92 92),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4038,(R Z7487 u116 116),(R u1 Z14 1)⟩,⟨(R Z1180 u88 88),Z5070,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2274 108),Z5857,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4310,(R (R Z7687 u92 92) u118 118),(R u79 Z328 79)⟩,⟨Z1398,Z5220,Z1398,Z1398⟩,⟨(R u108 Z2491 108),(R Z6131 u74 74),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7000 u70 70),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z707,Z4648,(R Z7827 u116 116),Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5396,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6284 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R Z7128 u74 74),Z3591,Z3591⟩⟩,⟨⟨(R u24 Z971 24),Z4798,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2022,(R (R Z5567 u90 90) u106 106),Z2022,Z2022⟩,⟨Z2961,Z6539,Z2961,Z2961⟩,⟨Z3794,Z7251,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4166,Z7611,(R u65 Z32 65)⟩,⟨Z1235,Z5101,Z1235,Z1235⟩,⟨Z2338,(R (R Z6031 u70 70) u74 74),Z2338,Z2338⟩,⟨Z3203,(R Z6712 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z4396 u90 90) u106 106),(R Z7720 u116 116),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1481,Z5256,Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R (R Z6163 u74 74) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z7035 u70 70) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4684,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5429 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),(R Z6338 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3656,(R (R Z7155 u74 74) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z1046,(R Z4820 u90 90),Z1046,Z1046⟩,⟨Z2050,(R Z5585 u90 90),Z2050,Z2050⟩,⟨Z2991,Z6568,Z2991,Z2991⟩,⟨Z3854,(R Z7280 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4208,(R Z7645 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1290,(R Z5173 u106 106),Z1290,Z1290⟩,⟨Z2364,(R Z6068 u70 70),Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z6913 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4438,(R Z7752 u118 118),(R Z483 u12 12)⟩,⟨(R u32 Z1511 32),Z5303,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2545 49),Z6198,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R Z7058 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4751,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z5484,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),(R Z6439 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,Z7181,Z3703,Z3703⟩⟩,⟨⟨(R u24 Z1078 24),Z4848,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2104,(R Z5692 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z6602,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3880,(R Z7350 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4258 u90 90),(R (R Z7665 u92 92) u118 118),(R u65 Z232 65)⟩,⟨Z1307,Z5200,Z1307,Z1307⟩,⟨(R Z2397 u106 106),(R Z6099 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),(R (R Z6975 u70 70) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4500,Z7783,(R u79 Z656 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5324,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6227 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R Z7110 u74 74) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z922,(R Z4777 u106 106),Z922,Z922⟩,⟨Z1978,Z5506,Z1978,Z1978⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6486 u92 92) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3745,(R Z7229 u92 92),Z3745,Z3745⟩⟩,⟨⟨Z1107,Z4894,Z1107,Z1107⟩,⟨Z2144,Z5834,Z2144,Z2144⟩,⟨(R Z3092 u44 44),Z6632,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z3994 u90 90),(R Z7427 u92 92),(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4048,(R Z7570 u92 92),(R u65 Z20 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5074 u90 90),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5863,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u127 Z3164 127),(R Z6695 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4324,(R Z7695 u118 118),(R u79 Z340 79)⟩,⟨(R u32 Z1407 32),(R (R Z5228 u90 90) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2509 49),(R Z6139 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z7009 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4656 u106 106),(R Z7831 u116 116),(R (R Z721 u70 70) u80 80)⟩,⟨(R u102 Z1757 102),(R Z5402 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2738 113),Z6292,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z7133 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R u24 Z977 24),Z4805,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2028,(R Z5573 u90 90),Z2028,Z2028⟩,⟨Z2971,Z6547,Z2971,Z2971⟩,⟨Z3813,Z7256,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R Z7631 u116 116),(R u1 Z42 1)⟩,⟨Z1259,(R Z5113 u90 90),Z1259,Z1259⟩,⟨Z2344,(R Z6040 u70 70),Z2344,Z2344⟩,⟨Z3215,(R (R Z6891 u70 70) u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z423 1),(R Z4408 u90 90),Z7729,(R u1 Z423 1)⟩,⟨Z1495,Z5290,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R Z6168 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,(R (R Z7041 u74 74) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z4694,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R u36 Z1824 36),Z5440,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2815 63),(R Z6402 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3666,(R (R Z7160 u74 74) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z1053,(R Z4824 u90 90),Z1053,Z1053⟩,⟨(R u102 Z2060 102),(R Z5634 u106 106),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3013 u90 90),Z6575,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3861,(R Z7291 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R Z4227 u106 106),(R (R Z7650 u92 92) u118 118),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1295,Z5179,Z1295,Z1295⟩,⟨(R Z2372 u38 38),(R Z6078 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3241 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4450,Z7758,(R u15 Z525 15)⟩,⟨(R u32 Z1515 32),Z5308,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2549 49),Z6203,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R Z7071 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z885,Z4755,Z885,Z885⟩,⟨Z1911,(R Z5488 u106 106),Z1911,Z1911⟩,⟨Z2859,(R Z6444 u118 118),Z2859,Z2859⟩,⟨Z3716,(R Z7200 u118 118),Z3716,Z3716⟩⟩,⟨⟨Z1083,Z4881,Z1083,Z1083⟩,⟨Z2109,(R Z5818 u106 106),Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z6614,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3884,(R Z7359 u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4286 u106 106),(R (R Z7670 u92 92) u116 116),(R u65 Z239 65)⟩,⟨Z1343,Z5204,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6104 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R (R Z6980 u70 70) u92 92) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4510,Z7793,(R u79 Z660 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5328 u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2636 113),Z6242,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R (R (R Z7115 u74 74) u92 92) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z941,Z4781,Z941,Z941⟩,⟨Z1999,(R Z5515 u90 90),Z1999,Z1999⟩,⟨(R u49 Z2920 49),Z6494,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,(R Z7234 u92 92),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z4900,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2154,(R Z5843 u106 106),Z2154,Z2154⟩,⟨(R Z3097 u44 44),(R Z6644 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z4002,(R Z7433 u92 92),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R (R Z7576 u92 92) u118 118),(R u65 Z24 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5085,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2318,Z5867,Z2318,Z2318⟩,⟨Z3177,(R (R Z6702 u116 116) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),Z4353,(R Z7703 u118 118),(R u79 Z346 79)⟩,⟨Z1447,(R Z5233 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6147 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z7020 u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R Z4664 u106 106),(R Z7841 u116 116),(R u15 Z728 15)⟩,⟨(R u36 Z1771 36),Z5416,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2745 113),(R Z6304 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7139 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z985,Z4809,Z985,Z985⟩,⟨(R u36 Z2036 36),(R Z5577 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2979,(R Z6558 u116 116),Z2979,Z2979⟩,⟨Z3821,Z7264,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4188,(R Z7635 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1277,Z5121,Z1277,Z1277⟩,⟨Z2349,(R (R Z6054 u70 70) u92 92),Z2349,Z2349⟩,⟨(R Z3224 u118 118),(R (R (R Z6899 u70 70) u74 74) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4412 u90 90),Z7735,(R u65 Z452 65)⟩,⟨Z1500,(R Z5294 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6176,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7046 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4708,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1871,Z5448,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6412,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3683,(R (R Z7168 u74 74) u118 118),Z3683,Z3683⟩⟩,⟨⟨Z1064,Z4834,Z1064,Z1064⟩,⟨(R u102 Z2070 102),Z5640,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6588,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3866,(R Z7332 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4240,(R Z7656 u92 92),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1299,Z5187,Z1299,Z1299⟩,⟨Z2378,(R Z6087 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4468,(R Z7767 u116 116),Z618⟩,⟨Z1534,Z5312,Z1534,Z1534⟩,⟨(R u113 Z2576 113),Z6211,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,(R Z7097 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z889,Z4766,Z889,Z889⟩,⟨(R u102 Z1955 102),(R Z5493 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2872 24),(R Z6455 u92 92),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3722,Z7218,Z3722,Z3722⟩⟩,⟨⟨(R u24 Z1089 24),(R Z4885 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2130 u106 106),(R Z5822 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6619 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3966,Z7387,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4296,(R (R Z7675 u92 92) u116 116),(R Z271 u38 38)⟩,⟨(R Z1364 u31 31),(R Z5208 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6118 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6985 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,Z4628,Z7802,Z688⟩,⟨Z1659,(R Z5339 u90 90),Z1659,Z1659⟩,⟨(R u36 Z2661 36),Z6254,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3561,(R Z7119 u74 74),Z3561,Z3561⟩⟩,⟨⟨Z951,(R Z4785 u90 90),Z951,Z951⟩,⟨Z2006,(R (R Z5525 u90 90) u106 106),Z2006,Z2006⟩,⟨(R u113 Z2943 113),(R Z6522 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,Z7239,Z3761,Z3761⟩⟩,⟨⟨(R Z1155 u31 31),Z5057,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2189,(R Z5848 u106 106),Z2189,Z2189⟩,⟨Z3124,Z6652,Z3124,Z3124⟩,⟨(R Z4022 u106 106),Z7446,(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4032,Z7460,(R u1 Z8 1)⟩,⟨(R Z1176 u88 88),Z5067,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2218 108),Z5854,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),(R Z6667 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4304,(R Z7684 u92 92),(R u15 Z308 15)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5216,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2477 u44 44),(R Z6127 u74 74),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6994 u70 70),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z695,Z4638,(R Z7820 u116 116),Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5362,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6279,Z2700,Z2700⟩,⟨Z3579,(R (R Z7125 u74 74) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z967,Z4795,Z967,Z967⟩,⟨Z2015,(R Z5563 u90 90),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6535,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3769,Z7247,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4160,Z7596,(R u65 Z29 65)⟩,⟨(R u24 Z1201 24),Z5098,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2329,Z5931,Z2329,Z2329⟩,⟨Z3198,(R Z6708 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u24 Z369 24),Z4368,Z7712,(R u24 Z369 24)⟩,⟨(R Z1471 u31 31),Z5245,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),(R (R Z6159 u74 74) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R (R Z7032 u70 70) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z737 15),Z4678,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R Z5425 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2775,Z6322,Z2775,Z2775⟩,⟨Z3639,(R Z7151 u74 74),Z3639,Z3639⟩⟩,⟨⟨Z1037,(R Z4814 u90 90),Z1037,Z1037⟩,⟨(R u36 Z2047 36),(R Z5582 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2988,(R Z6564 u118 118),Z2988,Z2988⟩,⟨Z3842,(R Z7276 u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4200 u90 90),(R Z7642 u92 92),(R Z113 u4 4)⟩,⟨(R Z1286 u90 90),Z5168,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,(R Z6064 u70 70),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z6907 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4418 u90 90),Z7748,(R Z480 u12 12)⟩,⟨Z1506,Z5300,Z1506,Z1506⟩,⟨(R u49 Z2542 49),Z6194,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7052 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4724,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5481 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),Z6435,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3694,(R Z7176 u92 92),Z3694,Z3694⟩⟩,⟨⟨Z1075,Z4845,Z1075,Z1075⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6595 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3876,(R (R Z7340 u92 92) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4247,(R Z7661 u92 92),(R u1 Z201 1)⟩,⟨Z1304,(R Z5194 u90 90),Z1304,Z1304⟩,⟨(R u102 Z2389 102),(R (R Z6094 u70 70) u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3253 127),(R (R Z6972 u70 70) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4490,(R Z7779 u116 116),(R u79 Z646 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5320 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6222 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z7107 u74 74) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z914 u90 90),Z4771,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5503,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6472 u92 92),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3739,Z7226,Z3739,Z3739⟩⟩,⟨⟨Z1094,Z4890,Z1094,Z1094⟩,⟨Z2141,Z5827,Z2141,Z2141⟩,⟨Z3082,Z6627,Z3082,Z3082⟩,⟨Z3988,(R Z7424 u92 92),Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4040,(R Z7488 u118 118),(R u1 Z15 1)⟩,⟨Z1181,Z5071,Z1181,Z1181⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5858,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3154 127),(R Z6691 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4312,Z7688,(R u79 Z331 79)⟩,⟨(R u32 Z1399 32),Z5221,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u108 Z2492 108),(R Z6132 u74 74),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3291 127),(R Z7002 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R Z4650 u106 106),(R Z7828 u118 118),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨Z1712,(R Z5399 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6286 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R Z7129 u74 74),Z3595,Z3595⟩⟩,⟨⟨Z972,(R Z4799 u90 90),Z972,Z972⟩,⟨Z2024,(R (R Z5568 u90 90) u106 106),Z2024,Z2024⟩,⟨Z2965,Z6540,Z2965,Z2965⟩,⟨Z3799,Z7253,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4168,Z7614,(R u65 Z34 65)⟩,⟨Z1236,(R Z5103 u90 90),Z1236,Z1236⟩,⟨Z2341,(R (R Z6032 u70 70) u74 74),Z2341,Z2341⟩,⟨Z3209,(R (R Z6884 u70 70) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z406,(R Z4398 u90 90),Z7722,Z406⟩,⟨Z1482,(R Z5285 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R (R Z6164 u74 74) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3345,(R (R Z7036 u70 70) u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z750 79),Z4688,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5430 u90 90),Z1817,Z1817⟩,⟨(R Z2779 u38 38),(R Z6342 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3658,(R (R Z7156 u74 74) u118 118),Z3658,Z3658⟩⟩,⟨⟨Z1048,(R Z4821 u90 90),Z1048,Z1048⟩,⟨(R Z2054 u38 38),(R Z5586 u90 90),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2992,Z6570,Z2992,Z2992⟩,⟨Z3858,Z7282,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4222,(R Z7646 u92 92),(R u65 Z126 65)⟩,⟨Z1291,(R Z5174 u106 106),Z1291,Z1291⟩,⟨Z2367,(R Z6070 u70 70),Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R Z6914 u70 70) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z484,Z4440,Z7753,Z484⟩,⟨(R u32 Z1512 32),Z5304,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2546 49),Z6199,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7062 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4752,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5485,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),(R Z6440 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,(R Z7185 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u24 Z1079 24),(R Z4876 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2105,Z5694,Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z6603,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3881,(R Z7351 u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4260 u90 90),(R Z7666 u92 92),(R u65 Z233 65)⟩,⟨Z1308,(R Z5201 u106 106),Z1308,Z1308⟩,⟨Z2401,(R Z6100 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R (R Z6976 u70 70) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R Z7784 u116 116),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5325,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6228 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R (R Z7111 u74 74) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z934,Z4778,Z934,Z934⟩,⟨Z1980,Z5507,Z1980,Z1980⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6488 u92 92) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3746,(R Z7230 u92 92),Z3746,Z3746⟩⟩,⟨⟨(R (R Z1123 u70 70) u88 88),Z4897,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2145,(R Z5838 u106 106),Z2145,Z2145⟩,⟨(R Z3094 u44 44),Z6639,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z3996 u90 90),(R Z7428 u92 92),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R Z7571 u92 92),(R u65 Z21 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5075,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2295,Z5864,Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6696 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4340,Z7696,(R u79 Z341 79)⟩,⟨Z1409,(R Z5229 u90 90),Z1409,Z1409⟩,⟨(R u49 Z2510 49),(R Z6140 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),(R Z7016 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),(R Z4658 u106 106),(R Z7832 u118 118),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5405,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2739 113),Z6298,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R (R Z7134 u74 74) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z979,(R Z4806 u106 106),Z979,Z979⟩,⟨Z2029,(R Z5574 u90 90),Z2029,Z2029⟩,⟨Z2976,Z6548,Z2976,Z2976⟩,⟨Z3814,Z7258,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4180,(R Z7632 u118 118),(R u1 Z43 1)⟩,⟨Z1260,(R Z5114 u90 90),Z1260,Z1260⟩,⟨Z2345,(R Z6042 u70 70),Z2345,Z2345⟩,⟨Z3216,(R (R Z6894 u70 70) u74 74),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),(R Z4409 u90 90),(R (R Z7730 u116 116) u118 118),(R u1 Z426 1)⟩,⟨Z1496,Z5291,Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6170,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z7042 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),Z4696,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1830 36),Z5441,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2820 63),(R Z6404 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3668,(R (R Z7161 u74 74) u118 118),Z3668,Z3668⟩⟩,⟨⟨Z1057,(R Z4825 u90 90),Z1057,Z1057⟩,⟨Z2064,(R Z5635 u106 106),Z2064,Z2064⟩,⟨(R (R Z3014 u90 90) u106 106),Z6576,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3862,(R Z7292 u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4228 u106 106),(R Z7651 u92 92),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1296,Z5183,Z1296,Z1296⟩,⟨(R Z2374 u38 38),(R Z6079 u70 70),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3242 63),(R (R Z6934 u70 70) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4452,(R Z7763 u116 116),(R u15 Z529 15)⟩,⟨(R u32 Z1516 32),Z5309,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2550 49),Z6206,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R Z7081 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z886,(R Z4761 u106 106),Z886,Z886⟩,⟨Z1923,(R Z5490 u106 106),Z1923,Z1923⟩,⟨(R u24 Z2863 24),Z6446,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3718,(R Z7215 u92 92),Z3718,Z3718⟩⟩,⟨⟨Z1086,Z4882,Z1086,Z1086⟩,⟨Z2122,(R Z5819 u106 106),Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z6615,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3885,Z7361,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z258,(R Z4288 u106 106),(R (R Z7671 u92 92) u118 118),Z258⟩,⟨Z1344,Z5205,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6106 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z6981 u70 70) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,Z4512,(R Z7795 u116 116),Z669⟩,⟨(R u32 (R u24 Z1623 24) 32),(R (R Z5333 u90 90) u106 106),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R Z2645 u116 116),Z6244,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3551,(R (R (R Z7116 u74 74) u92 92) u118 118),Z3551,Z3551⟩⟩,⟨⟨Z948,Z4782,Z948,Z948⟩,⟨Z2001,(R Z5518 u90 90),Z2001,Z2001⟩,⟨(R u49 Z2921 49),Z6495,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3758,(R (R Z7235 u92 92) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z4901,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2155,(R Z5844 u106 106),Z2155,Z2155⟩,⟨(R u108 Z3100 108),(R Z6646 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩,⟨Z4004,(R Z7442 u118 118),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R Z7577 u92 92),(R u65 Z25 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5086,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2319,Z5870,Z2319,Z2319⟩,⟨Z3185,(R (R Z6703 u116 116) u118 118),Z3185,Z3185⟩⟩,⟨⟨Z349,Z4355,Z7704,Z349⟩,⟨Z1453,(R Z5234 u90 90),Z1453,Z1453⟩,⟨(R u49 Z2518 49),(R Z6148 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7021 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R Z4668 u106 106),(R Z7842 u118 118),(R u15 Z730 15)⟩,⟨(R u36 Z1772 36),Z5417,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2750 u118 118),Z6310,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R Z7141 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R u24 Z988 24),Z4810,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u36 Z2037 36),(R Z5578 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2981,(R Z6559 u116 116),Z2981,Z2981⟩,⟨Z3823,Z7265,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4190,(R Z7636 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1280,Z5124,Z1280,Z1280⟩,⟨Z2351,(R (R Z6056 u70 70) u92 92),Z2351,Z2351⟩,⟨(R Z3225 u118 118),(R (R Z6900 u70 70) u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4413 u90 90),(R Z7738 u116 116),(R (R Z455 u74 74) u75 75)⟩,⟨(R u32 Z1501 32),(R Z5295 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2538 113),Z6184,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R Z7047 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),Z4710,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,Z5450,Z1885,Z1885⟩,⟨Z2829,Z6414,Z2829,Z2829⟩,⟨Z3684,(R Z7169 u74 74),Z3684,Z3684⟩⟩,⟨⟨Z1070,Z4835,Z1070,Z1070⟩,⟨(R u102 Z2071 102),Z5642,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3018,(R Z6590 u116 116),Z3018,Z3018⟩,⟨Z3868,(R Z7333 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4242,(R (R Z7657 u92 92) u116 116),(R (R u68 Z190 68) u100 100)⟩,⟨Z1300,Z5189,Z1300,Z1300⟩,⟨(R u102 Z2382 102),(R Z6088 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R (R Z6959 u70 70) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4482,(R Z7768 u118 118),(R u15 Z621 15)⟩,⟨Z1535,(R Z5313 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2577 113),Z6212,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3491,(R Z7098 u74 74),Z3491,Z3491⟩⟩,⟨⟨Z902,Z4767,Z902,Z902⟩,⟨(R u102 Z1961 102),Z5495,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u24 Z2874 24),(R Z6456 u92 92),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3724,Z7220,Z3724,Z3724⟩⟩,⟨⟨(R u24 Z1090 24),(R Z4886 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2131 u106 106),Z5823,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R Z6620 u116 116),Z3068,Z3068⟩,⟨Z3970,(R Z7396 u116 116),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4298,(R (R Z7676 u92 92) u118 118),(R Z272 u38 38)⟩,⟨(R Z1366 u31 31),Z5209,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6119 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6986 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,Z4630,Z7814,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5345 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2664 36),Z6255,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3566,(R Z7120 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z952,Z4786,Z952,Z952⟩,⟨Z2007,(R Z5529 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2946 113),(R Z6524 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,Z7241,Z3762,Z3762⟩⟩,⟨⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R Z2210 u44 44),(R Z5849 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),Z6659,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4024 u106 106),(R Z7451 u118 118),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31024 ok31024)
