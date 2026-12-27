import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31394 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918823943845543952) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 981868287690637336) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1117010363385823296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662515) (lf 882796797436133414) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 113260637044780) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447603) (lf 7379508363183486566428) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 860290892316508172) (lf 14430134419) (lf 14430134419)) (node (lf 1130536563082215610) (lf 111061680914506) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12013756563) (lf 119857706909760) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 100059853537324) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407790235) (lf 1099000915765919782) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490073) (lf 7748515319844572790844) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 900799095143497744) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 7600959377255090946100) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 134153237332072) (lf 7047274535) (lf 7047274535)) (lf 3342675))) (node (node (node (lf 1597579) (lf 810737553325326360) (lf 1597579) (lf 1597579)) (node (lf 1053944579064422562) (lf 837753097870065688) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849541) (lf 9150512912042392404040) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712114405) (lf 93469494935594) (lf 16712114405) (lf 16712114405))) (node (node (lf 81000834017446539126980612) (lf 1116999921649516590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855638) (lf 900805692213428252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 12818448404) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105583) (lf 134151425392744) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 1117002669690388552) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 117653516058668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 105015709139000) (lf 14832853149) (lf 14832853149)) (node (lf 3162419) (lf 8117513251714218213436) (lf 3162419) (lf 3162419))) (node (node (lf 10551816850932691550222) (lf 837748699823554576) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8412634141899923931268) (lf 963869284625989684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056427) (lf 90169349570572) (lf 2056427) (lf 2056427)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 1116999920173121560) (lf 4764852231) (lf 4764852231)) (node (lf 16174669969) (lf 9150485864056349065240) (lf 16174669969) (lf 16174669969)) (node (lf 43435743043599) (lf 927853681746493516) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781943) (lf 882806693040783416) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 107214598045750) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 8043699236229295472668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 122608701177924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067521) (lf 97863514849330) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330573028833030774804) (lf 113260637421646) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 68723839311925) (lf 963883575726948396) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 122608700686404) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 108858631127110) (lf 3473729) (lf 3473729))) (node (node (lf 2214830105) (lf 7896125277042280857616) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 9150485880549023481910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 909804096448970764) (lf 1957999) (lf 1957999)) (lf 3277173))) (node (node (node (lf 13490069637) (lf 981874339434151964) (lf 13490069637) (lf 13490069637)) (node (lf 6863008549520194945170) (lf 1116976278794076184) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 9150666042126304673878) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754200477940) (lf 103365099716668) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1225023081257508878) (lf 918841538850160698) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 66524279119897) (lf 95661806960684) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398212635) (lf 860280998456541222) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244301) (lf 891813886658396216) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 6641512492847125954576) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 7896107279136445759534) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 12818514000) (lf 1925283) (lf 1925283)) (lf 3195211)) (node (node (lf 417827) (lf 7379400274593406222360) (lf 417827) (lf 417827)) (node (lf 13490503876) (lf 918844280247222336) (lf 13490503876) (lf 13490503876)) (node (lf 1657386792662138960) (lf 115459727441940) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981874338628845584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 783709902341521432) (lf 7046897703) (lf 7046897703)) (node (lf 1679437) (lf 1117024657037197376) (lf 1679437) (lf 1679437)) (node (lf 16846315699) (lf 945847192219435046) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 119857706909740) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460787) (lf 8043591149838238384156) (lf 134702859460787) (lf 134702859460787)) (node (lf 8929206034056095482002) (lf 122604942458892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227619388) (lf 1098989370759610442) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 29139004497941) (lf 136350381572160) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 1116992771199516716) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 1004410480989077554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359007) (lf 7453376421863937851452) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084556) (lf 79173159059472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940561512800755778) (lf 900818889842688052) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781959) (lf 76971182817292) (lf 16577781959) (lf 16577781959)) (lf 3277145))) (node (node (node (lf 1089541) (lf 837759151089598488) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 918817891968090136) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980237) (lf 9150548940839411433544) (lf 13758980237) (lf 13758980237)) (node (lf 1117027414004498612) (lf 828760198977355826) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 86321394720901) (lf 878304193998700596) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669491) (lf 1080949679992602652) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 105014501867558) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056431) (lf 8117414160427787976742) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 927853684363739212) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 8322023468) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 122607895248952) (lf 1827035) (lf 1827035)) (node (lf 3424567) (lf 990895279094595644) (lf 3424567) (lf 3424567))) (node (node (lf 1564833) (lf 927820693310537744) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 9150666023434607001652) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 7453313345080875483148) (lf 16040943787) (lf 16040943787)) (lf 3342691))) (node (node (node (lf 1237127) (lf 878300893853155356) (lf 1237127) (lf 1237127)) (node (lf 1966224) (lf 8043699234030272217112) (lf 1966224) (lf 1966224)) (node (lf 1071978770998051014) (lf 8855419052257054507084) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440295513) (lf 945857087824085048) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11745239183) (lf 963870386754863158) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136309) (lf 7896134290838605381660) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 12819136592) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056881) (lf 846777890384609336) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 1117010366271782998) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 1080981565829988396) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 122608834707526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 6980042832) (lf 3178821) (lf 3178821))) (node (node (lf 2214797329) (lf 918813497142902800) (lf 2214797329) (lf 2214797329)) (node (lf 44535120453701) (lf 9150548930943806783542) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 76972793921548) (lf 16175194347) (lf 16175194347)) (lf 3424633))) (node (node (node (lf 900803498022584452) (lf 1116999920441557020) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 8929061901273685835922) (lf 837755296490553372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965257) (lf 1117024657305698416) (lf 7583965257) (lf 7583965257)) (node (lf 140754200477880) (lf 107763146031172) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1187983) (lf 1116994973108994106) (lf 1187983) (lf 1187983)) (node (lf 8120639513) (lf 95665833492524) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388745191374874) (lf 1004403883113906214) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3408145) (lf 909828285704781880) (lf 3408145) (lf 3408145))) (node (node (lf 33537051025429) (lf 7526956208386795044880) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564855) (lf 837768491032854580) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 14966128720) (lf 1876069) (lf 1876069)) (lf 3408207)) (node (node (lf 1466531) (lf 8043483061248158040088) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 1117002666804314176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 846777889042399252) (lf 1974511) (lf 1974511)) (lf 878285499884830736)))) (node (node (node (node (lf 1335429) (lf 1116999919636250640) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7527082313574408159256) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 7896125307828606435400) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936103172250681444) (lf 1098969579550310438) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 837765199141748782) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 7527091322972686172188) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482309) (lf 1098983321835044876) (lf 16443482309) (lf 16443482309)) (node (lf 1056887) (lf 11006705744) (lf 1056887) (lf 1056887))) (node (node (lf 10182836929063844724740) (lf 918844288233209928) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001394393259) (lf 918836583665713196) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369947) (lf 122607492595762) (lf 8389369947) (lf 8389369947)) (node (lf 3162407) (lf 891816087292264508) (lf 3162407) (lf 3162407))) (node (node (lf 990895282853224588) (lf 7600869285471334072336) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11953940561512599404548) (lf 9150503893848021368884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642313) (lf 846766899294863372) (lf 66528037642313) (lf 66528037642313)) (lf 3490139))) (node (node (node (lf 1155205) (lf 918823944382414872) (lf 1155205) (lf 1155205)) (node (lf 11142328850567594819598) (lf 1080947480969347096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738445) (lf 981894678251782216) (lf 14832738445) (lf 14832738445)) (node (lf 7986667575) (lf 909824992270172210) (lf 7986667575) (lf 7986667575))) (node (node (lf 918813498284261508) (lf 918841538447507508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617327796375) (lf 7600959364060951412764) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713690646) (lf 122607493218354) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023647) (lf 891806190613872682) (lf 2023647) (lf 2023647))) (node (node (lf 7896026202252887867526) (lf 1117004870861127756) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504365) (lf 1080973869248479276) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657805401) (lf 122608163815484) (lf 8657805401) (lf 8657805401)) (node (lf 3391803) (lf 891820485338775620) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 7527172381168909221904) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 900819985864589366) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175161549) (lf 7305757406889440149516) (lf 16175161549) (lf 16175161549)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 107212853215260) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 8855364980474223640600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 1117004866096398412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621024345) (lf 1098979475154960440) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 11745222791) (lf 1116992774085738550) (lf 11745222791) (lf 11745222791)) (node (lf 3825655833) (lf 8043744272225569259548) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 12819136600) (lf 5973286937) (lf 5973286937)) (node (lf 17249009904) (lf 9002857885863061717048) (lf 17249009904) (lf 17249009904))) (node (node (lf 10537361555) (lf 1117012565295038554) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 119855089664044) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 122608834904134) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 270353) (lf 9150512881256066826256) (lf 270353) (lf 270353)) (node (lf 57729796874311) (lf 1080966172667019322) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943823) (lf 93469494558740) (lf 16040943823) (lf 16040943823)) (lf 3539321))) (node (node (node (lf 109961364504708) (lf 98966985670700) (lf 109961364504708) (lf 109961364504708)) (node (lf 64325255864371) (lf 927827290380140572) (lf 64325255864371) (lf 64325255864371)) (node (lf 101553901283135817486237712) (lf 14966128703) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389615675) (lf 107763146227780) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319057) (lf 109962102112320) (lf 1319057) (lf 1319057)) (node (lf 136901614280857) (lf 900818886352863276) (lf 136901614280857) (lf 136901614280857)) (node (lf 138003542139091) (lf 1004411579695415334) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178773) (lf 990893079265935416) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569877) (lf 6641530507245635469328) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 918833285130879028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 122609640210514) (lf 2007269) (lf 2007269)) (lf 3178833)) (node (node (lf 1026919682161262724) (lf 810731499300421656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509478091) (lf 981896874993221696) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 891816085010481172) (lf 7852679251) (lf 7852679251)) (lf 783715955024183312)))) (node (node (node (node (lf 1335431) (lf 89620398571544) (lf 1335431) (lf 1335431)) (node (lf 102816082649227) (lf 7379517368183718068248) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388872717) (lf 918844283468480584) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724936103172250566708) (lf 882798996459388970) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 24740957888517) (lf 900827139535339566) (lf 24740957888517) (lf 24740957888517)) (node (lf 1098981675319574692) (lf 7527109337371195686940) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16376283332) (lf 122606686879764) (lf 16376283332) (lf 16376283332)) (node (lf 974959) (lf 11006705752) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 963880284506996808) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 102262903357484) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241755165) (lf 1004410481391730744) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 945859281344397372) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 819734301314039824) (lf 221207) (lf 221207)) (node (lf 15369576645) (lf 8855364995867386429492) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205487820872) (lf 90169349373964) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 963877532842246168) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 7600959361861928157208) (lf 11745419407) (lf 11745419407)) (node (lf 61028331806795) (lf 7896134317226884448332) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712130743) (lf 990889785562988594) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 1116999922052169780) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 9150485866255372320796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 105015978262588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445859000902036996286) (lf 1098971775352045610) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846101) (lf 981897981551394894) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860077) (lf 963882476215304236) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337443753328720) (lf 122608700489796) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3350935) (lf 990899676335702084) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 8855337954478412857360) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 7527172402059630149686) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957100675276) (lf 882782498147827724) (lf 131957100675276) (lf 131957100675276)) (lf 3506545))) (node (node (node (lf 10268844167) (lf 918841536836894748) (lf 10268844167) (lf 10268844167)) (node (lf 102816485367955) (lf 963853891463200792) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465225) (lf 9150666037728258162766) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445145505848) (lf 103365099520060) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187857) (lf 102265520652346) (lf 1187857) (lf 1187857)) (node (lf 35737953542169) (lf 981870488995971100) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 12819136616) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 1117024662070427760) (lf 12550627475) (lf 12550627475)) (node (lf 12685099164) (lf 6862999539014284247086) (lf 12685099164) (lf 12685099164)) (node (lf 1892547) (lf 122609103208522) (lf 1892547) (lf 1892547)) (lf 3260743)) (node (node (lf 10805780625) (lf 981863891926204432) (lf 10805780625) (lf 10805780625)) (node (lf 57730333745221) (lf 918836586887086138) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040714415) (lf 107763145932820) (lf 16040714415) (lf 16040714415)) (lf 3391869))) (node (node (node (lf 2885804043) (lf 13086752812) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286613) (lf 1116978477548273692) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512451469747699730) (lf 1004393985764278284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 945864784405479494) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 113260637044800) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475160) (lf 981883680853491756) (lf 136351858475160) (lf 136351858475160)) (node (lf 138003542139035) (lf 122606687289382) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326229) (lf 101162049798200) (lf 3326229) (lf 3326229))) (node (node (lf 103914386186381) (lf 7526974222785304559632) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 1080962874132135988) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 12818645080) (lf 16443547813) (lf 16443547813)) (lf 3162451)) (node (node (lf 6912598055) (lf 900803493190008856) (lf 6912598055) (lf 6912598055)) (node (lf 120410416439435) (lf 981897974504865856) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 765703207124287526) (lf 7718199347) (lf 7718199347)) (lf 89619861864464))))) (node (node (node (node (node (lf 90119) (lf 927831143100301328) (lf 90119) (lf 90119)) (node (lf 819750800901554310) (lf 1080947480969183256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 117656066375744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880275) (lf 891803996690890790) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 113262784528428) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 7527082315773431414812) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309248211) (lf 1004410478438940684) (lf 16309248211) (lf 16309248211)) (node (lf 68727732084829) (lf 945866983428735050) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161240211) (lf 119859854393408) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 900819985864507436) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 882808886963765308) (lf 3391773) (lf 3391773))) (node (node (lf 121508719763613) (lf 918813493921415184) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663171) (lf 7896107282434980642868) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 134155384815720) (lf 6912794663) (lf 6912794663)) (lf 3359063))) (node (node (node (lf 1335443) (lf 878300893584719896) (lf 1335443) (lf 1335443)) (node (lf 1053937981793255562) (lf 7896044216647034552344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758980293) (lf 927851482723237960) (lf 13758980293) (lf 13758980293)) (node (lf 136905641205941) (lf 990885387516477482) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 81000834017453136196747268) (lf 95668451377198) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407757334) (lf 918820090991345692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254355) (lf 14965932052) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105567) (lf 765703202024013862) (lf 2105567) (lf 2105567))) (node (node (lf 12282175639) (lf 1117002671837872200) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 119852807749676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733389981) (lf 122607895183416) (lf 121510733389981) (lf 121510733389981)) (node (lf 3309875) (lf 990895278289256508) (lf 3309875) (lf 3309875))) (node (node (lf 1319067) (lf 837748703850086416) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 8855419039062914973748) (lf 1630279) (lf 1630279)) (node (lf 1925323) (lf 1098968478428069900) (lf 1925323) (lf 1925323)) (lf 3539297))) (node (node (node (lf 4764917767) (lf 107212585271320) (lf 4764917767) (lf 4764917767)) (node (lf 1425552) (lf 900803496679899160) (lf 1425552) (lf 1425552)) (node (lf 12322920481182758551566) (lf 8043744298613848326220) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577650871) (lf 891813892295540792) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 900819991971561526) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 8855355975473992138780) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 122608835395654) (lf 5973401673) (lf 5973401673)) (node (lf 8658034801) (lf 7231970454783723536440) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416393367) (lf 113262784905294) (lf 12416393367) (lf 12416393367)) (node (lf 35738221912093) (lf 1080977167783411756) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 1098986074036666436) (lf 942181) (lf 942181)) (node (lf 3506497) (lf 108858631192646) (lf 3506497) (lf 3506497))) (node (node (lf 2214830097) (lf 8043699229632225706000) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 900819989354315830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 8117477196528920117260) (lf 7584211023) (lf 7584211023)) (lf 3309941))) (node (node (node (lf 13490135173) (lf 981891931620196380) (lf 13490135173) (lf 13490135173)) (node (lf 8929061901273753084066) (lf 783712100156801052) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436448841) (lf 1117010363654537302) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315284664) (lf 1098981674178215996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1225023081257508876) (lf 927843788759089210) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 4362543129) (lf 900815587817930796) (lf 4362543129) (lf 4362543129)) (node (lf 67626072694859) (lf 860285396503117862) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260685) (lf 891813887195267128) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 6715299469142098378768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 900815591307804718) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 14965997648) (lf 1990851) (lf 1990851)) (lf 3244363)) (node (node (lf 1351843) (lf 7526974227183351070744) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 927851479636181056) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723024) (lf 11006574612) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 981891930814890000) (lf 1106053) (lf 1106053)) (node (lf 19865075750) (lf 9150368770466037219352) (lf 19865075750) (lf 19865075750)) (node (lf 44535388921925) (lf 131949717749824) (lf 44535388921925) (lf 44535388921925)) (node (lf 16309182643) (lf 91270471680038) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 136350381572140) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573477) (lf 9150395794262824747036) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832787653) (lf 1004423672578670604) (lf 14832787653) (lf 14832787653)) (node (lf 114852675792889672658288700) (lf 115459727442000) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83417800140907063963435012) (lf 136352529055808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 100063880069164) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 1004411580500721714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408159) (lf 891816085681651772) (lf 3408159) (lf 3408159))) (node (node (lf 990895282853224602) (lf 810727102059282448) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11953832472922519257092) (lf 7600977391653600460852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 747687707492532236) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 89620398735384) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 927825091357048856) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 963880279742267464) (lf 14832738501) (lf 14832738501)) (node (lf 2023543) (lf 846774597486870578) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 98966985769012) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107859607) (lf 1116978477548437532) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788998) (lf 122606687911974) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056415) (lf 990883184466690086) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 927853686511222860) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026797) (lf 918844280247222316) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 122607895380024) (lf 1827031) (lf 1827031)) (node (lf 3473719) (lf 1098981670956892220) (lf 3473719) (lf 3473719))) (node (node (lf 1826977) (lf 981863889644290064) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 1116991671956865076) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250187) (lf 828739302619283468) (lf 16846250187) (lf 16846250187)) (lf 3211625))) (node (node (node (lf 1368199) (lf 819744752848519196) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 9150503878454858579992) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 9150566957436944203852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077785) (lf 101166076330040) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892722831) (lf 963877534855512118) (lf 13892722831) (lf 13892722831)) (node (lf 4362543159) (lf 8043708243428550230044) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 14966620240) (lf 48934106505241) (lf 48934106505241)) (node (lf 8657969217) (lf 846777890921480248) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 1117010368419266646) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 1117010363385823276) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 1004418178912763974) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 134148203937872) (lf 3195205) (lf 3195205))) (node (node (lf 4362346521) (lf 7896134284241535614992) (lf 4362346521) (lf 4362346521)) (node (lf 48933166964805) (lf 900822184887844922) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 76972793987084) (lf 16175194343) (lf 16175194343)) (lf 3449251))) (node (node (node (lf 109960827551876) (lf 89620667662364) (lf 109960827551876) (lf 109960827551876)) (node (lf 1482805) (lf 85766202294300) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 14966620223) (lf 5436416017) (lf 5436416017)) (node (lf 140754200461496) (lf 945863684893851716) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805715085) (lf 1116999922454822970) (lf 10805715085) (lf 10805715085)) (node (lf 101717107974297) (lf 819754091852234796) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696388745191309338) (lf 860290894061338662) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3457297) (lf 8117477220718175928376) (lf 3457297) (lf 3457297))) (node (node (lf 18143888187405) (lf 7895891089861657165840) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564847) (lf 7379535397975390371892) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 134155384815696) (lf 7852597349) (lf 7852597349)) (lf 3440975)) (node (node (lf 98967120789636) (lf 9150287705672744402968) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291179273090748661770) (lf 109959484866624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 101160438923284) (lf 2105585) (lf 2105585)) (lf 734172510832263184)))) (node (node (node (node (lf 1597573) (lf 89619862355984) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 7896017195049270280216) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 8043699260418551283784) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681396) (lf 801734203166572586) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 24740957921293) (lf 95668450885678) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460773) (lf 9150404801462079504412) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184259268) (lf 12819136532) (lf 134155184259268) (lf 134155184259268)) (node (lf 1056879) (lf 134151425392720) (lf 1056879) (lf 1056879))) (node (node (lf 10182836931262867980292) (lf 927851487487967304) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393243) (lf 927843783054671916) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869853) (lf 122607492726834) (lf 6241869853) (lf 6241869853)) (node (lf 3424553) (lf 909830484191166524) (lf 3424553) (lf 3424553))) (node (node (lf 270363) (lf 7896017190651223769104) (lf 270363) (lf 270363)) (node (lf 13758963909) (lf 918833288352202804) (lf 13758963909) (lf 13758963909)) (node (lf 8121098345) (lf 882795696313892876) (lf 8121098345) (lf 8121098345)) (lf 3539291))) (node (node (node (lf 1351813) (lf 918841536568459288) (lf 1351813) (lf 1351813)) (node (lf 11745452199) (lf 1116976278525181976) (lf 11745452199) (lf 11745452199)) (node (lf 990904631520952460) (lf 9150666034429723279432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130803) (lf 97867541381170) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095555379338) (lf 963877534721294388) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968418983) (lf 7896107269240841109532) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 105015709827128) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023615) (lf 909820589123387434) (lf 2023615) (lf 2023615))) (node (node (lf 1253401) (lf 112163273277516) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 1117002666804314156) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241853473) (lf 1099000917242314812) (lf 6241853473) (lf 6241853473)) (node (lf 3473723) (lf 909834882237677636) (lf 3473723) (lf 3473723))) (node (node (lf 1826971) (lf 7600959357463881646096) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 918834384642506806) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175112397) (lf 846753701128798220) (lf 16175112397) (lf 16175112397)) (lf 3441009))) (node (node (node (lf 11208417415) (lf 900809546141335580) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 9150512885654113337368) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 8043744299713359953998) (lf 5436465229) (lf 5436465229)) (node (lf 66527500640313) (lf 882808892064038972) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892706439) (lf 1116999922186387510) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 9150548916650155622428) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 14966620248) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 7305793459875714990136) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 1117012567442522202) (lf 10537361547) (lf 10537361547)) (node (lf 103916332548252) (lf 1117024657037197356) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876131) (lf 1099000917913403462) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 532513) (lf 927820696397660176) (lf 532513) (lf 532513)) (node (lf 57730333745223) (lf 1116994970222854202) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 97867541135380) (lf 16040943791) (lf 16040943791)) (lf 3187075))) (node (node (node (lf 1138699) (lf 100066497314860) (lf 1138699) (lf 1138699)) (node (lf 33538661834773) (lf 963856087935975452) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 105014367453196) (lf 1728595) (lf 1728595)) (node (lf 8255332443) (lf 1098986072224727108) (lf 8255332443) (lf 8255332443))) (node (node (lf 1204243) (lf 109964249595968) (lf 1204243) (lf 1204243)) (node (lf 101717040857240) (lf 918833285130780716) (lf 101717040857240) (lf 101717040857240)) (node (lf 121510733439131) (lf 1004413778718703654) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227925) (lf 101162049732664) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569869) (lf 6862891436130552741904) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 927840484519837748) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876165) (lf 1098993770618060882) (lf 1876165) (lf 1876165)) (lf 3211601)) (node (node (lf 1026919682161262724) (lf 819738698689380376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113813212455051) (lf 1117004865827602496) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 103359462211604) (lf 7852679219) (lf 7852679219)) (lf 878297594512916496)))) (node (node (node (node (lf 1597575) (lf 107212584615960) (lf 1597575) (lf 1597575)) (node (lf 129204361715851) (lf 7527091320773662916632) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140365) (lf 7896134315027861192776) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712114419) (lf 891806195714146346) (lf 16712114419) (lf 16712114419))) (node (node (lf 42334217805837) (lf 927837191689322542) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 8855274910680699322396) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184259268) (lf 122608700391444) (lf 134155184259268) (lf 134155184259268)) (node (lf 14093889000144529899582) (lf 134151425392728) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5838675991) (lf 981894680869027912) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 109955995140140) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 891817741928415288) (lf 8389369885) (lf 8389369885)) (node (lf 3408175) (lf 103359999246396) (lf 3408175) (lf 3408175))) (node (node (lf 221199) (lf 7379517363785671557136) (lf 221199) (lf 221199)) (node (lf 13490495621) (lf 9150512901047276126260) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 945846091097194508) (lf 1925227) (lf 1925227)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 981891931351760920) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 7896107267041817853976) (lf 16040452263) (lf 16040452263)) (node (lf 44535523139599) (lf 8043708269816829296716) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880279) (lf 97867541577778) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 107214464319540) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 900805695703154716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 122608164307004) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658067577) (lf 93465468403754) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210772) (lf 1080977173353726030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 1080976068271767596) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337443753328672) (lf 1004418178778546244) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3375425) (lf 107759119499332) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 9150485859658302554128) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 7600959378354602573878) (lf 127008023109831) (lf 127008023109831)) (node (lf 16108044492) (lf 882782498684698636) (lf 16108044492) (lf 16108044492)) (lf 3539313))) (node (node (node (lf 13490069639) (lf 927831143905607708) (lf 13490069639) (lf 13490069639)) (node (lf 133603213615283) (lf 9150566928849641881624) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434569) (lf 1080977168588996686) (lf 62127843434569) (lf 62127843434569)) (node (lf 113643749955257345633878072) (lf 945859286847340604) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1224996691971784716) (lf 107214866481210) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023605) (lf 9150666010240467468316) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 14966620264) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 882806687940509752) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 131954482577520) (lf 14698111123) (lf 14698111123)) (node (lf 103916332548252) (lf 9150395804158429397038) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892515) (lf 1004423676739420234) (lf 1892515) (lf 1892515)) (lf 3293511)) (node (node (lf 88521156264080) (lf 9150666003643397701648) (lf 88521156264080) (lf 88521156264080)) (node (lf 57730333810761) (lf 927843786141843514) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855513644349823500462) (lf 108862657576980) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3416479))) (node (node (node (lf 5033517067) (lf 109962102112300) (lf 5033517067) (lf 5033517067)) (node (lf 64325524332597) (lf 85770228826140) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512453668770955282) (lf 1004400582834143244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 108862657724486) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 113262784528448) (lf 5570453523) (lf 5570453523)) (node (lf 136351858458776) (lf 1080962874132037676) (lf 136351858458776) (lf 136351858458776)) (node (lf 138003407855819) (lf 1004423674323501094) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 7305793462074738245692) (lf 3375385) (lf 3375385))) (node (node (lf 121506572230797) (lf 7895909104260166680592) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 1116991671687970868) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 14966128728) (lf 15369543845) (lf 15369543845)) (lf 3227987)) (node (node (lf 3691307015) (lf 918817891967926296) (lf 3691307015) (lf 3691307015)) (node (lf 129206509461643) (lf 1080977167783411776) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 801732004143317030) (lf 16577896691) (lf 16577896691)) (lf 107212047908880))))) (node (node (node (node (node (lf 155655) (lf 927848735286345744) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 1116976278525018136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1117012562409111616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880243) (lf 909818395200405542) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 117658683621420) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 7600869292068403839004) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698569875) (lf 1004411577950584844) (lf 14698569875) (lf 14698569875)) (node (lf 68727329235005) (lf 111061680980042) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 131952334995520) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 918834384642424876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1004406082942500914) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490077) (lf 8117450201319434911804) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730829) (lf 927820693310373904) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 8855337974269622157364) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 90169348882444) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 1597587) (lf 819744752580083736) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 9150422813661565763608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 8043744296414825070664) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114357) (lf 93469495066666) (lf 16712114357) (lf 16712114357))) (node (node (lf 112709673787531) (lf 107214061666350) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107957927) (lf 963856087936139292) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 12818645012) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105535) (lf 6936777503711955402790) (lf 2105535) (lf 2105535))) (node (node (lf 14429659287) (lf 109962102538312) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 131948912050220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 1004418177973239864) (lf 14832738461) (lf 14832738461)) (node (lf 3326259) (lf 103361073053756) (lf 3326259) (lf 3326259))) (node (node (lf 1319063) (lf 900799095143661584) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 9150566944242804670516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925291) (lf 6936804511016068513804) (lf 1925291) (lf 1925291)) (lf 3162467))) (node (node (node (lf 4765048839) (lf 89620667007004) (lf 4765048839) (lf 4765048839)) (node (lf 1966254) (lf 7600977376260437671960) (lf 1966254) (lf 1966254)) (node (lf 12322920481182758518798) (lf 9150548943038434689100) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9150697582724241866934) (lf 909828290805055544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 900827140072210486) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558581) (lf 9150503880653881835548) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901719) (lf 111063493541962) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 7305757431078695960632) (lf 1056889) (lf 1056889))) (node (node (lf 12416458905) (lf 981902379597906006) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311917) (lf 1117005965339246636) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (node (lf 3522881) (lf 111056580640842) (lf 3522881) (lf 3522881))) (node (node (lf 4362346525) (lf 8855355968876922372112) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 9150503894947532996662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 76971720179724) (lf 7584210991) (lf 7584210991)) (lf 3252619))) (node (node (node (lf 13490135185) (lf 1080953531236483100) (lf 13490135185) (lf 13490135185)) (node (lf 8929043885775664726162) (lf 810733698323677212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965261) (lf 1080983765658763354) (lf 7583965261) (lf 7583965261)) (node (lf 1153058410315284664) (lf 891820489365307460) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956877) (lf 963877535123947578) (lf 9731956877) (lf 9731956877)) (node (lf 8120705081) (lf 918829986595848236) (lf 8120705081) (lf 8120705081)) (node (lf 50033349713947) (lf 1004400584578973734) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 891813888269008952) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 684626312492679184) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 6863008549512073887796) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 122610311200848) (lf 1990819) (lf 1990819)) (lf 3391821)) (node (node (lf 1368227) (lf 7600761203478323494936) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 963880277192015936) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323209296) (lf 11006705684) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 162734700691494) (lf 6715425574329711493144) (lf 162734700691494) (lf 162734700691494)) (node (lf 51132727140427) (lf 136347764326464) (lf 51132727140427) (lf 51132727140427)) (node (lf 2007157) (lf 990883188493221926) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 136352529055788) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447589) (lf 810733703155580956) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482323) (lf 105012756545548) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025499227422780) (lf 11006574672) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182728842672787832836) (lf 10939760704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393267) (lf 102258876825644) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 122607492530226) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 7748524327043827548220) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615939724) (lf 7379508356586416799760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 801730903021076492) (lf 15503777959) (lf 15503777959)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 107212584779800) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 963853888912883736) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 8855419050058031251528) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 882803394505900082) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093893) (lf 107214463828020) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669479) (lf 85770228989980) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617969311018801217558) (lf 105014770303018) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056383) (lf 6936804527508742930474) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 963882483530252364) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 927851479636181036) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 1099000916973879352) (lf 1827023) (lf 1827023)) (node (lf 3506487) (lf 891820483728162884) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 1116971880478670864) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 837769590544482358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 828739303156154380) (lf 16846250155) (lf 16846250155)) (lf 3285391))) (node (node (node (lf 1630343) (lf 837759151358033948) (lf 1630343) (lf 1630343)) (node (lf 32439284441139) (lf 918817895189413912) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 981896877275037772) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306077753) (lf 990893084097871928) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 981884785264377910) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 8855364982673246896156) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882073) (lf 115461540053074) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056833) (lf 8117414170323392626744) (lf 1056833) (lf 1056833))) (node (node (lf 6107144219) (lf 117660831416406) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 117656066375724) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 122608834773062) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 134148204068944) (lf 3260741) (lf 3260741))) (node (node (lf 270361) (lf 8043708236831480463376) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 918836583665762362) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 990868890815528972) (lf 16175194319) (lf 16175194319)) (lf 3473785))) (node (node (node (lf 109961364422788) (lf 107212853706780) (lf 109961364422788) (lf 109961364422788)) (node (lf 33538930286643) (lf 900805692213264412) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843385361) (lf 122606687084582) (lf 62127843385361) (lf 62127843385361)) (node (lf 2056315) (lf 107763146096708) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 102265521143866) (lf 1187981) (lf 1187981)) (node (lf 136901614297269) (lf 837768490630152236) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388194831515674) (lf 882810541465698342) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490065) (lf 945857082321141816) (lf 3490065) (lf 3490065))) (node (node (lf 33537050976269) (lf 9150269686876188377104) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 837768495059386420) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 122609640079442) (lf 7047258181) (lf 7047258181)) (lf 3457359)) (node (node (lf 125356406513826) (lf 702645113075236888) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291233316286277107722) (lf 927853678659469376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 101160975794196) (lf 1990771) (lf 1990771)) (lf 878287698908119056)))) (node (node (node (node (lf 1138823) (lf 107212048400400) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 9150395792063801491480) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132458688525) (lf 8855355999663247949896) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724918087124272316468) (lf 828755800930844714) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 42333143965709) (lf 107214061174830) (lf 42333143965709) (lf 42333143965709)) (node (lf 846777897163571364) (lf 837755296893321244) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14765670596) (lf 14966620180) (lf 14765670596) (lf 14765670596)) (node (lf 1007735) (lf 115459727491154) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931263069331460) (lf 963880277192015907) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 102816351084699) (lf 1080966172666970156) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 860290895269298232) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457321) (lf 7748542341442337062972) (lf 3457321) (lf 3457321))) (node (node (lf 270359) (lf 9150395787665754980368) (lf 270359) (lf 270359)) (node (lf 125907840344261) (lf 7896134304032744914996) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161865) (lf 891802895568650252) (lf 7584161865) (lf 7584161865)) (lf 3318163))) (node (node (node (lf 1613957) (lf 927848735823216664) (lf 1613957) (lf 1613957)) (node (lf 11745452175) (lf 83571205734424) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 1080973870054113352) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 945853789289201714) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095354028164) (lf 981891933230809140) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418967) (lf 8043681221830785957916) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 122607895871544) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958111) (lf 990885382684540970) (lf 1958111) (lf 1958111))) (node (node (lf 48929945346069) (lf 963883583041880142) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723570860085) (lf 109959484866604) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657772625) (lf 1004411581708681284) (lf 8657772625) (lf 8657772625)) (node (lf 3506491) (lf 8117477227315245695044) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 7896107262643771342864) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 1080963973643763766) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957100675276) (lf 7748479264659274694668) (lf 131957100675276) (lf 131957100675276)) (lf 3457393))) (node (node (node (lf 13355901063) (lf 900827138327379996) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 8043744270026546003992) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843434573) (lf 8855401038958056620110) (lf 62127843434573) (lf 62127843434573)) (node (lf 113643749955258445950812216) (lf 891816091318796348) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892968591) (lf 100066497888310) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 8855419025868775440412) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426767385) (lf 120959098191964) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 7453367412465659838520) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 119857707188314) (lf 12550643867) (lf 12550643867)) (node (lf 12685099188) (lf 131949717749804) (lf 12685099188) (lf 12685099188)) (node (lf 1925351) (lf 111063492853834) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 10805813401) (lf 8043744265628499492880) (lf 10805813401) (lf 10805813401)) (node (lf 48933703852101) (lf 102262903406650) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 101166076067860) (lf 16040911055) (lf 16040911055)) (lf 3219847))) (node (node (node (lf 2885787659) (lf 102265520603180) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 981870486713892892) (lf 64325524299827) (lf 64325524299827)) (node (lf 63227757748243) (lf 122606553497612) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255135803) (lf 909835987386449990) (lf 8255135803) (lf 8255135803))) (node (node (lf 1812111379) (lf 112161125400640) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475188) (lf 927840484519739436) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003542139083) (lf 122606687223846) (lf 138003542139083) (lf 138003542139083)) (node (lf 3277077) (lf 1098979471933440056) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 702640711002193936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 963869282075672628) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876133) (lf 1099000918718709842) (lf 1876133) (lf 1876133)) (lf 3244369)) (node (node (lf 1368103) (lf 837753097467297816) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 112158508154944) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896979) (lf 120952453726228) (lf 7986896979) (lf 7986896979)) (lf 878301992559493136)))) (node (node (node (node (lf 1204363) (lf 783715955561054232) (lf 1204363) (lf 1204363)) (node (lf 129205167022219) (lf 7896026202248525037592) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458639373) (lf 8043708267617806041160) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641320629) (lf 909820594223661098) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 80999653353768227677749252) (lf 981880387217866798) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 16376365252) (lf 122608834625556) (lf 16376365252) (lf 16376365252)) (node (lf 2105595) (lf 120957285761116) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 981894683016511560) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 112155286831148) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718491165) (lf 1004411580903374904) (lf 68725718491165) (lf 68725718491165)) (node (lf 3457327) (lf 990895278289190972) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 7527091316375616405520) (lf 188431) (lf 188431)) (node (lf 15369609413) (lf 8043744285419708792884) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 90169349439500) (lf 7181262891) (lf 7181262891)) (lf 3473761))) (node (node (node (lf 1105927) (lf 1080971123154092056) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 8043681219631762702360) (lf 16040452239) (lf 16040452239)) (node (lf 61028331806791) (lf 8855365009061525962828) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880247) (lf 1098976176620077106) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 7600977378459460927516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 107763145932863) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658067569) (lf 7748479285549995622450) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330573028832560988180) (lf 1117005968225271886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738221977645) (lf 1117004865827602476) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337443753263136) (lf 122608700555332) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3408193) (lf 107759119564868) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 900799098633388048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 7896107283534492270646) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15705342156) (lf 8117450174931155845132) (lf 15705342156) (lf 15705342156)) (lf 3178869))) (node (node (node (lf 13490135175) (lf 927848736091652124) (lf 13490135175) (lf 13490135175)) (node (lf 102816619585683) (lf 981868289972715544) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965263) (lf 9150566962934502342742) (lf 7583965263) (lf 7583965263)) (node (lf 136905775554745) (lf 103365099585596) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1225023080250851340) (lf 900822190994817082) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3825639449) (lf 1080949680798302236) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978131) (lf 134153237725300) (lf 67626206978131) (lf 67626206978131)) (node (lf 3326211) (lf 8117450199120411656248) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 136350381604984) (lf 12550627467) (lf 12550627467)) (node (lf 12685050012) (lf 819750793988456494) (lf 12685050012) (lf 12685050012)) (node (lf 1990891) (lf 122609103339594) (lf 1990891) (lf 1990891)) (lf 3457353)) (node (node (lf 319523) (lf 702645107706527768) (lf 319523) (lf 319523)) (node (lf 12101532535098593321028) (lf 9150548933142830039098) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1974385) (lf 111061680865300) (lf 1974385) (lf 1974385)) (lf 3506557))) (node (node (node (lf 9597722763) (lf 109964249595948) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 6862999529118679597084) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698602707) (lf 860288693293219852) (lf 14698602707) (lf 14698602707)) (node (lf 16846250171) (lf 108862657855558) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 117658683621440) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1116991671687872556) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 105014501376038) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 7453367414664683094076) (lf 3408153) (lf 3408153))) (node (node (lf 121508719730843) (lf 702640715028725776) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 98964368523316) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 134155384815704) (lf 1892455) (lf 1892455)) (lf 3277139)) (node (node (lf 6912663591) (lf 927825091356885016) (lf 6912663591) (lf 6912663591)) (node (lf 129207314768011) (lf 1117005965339246656) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 828753601907589158) (lf 16846332147) (lf 16846332147)) (lf 900809545336029200))))) (node (node (node (node (node (lf 286727) (lf 963877532305375248) (lf 286727) (lf 286727)) (node (lf 1035927981061849222) (lf 83571205570584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 119855089664064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 91270471614502) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 117660831105068) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995749) (lf 7896017197248293535772) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605092909203) (lf 122604942393356) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025499227619420) (lf 990902979702521930) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 945853788618670227) (lf 131954482479168) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550600218) (lf 1080963973643681836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 882810542271004722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 882808888037507132) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413228684) (lf 1080943082922672144) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 9150485879449511854132) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 828739301008375820) (lf 16040911015) (lf 16040911015)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 878301993096364056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 900803493190172696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832738507) (lf 8855401035659521736776) (lf 14832738507) (lf 14832738507)) (node (lf 16443547829) (lf 1098971778573565994) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479093899) (lf 819754099167117364) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957911) (lf 981870486714056732) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 14966128660) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056439) (lf 6936804525309719674918) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 109964250021960) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 136347495432236) (lf 1548349) (lf 1548349)) (node (lf 121510666272924) (lf 105015709204536) (lf 121510666272924) (lf 121510666272924)) (node (lf 3359031) (lf 1098981670956761148) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 918813493921579024) (lf 1319055) (lf 1319055)) (node (lf 47833655336967) (lf 981883683135504436) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943819) (lf 7231952416195958210572) (lf 16040943819) (lf 16040943819)) (lf 3309923))) (node (node (node (lf 1171591) (lf 783715955829489692) (lf 1171591) (lf 1171591)) (node (lf 16107552912) (lf 7896125281440327368728) (lf 16107552912) (lf 16107552912)) (node (lf 113813078204559) (lf 963882478765523020) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 101166076264504) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 927841589735833654) (lf 9731956871) (lf 9731956871)) (node (lf 3825655861) (lf 918820094212669468) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 122609103831114) (lf 5973401625) (lf 5973401625)) (node (lf 8658034753) (lf 7453331383668640809016) (lf 8658034753) (lf 8658034753))) (node (node (lf 101165808427158) (lf 1080981571400237142) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311901) (lf 113258019799084) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 990902974870585418) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 9150503874056812068880) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 8855364996966898057270) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 990868890010124300) (lf 7449731119) (lf 7449731119)) (lf 3375481))) (node (node (node (lf 83572548485252) (lf 1080971123422527516) (lf 83572548485252) (lf 83572548485252)) (node (lf 8929061900174174208146) (lf 819740897712635932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448785) (lf 1117012562677792858) (lf 5436448785) (lf 5436448785)) (node (lf 136905708437688) (lf 909834887874822212) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731956877) (lf 981886984287633466) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023577) (lf 1116988373152940076) (lf 66524816023577) (lf 66524816023577)) (node (lf 12765696388745191374922) (lf 860288695038050342) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3375377) (lf 909828285167910968) (lf 3375377) (lf 3375377))) (node (node (lf 15944730714125) (lf 7379382255796850196496) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 819754092523339828) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 12818645072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 1400995) (lf 7895909108658213191704) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 1080973869248479296) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200673872) (lf 134151425392660) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 1116982327450206224) (lf 1204357) (lf 1204357)) (node (lf 19865075768) (lf 810731500105793560) (lf 19865075768) (lf 19865075768)) (node (lf 44535388921869) (lf 7600977402648716738632) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727597867061) (lf 91270471811110) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 10939760684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859493557) (lf 819740898383806492) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443400389) (lf 122604942589964) (lf 16443400389) (lf 16443400389)) (node (lf 14020102025498824769596) (lf 120957285662800) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10182836931263069331474) (lf 13087244352) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916399583387) (lf 900822184887795756) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 1004418177570586674) (lf 6241869901) (lf 6241869901)) (node (lf 3522847) (lf 8117459208518689669180) (lf 3522847) (lf 3522847))) (node (node (lf 990895282651873420) (lf 7527082309176361648144) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940559313576148996) (lf 8043699249423435006004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720617126) (lf 828752500785348620) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 900827138058944536) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 981868287690801176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758931085) (lf 9150566955237920948296) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 891810593760657458) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 900827139937992756) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669463) (lf 7527172387765978988572) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713788950) (lf 105015307173938) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023663) (lf 828755795830571050) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 981896882039767116) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 963880277192015916) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241853521) (lf 1004423675799896124) (lf 6241853521) (lf 6241853521)) (node (lf 3359035) (lf 891820484265033796) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 79173159223312) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 9150422830154240180278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 8117396131735627300876) (lf 15772246187) (lf 15772246187)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 89620667170844) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 7896134288639582126104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998018190) (lf 1080976069077368908) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528305946681) (lf 101166076461112) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892706443) (lf 1080971125167358006) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 927827293467426844) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 122609640702034) (lf 8120901705) (lf 8120901705)) (node (lf 17249018097) (lf 846777891995222072) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107389979) (lf 1080983770423492698) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 1080983764853276716) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 1004423676470984774) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 4362346513) (lf 8855364976076177129488) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852103) (lf 927843783054721082) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194287) (lf 91270471270420) (lf 16175194287) (lf 16175194287)) (lf 3506553))) (node (node (node (lf 109961364504710) (lf 95668450738220) (lf 109961364504710) (lf 109961364504710)) (node (lf 31339638579221) (lf 918820090991181852) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965201) (lf 122608700391487) (lf 7583965201) (lf 7583965201)) (node (lf 8389615707) (lf 990899681167638596) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 107214866972730) (lf 10805715085) (lf 10805715085)) (node (lf 136901614297241) (lf 98960341893164) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 1004410480183771174) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522833) (lf 101160975990840) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 702640709660016656) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 900818886352961588) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1004423677276291154) (lf 7852564549) (lf 7852564549)) (lf 3490127)) (node (node (lf 125355399856260) (lf 783709901133545496) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 963882476215304256) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255348851) (lf 990893079265738772) (lf 8255348851) (lf 8255348851)) (lf 89619861700624)))) (node (node (node (node (lf 1204359) (lf 878287699444989976) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 819738699360550936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140421) (lf 9150503904843137646664) (lf 51132727140421) (lf 51132727140421)) (node (lf 13724936101522781798452) (lf 846770199440359466) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 42334217707533) (lf 900815593925050414) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098979476296319140) (lf 7379535384781250838556) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16376365266) (lf 105014500835348) (lf 16376365266) (lf 16376365266)) (node (lf 1007679) (lf 120957285662808) (lf 1007679) (lf 1007679))) (node (node (lf 1237015) (lf 963880282359513160) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1116994970222805036) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 1004406083345154104) (lf 8389369933) (lf 8389369933)) (node (lf 3162411) (lf 8117477222917199183932) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 810727106085814288) (lf 270351) (lf 270351)) (node (lf 112713432342661) (lf 8043708256622689763380) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 909817294078165004) (lf 8121032777) (lf 8121032777)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 963859940656201752) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 7527172385566955733016) (lf 16040452267) (lf 16040452267)) (node (lf 44535523139655) (lf 1117002667073142856) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 97867541446706) (lf 16712130775) (lf 16712130775))) (node (node (lf 918820095555379332) (lf 1116991674574110772) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135801968320663) (lf 8855337961075482624028) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 103365099380796) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958079) (lf 93465468338218) (lf 1958079) (lf 1958079))) (node (node (lf 48930482233365) (lf 981897979403911246) (lf 48930482233365) (lf 48930482233365)) (node (lf 33539064438813) (lf 927853678659469356) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973352481) (lf 1004413780731969604) (lf 5973352481) (lf 5973352481)) (node (lf 3522875) (lf 107758045757508) (lf 3522875) (lf 3522875))) (node (node (lf 1564823) (lf 8043681215233716191248) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 1116992771199598646) (lf 127008023060679) (lf 127008023060679)) (node (lf 16108044516) (lf 7453367388276404027404) (lf 16108044516) (lf 16108044516)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 918823944650850332) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 9150548914451132366872) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523155985) (lf 9150548944137946316878) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643491687329514818043960) (lf 909830489828311100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7600842263877932630150) (lf 107214598537270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543157) (lf 9150566931048665137180) (lf 4362543157) (lf 4362543157)) (node (lf 12691900403601495359512) (lf 122610311790684) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3219847) (lf 882806687403638840) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 119859854671962) (lf 14698127515) (lf 14698127515)) (node (lf 103916332548252) (lf 136347764326444) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990887) (lf 122609103142986) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 10805813393) (lf 9150548910053085855760) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874309) (lf 900822188377571386) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 103365099356180) (lf 16040911023) (lf 16040911023)) (lf 3375485))) (node (node (node (lf 5033271307) (lf 10939269164) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 1080949679992438812) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470404365078690807826) (lf 860278797688422412) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315739) (lf 108862657658950) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 112163272884288) (lf 3422724115) (lf 3422724115)) (node (lf 1116994424628740248) (lf 963869282075574316) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 121510733373595) (lf 1004418176765280294) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293461) (lf 945857082723811384) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280076) (lf 7379400270195359711248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 981883680853590068) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 122610311200856) (lf 16443547845) (lf 16443547845)) (lf 3293521)) (node (node (lf 3691372583) (lf 83567179038744) (lf 3691372583) (lf 3691372583)) (node (lf 120410282221707) (lf 963883575726948416) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255332403) (lf 6980042772) (lf 8255332403) (lf 8255332403)) (lf 837759150552727568)))) (node (node (node (node (lf 1335435) (lf 878297595049787416) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 9150404799263056248856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249052440094493458444) (lf 8855365006862502707272) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16443662517) (lf 93469494870058) (lf 16443662517) (lf 16443662517))) (node (node (lf 81000833945388945089052676) (lf 1080971124630487086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772796967) (lf 837755300919853084) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 111063492804628) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 1098999266364260444) (lf 2105591) (lf 2105591))) (node (node (lf 10268893331) (lf 1080973874818842696) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 113254932676652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 909832140437930040) (lf 14832853197) (lf 14832853197)) (node (lf 3506479) (lf 103361072988220) (lf 3506479) (lf 3506479))) (node (node (lf 516119) (lf 9150404794865009737744) (lf 516119) (lf 516119)) (node (lf 13758931077) (lf 9150548929844295155764) (lf 13758931077) (lf 13758931077)) (node (lf 1958123) (lf 990882087370981388) (lf 1958123) (lf 1958123)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 1116982327987077144) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 8855337958876459368472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 9150512914241415659596) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 846777896021753912) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 100066497396790) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651826838) (lf 7896125283639350624284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 107764958658628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056893) (lf 8117414167024857743410) (lf 1056893) (lf 1056893))) (node (node (lf 10330573028833030774806) (lf 1117005970372755534) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35738221977629) (lf 112158508154924) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443484827680) (lf 107764958167108) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3440961) (lf 108857557385286) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 7600977371862391160848) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 8855337975369133785142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16107995340) (lf 909804095912099852) (lf 16107995340) (lf 16107995340)) (lf 3195253))) (node (node (node (lf 10268844165) (lf 963877533110681628) (lf 10268844165) (lf 10268844165)) (node (lf 133603213598867) (lf 9150666008041444212760) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465169) (lf 981902374833176662) (lf 5436465169) (lf 5436465169)) (node (lf 141303956283577) (lf 990895283121127484) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035389081661512728588) (lf 900827140340645946) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120639541) (lf 1116978477817331740) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978123) (lf 134155385208948) (lf 67626206978123) (lf 67626206978123)) (node (lf 3482023) (lf 882806689014251576) (lf 3482023) (lf 3482023))) (node (node (lf 14698111115) (lf 136352529088632) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 7527172397661583638574) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 122609640030288) (lf 1925315) (lf 1925315)) (lf 3162443)) (node (node (lf 352291) (lf 702645109048705048) (lf 352291) (lf 352291)) (node (lf 13490512069) (lf 1116994970491748410) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723048) (lf 11006509076) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539325))) (node (node (node (lf 10403029131) (lf 112161125400620) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299797) (lf 810733699129049116) (lf 64325524299797) (lf 64325524299797)) (node (lf 16309215443) (lf 1004403881369075724) (lf 16309215443) (lf 16309215443)) (node (lf 16846119099) (lf 1098987171736354886) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 117660831105088) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 98964368425004) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 1098983323579875366) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 882808886426894396) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 79169132527632) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 7527172400960118521908) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 122610311299164) (lf 7047274567) (lf 7047274567)) (lf 3293523)) (node (node (lf 88859811120685952352403462) (lf 963853888912719896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456770) (lf 113258019799104) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443662547) (lf 846768000417103910) (lf 16443662547) (lf 16443662547)) (lf 900827137522073616))))))
set_option maxRecDepth 524288 in
private def p31394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40727fec1e51ff91d3e295874e806f078c01b4fd583a23f527d3c6cd1f4d3f261c18fc888030e0c2004fcd8c163f327dbc3831f6d3e2e1bb8f8a9f4b0d847d24fbd87063ef27cec3791f393e161bf8f849f6b14a47da4f7d86ce3df211fc36b047d07b60f181ec88a314b4228421f83ce087a111c1e7044508860f3822087430dfc1d045038a52140a203c383080d0ffe1c183fe889714b422544498a5a1122227c52d089d0aee1b482ba857f0da415f42c186d20b02192c36706490c7e1b3831e863b0d9c18e420783ca081a112c1e7044909860f4826084cb07a41324489870a1222101c1e504050f0e1c083c2898314ac26044bf8a5612fa25ec52b09790ae61b482b8857b0da415e426983d209a2131c1e904c5099e0f48266844f079c11343c587020f121e0c38107810ef61c083bc877f0e041df44038706100a202c383080912e629584b8897714ac25d50498b9a3d9a285c5290a15141e29485068a0b14a428245098a5214227abc3831ead40961c09024a03f0bbc80f50478aea3eaa7f8c1e71fe100ee0f1803a9f1314ac7c4419183d206427c7c3691f1d41161278fd30225410e3cb853ca08304ec81fc79b0dff1f2c37f42058b1a0812385c70b034140f62638b9ea0773f841c7503981f22eda81bc5570c511c4e3e58712a00f049480347878f421e1a394c7cb0e5140d602781bc9ef33de4127503382aa061a818c02f205f18541c781f10f8540b607b8bb6a05708d40428222a05307ac3e150278b16198a812c0570b1a0f12068c0d1019a009a1c7c377071d408e009855103dd40862ac801b1f7d407e1b4863902460af280ec6cd0a753f162328fc4943340741718a18a03b289c1688bb0a0130494804501b83c600cc7fe854b03dd40660e2832d029605d280bc15f018a06f2383c7470e0d3fe60e98ff8a02b172c2e48566a0270da409182b8a0231e6c3e4c7cb0f913f7e17482d305ca285a2bdc57b1fbd403e3908748976f0ddc01781111fc20e3a50fcbb7143d40361c2837f09312c5e58b900b95562a741958a78a01314ac31f83b7097d401e2958f691ffa18fc25f5005946628941958a049ff31b3429d8fad1ec52c5e7fc8b27065a2c5a190c36706412ede17182d1176d287e50f82cb1465400e7fd8ffca003005c0334fff84d2009c10c815d06453ff602582069ff7162c2c386b8849f07841274ff9866e0d0c5e94a1994320b2c5134ff78aea07ba7fac2bf024604ac036432386ce0c8a7f9c15503193fc62d7808d044907ce0f18579051607ca7f7c5d70ba6159a26bc4a109ad3fb64d88aaf01262caa79ac41b0832103c79a4feb8d4e1a743344c49989214446274fe78d7a1a2a3a7c12509791bde0f18fe683e31e543a7403b8af600ec0f841eb8f2a1bda01bc03703d53fa617486149fcf00dc0f94fe58ae218a27f1c377083a05bc7c58f9f1fc31d4437cc7390df13f7e01d81ee9fbb15542ab86809fb715342a786809ed316347b44fd98d5a1aa43538201058206d411f46df8d92171436f43738d7e0d7c0e9834506e53f5e36083709fab1b24237853c9fa71c843784fd1870214b429583c49f9f08fc04380d508051c863e987209f9b041424442a186c60a827d3c35f1f4d3f2e1c0805101aa0f12102c1e500ae08ec1024401810610027e4c15702a610027e3c52b025a009c0a881bc9f8b11bc22e89be9f871cec38cc7e30e313f063cc875f8fb61c0a05bc75f0ecd02ce059800d016d3efe0f282049f7b020c2014f6983ca3da27ddc19b01bd3ee60a684ea889b14b406a844c9f6f020c2024fb58cee120c2834fb38b4616e27d8c1d31f4e3ebe29e8fad8e861e7e3d0879e9f5700dc0f74fa986c60b2c7d3c1d306e93e9633a814f06093e8e1b3867d0b921ae27d0c52906ce19fc35c41918c160414132418f831e068c0c84f9f84ee03dc0894f9d8b0601141d7466b81b2091a333c66b0d3e199a7cdc7830fc61bea7ccc6d50e910e261bb83889f2f15d47254f95806203b4058439186ee0e427c9c13302213e460ea814681d705fc07580ae9f1f190c09782bc9f1b0f5c77c4f8b8ade00bc1c84f898c8604bc25e4f87838e068429d87090fc61e5a37ac7ad0de93e1601c83a09f07046c316813f0cb23e0638087a10f9d01c61b181190c5e0a8c32c87270fc61f1a037c071001601ba7bfc3830b5e02342014f7d8cfa0c7a7bdc4b70c893de639087d30f7911362ec844c98a7015401347ab8a5a11323adc7950eb51d7e3f187ae8ea71f4c3af46d58daa1d4a38bc7d30e2d1d563aa87608efb04940de477b89b6128462946d98db21df236bc6d70f551d5636b87548ec71d8c3e2877a9eef078c0f541ef83c607ba388c7d30e213dd60f181f29ee714f40718f718f3a1bae3db86ea8b7f075c0548188825b04a409680268b7716fc2a685ba9edf04ac09380269edb048408f80269ed702ec0704f6980ae081a7b3c52907de11327b2c72f0fc61f5a7b1c35f06e51b7e3ce86df0f6a178a7b0c09301b53d7e16b82df058e2eda7aec1a5035a063276ecf5d1dba104c7754f5d882a107476a4f5b9496131c6224f5782a6055c20246118ad619343084f5587b63c1a7a9cf531eae3d527acce471cb209b47194f579eae398a7a9cf5304f609b471e4f5784e238aa7aace3f1ea7394413a8e289ea311bc4d84f4f88ce26e21c5c3770715) (ReplayFast.packedGroup 6 0x2a2c0e38a8b21ca1e8c3a2909916f541ee3c2879a9f770ed42274b5b95fa26545d58b7b039e1b041a28fbb012242d48598b5b017a2e6c226907b0a2e14448528b909f772bf45d58b7b132a073c50a8bab15fa265454580931f762dea886c0df0dd61e74872510b9ec605dc884c7050e8543a605e80de9f7726540e190990e861c14376834721d2037c7dd8b5b017a147428a8b9b172242245d2510783ae017c013910582a2061a870c14b21c1440e0a88153004d438619d90e0a203046409f50ff837a0ac411f40b7816e110a87ec151031543ee29f903f028143e61d18444a1ef1ebc2f14a158d9a285287ac63b0d7143ce1f285c7088543c633c83210c0b181435c50ef8b8e08ba50ac34506e641ec50a90ed8e861e7c29f4f5d8cfa0c8a50acfc70a1a3d748278511034607545d28a15098e2e7c875c47d0a0e1a9c25e504f9f8e1434288904f031942661a39098a1d302ec06f50e78d5e08fa872c51b0d7e14f27b5c79d0dd63daa871c14b21c319c418350df8b4a08823bec52b0ef9437636090db9ec6436634690d78f5a1cf286ad04907de034c0678505090a009a869c785096143460e9907aa19f41ac2f150cd83a21344865c53f207e04fa864c0ad0311431e7b8853ea18b0dc4380813ea1873dbc15f50c18186111285fc67f0a1542f623e850aa177047425850b988de41ea85bc123057942d605d90b39ec641fc06f425f8cf2056412f8324a163058428447078e0e1f7a857c14f0cea0c1a7e3c32717562dec0e98fc706ba41f483d87430a1a145c28886ed17222e940ab90af132a0d5433f850907de3ea45cd50af86ba2eac1938b7b03a63f1c83d8511174a055c28b8b910a1a42ae05590a783ae06227e3cbab1f8e429c5c890ab132a117c5cd90af0a222e9482480d5048542be855899508be2e6c2358b87214e2e441938b7b03a641f439e87ad0e861ce41ae8bab0d7e139c226824289cf0f8c1f78ba50cde139c34584730c1a14941c98492a15b053c27550aba14e2e441ae835502aa02ac0eb90a98a4a0622853cbab064e118c2338517170e2654837d06f207942961f78ba4a1470f8c1f78fb11749428609182bea13f012c7df4fbb9f7605da84ed07f1ec5426e08d813ea1331b047b1509782ae142284ac58d0785424e0aa8354a123053428a908f8cde13aa846c7390fb940f60328a148bc316542f04fc78b762ea41938bab0d7a0d745bd81d31ec61d043da8fc720f614342888ba502ae40f2839c1d5031140f65d586bd06aa19fc2f185090b8641ca7e3c32716f62ea45d586bd03a63d8c39f86ff117222dc234846f08ba2e1c4ca8b9b03ae14b4065806500b6018450a82e306aa09141b38155089a06f41f981171f8e40f409f508b87e6023a844c3ef0899421e0b0867f0a1142161d8844f0bcf1abc25f45e18bce1a4c2f05083838a42063658f62a0ff1bb43a1507d8d9a3d8a7e0cfc102ed41ee3668faf1ec541e60659048a0ef41ac2f250758f6a1792839c3ef173541c60bb8fc10a7941be229846517362ea406585cd089e2dec1d8903d1ff11eee3a287baa0db1b4c3a4506ba0c214fa380c7010e85401e803853ca0d3412c03550678ce21a32832c5c30bc9418e29e90618f3e1ee2377c6ef01c1417e3b386e6a0bb0f6c107505b829206f282cc5c70461415e33784e8a0ab104c73450538f5a1e62828c66f0d193f3e2e690491f9e1eaa827c15717494136042808d0f553dce0e88467012e3dca825c047009206f280bc15701560622803c7990f5a1a3236dc6db0e19400e0d087a68ddf1bbc3dd4fff8b9a113a7fac01500cd3f8e2b7902e9fbf029c0134fd7876212fa7e7cba507c63ec63378fb89f5302f40704f7780663dda7cfc6bf1f07146c29d4f6184220c1a50fc1050c16099a3f3c1e91ffd1f960f290068fc70da47fa47e183ca400a3edc3831f9d1f662668f8280e30b5403847d586be3ec23e9c1c31ec11f2e29490168f8b3f7c50f47c186be3f5a3dbc02f1fc51e863668fa881d700c40754795805e3e7a3c8c6350cc10dd61af8374845f0d94117421783be085a1d5c37907550ebe1bc83ae85470d8c15141ff83ba07fa118c36504610fae1bd83ea84a30784128437186be0dc21b7c35f06dd0db61af836c871b0ddc1c64747805e0e2a23cc37d08f10eb61bc83ac88ef0df423b47098e8e1c223a2c7470e891cde3a387368ddf1d1c37741a18f420682382c7a10e091dbe3d0876e8e731e843c846ed8f421bb2380c7a10e01002639c80088dcb1ce437247258e721c9236dc7950db51dde3ca87768eff1e543bf47b58f6e1ed23b6c7b70ed91d763db875c8e3b1edc38e47158f6e1c523c2c7cb0f091eb63ed87d88f1b1f6c3c647658fb61d92398c7db0e611e963f187a48dbb1f8c36e478b8fc61e2a3c1c7e30f051d9e3f187668e5f1f8c39747278fc61c9a3d4c7ad0f811e263d687888eeb1f143ba46e18f8a1b823b9c7d50ee515263e985488da71f4c36947798fa61de234dc7e50d351e9e3f3869a8f4b1f8434d45498f4a1522387c7a90a911c363d3854883431c340d047098e1e068236ec7090341002636e80088db71b6c00446d38da60022381c1c70a7a1e643ed8703029605d43ec86710d161e5c3f1872f04ee0c161b08304860f0d8418343e986f60fa21f6c37b07d911ee1be847aa057079c815501d83a6)) (q (ReplayFast.packedGroup 6 0x182c1344ce7806a0e82671c42f074133862bc81ee98ef411c63b4c9786ce0dac8c24c7798ee33f46708c9700560a1c671829319fe465c673826b1fd233f41498cff0ade33b2670cc7719d633848cb8ce7035206c41b48c97030e05b453382cb14d533861148ce0a3332c9c1668b08a32f33f41468291050633ac67f8ce3192e411c63b919719db15ec676519782da17cc07b8cfd04d61e54378872104a20bfc670cce1232b0d9c1b590dea05340a40884fe98be603dc8ca824f0e461c840f587bd1fd204428cac2d105a604448148614a32718041315191865a2db253eca7f14fa0cbc546518f86ce0d528c2c081043d46062fc80fb08f145fe09c811099fb32a485a918d19c600ec6768cfd23020da467f8c97230a00bc8bf8b670be6093c391872103d61ef4088861502660b9c1798ce6a31b0d9c1b4826304c2153c8c5c00f1ee945fe8bf827719c546268c182f499fb33f42b68ca9007633b28c0d1811951461e2f98614a30b0d9c1b480f301ee09846715181a16a460c8c0836909ce0bd41698ce6a3071a943598660a30332a48bf8ce30d4a0da435990b519fe09c4673866105e945fe1b3836904c609842a7800f1eea32a28bec2f1028d45ee1b4836b22f3012c10144af899a12ba8bbc3410f8145d61b086710f492dae8ba8b6f065e2daa8bac33506822f2a859c7270e7526e60e790b2936726e4237845d136526e64dc845f183d45ce2358459139537de24384c08c0b18243024dcb9b9605b46fb50538a2219bc35f81c721ca0d3482951718156075c0c64c53837a03fc629516f82c219fc28350fb839a11ac87d40c7818a031c013516d82a605448b5c05f00b2009a8b4c7d322cf41fc1ba4305829619c418251658c820b028b1c6bf0a2214f28b0c50f07ca114c7a350e983a2117c874515f83a211ac29f515d869e084c87144af823618b42574c4b8a22312a8adc4d3098e318a8accf6f004e095415e4c5998b211a422e8c20a2af11a422c8acca2ab117455b4fc19f8214ea803c1c70a36401a8a2c2d5023218bc1514a3ba28a28ea8a9d15316a2144c53d51538a22146c53a51519fe2079c285808902b608942af8026a0cb164c832514fa29e45442628c2f0a2230da8a8cab30a3630aa8a7c4cf098631742888c62a28b13448a2514d825e1302865c1cd219527b628889eca29719bc8035149839a04fa51dd1491852134c51d5149898a131c5205147839a426a8a2c4cf0986295a8a1c62d0ca945062698f5a81ff040c07f81bca27f29842628a5895b3145c28c850f15b144f623e84b8a2771b140e684d3219544e60aa8351030d44de0e583410d820b641b849d188ce114c4e8513586ce05540de4fbb81a617347dd513382aa0c8a864c525219243540134c599866116462c4fcf844617447e749dba266276c22f8c58a26711bc22e89d0a263176406a844ea25f054c845c0cf211544b61958213215d44ae183912b1ec541f60e98213065619d40a7907d060e44ae398873ca2531694111512783a641f2892c6752159448e89189d108b226ea891c46b08be3082858c45308ce118c4d94ba9975205848588322a1ef1e9487b5121817a070c22f910c9ee33dc406f413583a2038437386eb0dba1e7409a853ea23f00c4057511d88fa12f288ad11502b6098288dc485092944560c8911504c544662d68224a22f146c28b8ac4a22b1824283476d8eda1e72889c355031543560a88188a1a71cbc7d2506f825e12fa82fc125097d414e829868aa00f1afc803504f870a0e0c2824fdf82aa062a7e3c525035a048408f907321923f7a5d5c19d01c12ea61fb815f0a111dae869876a974b056c0de4b9ba0be03825c8c509035e1eaa5c3c70702ed2dee3378fb9211a1a32381c51b0e052d6e0928fd695fb06bc2844a1588fa3e224cac6e50ea122de36b874a89cf2eac57e8bab142a139c45b8b910a2e118c8378b86916f139c4ca8b9b01962d6c2e687ab07c622dc86a8fc716f6074c83e87430e72075c0559049031a413c5d28149211d265645b8a1521aa3f1c229911289cf2eac4ca8ba9034e139c5bd4ba9916e43544ca8fc716f62ea4273ca15116e2d6c0e8907d0e7a1eb43a187390d7e117c5cd85cd08d62e1c2338b9120921eac5d2851109cd2ea60d7818a96b72ea45ad8995116e435450a8fc708ca444e5c890f18156063a86ad0d515fa2eaa86acbab16f622dc28686c103a6436c337852117492bf65bd834515f9428e1b390f0a07b412c03348b7916e2eaa545c473092922de5458b7b1f8e22dc28d83471eee397a45cc6ff0e7e0dd245bc50d175622e445b8b909f9f16bc3d54b9f8b120f0a45bca8b16f60d1c5cf8b87116e41bc50a4b9f88c6285245cca8b16f607145d590990e7a1eb43a187390d820d1c28688b7142a3fe445c8ba9173e2e6c22c8b870a1a0e4c28f8ba5029a19bc34584e90c1a11cc24c4b9f81963f3a45cc50d142a11a422e8b871736032c851844b07622e7c263903c916f2eac4ca8a8b16f6071484c87430e721e7c1af8a15117222dc237846b08be119c28d901d17522e1c5cd8b911f9e173485180b9035e11241d88b9f072644445d2851f21aa00c421951118e72053433781a1094a13a2852c75f02ed2d6e2378a1596b603b45d58b7b15fa42940e98a14a21f048c0a350b58af207b2858c223043e16bc85850a59756) (ReplayFast.packedGroup 6 0x14a45458d71070a3f346898ca703c203dc0b7810d0de21bd4369874d0716476c1d38d50951734c454591e9a2e614ac296848f1ae235ec2508d5123c301341ef83be9a6334c42488d409a6347a41358ca7005647848b9848d1ae235ec07c84a11aa2476c1c587510df204340b2816d06ba34c28f4cca7005647848b9848d1ae235ec07c84a10222354437a91db0e9a0e2a8eed1d91afe360c2958529194e00ac8f091e9070a3f3424591dd1a26350407b8b591f1547a66c18ca723c200ac6b880f923ca35047c587510df204448f3c26b1eee336a8f2d173085615cc6bd84a119ce478e1ef8d50a3c346b46ae840f1ad1477e2ae848896b32d643a851ad9fa6109c8d651dd8a5614a47e68d1304ee329a8edc52b0a5a0f1c6c04a5d8a52476c1f28a5ca3b714b48ed40c1888a1a4c29e40bf817e030436951db898a294a8eccd7b0a5e35a28d6d1ad1ad1475e0d581b3006e062237bc5790ded47562958529229929762628a5a93d327a4289851b14b928065008511140d474e01b8cdaa3a33f4c6ae50ef818643ba8e7c52b0a52310c2888c4683e700cc0f951af9fc204328d6d1af1afd45ce8e88d6922e646b403191cea2e714b42959173136a117c60d51d1a35a017c8e7cff719b5470e2058d68a37f14ac29691bf1382114c4e551bf8a5614b422f8467187141d683a8374a0c341842f251af8a5e35ea8d6c52b13fe14ac2948a5514b2144451681d3068a358283ad0750e8145de0e986cd0cde14441a09177231b435c345515787c201b28aac5990bba16da8a6c3851f99442e14e824ea1b715d414681eca12b31d4822c0331fed3216642902518f13f4e294852d1f6f168c1ff4d81809a0efa347c6bf0d1d35e603282489ae719fc0b083229ac31b0433790da8bef17dc33882509a87015c84a49eda2ae455455849e993da27a269fc6cf0cd1341e07b85f304ee04447e9825093af134c4eb4cdd8ad633fa666c077082a470a662c54708f532be37a86e2995b15741124c97a2de101a648c6a90a0532062d285bc98fb16942dc4baf8b46100a5d6c64b0b312d962d7840496bb0a941034b598df20442534c64322991e0602683c48ec71c946bc83d71ac11c961ec83d51acd07f61b3828f06a907ee0ee81fb03fa1b6a2a1c1c522150bfe2d185bc850f0cbc57741a98e8a1f4201fc1a9195e32fc639803f050e324c65c827318ee0d9c1b4836b192e32b417f8b5903ee2d92143cc9304d632e4657828702ca00bc07b8cd102261bc437a87210e9a325c65682ff04a2150c1c783d519911c3e12887250e1d1a963638374850f32e464b8cad05fe0a1c1b386a5153e0d1454a46a586ce0d0c1a78bd4850f0d9c5348b0d00f30d1c58c403f835232bc65f82871966463c639826b051e324c66e80f70ade00bc1b3835902ca06140898cd50dea1d341c88417199100260ee8079007e0022143ccaf18ee0a7c63982870a8615bc66e91af0d4a1d8c64980f7005e04447e9824e8ec7325c6568c77053e0d9c1b4813305ce2d745d6821316011a9664b8cad06ce1a9417f8cb906b2059464980f7005e4112352c36706d22d943128bae850f0a1c6494353a01e0e22143ccaf01ee09bc6a18bb719920f5466841a986ce0da46838287197e31cc1a9826b0d4a33743008289192609a46b9800f003a06a407680ae835315c4649802f035206c40b2818b022610c437a874d072216f466485a308163312352c28718e61a9464b8cac8d4b0a1c63986a506ce0da413480f319da33342f8876319da0a1c66685f118e60d4c1358cbf0d4a324c1b3836904d2003c079801d005e32047db84d908f61e0437c8c7c99033314640874d1f16102c6644c81805e1bd463ec11302ca02d2352c6a519da33342f8855d235a32b48e38763881210c42148cd5198a01ec2ce84db08f61d8c1f646a5a37e324a1a9cced06ce0da413186010d4a0d9c1a9818509351a9666e8c93035206c465c827f238e10c466a818b0d0a05c454642878d4a0a1c8238c908d4b0d9c1b486010516098a143d047050e31f4141918c850f0d9c352828706a91a960d481b11902061c161860d06ce1a943598c8d0cc6193458b4d079a0e15ac2b78d3e9a0f341c2b68d810ada0d9c1b4860104c60a2c66c4d4382723342683c24b197e341c1458d42a39b003c00e80b0a39700540584d7381e635ca8e4c36706d218041428262a38f153c2ae85bca35b0d9c1b591aca38b193430a4fb788523eda8e1c4db07d9470621b807707d531de8bd8c768eab1d541f54d7381f20d9c1b48ced04d218046b951bf81ee03e46578ced19991d6e3ad870ca37b0b541738b00a37733642b68cbea3730dac12151b78a9646d62aa85bc9f7b168c7de51b38c4a198a8d8c55d0c5146be135836704da0d5465c518986d24622683c36706d2350c8c98d06a35b020411351ab80ea02828d4c36706d616bc0468226948f3d6c8a08a46a34f16741f551a59496468e8d18bc49eb7127c2628f5aa3470b3416a8bf2a30b15ac13b9184a34311e436cc6d90eb1467e2878a5a93af275c263896ca3371a941b486b32335467606181a092c7258c1678964a3370be48cbc2f30c4a19828c2c5f319fd3fa635681b1091e12442834fb78b463eda654c04d078531de63b8ca899ff192c30a4cfd86762c325aec36906d62d7416a8a0899db0d9c1b48ceb820a))) (q (q (ReplayFast.packedGroup 6 0xf827c9c01d001e02ba6aec02f1afd340667291851a0133ce8008cf309c20f4c35186b11f2633ec24886612022122c8148d5ca0031cdc80044df89c20f4c0d581b30a5240c467d84df19e6474c63c8189221705bc55a8511157540c627083d30d4614ac35884910cc24044614848b2053128467b44df89c231b467d84df20523402817c4a11565137e1e986a30d621834325866109bd40a624890009ef303dc2f98f7923094046680864b19f1400667d8f938a5e33d27adc393016135ee2bc85329ad314ac29690009a9f0a9417a4cf1852642d2270ccf109c1352e2a585550b6d33c6295852d204a33a68228caa89c313846614545885e16f2270c4e10a9614ce01981ee89c334c4678804b09c214cc8ea85451a9633a46618d7f006607cc6b4827d0c9a353c2bd8d349a9f17c407c856d005e40bc30a83c70f8601b40f58f9299ff03e48bf44e19a6233c402581b90d62092c27082bd040d13866988cf11ffa35fc6618c991ad209dc64c8d690ad6138264cc2912169138667885f309c21c843de8cff1af52d7601880ed00d510062be8d31080235fa2a2cd310a8910062c0857f080209ac2be901103da42d42a78d6904fa09dc6748b5d0a653216244849896bb33c41528265002e2d72299c52b0a5a14ca200c57f0b0210046bd4a5d806a35c22a0c2910075138614e82a51a1603dc127440194ba10042bf85810afa15046bf84e109322a2c2a2ccf100962d722a0c52b0a520e147e68d7f09c315fc2c08a5d1ad2192c2a085450c2a1ef4390857d190a13845458cf11a163ff407b910a990b192c2a0854507b240c252ec57f0b0215042a2857d0a5614a452e8d4b070a3f3424785ff19321384244802f07b203cc00b838f1fa21d246788d0b0e42321252ecd4f14ba00ec8084d4f88020a448084c85a2163ff252ec5410a8a13841ec8c9901f200bc5db838f0e921de42638478880335fc2c0857f19d235ec32986b10d4619a40dc852b035614a42968139028e210420080f901ee352c7e685339a1640946724401837206ac0a3857f0b0235ec67481390d621a8c33486530a56295c2618a410a52296c2a085450a5a2edc27083931eb6297428785331a9e10042488c851ad200ac8148cfe9a9714ac2968cf7204a352a8f0c03100d9477614581ec99d314ac2968d1d204a33a2642c52b0a5a3212808c52b0a5a40426a3cd631a8e35328edc52b0a5a36028ecc0ed00cd284e26284d31425338e2b9803919c5474e294852d084a1002632c3d3079a34f256ecc6515b9474607d85f90e1d470e45b838c98cb144c63251b587c201aa565c437159546b637280a099b7336c3a551739516330a871c56d21c545561b1862f0f4945062d28224a1c70e34820c3d907ae358a808c5810afe4006655902519853dd620983d90719360e0e986cd06ea3eb480e4d7fa08a325264ec64722a93266295852d0b0215fc64c90251939351e294852d07a210dc60e45338a5614b42c0857f19e640946a3453188be02f40e890c701c11386295852d0b0215fc67790251a69137e29585290a5a30846178c29088210fc299853109c2137c25484a7200535ee295852d19f240946a64d71809601b26b4c52b0a5a34048128d529abb14ac294852d18ba30a462b839307ca31126a7c52b0a5a16042bf8cfb204a353a695c5a50b6d336e36b8598994f0a4c7ba43a79ab214bc6ab400999b600241d38579194e35ec09c8d2b052207b26a8c16506b9350600790009a27168c2034c8f88ba309a638c5290862149a565c0450b060eb2370c5f908f100263708d41001210247e991c31ab91b866b4800908121b84647840f23a11b860048409074e1a8c29586b10a5214b42008d5d081a35fc2458d7b0cc245cc6b883e51516354425086f2801335ec37080091a820e9c35186b10cc210bc56546e19b0600246a08c8f1af61ac4351866122e61b846ae83a708462b2e099852b22811b865458d51074e1b846bf848b1ae2128456584371ad12b2e295852d0de7134c62b46e180ee2a2c6a88379006a0dfc1d381330a5614a426d8d711f9a344c65381e104ee03dc015816f02261bc437986d30dc200f404f80d900cd17de294852d086e136c5654009801200bc65340099b0615bc1c8874d0f5200242f885f723ce18522fbcd83001217dc6534793839a1b1429d878fa022196239bc4271fa517de1d385f10ade0e443a4877901f2410423c4009a2e6360c2b783910e9a1ea43a487210ea20e9c638852b0a5235c41c28fcd1a26329c2f986f90ade0ddc13b879501ee185c30a81c1029a17dc128824f0a2a13a419d81190f1e1e4c39487370e12451400490e2a2e70e9c351852b0d6214a46bd866109a6131c62e5041899a35ea7c2c11b039a131c35f90410a7534c60268fd0951714ac29691e0874f45cc1d38c8f151615c46988d41085e3e142478d711af612848f14d319a62476c6bd4d319af60e1c54583a7191e46b46ae91730a5614a4653802f236a0e147e6848d1a2635fc07b84110e8e1d4437c8d31022146d62b88d71092a12842188d51009a46d47e84a8b9b0647646bf8a8b1a8215bc1d38c8f0a5614a46538d3123a60e147e68d131af603dc5db91dba3b60f2c6a851d3a3b235fc54584989a6309ac8e94a8b891647946b843a7a3ba47a46a0802d235a35746988d7f082a01dc1bd91730a56) (ReplayFast.packedGroup 6 0x1b2906c04b00920b02905c6c5039a134c29f42c985922c241628b26a41313144ff5207940a131c5a5520582f202ba901c2ab040d48060a184bea3ef074c8fb51ff96660b9c58d50b3a28a42cc1b847cd859e27ca3aec75d0f9947f6187822485930b2416d8b00a3f7133c4fc51f3838e47ca0c2c185016547e680e8fad20dd47de36690ed20dd47d607f8488a3e7133c3c7c78f0a7d47c63178658a3df117c5a151ed89a227da8f5d1eb06820ca458c51eb961a0cd459451e9810202c28f3cb3f16220cbc58e51e5864644cc0ae80b4a3c700c405851d983ae061a8e9c04d078147460808264875f03dc1d751c586fa47428b4c1cf22d13f3631d8fcca38315ac8e24d6589a235927bac02d1ee9452e288914aa1f7134487d4ba98cfe2ea27e3c1a51f8d433623590cc8e070cd438147e1a2f61f823edc36b0fb533c60808cf09073071c41c4ba583a22e9234bc5130d2d4676076911ea2ff15c42db4f7984ee3de28abc365233943ce06190f2a173074485c4df78c7637da182c33b060942660e29098a1cb071c872506f8d9a0dba81ac0cb1ffd39961e883d71cc940c61ed83d11cf540a60f481e720230d54800c35d1fcf05541924fd389de10127e6c5650ac604b401383b9097d35de321906e9a5f14846974d6f8a7a1db42224d2f88fa35ba4e6c9cd136e117c60e49b39a5e26ca6b7c1570a0d273623584591399359616891489ab701541df4d47835a06940c44d2f88d611a422c89ce9a0316141e04cfb88c611ac22c89be99f311ac2348463138933de6f182731c6d33d61e683d71ced04867fd8207024240d2678c1b30362322e302826698bf072c09d48398a2614ea41bc8371072159a339c4c50ce5311e2638948988717442b34ba5817611bc7b88fd48fab1b343ea4ad1817a11842e1844489ef022c27b8404959302041124a4d83b21f2c8b589158a522e92370c6250ccd1a5e0a681c702ed19ce36291428ca31e8c2fbc7451f4d0ebe2f9824e817f09dc658400789c206ac0d98529000e123c05f83af191235b46bf8491031235dc0b785f70ca23f4c6ac465189b6105456045f79afe35dc0b78d630bee108c6ac43af800e123c1d78651092235ba328c4e1000e12842488d7f09c2001c05f83d3075e19cc29581ab0366322c0c4865102da34bc6788cd68ce714ac0d581b30a5a12440c486730d2e2b242298d648ce714ac2968c391aca10dc3394697991614ac296809b1aca114c5a046739fa6356a1d7c4e107a602fc00381ab036614341d784a10ce6062434b852b0a5214642898c428d2f14ac2948abf0a1e2b42339c4a10a1a14ac0d581b30ce606243284673894214ac29483930a263092328c39315650ebe003848f0ca107ce147835c817f001c24784e1092202fc21783af03e619462978d5e8c93144452641f3891e12441d791d30a5614a425081f31aae136c62185498a2e317a1d7cd6f094235940f9c0ed237d02fe00384911aee474c6ac848f1ada136c27083a303e602fc6b141f3a3a635641c98d46817f14a42968437081a30ea003cd7f19e6138463283a3000e1b841f0854923aa07cc05f80f9199d02fe8ea856d005e0e3c3a687890ea21be43a480bf09c10eae22e8b2c817f1de436a8379080214ac2948ccb18d6333c25084d707560ebc6128915017d1526270800719e631942b68549176e09ac85a86968a9303cc1f38548817f11e432480bf008614bc33986508d2f13843708cf318ca15b4017838f0e921de46658cb101ee1a5c246852f19ad1b860038cf30ada138463286e11a2203dc5db826b216a334a370c1f319a51a5e66784a10dc1152607c80f71a1d110e27486970db90f9e2958529026f17fc2444007807a13841d1852b0a5204cc00385ff0912003c0259156800f33cc2708c650ada00bc1c7874b0dae001c09b84010b320ba46948c9919a504de0038133092a33cc2708c650ada00bc1c787490ea6177401e84e109be32246b184190ae21cdc2db8d590b364702003c4c719ea00f40258cf309c231942b6802f071e1d2c36b81370e921b5420083ab075e010424a800702660de4295852909a616642e1845d0d9214f43cb87990ece1eb42218cef00da309461480310c4a0f9c5c1852502122aca1f3c60d0a5606ac0d9852907ce0f942a48673188e149c7f38327030d33d6286849499e735ec6604cef87460f82672c6010c5133362b88d2a998b1e0c3e34cab8ae23f9463cc55d0b6d137e01884de98db0a3c17d45f5996209cc65d44df8096476201ec03d19f111de26d8cc5199900f6679803d19de137c6bf403d9afe35742b68cf309c20f4c6368379080214ac296838f0e921d443a6874b0daa1de437c87a90f121b5c01e8cfb1956339467b84a108f211dc48a8c1b075e17d433980bf008631e4328c3d3021a135c328814d038e068436e87a70f2e10f429e4ce58a5614a41c28fcd091a3402655c52b0a5203e407b8cf7229a339263cccf309c20f4c200852b0a5a134c2cc84c71836117467a403d9aba13841e9856d071e1d4437c87490daa33cc200852b035606cc294850d18f230941d7850f0a26001401e8c11156604340c480ad015604cc0344c798a1a357427083d30ada0e3c3a886f9070e14ac29484a119ee0e147e68ce5093a03dc63c84c7176e09ac37b8caa98f331e40b784c7021933ce27083a319e6)) (q (ReplayFast.packedGroup 6 0x38641148d92a4f715cc93d46db808a1b6a97ec56f1d414bee17282d316014be614d82a50531161e2c38fbe8477161c11d8fbea5ef0be41409250983f114c60f5199805e3f8a54bca9715422c6c19b8bca961f46644fb4a97952e0d0c1968b0e952f29b41958a96a5eb114c86847cda3321f3450252f39dc20f5c1e88ed2a5d31b2497450cf8d92073486752f1865a0d0c58841a98d8e06a41ba4b15866e2f3254dcb1514ee0cac54d52e988ca433a949c5910bc947fe8ff89f897bf4a4c5ef4bfb97f64ba45f34bfb88d22fea977c6cb06e94b4622e8c0e94370b3c1738a1aa5274b441739292a5db1b2c2f152eba1da3e9a974c45d17c54b9e36490cea5cb06b404752e383a64b86366853f1f5a449a96fc6cb0bbd4b7650284d116654b6e1f7844a962b0d0c1968b14a3f718b42554f0589a647ea77ecf05082e103477e4f059e2e102c78252d9820a126296bc66f029a145427447078e0e1a3296ac1cb038a27aa967d11d0a4d4b260ad92c897bf4b3c4204a9d97be0cbc1a38a9c97bf2b7c1968bdea5a7104c77345db8b0a176a93ac65b24e94aee4b989ae8d6b06b40da808f1ed9089e35b86b50b52089c95d8085037902560e88094a0e3264422c898c812b025428c9070a1c3117c5f141a98352195a4c5c9af069a262a7c1c6bb09a63e0a4b9c97312ea0cec4d04f6585c2134c09d43359eca4382199c333066a2ab24b9c32f068e25ca7a5c1a922853bd6779864b1de93d267778f4b0c9a3d22553c511154d484e0e9853e9ee31eb434349b19ee214f23c7c6c50c5a13143c749ad9362484c4d682e112c9484e16c82db12d926c6273898b05ce25824cfd0b119f626c24ccc62f059e484a4b1c99f12c60b9c16a8998933f26b44b682cd133d47ce362845923e5265e4cb8341068e25c24cbc97d067e265a4e9c45913a54ab628f8c8493af04cc4eb492ba55a244c231892aa5a34a4c16788269db73b8c77c83cd1db54b3e48582cd11a54a562349294a577022495d52cd8d8e0dc2965c58507894b26242850aa58f180413252c58196112a961c5131809484e3639212a583120425e4c4f989e146c56152bf83a6071c0e689dea57b2a242888a8ca57716a41134c0b9aee28ea5e8c58507792aa66058aa906762f4295ccaad0a26301a95bc11b02322ef2936d1bd24d94ad6194833f06822a7a305c6010c154ac695892b3899e131448c4b61899e13145b052b19296130c49152af899e13145f252ad88b2114c48844038b4e100a955c8f310aa0cfc45752a980fe01f40de52398c5a0e9491c84b0a54f16a41115201a3a64802630c0890379309e6138c61098630ca613c4cf098a309a952c4c5023a3e1a951c495093a17fc314460b8c161262950c8f708a623ea94fc12f0c160b0294ec51f0a054a6e35d84d30a2e14ea94cd15d1ecb3d948334b8f8a2e14445c74f878a2605347c35297870a45bc4ab529588ba28e2949c82d05aa2302948c78107c1430643e887b0acd1db622c83a50a7e1db4860528f88d64982946c5cb0b9a1abc32d8125237a12fc80a801907811116061845908894a2e0e8845f0a7d4a2616c84e6a50f0af415d812b1f7d04ee35f81090a3604ea941d283058111fe23f84bca38b07848e2503fa07e14ea942c39309394a0e0d68324a503167c2db527f82aa0d441298320a4fb14940c7522783ca07a415d413b838214ec3cd87990dfe1d7c913813a8d371e3434d527b8b3e16e2621c5d5188549e63068498a4ef29dc1a38b54a4eb159c8dec385070212e28ccd1bd2331182e0f483850c16159a40dc8191036159a446c88b111a159a939c257057947c616791f0a4e309dc71b4b4b899e130c5a5526f8c161262936c12d097d196e23f874e8caf196c3488656a4d711fc25c526988fe3e22933c157031149960e38974a4c7049488e5261930a11644c05249810a088a79fcf491e6e0f3479f4d65823235927cdcf9b2291111608e84448e0f1c1c0ba50c582364312307c60f249111161d286310889497e268925d8d7e432a92dd25b08c6116459b4ee19de63b841e68ed6a4b72cb42298b2aa4b31eb482852578d8a14fa92ac09514d9494e1298f8ea4a304bc160524f8d421abc330524d88de11744c24e3b9bca38ec750524b9d26377c13b8e32a4931a2434a8654a48f1eb43474e3b84ee38ea83bc3c91ce11dae2349076888b1dac222524599ea3a42921cf9b027d47e628d834723f133d667a8e68a0df06b41604faf8d9a3ebc83752418c5a12c291fc6c90a7d41de2c89076a45f48bc37d523d8e520a8a91dca67068e2c2a91cc19d088947de267845923ed41de2679076a46f0a5c12c8358a46b13442698be8a0ef1b2483b45db8762176a3aec10103790f763ae83dc9f03134c362813f1f021952919c12f057d457e1d28f3e89ab13448af407189aa01c2918c4d3240d48be39382a2a45b07143e0c3470f8148ae3108660a4531e3439e4b878a4a41ca0cac14d170e41420a0c309052d04f60a081950279489e0cc81748e071afc3815225916e0e22911c30906b12ed61698bb4a4431b1c862521f85d228c290ec053040d43160e590c4a4373a348188e98a40b01fc9025219943e0b0290bc1610649485602b8fbe97f711645fd520380a6480a859c6c7039642ca4e7c9cf08a62712909c37103521962908c4d109a630ca907c00d002a) (ReplayFast.packedGroup 6 0x16bc11150ed89ea43b2880c639269921f60e78343012621f2841c32d2105065628a819494fb0b34880433394fa4ad41998a94a77b108c17f4cd1a08a33429ddc4270b794ee60878f4aa1eb14ac87a53b78c0a09a27e9c49d1fa612629dac41307154e6e11c8fbea5a712dc1e240e3861609a206ec0dd032e038a952c36302321c22944c1ad06412e6e0e780bd17362b4212bc63d057e0b0412b82faa47f1b14952409588ce0252630c6bd20cd087e10f808518c11cae1728fa68e2b451410687150e55292e268853e80e307dc038483385ba0ba42734831906620c401348b991724a2452548b985b60b9c508413d827a072c45c505581f648fa783cf0720aa3a02783c40f0832399a76bcf071dfe0f4477d4d558832104c6aa4bd98ac24e6a59fcb3f1b4e36ac2058da8967f2cfc76b840f1da92cfe20c92d2932b265404f4b119a2610ca587cb0f167e0cbc5884b0f868a0cac5ec47cd8f9a2c3a97ec56d25f9487e172921ea767297c1718c08a7630b8c53045b58abe15442da533983ce4ce29d7cf891ed14eb66bb8df724291d761b481270eba4eae31c82bc84ab095415c53a9a206061a65fd045197d4e9e269935182364d429d1c12306d21ae49d190a0a74b048c1b48643242a1ae49d1c2c105d60c646784cd7a08a335a369c1df00ea1b4a36dc1dd0db5400e29a9002a74310dc1e784a1183541068208008a16311948585345805e374a7d9c5731f65056e0ad81069f5b4d147d692eea73f188430d8566a73b0a3c0a34fc1838e3f02966c2891f1d44f60af913c8f1300c43c450d78d16435c966538ba716113a9cdc5530b794e6624783e0a72f15c42de539582c219fc190518da31a0dc29c9c6371fad4e462ea83bb089d1dd61c185710ee94a767a585ff0bf606dc25e523381da10ca89ec15b004d0ff623e9233227a12ec353863f035a04b42b383fd0a150fd61fa929ca71f43641b8538d8b4610129c5c1b509812bf6224844b0d522bf29c4c0ab086542fe0b090be8cef19dc33d8566a70f17343d553858196113a9c1c04d26dd4e061198df6a6ff16842d185028eeb168c2b347578eea1d5a9bec5e90d714dee13e91c08ec31dcc3b053798d9e4d2a9bbc04d07be01b29bac03507be4bca9b9c3b120694dc6214808301614dbe019806c8f13020c01347598f121d629b6c07d01061eaa9b5c42f01654da631b874ea47f17e4127507ba47e41ec25850b18d9214f2826c5cd209a44a27d7c1d31f5d267e4cf90b108be303a9b3c3690c721ae25b2c08d16c94d8602b9360a6cb18dc33153638022007c0585255812e49529b0c58d07814d7e31f84bea6bb0e1424080d0a2330c4488c535b8c0a098a9acc6070c061ae29abc63b0d72181c2604f4b8bfa17ec35c41c3839e1b1c7a5837482ef070c1a7809302ed4d560e79059868a3d8a694c0c320b1349e6948d2703794bae36581d308d24baa9a9c6350c66159a9a8c2e30e012b262d28ac8a69f18b42668658a69b0bbc850534b8c6e19829a4c63707623f5c0da844ea2cf073c8b380e08e0345243808fa6a483046c2669240a68b1b249a25347876244c29a2c1d108de14fa9a1c2e71f4d4d061b482f90f8a32ca99fc637097d1bde14986f6a67b0d44899533b96360b9459952398b121ae2194cb6b065113262649238a673079411f50e7a1ce0b0209bc49d026e1252028c051077d4cde0e78f6286532fac1948bd6a5271b0c94952398b861b0c2c885e50f661ee43c2876f24714cd62af85510b6d4cce9998b6f068a2e22999c33d06962faa998c385092942762e192fe90fb4274071487b90f621f40134aed844a08fa143caed050e2bfa979c04d00d548660e1834f01260652895c3410d82463489b50ed8b560ffa038c59700e142062d085b68e6304bc6bb8f891bee486238dc6c703a63e9c26790ec845f048c17d41158656084c36585c5022a08bc0cb819b2255045638d87190e621cec18381932101043e003800880030454000810ea4e72f0476f4ee183b245b40c34edf9dc24bcc76f83c91dc93dd62b68f7488ff18ec23f526b8c7a49ca919c63b24d5196e31d865aa42b190c9194df78b1a4852629c1291bed1c3e1c08c5283c3078438750ff86d643fa883c059220d4cbe2ec85cd04892f069978bc117e54cbe16582e517892f061698bb297632f0416982e517612f065e082cb17d148c62c98597185a144c55b52099d3208247055207a40e48c49045329a65e4ca45f9532f85ca0ba4514532d8d8a14ea995c4b5092538361048e0ca6530b8c5255327801e005c0364c47a4b64b7a41fd327188e20fa993c4d3098a20da978c5671036131c442529f966e117459d4f41963a4bc45374f3ba53e3e22796cf411e5a0f4c79d4f4187b20f2c7a0532588d2118c22c8c3c9e6f3cdc991c41d1b894c86008801900d93c0e79283d71e0534060268d00a63f050c0de531d87960f641ea8f40a63737147a284131e6d4c661d88d76a62f387c1148d98a62b0f241eb8f10a62704fc380836ca623012c2c34dbf882236fa987c4fd02c54c366c9816d1bb14c2e6cc840b1b2d4c266c582291bf14c1e2c98b169333165c4cc47bb8f764bba982ca29098e2fba981c6c920c7418c2f143aba5be0eac59852df8faa2c6a3ddc7bb25bd4bfe97f9080a6034a5451f52d1a5a2305297fc7bb25d9469e03d91a69c33)))) (q (q (q (ReplayFast.packedGroup 6 0x23ce1bf90231cd9236e31c82ba8ecb408c3b248ad82aa0c7243dcf3f07920f5c7a14765915a0e043b2837f10f60dfc1c08f4307ae3cfa456c37f1cd922567368e7b07923a3243dc3c91e7d2146204882d8aa2157c2de47fba56a46423b4c6bf1f0d1d9601080250036004c460887a8ebf0a3c24c470384a60aec15c86a7251116d6353869d0cc914e646b8a6912991476286851b0a22502a20fc38107064b120c9c193121d037e0e880de83271afc28e88510e06115c44a8365105a16d420f93ed120614443b2875f12164fec47f87690d0e1f743cf87390a7a14e40c987b1894613a23b4c41f06fe0e14a0347658d7e0dfc1c287a50fae502220fc7b1083d16d620f85b5120e1474428837f0706504c47d845f0ff602ac2928432883f16d4483841f28264a8220fc8f70b6a241c28e8851083e4fb448183832826458447d441f91ee145c2da890708ae225445688db0122504c47d90f307ca1da43b2841e91b70dfc1c08383263650041f088f2915b1474428852112051ec628e94028b6b16d428688ad11b6115c44a85c50d7e1c0c2f187b10f5a1a1c306900c8b6b177428e885127da240c28888ad06fe0e0c9c485b491b70e041c1845d282122b622b88950b8a1fec0e8846f26051c0e1c183850ce24fda28ec82d0a3a242c35d875f08ae22541b28383070a071c28d87030a761e5c3cf87a722ea4fda416c457112a0e041c185c10b8e112447d4703898a134c47f93ff1059147638186bf0a3a240c456940111e623061bf838107c122b69fd88ff08ae22541b28f870236047441688c10c7240849a6470388ae22541c083830176030ca0887fa8a3b14741bf838107060e1485f851f0a06413c35481af08a223ec381862509251c0e46d833b0a3605941c08383115a0d5c3818f0f086e3c5a28ec5b507020e0c9f781c70d7e23dc28e8457112a0e0c1c288fb254214f43cb87990ece1eb48798903217e4fe446d541387020e0c9f75411a58a23ea22bd3350482115aa07c52127d950361568206a0c71b2422e9062a8171fb49f6880aa6630dfc998540588be11bc49d53f5898e205a71cce9f1c7209c472648798b864b9a3afc381070a18bc31688c114d223fa22bc4570d7e243a22bc7fb27e623eca0288f708ae1d7c28681d110f24fd429e48798ff6501447b809710f15016a02875f8ff64fcc47d845f0ebd4fd63ce86eb21d11d7e0e8837f070a21e448786bf27ea1e643d6875f10a24fb448185110cde502634394078c1a126a3afc51b0ebd4fd6872916327e950169f988fb0ff6117c2868879121e1d7ca01c52510a11d7e0e886bf0a7a1e643af8383070a0d3c0bb9219200e0524481866d0a1550061c284cf09a2130c485882d26d223fa9ffc381070a4ff609284baa7f718dc8de53f98676419a9f9c5d927e54fde46d866f217e240a9fac90327da21429f9c3810706035422853f1835a06940c553ef8b9a11229f6c157209d4fae0ea818aa757094c9d550278c720aec8139286a7d30bbc88753e788ca4c0a0a0c14105354f960ea9134a56b0d1c199519186664ad48c853e385d20b9451a53e1801e00340be816284eb4f846f382751ba54f86139827f1c794f7e21387aaa7bb4f6415f53db84a60bea9ecc5890c8632a27e0c14b0a320cdc04d8fc0a7af0cbc83353d58b1218dc654524789e21a027a2c4fb09353cde2e68d008f83146c3e08347248e1cf22cfc59f0b421ae26ddcf451e6e106c6dd53d389a6046416a91489ecb0d347b24f3b8c863cea9e8c34312f94eee2d193cf0ae217fc9dd84949dfb3bf478e8eff083a36ca9e7cfd32487109c24e4aa9889a4eba54dca9b155147be8f78986a36315348d850bb8c62046c92190baa79b4944082c1051f114b0631b92c0a7971abc350866887f7033c1fd53c99d32193474d53c789a6280a9e2c36b019a022c0de53998b1218dc1e25393883200b41c65323a592149a7dec4291f79480e1c083b724d2159a243c381076e04a425e84870acd441e6c784191c8d3716727864b1ca137066e28dc09e8b105c99145ff8bfe1dd26e2c40b082637126e0cf45083237021fdc3fb0f553e6e26282e902363e6c92050ad8b9a4b2a5bcc6370cd12dce06593868e2b071c289853c837f0194507824116f206fc27382fb0b260ba42698ef8837f1c540328a0f04822de45b981bf04822de40328a0f0e2a2dcc85682c30cce42d47464b73839a1b2431c84c716ea04bc25e8d77142a4e4c23983a316ee2dcc22e85c316fa458c288866f0f2e35bc3c5819b09d142b61208b790e2a08040328a0f215a480c0df81cd0d9214fc8658797033a046c3b38b7527262dcc6bb85c321f142b61208b791dde06fe232845d16e22dcc0df844c8e2b07d40328a0f04822de45b38ffd1ed20bcc16881190b16175c38a84e70d9242b4865845d270a2dca856c065141e131c3338b75273212e238ac065141e0b445bc85930e29030622f80bd01813ec61698b6691574e7c9a541bf8a5a2df445688ab07c60fbc1f98b770cde14440df87970f163ec484790ad14fe05245b481d701560d9c82590c8837f0fbc5bb83f316fa1444065852d0d7e22b445588390a7629fc0df81cd0156283c8b59107023e44d41aa525783a2495a9e1c123243940ee81d8000a4a3190c92853c187624e129d7d3af2049495692a8980a77f191c2cc45af811a) (ReplayFast.packedGroup 6 0x1314286838107061fa4408901f0a4a147c3fa88150fda202c1b1811d0c62071c337814d08862014228c44b089202e42e0878c88871b2422e85c308a10d7e04a84c31182244204ac35f01290fb61f684d30a4a205a1f6c52510d10d7e9ff93fb06be0fb4460844288a31e9c3cf87148887134c49143ed86fe0e04450435f89a24ffc9fd84cf10810d5e20f893500ca201c22f82cb1f5d025628685630aa2157c2ac835f064e25341ab894b0d764ac42698837012a217c290900d128a1834337819303a60b9486b4095929a1aec1c1838507da42fc28f88e5125a052c04a84e287db14342a1435785420d7c1bf838508a2064c125850d06fe0e14459835724f225144a6890722ee407c16288ca86bf064c1f6894b06be217c28685630aa2157c2ac84d3106e110c496851f0a864ac2221c35f10be25341a3850d083e4bd449a43ed86be217c150850d0326253412585630aa2157c2ac83470fe622cc1f688cb203e20dc0849137221238c21f6c6c1068e0e0c1c2824d058a239491690bf0e861cf44a287050f5a19bc0ba82770d150d7e28685250a42253449689450cde0d7c3f988b303260e0c1a0841f126a0f9472b435f929a1afc2b185510abe15642a342a18a1a158c2a8855f0ab222d4150835f0886217c4a68521128a1afc33783ed0a8f252c95884d3106e07540c3900d035a0554306814700ca239416188070326074419790d687db0dfc1c28499129a158c2a8855f06fe15641c083ed106e1296268881e87db18343f988b30a4225140ea93e903260fb4465444386be110c25284a990da149449944a586be22d422186a50a8e12a425284c510d112a645a835f08861a942a381330a4a131480689310c4a12a445846a5804a006c010801327ea149426388308a8f14342a388590a3e218c337819303a643722a3c50d03aa1494290892f201a061c35f866f0c1a055434588e121a61f5a221c8b506be110c2a384c5098e20d4420895f03aa061c0aa86a511d520d645a835f0886151c3f984a9104622ec0ea81870326055419788a889531fcc2b18025095209940c98341108607549f447f38c4a4032352c32f0325151e262886910da12961bf838503260d0442484518c4a12621afc35f098a1292221c6a50886104c22844a586be0a8428685630aa2157c2ac92b309a61b1441b84a5125a147c2a1c9450d8a253403288072432221a252c1650a1a0e0c1c28409129a149c85f88e506760c1433884a489c7019440343ed858a45da1afc2a10a1a0e0c1c2835f07da251485f88e5129a19c418286bf0676129639787d7201a183434543ed86be22d41f68385094a12846cd44a5870236521f6c3ed02da0e0425284a11bb512960b683851bc10fb62618381070a1a9403b8451005a104c1c587490ea61de41f683e90a8e129478684371e311296250847b01f237c2228c37f07020e1478084a11df50d7e27182a10a1a064c1af893508a2107e1c08383083e4b14403441fa172504c4a3435f916a053427181930a1a131c261835f1076107c41a8913094a1b342a18882883f4fcc20f87f32172504c44f435f898e234c41d84c3098e14341c0838306be02e4225883512261296032880488870e041c28db1094236d21afc6cd06be071c0a68f6307020e143a1873b0342110c2528f0c91a7131c0e3850d01761ec44a1883b2172504c4ad47b186be44443d844e3854222d428684e3032522861f0882e89c70dfc1c084e3129a1cb422c881f87c22462396c3470d9a071c29e8799201a1eb4306890a89c71b341af81c7029a0e041c284c710761a9440f88a11e1a129427186dd0e5a410a450c443086e410a40fc6a507020e1440f844109c63c3241dc347067e257c42188bb0c4a0bc414d481f833a1b341af81c7029a1cb486847b18e8642623c6c1a10e161e9c3c687b08e5b1a941c08385086e10e421d8f0d0342128c3d346a587020e0c1c28f0909423c52228c343110d0a861c08383070a29a48de84bb27f64ffc31586a70d5e045c0d681b50a1611445ef88d305421cb4393873b0d4a21044a9893f103e21a40e0814d22ae228471a8456903f4fec1c08385097606d41c191bd0d5e114449f81ad0d4e142c4a993ff108218ac08b88d305421cb43cf81cd0a4a24c44af845322c51a9645a8381070a29a49fd93ff097606945ef81ad09a61a940c388168d4b4ffc2698381070a12ec0da8383237a1abc2288835035a1a9c285883b0c56045c46982a10e4e1cec39681c7029a455c40f86a508ad234e1c0838527fe4fec534882709a6234a78bc629201938d6916895e9c630e0c1c2901902ea33fe47290bf1289243e360836e82eb07140a68174921719bc360868a86af0e0c1c290bf0a420d5a483c5630aa2157c2ac8837128a2534337912a916b22d4135835d105b149441644a987020e1471a84a11c5d110e3c584a10952110a45ac8b52019150e0498542916b0c9c2868563004a15441c183850c1a243c31488bb120e099413390bf116a19bc48582c305de208c0c986c103964632485c6390aa2157c69f85b6920f242c483490f851e0a24483490b8ac615441c2828f0c524fec459890b094238d2483c37f1c5a241c48593451ba60f2c1c18e291b1a38c467f8fe12769242e1c08e2e920f0e1471a4903886202d247fc1b30d7123ee811837f005e39b247bd0231bc5)) (q (ReplayFast.packedGroup 6 0x1fb23fac52525091fce28a8d608ecb211c451876506b20a8c44e88930f1e14543f6cd610fd3074c449419581221d943c7889311461b043f4884706b20714151819511391fa644988a30d82154c2b085b7085202443c780ab0fe2073c99b87430dda43a444d85cd0f5602e406d476591461e3c44991270e7a1eb436687e9108e07a40f3851b03261d94336831e8fd31e3c0f185530ac2090c45185b717b217a407487e920924f7c44e85111cbd1fa63f4824317b202ac00f889b08b2225c292839322e2055c58847e98f1e078c72c47a783a64bfa3c7c86f11260d14451478d83c6397a3b6c1e903c60a5a151c16105451d96448884711460714196867121b91cb62e9823e8e4f1b1c8b346738b2619ca38ac51d0cce18e417946db82aa0d540c746a5838e146c996469784ba0c92345c01301da3b82201c5d9080519ce0e9845d0b86008232ad34f198a49021c2c4c70709194611982448bef3e641c6456388de11944c1455f8c6a163a29cc02f01f246bc1c74457834e06bc8894383806a01aa1c0c6cd22cd0dfe293813686af160c36d42c59b663c740b78df2854707a40f3867f0649064e28d868c804b0354065824280431b2c83a401b8ade0e3a009c0130bba4cd2009c8c10042006c009819300d60e0481a8357004a0dfc1c185391b0624ac28692328043158c4068021123e064c1c08383058a14e2010c563101a00844678357004a157c0328947107a18c408e91490df61bfc393873f08ae0a8a2b1c8c10ac5115e0fb889f0f42115a2b1c0130036036403544458b8e111229cc357004a0fb228ec6cf0cc1008600980210036158a1f6c6cd0a710086010863905de34fc1f68d79123d0fb601082ef07020d5c012837f1db50d5e0c981d30ca217dc1618021004a0fb428e884306ae0b5c16592e11176235c1958123275623ba28ec19303a61944012838107060d149708ff908d6116428e851b0a224b1442e940f12710b1696282c48ca3194400d8013118201aa328c5f70ca219cc0328655104d19ce32888c50cab0b2c0c94651832600842fb80250ca220bc80f910105ae074c81088af27e6094c48988df0482247c22e92e1065e249a328c0210bee0b0c03282d70dc2208a2fbc1330036004c2b1c8c100d9157e9fd80208ab31afc29d45518c5e0b3c32a45479dba36ba2a1c1cb25dd0dc635f834506e2407229cc651242512a622e887887db00943b242c588b211a449d402180420b121abc35708d2256a1c2c11b18bd0d7e0e6929a86af1164a09894280430d7c012802106fe004c1c2835712be1b141f689270eca408c24a80650a1a20547b984a902ca024c0578d9c87db0d5c4af83ed06bd12962e3876c87db165c9ff894d0c5a1b1401283ed0cb2064c2fb87d087db0b940c94357894a1afc1af813304d600941bf838507da14e442a8765092a019428683570fda23ec0008f730dea1d341c588f28a7321a49ff885f0326165c01281d305ca4bac3c7886708b2504c42e44c185ca47e2252c82d2661107e1a88fde87db009428d86bf038e14ec3d187452132064a1b8d2590f310d7e806802506fe0e0c306835f1086257c0e686c506e220b49f6895707da14ec2878933086602ac99a881528264a2c4a1437186be257c3628843039a1834012886d06e2143429d83ed8f361f241f6437186e2115c452841f0f9e0fb617483ec883f1b140e6802507020e0c1c2879f1072255c827850315fa05240d686a71286455c260811b12990fb6362802507020e141f643718d8a07340128381070a0b9c1b883ed8caa19cc317853886e300943e787d10f3e1d1441c8371252e0cb4477435fa6620094286876503260d147fc4357804a23da04acf710f31009699883ed004a230404a84c7098620ba04ac35f07da23049588025012a130c0c987f30122074c366841f06ae0dd43a194130e0a24ac292851f10aa4aac34b891c883f0b5c457435f87da23049588025012a024428684c3123e1fcc20f87ff03260d5c1c0838308ba4b1448943578a1a43443ea92ab06ae0d7a20fcba51faa22643ce93f30dd643a448943ed87da02540108f9487db107c0b293ff27f60fb220fc09500424672012c1930abe15642a88563004a20dc1bf8381094900962a18025058b158c2a88f16804b150c04a88b3012214342b1802507060e144a68341083e24d416288cb203e099c85f894506ae217c2a3872d08b224621abc18127d10b1620f893506ae0b1448c84591f5d151e1a3841f126a019489088068a871b340e9850d07060e143f9900d129618344a682e50a86217c1a390d70ce219bc67f454385ca1b340e9850d0a42251433790d7068a221a271c1d5030e110e0d68146812b408c04a435f915e0b1446242a19fd60c9204ac85106fe0e041f0809509860d7c493851f123a19bc2928855029a127c95884c7105e150c0e386bf0542092c80f88c5023a110c286941309c6244c22f868d0ffe1f741209157113111461ed8f3088870d7c22184508a870d1c0c94443812a0a84125844309c70254261850d06fe0e041f085250a3e249c42a84e31239110e261837f07020e0c22e846f07c2244c962844288a30254150824b0a1a0e041c184c5098e130c4ac883d123e149428f901f12b6219c4a788cf0d7e071c0a6866f06c60474032880d09c61144a0244e38e5a064a221c6c9098e) (ReplayFast.packedGroup 6 0x20de8548bd88c17153c305467385ca19ca41ac345121d20c606593de905f11845cd482d805a4ed2415c1cd1495208e63b93b8903714ac94e481983a63eb2409ccfb133d11162618444901f40a408a469782b21a5a401c58925a5038e08080e284ab049c12a480188463eca3ffc43103090fee2e883fa81a3004c115819501a11fe6956849c8c1f1aec30747f183a226c2305c5570c151fbe1e3928e894b130c252413b869a04ea3f5ce6519e91f7e17392208faf07047c1478f859a42ca3c6c6c723e11cd635382c08d07045419391268c63108c5b9424d849a02ac5ec424d97b204740eb8823049a149448681e7022a0654318835111b2062410981571d6a144448046318c620452126c115064e4344893850d0e761cbc126863186aa0c1e0aa8188849b143408a8327032a079c1a8828f031205240ab8801042641f475c83070d06255208ec1d7022a0c9c08e888f049a21fc055887721a2143428892671111093608e888f022a0c9c28b90d110ed04760eb8115064e0474447824d224e21da126c19503d20794928887303ee31dc2b285530ac2156c39f87430e761bfc39c87191a5222042e680cb16e64f041f190c108c6359443f881b20f21df444481490a22423a08ec24d022a0c9c0ca888510e607dc08e863110ee449c165923d0e7d093643b824d022a0c9c7fc850d03ae223c28885171112405c43f424d802607a40f29251110a15942a985610ab64bc4262824c8e671194868471d81961eaa275c1e903ca0b0c16588db117908c646884d3104908368938fc3046105de2898fb8822b0654115824302ee04543ef87f1041a065438e8733042613ac40647338a36213238ec51b109d13ae3f88177022a20245ec87df0f1e08340ca91270e761c6439790ef20f2238c8ae885a82ef1e3c106819503c6079c3ff8bd9032a1f7c08a850d045620040ab9171048504565ec87df02ee236408a878f0fe2078c72f852311ce074c6b041778f1e08340ca81e303ce1ffa08ac1150f1e1e3208ac1150a3e2f6208ac20d0fe21e3c3ef8177032a213c430884d0cde084c896814f022a1cd4399872f10ca1ce438e873b09d643bc3f583e316e6216a0bbc7df0f1e1fc4106819502ee240447386c1253105de3ef878f0fe208340ca866f029a1fbc46c821322ba1cd4399872f0e0a1ce438e87d702ee13ac63087f907c624145b990ef11f11fbe3c787f70fe11f7e3c787f103d2079c151831d0fde055440187df119a1ff442548098a3620223efc8030fe21b040f481e7063a0c7c336815505461e3c407868d0fbe1d14165890e901f1b04893873d0f5a064c404c51110c1200e3f788bf0f1e06540f181e503ee37fa3c7c7f1041a07a40f38345069e1e3c456884e8fe308340f481e7121a1fc4195834311da22b443547f1841a06540f181e70fe207dc46a87ef11da1ffe1098e168fe3078c0f28dfe8fd71b0499b90990fd50936880888c845b06541158242841b1ffc0ca822b0aca07a42a9856103ca156c43b888f10ea1b0419781d3224e1cfc39d86ff0e261c644068243045a3a946948881206a1fc492883b110e64304165824d1aca3a9c438881b05e208342cb888a8fe3004c00c855b078615940f185530ac201943f8422d83c6079c70b801303d207940ca81f710e649442b285530ac2156c11691750c560b0415d811702460b0c40c92f1027d2006476851111cd1ffe44781e903ce0c740aa88450ffe0d1c43b47ff83d2079c18e8155054621dc44488450ffb14543fbc1c51ac11fbe0f481e503ce0c7c18e86a720dd1e8608d86bf05d218b47c091490d0a40fa3b2d2091c9517962c985e48dd315940f485530ac207942ad92510d120bac176883e8d1307a40f292510aca154c2b0855b2026236c41f44d5824a4cfa0cac195101a079412081e70b9e08fc05c81af034e13543b281d11046038416186e90dd60e043d6879d0f42243435f90e50a7a213c286818b064e243435f914b12020a8c34488d88f4321dc0f188f526c6025c6cc476589aa06544068241102609043fc86cd0fde0d141b990d10e7a143428b85110f5a200440482a30fee1a26338801900221a24306928500d513560f281e7032a20342e7823f036a069c120801903c600443d087f90fde074c36684d510260d141b9873d0f5a1d94297851110120a8c72e806722fa0d5226ac24109aa200c22c87fd08a620043fc86cd03a61fbc40782e51f4e1cf43d68813068a1ffc2978765a7ae35843b247ff84821fe440782e51f4e1fbc1a2873d0f5a1b347fc850d0a22202415187f70ce21ffa3d0c1e503ce065440685cf047e06bc05c824109aa1e82413c6c126a91e8600c81e50022119c0e8845f1252220447c86cd00ce20ac49e9101118e1e84165882690571b340e882e50e56209e8b4874310b61bb406d8091170d208e40f81e31d21207e0f181e51c8e0824703481d9056131c47e4817817a459a40ac39307c120467198e4704de377a406c5530ac216da405c489092d201e0f481e71fcd20160e990628fe34bc472e47ed8b2a00823f4c1cf25dd1e3e43b890d067223623b2c80905461fda26ac0d50bb24ce20cacbd911461fb444e82a3112219c43b2852302ae224c360878f0fd23d8c39e87ad0e861e7c0ca9073103a06240eb87f109aa225c3ffc393093a183434447ed9146144445188930f1e))) (q (q (ReplayFast.packedGroup 6 0x21ce26690c490e30754221907290df1454426486da4a20f12435c47d097521a61e283e090cf148c0ab90aa90cb145490c48638a2e42c2430c1d70156149442fc83703111cd693f82530d061cd242ec7a30e8a4d0a42dc2ad0c89216673182771c552156069802690a70bac887485186864342054c0a923b1213e290815727d521360a69057245248b23adc75b0759212e0d993a490931abc3508662908f145c9f346ef83921bbc94945858b0a48e2009c0131155210e009939e8f13004c3c44677802619da1fec01307f92106009913c907f004c9d448378026440a414c01326a5209600990c29043004c77046b580261ad240fc013188520760098a4c9013004c8b547fd802645b2063c013018d1fde00991588fcf004c864477b80263fba3afc0131f8d1ba600990148d13004c3f3468380263dba2b3c0131ed904b6009812c804f004c01345618026159a275ca1309cd0df62948d6919a6331c6658ccf086e1dea151c4271f6d08c630384f1091108b6016838f083a2652109c48f097107860ca822b03c2090a0fcc3ef0e39078600881e10426065411581f90489084e08a832706a20a8c422888f11121ff443b41f9822a04741ac41e386ee4e4c016906c816b02d449084c5122d02d626784c3129100660f481e505d6404a008c22d032a08ac08a8231048a047400f8011003202d40f0828f120610bc24e4019832a08c400c81e105d60bc411681e703c607dc0fc88d100ca230c2cb84cf1d75078e08a823103c20a3c00c8133032a07a40f181e503ce37e46fd8dcf1b163844109802b1a0d08c61168019032a08ac0f181e5046207dc6fe82cb1c1e019440f8245108e23c2118c01903d2079480981e103c6079c11881f9822a0c9c0ca8213117a23541a882a3109623343fe88be83c306541158115048a090c084c11d06b9008e8bf86668033004400c81f902120df40368195045604541218245023a0a3c2b2802306b20a8c24481e1092e0e4c293437d821206542b0821303f207940f184eb24120df440e82cb0d0513ae0ca81e303ca392c6fe86e903ee1a0a084c109032a08ac2758242821306542b0821302120df4344882505ba229a344c2d1058e2082341c825098e2322084c0110032019c0ca822b048a06540f181e51bfa07dc725811d0d12375441288a70212212a2b0c01903c6079c00880670d0613ac118c2311c2913ae0ca822b0ac2091427582fa8d0704540ca81e903c607940f38df91c4a384c710823103ee38541478dd11ef2389a2b0c35d022913f60e5931286fb065411581e903ca156c0f388db05724a1c0d686a7064a23a417488288463078c0f281e706f907e60f481e524a207e417981e503c607e40f49251032a08ac2b28245049a1f146ea8e4b1c5237f472781f71fca3de472841f983ca07a492881950456078c0fc8245049a1f147258dfd03ee08c21becdf9041238920fcc1e503d249440ca822b022a0a3c2b0824483c313f408e811506b20a8c17e826b092a149c341875f03ca07a4928819503c6079c12687c51c9238a470a8dfd1c9e39041be80fb0bf208540fc856d03c11a0e00c855b002201b42f48831252113f627e8bd88c63019467344fd81e207a408e811506b20a8c2b280230912078c27e83930916123c14b9379023a07940f4811506b20a8c2b280230912494434182c30a560d9c17c812501d2416c3184683822a0d64151892510121fda318c1e503d2047408a835905461594011848924a211cc0ca8837101218c445f890903ee165c75546318c621a0a41bc115064e21ac4ae890d11aa0714267899889fb047408a83590546159401184890a5611cc1b3832703d2078c2a9855b09fa14342468297058620dc178812501d201940de928d029220c4900862b0fee20fc341895d23ee250241fc8f91212213c2cb91f28d07045419386830e861ce482b895123ee24da3fbc115064e249442988f10fee246a41bc1e503d21594011848924a215869bc82f889fb04541ac82a30ac2006400f801109fa01b22b0c49d024a4e7227ec3e101da0ec4588411d8aca008c00c801f0ac200440eb811d00da2f640558525072610cc07484950312351c27e8489210a101a275c0ed09d6075c41b480b805a0e2a403cc7719d206f2275c11d09d604542b280230ac205540be81570d02203c1479379101513ae00c81d7022a07a401181e511b603a4126813109d644d437083548d5731dc66c8209196513ae0f181e5196a33a4150c2090011093631b8d3e823b20fc08e824d03d2407c0ca81e303ce1aac40380e91c9e38944248213035a0a8427546ab822a050c1788355101e1aac07493e4900f07a480f8065032a201c0fb82091086230a403c19503c607940f38dfd1bf2084c2758feb100d13ae27588d8907f019412681e903ca20fc8098847108121260ca81e303ca079c0048e251c1e4f9410981f71179211e0f181e5108648241e783d507b6078c2a9855b1cfa39c48e9863119cd210e0f18e4f07b6392a420c19503c607945d888c303ee37f241fcbd9022a050c41d8351051e0bac16180650aca15840558b8702fa055c24b883f0d0217a42f5883c907f047412681950aca156c32284b3206a20fc42088f120fa246a420c19508b223e483e8936907f045419388dd11c623648fb88e8907b06c447f483b83d2079417a8735101d) (ReplayFast.packedGroup 6 0x294a253c45d1a7110961c88d450ad6192c44d80070c2a1efc36b88a90bba14b403289db1a710e461c88cf287ff279c2698ad287cf00f466b85290a5a103c1518d58874f198451d424f8c9600220ddc5250b7504e62b788cc822303dc45c4007849e001a05fc737198d001e6bf86a3000e1ac433080bf027209ac0888d4f19d1044635180070d621984004813904d6337c669864b05f604cc08883a707a645ca088c0070376333c6698499022245ca1d3c3c707b222fa1c8c03d0922335a003c0090802043c12781bb000e09ac01e8cd71962333c6bf8cd30922330401783d90ada0e3c3a4874b0daa1b5c45a8cc31a62152c2aa8c9d19c906ee01e8cd708e6123444e4139827209ac0dd81ed19690df600e8224837715d409c8cb4800f001c1398d7e800f092c09c8d7f04ee001c68b85f5193234ca003cd7f06fa002409c803d19ae09dc696848d1a4a32d40dd81b9035606cc00383911a3a0a8469343918af209ac35186b10cd218a42ab8d3086fb35fc125826b007a335c0dc86b10012436c1ff848d021e334c66781f505820a84661803d19ae12346679173198215b4296852b1b020f1c17981331aa214e2150c3d30db10a7e4b584c512d904e609c824f84d63dda09cccd3007a335c09c848d053e0a84127429f85ae0b7416181b90a5606ac0a38a2c849f333c2508d688273337c13e8c94822322d43ac84d6807b04440998009074e14346bf837d02720e4445091d5093a35f49428d11073e09f407b85f326f61ef4390824f053e35c401e43a596ee14445be439186fa0a84087437d9afe129c286852b0a520df424e8137001e03cc65a8579194e129c35881b9021e07d415f83a7081200241be8d1909da1d4437c802f1a2e05c4089826b04e6171c681437d874e0e4c0888133094e06ec0dc86a30a5606ac0d986b10cd228ec69341118722043c00484a7022235fc1be816f0a1a06cc0d5809103120e941048d18874b129c1d381b90d4614ac0d586b10a5a0e4c5458669028e28ec4f089e713ca0e946a6437d8722002425383a703721a8c29581ab0d620df41c98a8b091e19a40a38a3b191235342128d6307a2136a1bec39106fa15e40888fab19050e461be8d7f02220024253850d03721ac42bd8d19093635148ea827d057a34242f9937b0f7a1c841d7829f10e50df60888cc1074e0e4c25381b90d4614ac0d586b10cd2051c51d8cd282233574004856d074e10241c8874d0f520df408891db19860f341f388c5021d0f9e2538cb500121a8c35885290cc6337c326869b185e1444308411180120e1c253850d03721ac4088803d021e126c8ea82bd203504461c3850d03ea127425386b103720afc6bf80090ada0e9c20483910ea21be41f3816f02e2232c37b80f711a204441e6826f23b6347237bcd050dee31ea465c4a70d6206e415f828b0b8d0f9e086800101e603dc07c826b07ce4b1c687437d80120f1c1be88cb119e23441048579094e477468148d19afe00242b683a708120e443a886f9094e03dc5db810d04de09cc0b78d170dee31fa467c3a70a1a4a12466c2772059232e1d3850d021e4a12439d01b00790df6004856d074e10241c88387118a043c1be8872918b129c1508cb486fb129c65a874d0f52002429585290a5a043c66f869b238223146588fbd229a0df223bc7530ef211da464c51b0a222a22463c02f16b21d1a462c27119bd1b6625088b50db24602461c54f18f122a62008bac894f129c66984a71151230669a83cf1a7122fe632852b0a5a360469a48bd805e40ea45cc02f02263f841c548b589423e72457cd2b047d2276294852b07fe453466744db89b610dc44e44db8a5214b460e852f09b522b629588ab899e1314615469b8be217cc34d8cce9143143424b48738a1a337c6608c751afe1edc24d869ba3aa32c2324c01d0911171e2bc860123160992253cc99094d13b62b6802f0721129e286857b0939083606185c7041910f62508437094e10f434d84ec874f228445583a70a5221cc32482e311590b8645c8bf314520b845b8487390e622d41d38529115e22ee31286a30d62198245ac8ab074e14a445a91cf098e192245ac50d23ae334a26dcd5909b635b2459c9c90a22270a439c50d074e22ac45988b50d8a06ac294841f161e473c4398648916b191c8eb82fb196922ce1d38529115922ae45588a0916303b401891cb00d522ae28681ab0366062c0dc81ab028e436c45548af98963142456cbf10a222fd2455ccd3115314bc66548a7802a01aa452c5c3098e4b9a324c6491491228e26390ce91430e9c294889f913e2b1c2888ac0913f144c28d8c4c8a932e3c5c943ff992a02fe05f8cde874f227c2968529074e0ffc6ab84170a9234da44fc411081a0e9c69c85498ae616f21d3c3a7081a105464384111a7200e42aa855d0a5614a407691cd0162122400a8d5f1fa235242a48d62874f168c1d3489d8a5e3562005c00b23951526295852909b612842a4489b8be217cc44ccd3b23aa342244bc5170fa9224e27a8f4491234c246ff488f8d7e4332446c28f2599222e2f5937c911316c42d98560910f003400a808900ce051498f48858a2e3eba311c6230c3a1582441cdf71aed22063798a53098a293a379c4c70de521fe1348265051235ca43cc26904ca0a046b9487781264432117c22f058121d6233851721a1)) (q (ReplayFast.packedGroup 6 0x4c244dcceb052d226613e8e92911711645e347ef8fde117c59646ad8d5a1422443c12d097507ae0f584e690e70a8c132485d83120d6236cc6d908b21b642348b9890b32e8c22e8b96909b17c475e47f18b56101a3f0c31b04491efe8dc83908f7b266c22f8bba8f2b43844d247698de21d7623589d28de326f422f8c22888b2d3459a8b4715d2111458540a380ee05bc01580a3195e000223bc6770a11044e07c816f005611dc37881128093155c0258049002e0bcc1b49165060a06e418c82668eb3421c8a647379d0a3a047418e891c0a39d41e784a101f217c48d088b483d7133c0f544c195fe29942608aee8e1f031c0138489014a1c2e42083f7011d1bde6c78e4d02de3752379c3f70a091b665c2845d17011b4e5a58b33098a2cba35cc51b0a222ad2358c15d0d47056401344b7896e2e7a34dc08b08091a3616682e7178919be7968f3e8ccb049c083461786862df2309c4c725d11846268860588d60fb22fac3690246010a2f9d001063d171e42e920a8b3f075c127458583b20324021456f90b2375a1fac47d07e90f261db83e0875f11f428f916e866b053435e834f0a2a0946828908d20ad059e1728bb4827304940a340f781a208fa029c053009e010a020c1af1f923d5c2e8844e80370f2420c856f005a17cc1bc80f71f1604e413b801b0e921d340e08fe302ce1c843d483af04a2185c08c86710d761a3419a87ad0da60104385453981e2010a00dc7951fc2006a296c0d51ffd14ae04480428a53190c0978731279a009c063815d008513b635785890e3a0f02001c00320791386001858489b7000c44344d78006222a266c00326b5129e00193c48883000c2cf443f80064f9210fc003043d10f600193b6884b000c9d1440180061d721ffc00326ad0fa60018c8a87cb000c95443cb80064d621d6c0031e950e460019068860b000c9b3412180060482151c0030c090a0e001870e849f000c89a40ff800603fa0f9c00321fd06f600190a28373000c82541ab80063fea0a7c0030fc1043e0018fa2817f000c35c4043800606f201ec00326b247d2004c44d1f9d001e56c889e800b128461c40039afe00f466b8737050641140a78009017e06e4003803d19ae000c1048cb519a6001466f824f01f222e40b28c71212a05b40f98cba800b053c0178009017e438c3a687a9000e1a6c66e400398d606ac0a7802f001202fc871874d0f521d243a986d50ada10040dc800709c2043c21b8cdf075a1a6c00180050086010466e861707d21da445c4283a08a331a05fd0450356053c205803d017e335a0dcd041029d06ae6b181b9035612846af81b90356053c1e58007007a335c24691d51ad6343465185f3027213348cc424f807a335c2468cce837335240dc8d310a96321c7d58cca83730024270814f0ada0f640168d7f071e1d343d48209037234c42a58d23199607b464c82831ad6461468641b999860024270814f07b215b4016838f041234743a687a91afe001c35186b1193219846a9864b230a139c1418d0a8357053c1e581b9035600f466b87371aad06e6003803d0d4614ac358852d172a306c0dc86250cca0b0c3ea8bf6837314ac296803d18ae129c36280651396074429e87a317ee1d1439541ab829e0f2c01e8cd70a5614a4220843f049e0a8c1c881ab148e149421e86bf07fe0f9487287970f461cbc26b8a5714aa19bc21281b90a561ac415e824b04a60c1451144d7838e06e429586b10a52134c62e814d254a2f2415e824b04a60c145ee443d98c6134c52c43e5858614ac87287a30e8a48b41f28a2c884b455450e43e58a560e9e2698c008357053c1e581b90a5606ac1d38c1100ca27040a382c307022fba1d3c14f079600f466b81b90a5606ac1d38c290a4a22b40a38ab305862f941a38fae874f053c1c38cee8723001c01e8cd70a56139c5c18b8d0d8a284c03289930a4a1fc4543809315ed0a8e0a783cb0882093c003803d19ae1a8c29586b111762e342928a87174243943d187450cd2001c29582c3245a2dd2127c14f0a5614a420983e5184a093c62e852b0a52001c45d8b9c849f14ac294803d0d8a134c3f88a5500ca27520a7c03d19ae1a8c29586b10a5214b41c8814f15160a8c215848b001219841278d6b1a92355c6b18d5f0c9612846228c5d07ca315a127c6a307221ac40a7803d19ae198421580350ae60e8429583a7049e01945238453094d093e1d386a307221ac40a7803d19ae1984004842b0a5a46fc127864b07cf274461f845f138d093e01e8cd7029e122c5458391049e354a1d3c14f0ae60e9c7d58cd2874f053c01e8cd71516353429685290546356421b8009072235f421586a30d62198464483e7187e19346c18bec849f12846ba414f9a7a053c296852b078e3604460414f87221a8c29586b1084a053c1d341eb898a2e0a0a7c3911a8a093c0a741b3898a2d840fb8bbc829f06e40d581470722001c35186b1029e1984273414f87221264239889919360b0c21281330a5a14ac6c08d351a8a226c6378007007a06e40d581b30a5245f46108c2f18522fa40a78613109a330455c828d208e061a0a7c6cd01ee001c01e87bd0f861c840f582510002053c1968675087a3eba212c3910d461ac43308424894f14ac2968880884b0e446a2889b000e14ac29680090ad6192c30a87bf0dae22a421284a70de6) (q (ReplayFast.packedGroup 6 0x2ebc5dc8369169606e4321830b0fbf2bac3f587df1b8239b23efcc11182e28dc5f0811b0fbd0c2e321830b06b205f40ab8136977303b412082f90f8a2cfc76f8b5f1772305c51b878f17c108360fb820c97df2eb42fa4bed86ce010a56ecf5f15b92f962e585c90d9e09046fb80f1009a3cdc965806116f24de45f28553022a3cec14782f297cb1adc311852912911e3e0fb878e97bf03fc24c4bdd86b20d741298324979b0afc9ed82c09797088c044877d241d2f1e10f82fa916f16042cc88b727250dce1b98c0e92a306b41558950978b234c0aa8a86977b1a0c2b382f892a30be40ec8950976b0a246724bb3881e1d8210fc1e700b2050c021821f01121a8a5a5cd7116952eb602c87fd174b1ac41ac47b795122a1c02d883e80371edc00d4ba386aa0d7417d8143087d2e7e912859886e72d7c5f08c1921de3f0c1b94b9d976201943e247e3878e1f8c9394b9ba5ee0bea5ccc393148d1d8621b84710ec2469a5cbc2e905c62aaa5cad00f20a91cde39b8ddc971b382c73d87551d092dde72b87551ca92b2e5658df896eb3acc75887571d452b2e70e87571c350a0e14184948f27134c3c94757959610dc3ab4b7185d20b8c5f447558b3a1d525b0c35d06b20a044b6475580f610dc3aa8aca96b306e4021814323c12d2e9078aad8d06252a54fc1f7177116ae2d58680952b159c0a34a8995122a7c54a833915590d5e1bc835692af079c18782fb12ae094c49986a712360c8410e86a29423139c2698a10961f094c1768625204d266e1b38315133525660448026861f255c1b48955061e256218dc369025e190c021831b017d2bf692893611aed2bae51d8c0b26c249424abc3690442087c2d6895695bb139c1728fb095b3047c56ac43d052d2b4e4aa80bf13cf279c110821f0aba0494322433395120cca559c31b10792a9e1188498953f0cac1a28a9e95172c3c5e6833917e92a261a1834f066e2f52543ca8717d60ce45e54a87868a0cac5eb4617869e185a534c3ad05460a621a4c33d06920d2c5564a298b4216f250dd2b709f927a695f89e9144e358452142d5a34a0b5450d8a2885ab0b548d14a5f899e28ca52cc48d0865295e259849494ab246c85b4a4f836a069c0a34a4d811247f24e9c35d13a60d62525c0890449292624084ba947f3f342438c5294471b0c32c4935926a0c9250ec3ad079612624f3c30f0efa19124f2c281020d278656e851b0a222b52082c1051f1d24ce1b380bf021f043c49949db8d6606dc25f48e58ace2392062d12911fa4654062804293af20a433049d5862613e49f049d385020c924e8c5bd1902168c04749cf9bd63bb46d58ee702263bc24d8c51b154d102e2058dc2934315c447649558b5a25524cfd21114be133c51f499b8086266607e887292db19fc90b496b88821a023f5c7eb248a41dc73e495f90060f824aec3ad1fc9256e2e489109203005448049598086255e15780be92ab0c44110495387e61eaa02ac055088e010a4a8c0530405253e48d80be929b0bb4311866284ef394471482771ba9252e15f82c105020bea4a4d24f2796188c17949478c4619824a2c51b1f09250e2e7822b032a0dac3678829017d250617590b6927f06ac103493d817e06ac48d820683b7076c17c82ab008524ee7238e43086e3912446cf69111a409249cc107004d24de353922b126b1684499c6790ac124c687a863f0ac10dc62888370925f378c9388e9a925b39a41ed8e70925728d42638c02925314941ac4927876e163a492c45f17d9248e13e84e6924315cc640491f896a010a48ec1cd12c9097e12f83250cfa1582346c36b09c23f2a16ac68d05aa2eca1e0c4e10781246e320863d0ac12466115819506d60864187856700850a7e4eb829e922f19dc4208508807300e47ad490d9f8a2432489c22b032a175c2e989119086493a487c5ab017d243623389ce9217010c87a81309213197432f80be920f191405f49058b4a1582481c3930b75240600e81309047208c7f248ff817e0c94151864491fb0c3c044914091f7182434044b7913a010a02ac055096d23b622085b68c9b23b43268f2b0c9e3c92326c64d0ca63c9a47cc1d5030d23ce4798db291ef0f641eb8f1a879b3b5c98a8f1f079a3c2a47ac481020d23ce78e8f131be6044c78c409b8136025c4bb48f181262a82477cec31d8e102c76448ed9da23b3c3258eca91d7268419c89ae91d311042de48dd8b16503246bc8dd11ad0ace0fa8c7705460acc473c4410ac123960ac804291c7081c41b86830085238622c89a891bf06bc0d3818a91a7237c4698aa091bf0d141a18aba91bb0d149e848d9a65a303246bc975069e26ba44cc8991bbd1d5e3ab847087d7395c46a8077081e0faa217c131008502c601c842f0161235672b84371ca9234e1a78bea91a305140a183e4919f0514466c1430085232e13e8e628bef17dc565469587ca02c2256cd3f0cce15c441440ef906e010a073c0ef01ce010a255c79b0f2e1e143c584ab095a1a540cc84e887a70f4c1e88e8c918b36346c58d951b3a0a846cd46f79c861bdc7258e4907a640ba460c1d7060d22fe6f6852f1bdd22ee0d781b5020d22e6312835c916b19dc3f848ad8ace3e42164c2c915d62bbc16784e68fdf1fbc93048a986ba488c14b48a1a0be1b4a445c4691115227e33b85028eb31d64675489d81fa) (ReplayFast.packedGroup 6 0x19402f80e901da03c42f585e9175a0314211842b16e6429c42e835d06ce421c13580430efa00f40a18d5b08a22ec44e78e4d1b1e442c45f445187fe48244e78ef907a23b8a1ffc3ff139e0f3c1ed8ee487ff133c2618bc905963002062c131024e017c5d680ed018a0d9c5c38358818b0314098812700be2eb402c806501d203b407885eb0bd2036402181430ace0fcc1df810b17620ffc21990a707ee393c01e86f687ff042c5d88e471b1e392c213810b0812177428f803d07fe3b4c76c93a11da90ffe405874b0ee624ec23843f387e62dca085c66f021621ec79783d11e79042e98e83cf08a10316098812700be2eb42048059026603a407680f104820364092877d018a0d9c8c791bb197e0d64135816510be00fc213802d0fbe009c07983ff071a1d4437c86e50216027c03b8c9e87ff1d8c65f413197b2049c032830b00be016407680f10bd617a409885a3236e16f42a783ff1952191481a8fb71f420d64290885e87ff049c032830b0262168c2de856900be2eb41208059040604cc07480f1024a1df44038367231e32fc1ac826b02ca00fc0168cd10e4a0c4c20c903b19410c4e54f8b5e82632dcc120812700b2080c032805f01d203b407885eb0bd2177406c81310d6a46dc5d691d300861acc65f803f1aaa2f0418992010fd6334460884c5182d0c4e02186b30fc61d5a116c3ff26be1582098d1950b4a255405f91b70b7a153c4f341278bd617a4120812722f637dc84f90350a96162c0d58a290262108c1f0822c85bf15b45cf42b5805e3612141c83304b20b5c16f8a3284b32f84273422da41e1fc44338fa106b104c6120812722f603c407485eb213e06ac025820303ca17a4076854b14520ad45fa80350866275402189511bee01842048955064e177406c8c0b0fd604c47578ee91dc61d8477741318a4a147c5b889e91479049e07480ed01e217ac2f481310b6216cc12c8423084e08b41b481e11236252c26b81ad0256049c09782830aae163c189806117ea0fdc7ee830d057631b43fc4313929604bc0938d5b209204da141c91b1266429c1ac422d83c203b4098825908460be43e28e41084e03a407885eb0bd203643bc804d062601841168a37004e257c42e8367050528de0458901146d08b61e385b30b620edc444863b103628fc49992fd00e60d640b2822c86270be43e283130ef2483c098825901da24a2556c5b3111224cc30f83549253109c21193bb092a0eec44dc47d16211de609887c5102a1de2116cd8f045a39323bcc2f90bd617a444d83139476392a12cc1310b6616c407480ed01e217ac2f48241056a096401a831303c2246c556431384b2121c0088312890f00d49bb43138f8a0be40988259048217a42f580f101da03a415a91290812177406c889b06260f1c5cc8c24862717a42f5813105f2226c3e28c4314763b8c1e98ef884b3078409880ed086609042f485eb01e203a415a8b730b6616c412c891b129604ac341812f00c20efc2c7893312510966189805b00c204c412085e90bd603c407680e9056a009c4af87c505f210cc8948b730b6616c41f08487078a15f4720852506ba0d64135825905fa0d9c07f8e451c5238547278e490b3a15b48e244878252121c3598042862703b417c81310f8a39042198c4b009a01b401485eb01e203a40988b73077e127c204852506b20d9c1e08313061a010c25a8e47189a0e2c3a487791c5246047244c4d87aa3e32625c7c505f23b7c621c7c505f209042f485eb01e203b40748131056a44a42ee80d9113628ec612cee91dc63abc6128eee913716cc61488890c7624cc25c881b11360d52614c63f0b1d242e096926d26be18ec44442b58b6616c40068015003a007c3ef9195149a255406280bf1236242c480863f111104c6098857305fe0ad407881310ae601841ef81e100b603a407685eb236e24842de87df0aba2fd40138a490c8a4d042204a4982522922612cbb31b590c6e31f892682630ad4030805b01d203c4098836903c22fd418d808b008604bc2d185bd0ae2153c00e91b700b60f841e28bf787f232125fac369004e1a0c5f9c95f00850c6e5b98131056a018402d80e901da03c42f585e90482007c8db87df21be0c6c4344bf1841238025f0c2e905ca283a575cf07261504c615a806100b603b42f585e917b246dc57585a30b7a153c0988baf080a4f0442086451f420d645a5c521214d04c607680f1056a016c3e282f915d6168c2de85711c8203a45a59107011600743e2813107624d047db87cb08fa200c24984f509ad2d2e1f082b495d703c415a805b0b7e46dc5ec806101d203b45b987df004e257c1f083c5025228de9a0804292bf20dc0ac83588fbf023c41b815d06b116fe12089550b7d04c60988a471a4d1d5e02188071a3634843ab8d1e8b7f17ac2f48241209a4654062895f017d0ad615a830b8ae6339a15ad20f01da0c9c57591b7056a0bec1409251195240d45d787de856b28dc5758369264e03a40788b4b056a135c4a58a29061a06b41ac8fdb0a4216fa15ac369056a0c2c0214b4ba41e2bac8db9215195240d45d780ed064e1f7a575c241241e44a499380f10bd617a419382f915d640d45d78bb895d746dc8e98b730b4610142de854f0ae22bac13480e306ce01547d04aeb852e25b41aa4a37a41e4c8499380ed01e20c9c036804d206a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf843c083f9018912de44887eb0fc60c4a1f5c5af1ae63eda084c10910661dc43a98d9107d63962084ca89107501ee0088019101e09048db909f0bd60454084830b096e01ec27f8703242a32a43f844ff802204542f591b70032203c25b807b0482042490791290616471c27f85710eea0a142de8b731efa201a27fc0110032203c25b8109264e483c18580e901e20a6415382a904a6010c26b816309fe13e424d44b7848204249079129264e0c2c8e391b70032004425b8b7323a6188c5dc87c505f23b7c4694623a36e042400891c7241e4c9c1209129096e2dcc8e9909f01da22441858019022a219c14d82950c4609a443f85a10a4e0c8c3f5876090cf004400c880f236e17a408a88670c4616844844867a36e042400891c7241e4c9c1209129096e2dcc8e9909f01da22441858019101e03a4078829910f2149c99393790fd61d8421744b7822a1dd49c6829b10f20a62084c01101da00644078241236e427c8e380e901e217ac08a805b00c2042403d84b716e621a414d8703242a2a241e2882110cd21a68db91c7101e04542f5807b213e17a43f3829924a215c41e28957104216f47be8a8910cf3974523883b9b22396420d8e5e9067396446a8470904312441f047e78bd60a9c15482530086110426b88410d0112de08a85a30eea047414d8299054e010a084c06100b600440768019101e471c8db80e90bd6045408482f905360a542b887750b7a16942d084410c8a12dc3f38487091e292425d92e5004d1f9e52b83e0896f149c991887e8213018402d80110032203c8db80e901e217ac08a8109096e2dcc3f3480f86ce2a2465c47e78d361dce2f585e90ae6245c312849726f200f234dc3e1273211044a344b7a38e46dc08a85a30eea16f42b9849c823b210434d4109822a149c3708625233621049bc84b70531006607680f100220454084811d0fce09048db909f003203b40788011241e44a44488187241e0bec1858241236e427c2f585e9035a0554678815705724e345b991d304821f1417c8edf0ee51f9e008811501da208408e920f264e0c2c8e391b7003203c48ec913902ae1f9c9c68b73100f474c3f8c0110fd6302c5438e5c8fcf0be413482948fc73c1c5758d92803303b4078801100321cde08a810980b2017c41f40198bd600641b486390083110491585bc803300640088241236e427c076811d241e44a444893270616471c07480f10bd604541798265008215c43ba85bd16e63df48e9810b0ee5010699386630b6a4d9435993d5063e10bc02087e2803346dc2f58011022a04240088241236e427c076811d241e44a4448830b238e17a408a87370eea188c5b985a123a64cf400c89090fc71fac3b9ca87062628644774737802203b408e9327238e03c439b4761978a3bf41894019848244a40088367003232fa39bc299227209a208ec0ed01e2004408a805b00c220fa084c36900f718e4220894c803332e498b8a8b083231ca008c019002201ec08482f1023a22e43b6407b802201ec2d88019095a0bc41ae8355015605545c345998ada470c2cc41fd86ba0d5405581d702aa0d9c095c1b90fcd004600c807b002216c42568feb0dc2203a008c0ed00f616cc2d880190d9e17a40088487006a0e4c9908d711052275c2c78842802301ec2d985b100321b3c07880e900224c8490789d7051e0d741aa82f302aa093c09587e6802317a400c86cf00f616cc2d884090c8e0f1c008828f06ba07840fe83ad0a4a17742b0857d0cdf19bc74c82df1cd919be39b852f0cdd1cde73482df1d2119be73782df1d390046367801113ad16fe2b881fd0ee501ee076801900f6471c8db8bd900be2eb420bc05f03b21b3c07484170cce12b433487750b4a1acc35a8042882f0bc40a1918f00850dee132901083f71104311407ba38e2f6400c86cf01b209042f480f101d219bc02d8061082e15cc2438921145216f4182859b0b461f7c0138a4900f619a437086b301c6404203dcbd90fbe009c524895f01e61b3c2f48305078e46dc84f91c7064e17748cd89d31212038c07f885f0a1a01ec0fd8e8d171a2dd20fdc5bf1d1901ee03d87e3260901ee2ee87e321a22b2c39b837b0ec201ec7178d951cfe39e473e8ddb1c0617e4015856b03f63de23f1c5bf1c0e3a4473b8e3305423a2a2dfc737081e23146d044178cde0f1c00c86470bba105c63b8cbf237600fc66c88b71991105e2df85e90032105c2b887739452242220bc0190e2a006436787730d4e1982206c41b081a105c6db47738cde016c07885bf00320bb49bc8bd901d2018426b83e127322dcc3b9808b0ef3257c01347738b46010c48093ce8b7f19bc02d80e901e2471c8db8bd9003209342df87750ec72dcc43445bf803209348e386cf0cc616d435986390b7e038c14b901081c7038c25b466f80321b3c33786a7245628a2337c0190d9e090418585e9060a19bc26b8c77197e00fc66c8cc907ae1d5e20c83128cdf006436785e9060a0c2c99380e901e21acc31b842f0cde242437bc49d093205f427985268cdf00643678241241e44a48e385e9060a03c407493270d6618dc21780e3202218943338018885f06e4217420383ee34a2098c35d06b2049e1298940818b00f4293849a803303c4074812700be031409185f5175a07940f480191076404a062c1e10262090409380590406) (ReplayFast.packedGroup 6 0x234a1a9c0f1058201ec00c85b10bd200441a9931707ae114671282291b410d4e5e288d3150e0634899883106a50f4e35c8abb0a2630c2160c01908e210ac2118b73002232e403d85b10bd617a4120811501e203a401a847903560b0489490df01122f2c9079087037a17d401e801b092e1d8c7f2826b08a22e7472e8e470a5e3b320d5c04b213e45e46b88557035617d425b8841004e056434042c18022006423881150bd616c403d8cb908462dcc07880e908f2177406c82c11cc21d5c1e983db1e1511e6026848723a6360427683c10aae1d3c3be8103096e2022238c0110032090423c8019084e004423883cd01d203c403d8241022a177406c847b2252022490785f500361d8c5ce8e3e88f70f341604471802201ec00c85b10bd617a412085dd08e211e621985af0e9511c66fb804d01d203c465c84271062147c8e98d8107823f745e58e5308e204bc9288319008511c68e9804d01d203c408a84790462017c2388e6088f339846c0877d08e323dc311875686a7474c2ab85230d0205548ec407b81da01ea189c1b10d5901ee00c839300f50b0670b8d911cb239545d98e5684b3367c1148e2280f7090403d8df707c108c62ab84b709f2009c0ac8fdc81f706b4047868280f7018402d806501d203c41e380190b6616c41208011022a177406c831300f60a741b4891b07d6135c039801d058219b40218117025e09642d790df08660c5c11882bb0c2e0bec13584330812149495f80fb1cda3a1471b8e951b3a2e5441640fb81f610e421d8da11b3636342b6835320a910ee0168995101510e61a1834f125503ee7338e2d1cd639a465e85f901f64154391877f0eee11ec23c847109ca128c21c843b2005185e1768525069213fe30b8373869229fc1a28a8c84b301ec1b480e901e200642d885b30022045448d84d700b601841f582c100860c4c032808f084e063c5448349063a0a9c1298771095a096203dc31300c203c41e38011022a01ec1b387b680f7019407480f1078e00642d985b10bd617a41208011022a0dcc36b807a86e703a407881150d4e24c44148b9d05f21dc4894808909fd0c4e030805b00ca03a407883c7003216cc2d884090bd617a41208011022a17741b98cb909ae0c4c1f5801d0582010c09787610b5e437c2198317126608c42be82bb1972394c72e8807178e09ac7308e5b1bae15b416f84d3207120ce32582de900f191c3f8c2df1cc11d860088cb9062603a407880190b6216cc1e3806506e6135c08a805b00c20fac160808f084e1d2e72f87610ead0b060d684b70c120b02189c011078e019400c85b30b620dcc3a583128ec314bc72c407b80f61d2e00881150bd6006403285b1232e12b203dc2f900f51b5e89490df003a05744998927085d188e4488e611cae36442c0856d04123dd471f874b05f21b5c9df4373822a20a448d8313973a0be471f421f86560d0c54c41fb84a60c72084c65d03f50316191815910e60c7a03dcb9d0ee1006e02f9195043d0066062807b00ca0c2c00c80e901e217ac2f48241002204548db91c7101e427c00d85f5109604248098101101205744298cf0821303a42f480f10bd6004408a8123103a00f41758fe50931006e8db807b00ca006c5b991d30482427c00880ed0032031418581090626084408588d306e62e74477431391221fac1898b9d167d04268db807b00ca006c5b991d30482427c00880ed0032203c185805f01d203c408a8108803709048db801101da006440791c700f60194185805f00b203a407881150b4604743ba80430efa050c654829b206a006a062c07b00ca0c2c02f8059003203a407680f10482004408a91b7238e203c84f9101018a2dcc8e986230ec61ad43b0881d0a4d1d8e2d284ac8ec3045444886b50fd61d840214623a36e01ec0328011022a03c4074805900be471c0768019101e03145b991d30482427c880830b0213050c10f87eb0086207444885270ec103162d1811d0eea010c0a1866680f701ec008862305f60904062920f22520c2c08480ed236e427c90a8ca9206a2ebc3f840c580f6004431182fb003204240768241236e471c7f2909f242a03142b985bd0b4a1d5c3b1834909d51d8e3268e631bae248c71f40c5821201ec31182fb048246dc84f921500b603143b147f185f61dc43f19328818b0424008811500c203a407883690b46016c08e80430d0616f42b9824100f6188c17d91b7213e48548e38fe5003217ac2f480c48c4704242f583690c72110403d85bd0ae21c5225bc15f02ba1a021f5c3690d06009c02181010581006e8e38baf07d6007454482671ca6375c7158cb71cc639546c8801b1cb104261208109241e44a41859179002201ec17980ed0bd612dc3e28622896f483c894830b22f2045433484ad27aa168c25b47719b1e38541148e3e8213004403d82f301d203b407885eb0bd2090408487c50ee216942d7912921be02244cd81bd1fca16f47a985731f2e2cfc508477180f6006400880ed02121f1417987571c9e471c7f28e510c96139c1a48e3e8213016c1e3801100f60bcc00c80ed022a036469f8667095a3fac31986350eea166c2d28b73273220840848f7d23a20c8a084c5dd151204223abce5d1b3a08a471046239c821f1400882f91c9e090431183d91122391c3ab8d8e8c473b2c6d682291d5d13fe4808042818b)) (q (ReplayFast.packedGroup 6 0xc1e18380ed023a0d741aa852511810c1e000811d1eee03a407680f10022038c1d081e104820d741aa8155049e0c1c097825f07fe363c72384191c8200d42b989d10d050c1e1ae835502aa3ddc35583a1060e363c72384191c8217a42f591c7236e2664185857311d21a9c7bd832512420f82071c11d01c60784076805f082e2eb45c3835c882f017c07681e1238e2eb48db841683fb2c6c5718af113f22cb416b81cb1a523f0c1b640e381c6000408e8f770d56483c99384fd03fa000436786390cc6148e0f091c7088215c48db856089fb13f40fec1e103f913f60f08763238e0d541bd867d272e16d2071c001049a1b3c08e81e101e203a47bb805b0d5619a435386330c7212b407185a520210fce2fa808b10110c3e97d8b2705962c22096cdf727b90476096811d0022078407880e909f20e841f9801103c204b407880e909f20004822811d061d13e602f8bee87e70904000812d208a019408e8011275a097c72583a187422c9c1718a0487430b9417489f687332b9c6948b4482f320dc5d2412d823a000409681790af600440f0824101e203a48bc803507260e645d684fd0da61d921ccc57b00221f14187c4e51c9505e6096811d000215ec120801101e245e401a817907420c3c0a381250da648247cb430f80221f141878f9682f300d407480ed0af60f1c032805b07be2e74725801103c2481c1cc83fd03c22924013903512423edc3ef412d823a000409683f30bd205e21f9c0e901e200440f084f900be2eb427e86d3152a0fcc6c0810b17620a2227ec77d208a1aaa27cc0110f8a0a24272cf0525b905e600883c700ca2e740bc42899f2e14cc725417983c217ac2d885b3208a392c90383c90ac218ec55686ab0fea0d6433c90f4825b17a40bc828901d203b4078811d03c2471c8db85710eea32045b9812d23a62ee402f86b5273904b61f0805b00c21e043ef8027025a257c47a430795ca2c7459e8b050f1e27ea0bcc24101d203c408e800103c217ac8e391b7208a1aac0bc8359060e139402f8bad15a61df414b830d11fd139600887c51c960c3e7828e471666118c59e430786b203a4078801103c20f1c1f0806500b601845ce830f00863dec4998fa11f2e149c995920682f341142f580e901e200440f081790f8a13941f0805b00c220dc0218307017e28a47cb9207096a1262183c3070c8913961a8932715a90c1e1f0805b00c20ec440180ee82f30d4456c8146823b1b84000c307000207841ac836701cf0764074805f175a233204ec17901cd000618384e5023a04940b281d9026600440f080d921b603b4074805900be13e45d1885f0d6609ac25e848b090232fc01f8809005a01cc04e86e30dea0004649411d860e047400881e10da6334427cc1d901d21ff446644e5860e0bc41aa81d901d2050c12744a38b9a20c224dcd83163511e633085b10b6620a2222c8c106a90c1e08e81e1241e111425182fb05f20a0418380351ae22ef48b2825711110c1e25182f906d211142d881e10b66246c26b811d048217ac2f482fb050231b499380ed01e20b0418383590cf21fe2183c52508660c1c42e81b108f2126a251c445023a483c36781e10b6216cc4eb828f03f9111608e830b088911ee02691b70785111608e82c30482111417d82f918da0a0416080ed002228ec1ff8dbb08f640d40858c4688f7483c0268d8107862dcc2aa8fd288f302fc1e588930b551116367811d0586090400885e9236e16fc9bc8661195218e481a810b088a496c58d888516550b06441925084bf0044903411d84be04740f0824101e203b4074806500b6018416082f8861f05743bc42c18bd217ac2b98bf5061e4ef43ef425f823a004407880ed01d2019402d8061090e40d40f0825f06ba0d5438a824f0922351a12fc5730d9e0b0c147828126f214744eb86b30c6a16942d885a30ee61f7c286848b004e257c4f2825f022e11e41608d830d7e2ca223cc47913f6131c59c447988f22c8426389f688f3449c3668faf0e7a114c3d68b4720ce2c4a1ffc9fb1672046c1ff44718116009a1ffc9fb09fa2c72160c2c11b062c7c4fb845321950d4e2e5895a823b04741aa835d03ae059486d85eb0bd20f1c161801103c209042ee80d901da03a4032805b00c22e8c12782f30c8e045c1538bf5061e0c144b680730fbe19e41a98409084e22242be83ff1d2e280427e8b2908a3144459143ff87fe14bc73482df087637221ffce6f05be10ec6e643538bd607848db8936823b04742d985b100c2016c03280e901da03c414785eb0bd2078412089d705f22fd418787df084e4a12160cff91639047612091b7213e471c5ec8281051e17ac2f4806100b6019407480ed01e20f8408e82f917ea0c3c928801d0fbe2fdc3c0411da36e2f64147806100b6019407480f10a3a4de417686b327322dcc2d1811d085e00749dd407b96e2289c1728a4080373ce479a8dbc802341140084019806247844728026802303b4160807b003216c42f585e90482004408a80f101d211c41a9842308562dcc23c8451232a44a486f80891796483c7f98ba90bea00f400d83490ec60ffc90d445188e24c5c23d83d108a111ee6ca82291c3511e608a8479031e203a1a9c011003201ec16080f108e203a42d8824106a641348ca8bcb1b02042a1a9c01100f60b042388e1906a61faa238cbc523b2) (ReplayFast.packedGroup 6 0x4b60208001002204b40eb81a9049a11420ebc2e305ae1b844f841a989f204b6020824d02590106020801103522c9c25b8b1b0b2e27dc16082f906d20b0c36281cd0fb22c84321812f03ae13f453541d780222c9c58d82c303ae14a459441d783ae03a40214529839a165c0ab8b230a2215643cd8713041d12de00881a913ee010459382f9058612dc53585291642190c09784fd965209040088ae113ee2c9c00087d706761e5c5868719179a07d46fb8d2909f914a60088b2902d3046c0e6824100222b841b280010fae25143cd87a302d21e14384924101860e8c27ed035163d12de00881a913ee010425b8b211652004459381cd09a61e84000425f940e0cbc4fa41a98082097c1608001002213f495f82c3027b06c424d813d1b0605c453c8a7b14da165c34281a889fb010412f82c1058613e6000832701da360c286818e84bf010412f824105f2078407880e900b601846bb82f9025e0da417d8df724a2095c3f344c189a62c5a25bc2f9025e0da40f084b183ae03a402d806101dd128e53983471699126e36386c116ad097e02082c304be0004193801101da360c286818f08a306c41e6cfa70e7e1bfc6c186cd027a0f348a4430f8096157a0d8ca07068e2772084c1b1107a05544b540a98e3234a2020c04104820c3c0f0810880830044228804116360c3c05481e1009a3cdc9b786cf0c6e33449bc881b1d1a148c444845907762c7a228c0a9061e01040f0824101da042490782c303c2121c3678d830a1a18dc66893790a4624a42194417966a0d1c53643ff8ae6108c2de430f81520104161830e87a30d0419f8a7a861f0044187903507a22c6c5908b1f08b2457a1e8cfa707da1cfc37f83d108b227f48a38b4087a327e48a38b2e861f4c9c0748cd10d9e4f542438ca91b02198420b85228153010400882c903c20904084848701510c068f68b1a82134de499f8d77036e0422054d20f01da0044164937900020c9c026806d060206c41b38cbf01521c9454b4301859218dc36781e10a46189449484a305e50b2608e84c309a227fa109c2ed0c72148c38a404184260784120804126f2334418784871aee04268bc82c918520422020c0e901e2084c1618001064e09040088cd107a240d402089f715c22c8458f81cd06ca046c06191490df61c6436e8d2921de052418081f70422010c5868b01054e0c721e8c05b0d9e0b0c0008011074642b402089f71642073408d90bb22922c0437d86fd05da18e418287830f5a1c54577866d096218348f5869116523e8422886868083018402d80ed01e20004193801103c21b347d381d31b061cfc28686ff031e010409f813d079b046c0b88a7282131b3c08482f284271b3c00883cd13ee131c8cd8b2126960c3c31b8212879b04b431b937923360c3c109c48704250c3e9bc86370d9e07841e483e107622f942b8881b11cd06ae4fe820313e504b6030805b01da03c400083270022078402084c7169a0d1c41f8a7280830c9c5038347107e2772000c4c100be019407480f107fe0104000801103c209041e8830f06d2048c99d812d079a15ec1b7909f0aaa17ac0d543d18982019407480ed01e20ffc02080010022078412080d91a2a3b246d28ecf096e3b0c2bd836f1bee427c8bc8ec50c82048c2fa83d1103a1ff41e988a1093513060768001008200441ff83a11b4a3b2412080d91d9e12dc761857b090e0dbc8bc8d7704be3b2a25bc3d7083200b42b693930ea21b9405091ab00ee3ab42d78ec687ff01043678001048241141b7909f0c6a19a21b7ce3f1bfe082473042c1802213920fec6c706dd040e26084e68083040c81a80410002004412082c1208a07f46bb86d31cb907f60fe8e5907fe3972160c1030082000403283e105f215ec6bb825f1cb9040e02682411bee03c402080010022078408182fb05ea3ddc032805f06d2397429486d282074114160824101d203c402080010022078465c8e591cba139436982eb0efa040c8e981fd0aae16241ea874f1ca603fc247880905320574134410396e60eec04588090202040c14c874f0bf61dd2160d0450082019417c836907be01841e3804d048237dc07480ed01e200040f085dd1cba394c12f82c10c8604bc14283eb0086398c0458dff1cc21f8c2c088328083010417782f102863ddc120806501d20764000801103c232e472e8e59103a010c1df903503fa0ffe1ed83cf1e210efe03286cf1e6e4f5405f8661088217f434084b7041b056440441fd96362b8c581820d165904764fc84c7165d01265778aff23f22992020c11d05da0ffc993920f06d218e417680410d9e198407480ed01e2000400881e1048217a41d68889009201b401a841703fa0efc49484a394b23e220fec3cd0abe07d40fe4417a06a0eec82484a3026d0ffe1b486391eee010400081e1078e102436786390cc20da432385dd0bd20eb444483930afa0c1e3f88e5280831b3c020411d8d9e0784179811d0b6616c431289d6823b0004367801103c2411472c8cb905e646dc0849379023a496c23d9034859317242e58948823b018402d82f301d203c4367800103c217a48228cb9236e04249bc811d008620dc420803d0a4e125a08ec89d0531038e1ea838880030c1c071811d00020b2407481d903c213e2164c01105923ddc355805f00b2019407481d903c205e43be86d31c95))) (q (q (ReplayFast.packedGroup 6 0xf823dbc369177a2fcc0134725800216ea2a3c1571695104676e85470e4a10446d447b19666164c59847a192c2131c4c9478f893212747e984ef23bd04069638601020203f45f6826285bb139c2cb859317090b1e16e82d7058e285a3c6ca2b08ba28c22bcc1ed0af2199a2d3c5a7121d1e0e27d84948eff147c88d47799f1244743bbc48d16211dce980929508b229423b8d31127091d8e7ed85608ec336e420a8f328e973f144e2845f18791cde99292d08e630c1449f42278896112489881a7036a089a394d20d05e516a62d685a912111a2e1b486390881179e32f868a845b179c11646f58dea16ba392cedd1b4d1c8e28c8aba8e3f165c2ca8c08882f105c58d471986d2253a384cf1d1b8e05b46fa4703a43e4eca380d20f1ae211da37ed26f0ff11bee9d88c0c8deb44c47bf435f8b5a44641af8224856b00b415a46f38d4e1a7433045638ac62cea371cd8316490c3e0f08067061e158236ec5950b2e2b6a36bc77508651ae6219848d275d13c627d84f108651ab6561845d15791a962b9842319cd130656185931589080e26082028d234f1c5a9438f8ada336c1c7468b8cba1104421468795ee131c4f842138d9e0da41094685836a095c33c467d834a061a33dc45521390d2608a883e83530d240d4411d8d3e04721ffc5a307fd182e00092808aa31b1c2a844c98c0221fa22dc45b099118262ae860a8207182408143f58cf60fd20afc15f0de516161b585848cf30784444412982524b02334c0010485198e28a87b08cb3168c9e746238b86201230bc6c320c9064e35f81928bf7071c3e040c183a203021b1c363247d17e632187308b93489c3fb45bf889a37da2d5c5ab08be30fc2698a448b5725a426989c68b3f24944d3453d801a3fd2294c13d164d04c69e18f91026113f67108b8d1d19136e04284da89f30bac85044f38932127429084888997226472344b7801a229a209c6c50d7e3032206c01b1e8e371c2098f388037103400d44a585ca0b8c52944a3a20e390224dc52709e6126223bd22710491146285848b08ed1096080804285a72aac1698a8e8817146c60c43d1824a417c359822c879b36bc2078eea877f07141ccc6c1271d0e1667b8e5c86bf0c5c14c4301a46a297c51341b3899e06ca160c49501fe04da143caa70939097e5408b6f068e2e2204ac6bf012a14f200dc01b1e6a102a120c931017d06ae57f81ab15dd08768f582868407097c4fb41a987a206a20ebca6d166a47e458d41b1a786076402985851f7d04760f286a71236053a084c6d311421a9c4984103861a098a054c30d05020fa2020c157021100461ae859f06a900060208011020606c408e8b27000207840548b1b0b2e075c53580ed1b95075e193868a836300440818041023a2c9c267806516350476008810300820004193816915de04740d4ca6b069a2ca209dc15d0ef904b62fa891b0849040e09d80410002004424d81b1025a0f4409e81d302060b941ba8d830e7e1f2405484170b2e1e3432b86590d0a18ac53d8b0b12820cb40d441b182760004008812d027a133c0548416827b29e41a38b5680f30cb403c412d808204b4000413b8d9e01040008011015204b420b813b027906ae1a38a648353094c58c413d87a204f4024816985e21b8209ec2c3059619a431c923a8277004400086cf03b2078426184a309aa4da431b866905e21fec23e836701d20efc3be412d864e04760ec80ed0e6d02a6032804080e30b8c1f64041802204b408e8b1b13ee0104180807114d62ca40e6824100222b8400083270d7e3e7c1a6833b01521e6c5778b0d163e1bfc81a8d651bee1c0c5804071802204744fb81cd025a0c0458d824115c201040008b290d7e02a458f9035027637dc59380710f422c0490a8b208153073422c84a510562c843cb8203015104ee3678011023a2ca40968301163627dc0208001064e090481a824d074637dc590813b05a20b745808aef0c7246ca09dc11b039a497c85d846316022c7431c82bf0a4a06b48b8411d82764afc096811d058200441d0813d000104ee096811d0582075a08ec12d0082000400886cf02762de40d882e309460f34265811c82771b3c0008241002204ec17182d70596097c4f88b0f13e504ee020824d0022000409d8169025a0c9c1f681a9165e118c59c80ab24f906a608d870082d30c9c12f8d8302aa14348b881aa827704b402080111a7e18dc164412d8082004409683a102762c9c4fb81a914d62ca4269824100222b840008f650d4a0cec0b48aef0f362c34590872924a6080c8a28b008353004409d812d00822ca400889f7039a2c9c36284d304822b84000832703524dcc58f82031a521c7c3cf853b06be14348788b1c840707d40fb9215160106a600889f7039a2c9c26980010f422c8209dc12d008206a40eb801107423e9c39d87190e7e1f2437f8d830d9a000412081b1043a128c9b993ad02760e145748b4704062c2a1c2c3470d0a1544533421d8d9a0e140b88a7914f61a148a141d780220e8427c41ab940e145c4fd41a980220e841209207275a4dcc7d3873b0e3204ec26981ab13dd04ee5738b0903ee0e62096c0410022093409689f71642131c10e81a914d62ca409d81d6843b0b740ebc6e115dd06a612680111642131c3678001064e078412086e10cd22bbc7f58f9723d644cc414821d2251) (ReplayFast.packedGroup 6 0xf649ec806f00020914074920f23a64d842aa8bcd15d90f669978d0087ab05548a0434197d2164c5f3433f86820cfc55d437397ce30d455b886f18590d7e232851718690ca63b98a1b17f50c3e78183d51ea90ab61ec8e90854b2dac1948b8881c714dc6b0401181c600441b9800104860a9417c85cf1a8207842b885eb075a0c3c29182ad1236169439683e1006a0342187c5cf03c216c433c891b0402163a176ca9b0b262a72155ce1716ee37fa152c65d07c200d42bb8067054a18743008728854b019c0258d4101a207843bd8909047e16b418740e381c60bec38a8372837f119c22989a881c70dcc17682f9037e350429e81e10bd2090c071803109be447c068823f0e6a2b22071c1bf00220bb41b982430bd2350415280e3006a15cc03380d10096320411f401b8036103420e8760854b17ac2f482f90a7a07842d985b10cd2246c38c913106be0fac025823905560a9410092f900ce1de445a82af006a10ca1f5c23f0b1e1a12176c2ed037e35040f0801106e61b3c3c883e10a3a3ff42b980351052090c2d280d10e590dce0df8248860f0c9434b8470854f155414fcffd0e5909d61888354842705e44e941bf81c605261c9872481c700441f040a98d022422014c001048900460718029000202a417986390022197c4d0401181c602a4179802900c203c4074800100220454243804d0586493c37982450b76352c10982ab054a194425880430be6012495f8149108206fc3fd836d0e861ce43fd800109324a14239850d106209d42c088591ac213a433a8b6c84eb2bec3118af484271fdc11f808d053e113443640a981c6189407182ed00520184008924f1ed203a40008245047e34ac02680e901e2000412286f30a9e02a414c41db8c2a461c42641118f8607c41c48e52815303f4344404984ea15ba014c04d00ce00c40148d410a7a004407184870492090c36785e900920bcc312865926961e4422683c480931b3c2ee81150c8e0f1c161863905da084c182868b0a3a10242d985fd0ac2480c2be81db22823e8418b81370a4a01240d480a88093044402488d706e610e40498d9c8223397434381110f41076e2c6857d05da102432382c3047e06bc0d3818703b6080e0d4830683b702a40ed80498d0e01220edc75708720dca054ce61071e394a008c0e3090e0134054800101d203c4030824500220bcc7b4828f249e08fc47e804317be12643e0842e80230004122822b032a0bb40ed87f7000209141aa8011043204bc1c5823e83b70aac00840a981c6078429e82491a82090c36785e903b616cc2d889d712860a3c88c80a905e63f642f341db809a092407186cf03c2090c29e8487236e084c179869b27761132071c1db090e013412480ed01d203c403082a70e420bec17c83c70f1e0d2495f8409048a08ac0ca824901b20bec17c82c30f6e08fc35785c125020e2c1f585690ae204bc0398bcd094e10cc286820301c6160498186908b032a2472c42038eae397474c93070dc5038e2c082031ca6038c15a8751235a36422c0c89115123984729858107121d243a98e630c96395c70b82df08ba469a3dbcd2b053e15c414c478f848a08ac0ca82490f6e0a04928838b047e02346a5871d25211c860ed82450492018407880e905f60be402688dd0556010c39092f90ae21b444764721845606540bc43c996ca11321c5d32f25950a9e0ed85ba853f0a9c07e89590085076e3c781db0002090c2e78409053e01340338031005214f40f082fb04d60be414e8487078e17ac2d985b114d21c6433c83c907661f4c1428fd922824e54588848d1cd20e2c3a487211d16415471947d39a820a1a3c7c1db000214f417d82f918da0a043bc8c6d0fe9107620e8dbe8ef30004121880506b115663e989d886ff28b42628a32853f076c17d82f905861e3c142828f090e000429e804d00ce00c43bc86270c3e49f495f80010486173c0268067006214f40f084870bd616c433c87190b1a0ecc7ec91652282045c9ca8b110a1a0a7c6c1837f027e1bfc3cd855911b10a7e14f845f110104467298d911c56375c04981108ef30ec409786430ef120162e781e10bd616cc2d8891b0e3224cc1af8fd88f1f076c0008487093235043c787f9050e180c26b478f85f20f2493486788cfb117c58f437f92ca117c5154257835a19f20edc0011a8214f417d82f9090e090c12b8285051e20140ed92510c4e0dfc9ca91b70b7a45047e5872c83b7201412b8001048608e40ed858d048608cc17d828f050a350429e81e105f2121c313861f0f1e158424a8f7d02c64c3c50a844d2049201617d8257051e0a140008243009a019c018853d05f2121c0c7880524a214849c691b7089a4a42402c04d0002019c01882fb04ae0a3c0c7878f8b1a14f40f08487091a4eec3f342af830605f402142578002090c2e7804d00ce00c46a0853d05f2121c12b878f055e04bc14384d68f1f00042438499093a090c0268d410a7a1bdc3c7844d236e0f1237bc4b3259d095e12182fb05f2095c0d281b5055604bc89c823f195a13ca12bc49904860bec17c86f7100a095c279480585f212cc5cd8bcd100e061c0d38804900f06bc402d141047d1bde24e823925f21bdc0c180429007234c0eb47f78c720faa3f8c1e9106d1f9e5548df68fbf152c81b47d988a62d0a212c02701fb03f421247c1896a)) (q (ReplayFast.packedGroup 6 0x44ba42dc63f10b5181e2d086068eb71b0482c421b819a086a272c1e71209042608484e480330d9c00c46ef83ca238a1bcc3790eb5114633b84508463155411843f383b20fca309c1cd0c250ace0f482b288db11b43774663838a198a02ac6b300a91c2646190810da2241a289c5d906970d2c40543b58a262b7c2888ad686970ed4067433da49a47ba12cc2591cbd05c6440817302e2361a0c6c83703190b4616880be86630cf4198834b17a9144e28d851318cd0b161628708910b062c0a881570911220e2d2902a910337a4766816f1b49087e10f8f4090ff03ec15e487b94d629dc40c896e87930f2429b45638ac6119c232898690ef050c03186948b3f366470f82291cb109fe2cf919e84f709fc13d88cb1bad09ee13d82791bcd09fe71f8e5104fe3752437c06310db017401347618d3e1d82170c9ad08ce0b82434ce471d2609ec72c48679e923bd432786531e9921760e892648bb7176c25c485b876e12e2051c7291be636cc78980a31e39216695d897313460cb44be4347868e302242ac2c5257921364648ba090970ecc2ea8448907f054c047426384c620ee1b482a90881112e3d5844b0baa0f0a419c04b0705097e12f82428b0f11346fb8586882b377c0158d988147105405147d399f21f4a162c80705891bf696c86fc845f08bc17a482da5fa39cc2b58e70819f033c227482588d2278240dc36704c1203e420850a9017009c06789528f13033c3c4844a825b0bec09682f4900f05c40b98d888fa71f4c2328f4e8e6f1cdc2328c1e845f246c11745878896112406985868e9724343a54805835e069c0c34087810e2eba401c3670dc50d1e1a38c6886e70dcc42d427384e6377a3fdcc3508ba308a3f0c19109291f6e3ba849c819f033c42a47d399f23d4460a422f845e0bd23e1c7610979181e3039246840b3da410287188f6f4da47c482f48f431a7c3d0450582ae14123d0c6a70d5e09023c7c64b1b410ab6156892c8bf72dbc54085fb17111dde03180270efe1ddc08344fb8866125427d813680230bc40084779805a36623b0c6a70d5e1acc1204753a2623da429b473585d60bb2201c5a30fb6129c20147299cb23a4c13f8dde8e433da41f0432f968e2c7c1978b128b3f145c2878c0705ce319a252c4a517fa0ba42cf437d81121f8218bc5ad062e0df421e450b8cee142a10fc21f162a2a8a38ac45f15610b4e16982e505962a4a37bc1d110ed14ae86886a289df246c850425f88d6097a042c0850a5506f60de84ee815b02b405385668137026c7f6441791a6105a04dc09b24a91b8e199821c8d4723c44d2469b8f560c7c06983c28d2f25bc22f8a7084bf265c4c589748487090c12f40958a2e0252345c087080903ee0da80fa87970f2c33c468791d60d143434689966e117c4c14687935e0cac4d146859516479a30ec339068a2f3a30cc1e112661a9c89946159c8638547238dfd0eaa391225ac499096a13a22f7c8db058d167e2528a2a837f06fc2cf45bf8b2a2d4a1ded3610779160607e82648adf04946bb935f040d15a689889b28437086c11f42bf92360afa1ded215077a356c2c482be8a6f176406a823e8a470e4c2de44ef9eba1582274c4990dee1272258c525093911c61198028879b0f347784439817e1384322441d846a010a064c0290492032411f440d81fa09a21f5c5bf20490b4611b92a6858f0b1c1688a0f05962832168c2e305a22d9a1ecc81f0e390eae000898c86e73e247b484b90976162c90e434d8192492219fc6cf0491099e07e826686770ffc2264329a61a394a18fc81f08910c5618f832104321a8a176d0450021091654d82ed0b260912164c49909de1272122d00b17a60cec6064243867e2fac1a68aa0802300440edc36b005300a412140a98cbe0eb405441118dda3ea2008c01100de4c84907800101d2091408882f903b604bc6bb848707d611349c893ba83b7044417d82f90022076c636828100de0004122806f01d20004993920f264216ec46187f9006a15cc6b886831a56439a0edc01100de000412280e91a9632a40ed810b006a15cc6b8860b115d076e008806f0002044407685bb24fa0b0c51d81da83af3fc42264111822200440378001048a01bc000920f2642352c2f381d7090e474c32c844c83af01bc00088c30b7603a49938d770ff200d42b989131ae222ba088c2f30c4a0044037800101e203a4993932102220c5424384990592075a18ac2f30c4a04440089321241e0c5431b926d006a127428684b908e611f40378001048a44c419380ed058616ec20692bf02160dcc19493030faa170c5f1432986e62fec22e8c231ac2307218ac01100de000408880f101d24c9c990842f059309146a588fd065104461798625002201bc000824501e203a49938111090e3da41ec823f05321264675831503af247c217411185e60044161806f00020914898862504d6191c07480ed241e4c846a585bb081249f495f83291a5645042b485730216075c1d783d30756234c0888e5917f6398c30a86190bde0e620edc8031cb9075e03780011a5615cc085920f228203c40749327085e0c540eb82c911a6076a194cffd054e252411f41db8b7610244618d2b228215a40b081111cc612240ed41d780de0004122913103ae042c19441d7912a075a206c5470a4a2c42194c06f0002234c1948e5887d7) (q (ReplayFast.packedGroup 6 0x2ac43841138aee05243188491091e0e1c0ad81130362057c6bd829482bf15dc318828b00be07640a381150ace057c0528123024a0194000816704860ed41e982d305ca0902169c1710dba3be20b3c0011c9a0b4c5d8816708d20b120b3cc2702ce0d1c79142939342352c32241b183b2051c85a81b7035a019402f860d00021f7c31481b11f6a08bc121920906d908be7268e0d1d39044e0ad81490922123c07681d9028e017c2bb863100ca00041ae826b052608bc12186d1036e044c90493c30b162682089cdad1dee37b408988011dd1090e09280b5229e057c2b3422f83b2051c091812500ca000411793c30002352a117ce4d1d1e2ec42348c272411056e00085770292019431881d9028e048c08f81ad00be0164248848f0c4a15e47f593cb258e141c0ad81150642159c37180a5022a202c72f83d3045e1b6442a422f9eb20e141ed8e6082b73fac0d6800106b634ac192414982b60524248857703b2339c02c805f0156078442f415b829212440ec822f0c4a186c177814307120bec08a815b0a82000412183d306ae2094139ce3304e63962121ce8f1d2e3a741ed82431cbd0e260a18149045e1244247936905de1894161800103c222e40ad82910711056e248848f22de44540ad438983c2050c161860d07110d5e8e4835687130764074838910061b8c021820d82ba08321c4cf291e463c741ed85fa85f722e4117429187a621341d289e109864baa117c22f051e0454000814905220bac14282c30922123c2bb860d0da2339c0a1832905f6056c8a78cd500020d8e9408d4b0e11056e2478fe902b50bee08a8cd102b60bec74b43298e9e4ff41b187c282b707643e5815b10110bee0008387065108be2bb86290cb605242488541000215dc3ef86290bfa15948d88ce5058618341c386d105ea08bc1b481230e3206c40d79311103a17641b681eb229e3a7461385950b2630dc17d8ab918b2414a1b6ce9706530f4c1da832913c105be0b789ec86c718fc8e9804d07e213b21abc0e90b010ca6234859107ba195a17dcc2f0986317216fd2c31555080e0e98202846b08d448c42af86d6107212bc44d005109064d892b8846317c41ab41818166060434a42178f1e368a101c1d11239064e324840482eb0d141cc40cd83c2009c2ad80ae8133206c439403f849200fc06683e105da0bbc7b480630286051409990450022013432e865f0c8e0b0c1e381e10bba0d4c0ed80290bce110445d857d076e0ecc8db8027081203cc3bf80a902b2010c05c902b01320d74292866e8133102418e87e10a1a149421882030132167c45b832905be231c6f2409995f22bdc57f809914ca198c57740cd807e0bb41f0806300ba050c177872123061bcc17881e1093a12640c8824900521b3c9bc80cd0d1a0c54157835c8133360c577403f849217a404c81db0bd6257404c828f03b617ac1d68735007e19e41f0804d1ed20edc1d984e102ea12340c9814500c600a444288bb223e13c458841939a82019c01884fa82eb17ac04c81db075a00fc33c83e109c20ecc39a8f69009a0a140f0849508620bb40a18063005222ec1188776807f1cd404c85eb03b615c4147828505220eb40f091b70b7a13943ba88a108820f842598495007e0be20a6c1db0481033602690ad03b600a424d868d047d03061b1899c8133078417d82ed028a050c02e806302f2076c2f585e9005246d402180d10472129c2d885b307961a3404c835505ea0974117409985da018c02e91b5028a07840bc814303b6010c01480d50f020344079823501720e8c066822b208a04cc19382c30e6a0a044f280990ffe127204cc26b0cda102441683c709e22c446898fdd0a1a1fd417e825709d202640a68175018239b20bac389117a1d2438b82168183030441a86c121b10536567845f12f9030655584c51549026641684db018237647168d931ce6026468340c1838e2edc06083bf06da1d0c38286ed02ea1562060c1c70a6a030460184c5181903060c987070fba05343cf876f135603045fc42179ba236146ee80750b3a085a274c82d1bbe2edc73444db9cda2edc6f1425784ae1a5c7d78a6a84af095c1df897f0cfa401a253c02905da05140f0806305f601740bc814303b6010c11c80d1236a46dc7e593cd05ea4d744f2449b89b6450217dc1e1117e076c1f0804d05f605140a1806310ee22fc17d8063028600a41f085e90bd6076c0f0849b0b6216cc1e586fd05f6050c0a2822f07d6129c32c449b85f605140268349028600a417a91b7093a13a424d8fcb0be90f2e2d985b120120f2c3e1487790ee10c41f2802721fa02ba45fc7350e4241140f0829905f2017403181db0bd200a445d92d9004d22ee00e84db01ed22de542845f12e12286534864511cd095e5ab8b4d16a20d8c585403f83c2123402e806304ae0514048803f10ed13be45084ee916b445c45a8c50916713144e045198a3614644e4487f92f2145c4be45498c7221fa12bc80f0a4e095c44988371271143e2a48b8f0a1e2e9a453c8a7116522d688b851915bd21a6433886909cd0a867918ebf1e423c3c79482a11d5122be2298990914f145c28789d891430acc52a489d88be131461c489984123a4244ac23f117603da449c805107d156e41b81068463156c11848918ec249d239bd3250e6d222600085b886630cc48f540a7814e) (ReplayFast.packedGroup 6 0x29dc2e086af03a21dac5368b5b14e613147b5925685bb074405e82dd09a60d1c4ee42dd85ba495a1a3c6c50b821abc2628a730e9e417c23e83a322a635ba1a1c6b70d521abc26b434192de29c453684d10a621afc53d416f800229dc36485c114da05bc415859520c104a60008a77108a04a422e8a710baa17444884129839a04a4539811b098e4f2c53d82c324b904a61e3800114ee0364350884502520ccc537839300c2016c076934b19c2009c6cc8073087639a2199c5c1108e29ea194c1cd0b8211bc973432194c617645384315800225bc189c6c50a610a46536816f08d60a4217dc29314de0bec1f78a7507e2211418982d314ee1b24237896f00324e149e089dd07460ecc53981cd098e14ec3cd84ab0f0a11cc9208a7910861262189c293072629ba17dc29314de1c744b7846b08de29b453b839305a700044b7846b14da1a5c1498a6f05a6000442283e107620bec53c803f0b6212b217dca73000225bc0e884c5265a0b763d187450e5629aa112c2250f2d0b4e2e6800105924db488f42d187620f82164c50d0b9a21148a983ef08662e4442583950ced0a4e232846714ee0a46000896e851b1f04249428b86d21f12130d11905a1096e2f7828284873334396917e8483485413442258f164492111c0bf05521332106c1e70ace089411180d1087d07be598846f130107ae007801700d507661dd84be83af0eec44841bb893a181c24c405380a623720dbce630c9639820d5cc8f183505be0b78a6c835311a4561416f88d229da083c107181a0d3c555416788b231520b1c0c70931052693b8b24824733f4594411f85922d92072d24f0cc2026400b9398818f12cc2c486030c8902d6525823e815313841e14087810e2cfa02cc08b00b220f2051c1d70ea502263a9802880cb2ff422e8c0880b31404202401981da000400c8123028600640ec80e903b6010c01480590ff9017e55b8465155d00660768018809306a405a40198092076409c804903b2443c02f8ff7011201240ec8001003205a414d8147036e02a200cc05f00ca0124044801903b200047fb8147035a047c0638499050e064419086670145031e08a85711956186c6a58d2b0eea1ad205ac4ff0355028e56e8e4f1c7e0ccc05140a98ae20d8a044c089009200640ec800101d2076c2fa877d0086047c1ae86e10da216ec46182930ff10226024808881471ec42cb85be811306b40ec814680b308ac0ca40498092017c7fb404980b2050c04482ef05d6012417582ef000232aa024c369022a019400c80010932058c072804905ba07ac74c408983b6022402c80a9022a000417886d10c4e187c032814301d200a440e877b01461234293832906c5028e0a180e9103a076402180190002125416080ff014502a608a805f028600640ec82990932182496c8269016a33b4063820d0ef902260ed808900b20bd408a814303b203a40148043103a244c10680a90b520a9a044c05905ea04540a19189249e006424c814903b20004074808917be010c051c7e50146202202cc05f00b2050c000880d02cd056e42184928227350c11f853717a1006607680010032044c091c1bb10e1044e076806506160e74089805f03dd044e000806500be016400c811303b2056c2108147036a0494225812305361db414b92230d69048e0918125023e199c0b781e904c21ad4184827b0db221a20b7c66702de07ac2658e3b18b2194c6e2416f8cce3a3462c815fa792392a0adc39d0002019402f80590032044c0ec8147092e047c092812302b61db414b8ceb04b60504387415b835a07842b3815b07ee4204284415b82460644092866702b607ac0af415b8cce24bc8a78e38827b36048e9863f0e9d041e09e834506862b7a00cc0ed00be01640a18019020e1fc40ad410780be076400c805900ca050c0b78ce70aa61ff442f848b020e031c0d9c1db008505be0f0886082770fb438f834081cf4a7c23287d88033019400c80a588560c2a00cc05f0286044c0ec849700320bac052811502de1204063880901ce33b409d8cea82df044c24b80b501cf15ec14c40b599da0392052c01905e2044c24b828d016a11f424081e11012017c06381d900ca016400080e7000e02940bc877d0d6e202c0d98d67191a05bc65241b3a4620ed2073ccd500be031c02c81d902f21df2044c05f00b20764074802901fe010c40484890112155c10380f6816b0064146806505d60bc4089849700be0164073836b18ee334405a8cd5229e0c4c241848523521c3c0d988b481cf078407341b182f2010a0b3c17902b71614014401986ba045400c8113092e050c16182f52312056c0b1c06500be076424080c710121df41f9815d143e17e42268afc82b7044c24b8115029200ec032805901ca0124000829102b5057e49782dd1d31056e01d80011d2e3a7474f864b184e16545f486230616308421180e9089503960f48149229900662b980188147022406440198226125c177819100760b0c0a1835d00920454032805f00b2076409980010c62460c92786f30292006407284811012031c405877d0db20574044808b0b3e1b8c05140e5832200ec024806500020a440ad401981ca02945ac801901fe058a0adc1910076017c02c815b0dc6397a0adc115062a00a20a4c1d9090a1f2c404401981ca0f9400c41138aee12440a486310226))))) (q (q (q (ReplayFast.packedGroup 6 0x10c34180ed04b6056417e80010e06029c994919f200a1cca061c2e5003207cc171806100b603a407882c305161f14000870305060784076825b02b21b2c1b090830e861cec39c80c3004e1a0c2e489150c56190452d909f0cea1e942e18a53089a0f8c0bb40c3800200640f9870300c2016c07480f101da096c0ac90830e821ed43a187390e760cb40e2814b05ca0b8c14581e10d960bf41b0815d14b61f2c08b81a1042208cc9c0808d044e282c06184a48423210400080190e061b2c385808f07f2129419485c30bc5057639783610f8a19d47d290af049608440ae80fb07c64244530415d8f8a0a2c1618043057a022c31585870f4a170c25241598032078414187c505160d1c129815d004e03fc0ac866482bb006414187c504a60004381815d0ca2023c18e896d07c60c9c1a88353058e0b9496a8a6113d61fcc52d42c7946628d44ef8a2f0d860b1a1a9c2e305d22e5c6068c050d7a0b1e28a8b7a84b700640f981e105061f14161805b00c20954013825b058e0d1e1a382e305d22f4a1a3ca2505ca2882163c061058600640f987c50506095402d81e1004e4854000870306c20b1c361859305d20b949f18a2d0ce218b41a3834b8f4a1ebc2ef434785ca0ba42e085c30b8a1294504844d06960fe41e442c783e6006437d80010b760b1c0f9801900520e8419c80010e06018416187c5050609540f08513094a0d062e1845d0f4d0b1e000801903e61c0c01482c30f8a4854141825503c201845198c010e4a144c25282678b860194451425b80520b4c10c82530d5e1aa494141f38032078401481db058603c4074805b00c207cc1a082370dc2199c30d82c704b61fdc1698266868307cc1618001279603220f9c01905860d04000865100520b0c10081f30dc20d1a1a7c01900021e321a3c06103c203c407482c303b603b400088c304ce1524183c7750ccd07ce03081e100b603c407482c30802009c014820100021944076823b02ba07cc0478307126a18842da4343839a12a210dc5610ef6086a1a0c6e1058d06c68bd81e501da03c4074800122fe352c2d18ffd01f606c2199cd4b213d0ca600c800126521c0c22a84a485531a7c154809886433fac9e58730862b474c08543138f4212e217dc3e705ca06fa16ec9bb098a26d2169c01d001a086407b42d1a08a3872164c7351ff901a602683df00d10a4e21185b88523012c5ae406da08a38f2035c06b003201b20e4c7ff08621c920cfc8d10a79067600c82ec833303a429c40eb8062481425b80eb072105be1ef844882d30004037401783c2003c00b91cd10bd056e1c982d0826b3714329864f1d4102d60d78155016904a6024864c812b173c94040718d9e23a2010c0190491004e00989dd003209240cc807114d6004c4ee801912de1b341c087d5102e02e4538802114de41248a94021804229aa038ca6b0026277416b8a6502d20b9453c4021912e29ea009c09514da01c453b8a7b0d7e07344228a6b00420b8c3a1879f10c629bc009812924160fb43ea8a79098e14348a98a7308fa0fd41c9885b02b5004e0e6807114ee29ec35f8a6b00421d0c37682e3012a29b4009896f10f611bc7d484d3098e29c453c934914e504a604a8a6d00e229dc009845d14e20bec0658f6722a5025653d86bf00e229dc234882b0f3a1ed42f04071800225bc0ce816f14f201c453986370d9e066453d81cd0026076c05f866d026a29b49bc81290c1a025453741358d7e223c09a90fa825301c4539816f14f20004094824c833b05bc53c807114e60b0c12640718332131c0388a6a82df05bc0ccc00100262114148829305a61a5c537839705f63eec4058f93059105be000896f14f61afc26981cd0a7e1e7437582e91756497209ac19d0332067c09a402185c60dd2009c01314f205bc53684cf004229dc2e68a71000225bc009831314f1008618a801314f205bc53685c10d5e4a4c3dc876f004225bc0e489dd068e116c16e8ad0839300844b78315002629e42e0816f14da4a4c3dc86ed039211b47d480bb064100860098a7902de29b42c883150b8200644ee8a6b03960b9c010431582de0a42009c16f0522004c1a18a7680274f2c00989dd003225bc0e8816f14da170416187ed14d50b7653983a320bd05be422816f14ee0b741a98a7885bb0c5419480190d2e29c416e896e82df17740b78315065229c400c896f08c20b720b7c16f14f10ca63578b5b069d0c5600989dc82df004c4ee80191226091a094c393007d004e18a8a7906ae29dc094896f08de004c1994129825205ba009c5d10baa29e435088450652004c539433394ee29e40e6884506820d6c1998a6f07260d8c2eb85d3108600fc4244363839a29dc1a0835b12de0ca4539833314de1abc53186df1faa454c1fa847d0bb50d060b7834086af0c5453c884506a50c56269835714ee173418a8a7086af07341ab435b839a00040948a7714f20d5e2698357265e29c21abc6c908ba41ac30b434f94e6170421a85cd0bb229dc53183650d920d3c149846f14de25bc00c80cb13ba04a453c862d0b260ba49a787930caa1f3c3e383a30f0e1e9496d84af09ba29d21a7ca7706ae18b4262834f12de00644ee920b0f361f242c982e914450d5e53c866b12de006409489dc8653131c194434f868e072453885d914c63dac905434793ba29c42ec8a630b9a) (ReplayFast.packedGroup 6 0x46409f92110b26083a090c88b177e19cc5dd411b82361fea08bc1170086000400c877305c62fea08bc043003200043b98bfb039604847d3873f0dfe045a090c1ab08d2059a08dc45908d2316a08bc4c72135044e0ea885e81ff1b143668be881bf074486380de81fb3a442b68e6881f721642358a9681cb075409c40e3a08a379a06bc5170e450336235907081933e3c159921481870c9c403818f002501466a1853700a2044a053d0250575023634389888117092401485cf047d01fe1528b8916de263443a8b7e80e707540f0910510dd01c6198807100e501f60ea81e10316063c03f8151006221b2039cb7d15fe0cac5b64071843a0ce41a28b68802f00640f08031015a47a2002c155028610fc00280170de6220c192401782aa0d9c32e8017004218845c38070802f001400c81d5028610fc0aa8367037200c403e8391019a123c01f400583c200142ae854f0c02275c3678020800b07549f482f104ca0644039830921b60c340028019049200640f5801d01e60bc43db81d527d2050c21f815506ce06e40f086cf004a048406b85cf0d1a242405f83e10ae602c4414859b082a36647488e071c3e3a4c7458e7700ea15ac118400580e60c3486d8309064e00640ea93e905e209940f583c7001e06443db8143087e05541b381e1005208f46bc80d504722424367851d01ca18d433c803f0d2a005c20181bf0ae6143422888290b360014022c68908ce114c4c24005800a011404584fd081e3a12022c1dd1b4636546d08d9b1b2e15ac2c180450be210dc1bc408b8116114c22f89c901c6270a045c08b081e025c73a8e830942272a045cc41137e30ec0e88d60800b362c7028e0b1c12380c2078437000901ce0ea81550316061c00c93e905e2099429291cc80cb2fc4720404380320bb40214061858a004a02dc019090e4b1400088008087019400c904500b6010c2438e42808741140328e4f208a01940768d8f208a019407684a3208a010c03283c71c523904016856d071a392c3a687a900c2029c0748001048600a2030ce51230a375202dc0a700ca41146fe805b00ca41140768d8e80b70e8c82280a700ca03b407880e900b6018400083c700e6076c04580fb07462cfc7238e41005a045a045c5a503ce02342d78ff10dea009c898842701fe325a039c3a3208a019400083c700e6030c72387551c8a20041f0407380ca411470a4043808601cc0f480a701da03c4074805b00c2076c07e802701161ac404782190051022e07480f101fa00040a585a5044211340ac404380324114039848703d2029c07880e900b6018400085a302361aac07e80270116010c392842722fe0324146838a82b3352c46182410789052e00080c907164854206854f0c15046e0f491a9011a109208bce4f1c8637f4722856d0bed01ce039800107c203ee2b9839318f901ce053806500b601841e380c300e615cc82280010c2a168c1494073a08a390400c80e901e241140768e4701b21aac07e81e9004e363c039800106ee00b430a8e4f1c2a390c6fe808b0ada077c2bf80452726078c3a4875103e21b5438886e51f3a028424f842f053a07fc10a870d0bda11d4724870f0b75030e2048724816f09ec27340a78002194406180b7014e019402d8061000203c4199820101da41148bd81e501d216ec71f80fb031a1bbc213883e81f7012407d86b103f503ee1228e4e816f02dc061c05b0002352c10340b780021944076805b01e245ec0f280e900c206c40bc85bb00860e4c92180fa814f03b402d80f101d2018400086670c3607946a582071086100401383fb0b761dd440a83930d71019600c81f30742029c17480b70032018402d80f103e60a0c00087030f8a0a2c1618117172e019408d8f890c8604bc23985c90f96301419a8c0c80cb07cc05382e9018602dc0008064823707cc05b80a705d2300405381f3022e2e5c0e080190002030c25288a50e05045e00c81f30f8a030c25280a705d202dc030805b01d203c40f0828b106e010c0978c010032000413387028187029c17480b70032018402d80e901e203b40f9825b02b208ec0f080010e060a2c22793c10b0e0e8c9c0858d1802046c06188370dde422c99481cd098e184c232869920f5030e00c83a107c60ba40008703172e070436484c71f824ca47b382df180a089429d40a7816e0064030805b01d203c407681f304b6056417e80010e0628cc2c980a713be00a41d0833701864d1c51684c506b23c92061c25b003200040f98703016e28cc0fa84a5069e164c30b87b30e26082a053c01901e207cc12d81e100b6018441b87c501d20a2c02184710d06000406180a70b75030e00c806100b603a407880ed03e6096c0ac80b700021c0c0f08a330f8a0a2c41b80430d060ac4238808f025e28b431680c3145e19d42c986c306c212942e1834a8187164c36183610e160fe499484a508aa170c7608eb7060643da05bc01900c2016c07480f101da07cc12d815905fa078400087030f8a0a2c17282e3018627ac41b80430d0611c404783e3022e296c38583f926520ca425285c3200a19ec9768197016d045e26c801903e61f140f0806101e203a4145805b05ca0b8c06189eb106e010c34180010e0603b412d8159011a045c25282fd200a0d0208bc01903e61f140f0806101e203a4145805b05ca0b8c06189eb106e)) (q (ReplayFast.packedGroup 6 0x48ba095c1b1000204ac9e085c1007e00644f181cd1586191c26082e90f762a8a0d8c03f00022b0c00c89e30c8e0804905879b0f9207c40d842018032278c01f87b90f3e482a044c01913c500fe2dd800112f22a8c1008abd0112087c1618605007e2aba10fc08904022af42e68aa3158a215c0098ac7238e46dc1a283711a7e3fe456086a70a1a0c1c5c8408984022af45628857043e34fc25686390b4a022210fc201157a2a8c0008979158a0b0c01f8aaf08d6184426189e305422afa01fc001007e0cec0144201800225e45518ac5017a117c1c082c305ae1b8454141f18d3217742608ac505d2134c5114127858600644bc80cf155e07c456282cf05b62a44541846b099e190c093821f25c507c631b8d3f0401033e551801912f2033c5488d770c864c641d18abd03e220bc16182e5158634fc56240cf803225e40f08063059607c455e8b5b07621abc52480ce84032b0c10087a30e8a00644bc81cf158e1d6c0094201803225e431b82011fa90a8631b87d50403498c00341f1839e02f422f88171f521c9c34986e7158a1d9c87c84d48347068c22140a181b201d405041ef80624bca0e4c1e106aa043c80841c788d6119c0a541598a3221fa066c0cd02b104ae09586ac83274abc60040b18e2a25da040c18f11be02c4040808a83230784374416386fe131c1d3411f83e211ac0f740d7a46e0d7204cc5a3272e0ffc24e85a3272e471c1ff83e10132168c29084991f6e0ec40c9409980020ffc2d183e1272e00fc333809909ee08f408f8bdd02c502661ff85a3238e4e5c2f484f521da1a2c22783b10326126201bc1c70a5621445f589a521ca1bdc3cc819b214900be1e980d7082e0004017851b166a26f45f58c1901261b344dc80b9017a4124611402f832e0f4c06b80011576004c4bb8aa1155e1d6c3a186ed01c200044bb80b9017a4124558400b805e0a9469f800103c212b42d891cd0546168c059800b0b4a18e49e586cf0c4a026431280370c6e18cc7f582a9091218e49e5837b0be601c40c893990392081472c41c9806e01f426f82a10a1e080429783848323115c3d5402f854a34fc31b800103c212b42d882a30b4602cc00585a50c6a4f2c2b886cf0922072430c8625006e01c4017929126da3e52017c1e91a7e18e431b86350c663fac3678647000207842ee81910152204c18a8eff04023c2c78f802f17062e041d4838e8553148484b42a58d9e0a8c32e82310ae216f42188001054a00fc0f0861b0062067c176814501d64bcc24a911f24da2212152c5710a890a8e36781e108f20744333429f8b464dc4214888880ef018c45640238e4a0b0c03b80430032008c03d80010e064114234829880ef010c00c802300f60004381859500964dbc2348e9080470b0c00c804300ee18e4380803501da000429284330b46008a03bc0190086286407480290086000400490450ea60a9c6a585b723a615cc3f5407580ea01dc16841f983aa006402e806304f207e20a9c8f902a601ca0bdc03102f61efa14ec47325ad0a6614c8e4685270a4c6c7406580ca39c214cc8991c0d0a4e6d082091b15076e0ed88ce833f076c0cf408583b602120ccc1db03310a360ed83128517076c190426183b60982111c1db044502a60ed80a88303076c0c0427983b61a520aec1db02b909b60ed843884cf076c2d3426583b60b02131c1db0bcd04260ed8108813b076c04e425d83b62d6212dc1db1439092e0ed895c848b076c1e0424383b623a201ec1db0079000e0ed80028483076c270423d83b6135a11dc1db099908c60ed8440845b076c21e422783b60fa2112c1db07c908860ed83ac843b076c15141b983b606e205fc1db017d086e23792e28433076c49e4215842a23843ca421588d61e52108c04d16b9082e30e8bdb06562ffa0e5c019048d01e654480788247072c53e4079802601e4091410f8d4e043a102c7370002204a077c1db03aa03ba100c4cb232620420ffc637223903ae0ed80ea837b00d40de41fb84ba001417a41f983aa0d220f9d045053107c60f78469130d07460ed81d083d341146eb41e7808600fa0f1c04307be00fa0efc26d04f2374a0afc1f907de324209ac13502bd07766fb877081e703cc46341d9a26200a20e8cf9501da067a0e2c033009a4e0c033c04300cd07060ce8248837b01341ef806a83631b0c2f24185885a0612073c0e70002011200fc01f0435014e359805282bb1a740ae41ab8d5e0aa2034c03500d1013e027939a834318fc0ec4009800200220cbc1d3257e006442e4191903e1a6a0c6c0310f11062e0f28204830f162c1b94177822a06f2062c367018905c64ed822c82db078448541678aba098a0aec6a9062d05665c086d908be0eaa0aacbab227504ae232845315990026695801905da16940048a4d0b7615d40219195199a00640f3920f01da03c409588a88013333400c815505da169400c80430ae615d43338869022e0d349078659001105562ba8ccd00320bb414d413b82763bca0a8c171110236bc0b68dee829730642888c12827f15cc40083d8822f006417681168243368471282291cc1045e0748117024200a400c80432642000433385711a96230c2b084e5053d045e08b8121008604bc1de933e8243045c0218121077a35da090c0430002316400c877317f61f1436281cb06ea1cfc37f87130242) (ReplayFast.packedGroup 6 0x1142dd80010bd20ffc32380c1005a12440b7803a810315ec2dd8045061617a40024045818200b42dd80010af601149ba82cb0102000413d829b131e117c5c540818b76000402280c104fe030c2bd8491010208bc01f936b02e60a4a061c5bb000201149ba802d006a012c165806707ce15bc17d8289113a22cc4e34045808a16ec0009374808b15ec060802d0b7600042b9827f03a20b2c02283e7190216f43ab81210c96030c7138229042d030e248848f26fe087a060c0c30af616ec0f0802d013600042b98a29047a0bfc06081bd27de0f9c0b5876502da18ec7f2813482db0f9c44e88b282d716ec2b980c1006a078404d85e9190205ac12a80f7005105ae2b985bb000207840608c81013605ac527808a82d715cc2dd8001018603040de802d05fe4fbc16a85ab0511030606185bb03c200b404d80010ae628a411e82ff0bd617a41618029089a01141f381bf006a0bb40e88143028a043439a82810182220c47e81b281831b1c04580f7112a02e40d7935d090a122c0c4803f22d2270c06089c0821b0bd431e8641123620ec2729010818715ec2dd8573145208f431986350c6e030c14f86e0818716ec1858573145208f431c86350c661394061857b03c200b404d82ff078e199c0de8491045e14bc27e40c3821a4044179835503f60d7204dc573145208f4238858b006a012c7fe806711ba0adc7c8817917b9014e162818f0b3e004a016c30b005a16ec2f580010ae616f4118816d236e471c64083ff0af617a40e8809b0736122c061852702d600a40be818305da014c0de93fd01ee225414f81fb107608ea0b5c5a102d607cc4499133107601cc6a08268818716848e3852125922d840b581f3107621e204dc30b02da15cc2de81d10b4232041ff81e10136425c01f8b610589026e2bd85730b7a07442d0839b1d1e001c04d818e805b16ec2f585730b7a08c40b691c7190215ec32e849103e2123c0c38e8f005a074498b80c282db15ec2dd8001061617ac2b9839b190216f48db85a1046205b424882990096081c15b806703463e445ee803f26d60b120b6c5bb236e15cc2bd85eb0bd2199c43382a305320acc7fe416b8b3e1ca457940af831e02ba086c1ab202103e63bc8e68818b111c12b404980920d7413f4011a70a045a002c573002203e40f086cf072628a413189d70b4a0014111901100e209fa002c6cf058e0314179800506b903e6000854b0aaa172c291883326ea157a015cd930056376207acd8317d502be162803e813f18e423b409b80520bb40a181d100ba05140898179055e274a03ac0d900ea027a023c11f268e0cf2016d0451cb241141b7827f03ce00b401880ed033e2d740e881ef00de02bc0238431028a072c12e816d02ae0992016c27f208a0dbc0f3830f1ca639746c8802d0832026c0f481b70e8e14943a886f901ea0bb421380190a3e03e412b87ee81f300640f4816b0a1a024c4de89b71ac21a8a07ac50d05da14d428f8133156a2aec08680f901ea094204dd0451b2209fc187836f05da081400c80290136213c1e44201a08a080472c429f80221cd4322428d822e26ca09ec13d00d109fe03080a5059e15ec100ce5d036f14bc72f40618ae600d4021839307be080448182cb036e1244247828d055600ec7858f1d1e321284152829f00164dac0308c450a0a01f413f8ec8854b063c1628db3007e004c04b897a8077123c1c98573022a039c1f38625001600ec1ff91b719020a92155c04307260f7c48182cb0402191c03082b1208a0bec71f428d822a0ff425d8887051a3edc0d681b527e21694059808e80c315ec1c981b709220f7c0218903059615cc0e8818f19020aac02280608557123c2b9811507fe46dc152c89f043d06de1ef804312060b2c1008393059e0a941f39045036d0a961c982cf07be240c1e385730cce0b1c15286cf0f2215ec7fe83ff1902364472b840f05550b3e8228e5884030f7c1c980431e360804021839307be3c6c82285730596039c2de85a50eae002c0e882fb05110b2e1ff93ee816f0a6c3268667016d0b1e17782ec820f041c2678416858307a471f826f1c550af609c86d285633b243298f1e80cf019c03541cb803215a40e5423780ba018c3584085846240ac0429141046e2acc0d942a9879208cc3a942a3a4960a5c27342a1834e2a52100c2010e95096609290ea844f11140c7421f831e001c12c4201900249ec22441f7868a1a14233808c82ff02fc1868226813b02740bf8278814f104405341f1851e3f92083c1070a5104a613d829b0252139a0e1c5bb1a96230c36b41b186361d8449941a9a08a37520a8c09b01660d7420b8f771b2104ae8e38fe4824f00242cf40cf945208f2053c151007d02267c783c50b12029a01fc089007e04ac0678abf000225e4551812707da117c55e8fa70e7e1e146c1850d03861834014852d074647ec23984968257033c55f84c5007d02260678abf007e13145618127007e033c55f862d0c8e130451187d10e8a2a8c09387e90a8602244bc412795460b9401f40cf807e2a8c06782e7024e278a067c03f019e2abc2678aa30e3618140d4800112f1033e01f812b12f22a8c06789e305ce134c2e3881908be2b0c55e81b103e22a420d8c3b11ffe06d40d841f1954600fc06789e326861cfc37f93d28363190c7eb411985d218bc9e9811903ee))) (q (q (ReplayFast.packedGroup 6 0xb0c11891c7236e16f401b92010ae213ca012c025033a12dc014844d01aa4e340ed815702a100962e6830b033a12dc01485eb0216113406a938d03b6058402c93d9014500160028028803f0e4c0f340058382009401585cf03ce41141768063085606740a18181000a061c02e857303c217ac12186a711ba471c8db801f053e04340398048805700940f1913103ce0e4c01580e68103103c20d8e86805706740f082ed00ba0514031814304f2217c0f38573208a46dc64083ff009228a448b821f06b20a040404025833a01bc0a1819d03d612dc01280bb084e108c0f093bb00560fbc0d08136805700940e080bb084e10a4015819d084612dc32c828f24fa0a142d88407272a03ec100402b819a411401280bb084610a40e0802b028a067425b85b30b62177420481e105ea191c36789d701564eec45c825f0afa0c3c06040cd8382009405d8427084616cc39a82ef254502ee822819d0586095c10a87ef01761d7441a873f0e264174107903107ae06f473640bb833a095c3f782150de20d140ce81c10bd601bc12b82c3042a1fbc01286f1106a1cf43d681430b6616c482281e1019a036405c80bb02e206f410884328173051405c40d98d820362066c19d04ae0b0c10a87ef004a1bc441a873d0f5a1b0406680d98a1a414428f89cc819b07040ce806f04ae00a40a28025019a448c05cc00b05e210cc05c8048819b0674161806f042a1fbc01286f1106a1cf43d6873f0f92051430780cd05d61ef42a8860d093a09fc04a839f11fa1efa05dc21522460b740e7803f01b214bc0fe873d0f5a02ec74e40d98a1a147c6b089cc8177192c16e868f007d00961028025236e06740f084b72776095a012c205033a1f4c1ff9387004a081201bc417005e4b7c01b87d5154102e6671842b0db60622055c5250312424c93e4003835e069c5278002812f0584435867f075e35cc85e83b11efd00fe06c8b35012e234c9998a87007e290c0ea817a812f025c01f8a42812f2fac3638b35266e1d0c37681cf0156036c0708097183222ac22f81251846196c0d0867881572fac36380bd1846173445581250342196c05584670cf23062055c125017a308c0d080bb16c602e45f58b35266e1cec39787430dda21f406e90d1157602442868183087e21c40c78c3117ae0d5433a82c902f900fe08989bd17d6171c0008c3508ca30645f582e709a603d49d3850d185600fc1e9847d0155044e2698beb05ce206461a811908ce3064089803f157504662e38bea8227134c3628113186220e43d1874526862faa089c001137a117c61185cd21120fbc5b1844907463e6c08c8c2b142a2f0a055c00102be046a01fc113166a191c09984d317d60b9c14482f71b06171c01f850d2666047c0558226823f2fac26982e71b06171c01f89bd02f24e9c22f8c2b184604bc0d0847f0cf1044e2698beb05ce4d0c39f86ff0226048c5e141138e6a0a2207bc54d0aba168c18f40d38b5a0df2053c063067e017414581e1279603dc11f801d0541011e0c780a680430064000899e80272c940098b490042280c26393508027011c5018b5501a6143428d85110026060c5a740d3808e280c092801901a6044c1618b250292434408f833d149e4212089c01316aa056c59240d382260b0c0698b248227011c0728a02808f05540898047048d0556089898702de2d4c0e6920b0f3a1bac1748154822705bc08981330d22008c0e0828882df04cc0b782ed16f105be5aa81130d3a34bc5928b4f0a22034c16182d90dc22bea089c01316aa2c940898b07059a056e28d80d282272d540098b2521321d0c39c812f02b62d4c0ff811282b72d540098b2521321d0c3cf87d682273e2414e8b4e81a7360c0698b49098e008450140d39b06034c59884d11406006408f87d481a71f54021856302b60cf2056c467115d01b6036827680371024059801a80db034c03640839a8214f401a804b004d01f63e282f9051100e60f0805d00c6044c8238017807207840ea805d00c6044c03e939d015a005c0da885300520a9c9cb403983c2018c02e81130106159c01c88ac81070754429822502de020c09282970eb2125a0c3c3df09164ff201cc06300ba075400c81e100fa044c147816f007212c413c418382ae09620bec0b903363d8411f417b883e05ec89c417997d626f410d8c3482e71b34209410f8d3a043a02cc26700b100ae15a802a82df03b40cf416d8cce21a209fc001027d021e204808682d70f1c18a415984160cba075c0ed01d5052e14187c504a60ae2071c35d01c60d62090c4b703d600c488f87bf07aa03da071c30d052d034e138827d1ba5030e0d48de50412373a036c0e300da09bc13b409583d615cc01a8833012a03da02fc1e50aae017c10340c19ca61664730405f8aba180452a403f818200fc000805f08d2118c627405f818200fc000805f06be102a060c0c1007e03b42a3409d84421dd201fc0c10a1a030c23584671832146c01f820503c202743e940c3818205643e982050a1a078404ec0c308f6055c2e681e1089e034c0d381b511be003c04e90d481a7173422781a701a606340c440c38b9a11f469786a727160eec33b8571092d030606081c70002229a060c0c108ca145c2318c348183052c2348c488103078411b8063046a0c92022c02d07c100ee1708288805b011404086670616) (ReplayFast.packedGroup 6 0x360465491b704ae3d9c2138136801f00040de802d001e019425b8658801f013c2f58005009a0004007806f149e4e1c1228d810d4e009c3a7400f803a46dc027802d0bd617a400281bd009a000412b83c5242a003c11e84b30931003e0028667208a003c0148005208a07841aa835d15ba09d408182d300ee0a24045806d1f2a021c508404f8bd617a4002804d000216347fe804f00ca1f9c2c383eb00ae0224259810502fd013e2c68ffd00de4f640274065803a026202bc58d000a3ff401681bd0fce0fac2599253047a181c24e402d8bd617a4002804d03c200b40fa858d1bee0a2c411809d089a2232016c005009a07840168d3f095a4e64028c5a304ad00b62f585e9044215c400281bd208a00045da805100de14f400e80991f2a4e5c514823100ae06d415c826d018e0ec424a850d005a01f459f85ab1c8d015e000938705321d943f185aa80a317a42f58571176a088400281bd03c2404c0d180510b12031c322809d0cf2142c24a80e50a4d01460028a4f0bd615c4000823d1452007425b82610115013e2c681311ff900b64b182d50f9a05cc7b94027837a12cc01383bb236e0014000806f208a12dc075813903aa00b4246889a805b0014071823c804f001400081e100de411409c91d3034e07549c3835906ba17fc0a0808a803b17ac2f483930b6216cc0f0800507c2007403581ed004e4e042c6818b1ed20acc08784ef039201c41418e3e804f16c40f0801d00d617ac2f4824b0726009c10e867906361bf2013c3930b6216cc0f0801d00d617ac2f4824b004e06c40dd814c804f0e4c00285b10b66078400e806b0bd617a412581ed078e102403684e70eca284c099825b0ff2019407980c2803b17ac2f485b3000a14cc00e821d04420a5a00ec0010b6616c41c985e90bd600b400283e1009e14cc02686790482003c00e815d004e1dfc26440278b6616c4000839307c200b42f485eb009e19e418d8241003a057433688fb229a12542868669000a16c400081e1095a17a411f81b5149e052c03e8055240e080c0ba8162803b00041c983e1000a00b42d881e1095a17a42f585b30a66013c33c831b048219b42c483b3052a0c9c00e8fa106220d44014808b05a606d4527919d1622052c03e8055040614341cc8162803b00142d98393005a14cc1f085b10bd619e412086810eca00b42d985330a3e001414c852f045d003e0f0829705360c34116800f003a009c6a0404f83c2001448d82bf09f20aec0da853d04a64504045402d87260f842f585e90b6216cc0f080050b1a015c0c58f690ac2013c08782b3011249ac2fe9387035a0694213842903120d640f94015808602b2003c5eb0bd2002c0f08007000a0e4c248848f002a1b842568feb060a4dfc0a7850f045d00560058573072600140218035000617a42f5822103c232047f282950136022a005c3ff001617ac2f48221000207842488ce3000a0c2c2d88679095a095c247813d106630a42c786a70a0605a44388765229e08ba005c249000e002c30f880d027e0e1c1468038801712440048ce30ae6200400581151186014c1ec86d8801712446718050800f15cc00280071002002c408880d11860f6408b400b800a001c481880104ae26cc408400783c209ac2b9800500f201cc005848f092212b400a8feb0b62168c9bf802d2022063c160800703be0f3203fc081052501e6002806c80e717ac2f4826b049501ae00284ac80bf20c48e9405d9bee0a6202dca3b051101661a28b9280ab456c89f4051844e0d72024c05b022d00e6020857b005201040028299009215dc01a804b00ce017c03581a3003208e4119822b032a1244053803900a62ed41ff848f011e1ad449c40398aee00649b580390c51012601a82990096019c03581a3003208e4119822b032a132c333886709ce0a6c1ff8027011e4dac0c28038804f01dc06b802680834114734403d8e0611a403d4037803200046198a4106863082015c48d097900562d284ad1a55003600a800d00cd009605e845f01bd007e28b8f72800b070417685e9005200140f385730bd606740f0806300ba050c0a2801f04f20094514823d11ba00ac42f80ef106e320424580d10b7a22544f281fb02cd00ae002805d003e079c2b980251452018c0f08c810425009600281e70ae617ac00f819d028a018c0a1827900ba17a40f0827f069246dc64080790d6205da002c5eb004a16cc2d89045000a07842f4802b006e0f440de82ad1d1900de01580050bd200a401285b30b6205140ce81eb096e41140f080370216338c05288330d4a02541c18035017240ac8a081b9041a04b40b0891904d600f447981071d1900de6c080c500a2015406981da805706741618025000a00dc0a280410056051414880aa808306741618025000a00dc2f480290b6616c40a2802b0592047411c85570082076a015c0370bd200a42d88121016a2e1a012c145033a04cc822800505860c2c012826b05d601240154055809a02a2024c029236e01240b5810b089a0aa4051816100a9012607e803702ca39a445e8dde805717ac01482eb033a0c2c0a2814303d608f411880850ea646dc2de92010ae20a1a012c30b004a00ac8db816a8057001401288b1028a050c0ce81eb00561a9c0d58005208a06741618037009209cc819807e809340441aa85a52056093a015c5eb0616)) (q (ReplayFast.packedGroup 5 0x6c2d98109003e001c89187690d76009c0158429084e05a41e8887105ba41140588865139a00940258783043100ae000806f004e006c00080070ed200140f08015095a448c35d800f0bd217ac2d98109003e0f4416e802b03aa00c2015c0b110ca273428f8433096e447a013c01b0856338c002800103c2005425680070bd616cc00785e9003e20cc2bd802583c20424037887107a20a4c058809305b9007e003800f0216007c1e783db0af639f200fc00f0216001400088330af61d9200dc007040a005e00785e9089e00145278168802b001c00781e10b6203dc1024007800e003c0ec4007800a411400386cf1a7e3fac31c80148007000c0454015829e0a62003c0150ae241140078001003600741f091c7190204ac01a8491000e28a45da806100a64794048936b239a09a400b8d7702b2007c7468163068a481a00fc08d00aa05cc012401b8036000401580ff003e308c4de803f0a61007e00d801500561834000802d03c2001400f8981134a0d142e381d3229643449718967136e14340c182dc803f1aec01785c7004e2cb451c801f03aa303c018c75f028d009e0138531102e47fc0ea82bc805f2f8c29884c503260394180402d8002105c017868f21a2065c3ee8be302222692015c001166630844dd802b186d005600d800510ce199c00a802d186d0056007801507c100b600080050cce006c43389bb18422ccc015cbe9004f073c413907f1f51006e007810b002b0e1c01c400f8036003c0138001003a17a4015802d02a646dc002801503c217ac8228805270e168c04e84ad053609ec0b684eb007500b69b691e28057009c00e91b7002a1e0200dc015004e00748db8781208a003c0f08005003615342b884ad0251006e013801d00a216f200ac02707620014126801d001e00040158fb7002a04941ef81f90166149c00d804705f602ba00ac027003a00ac0008069002a149c25a84950ae212cc0674015804e0ec4002801d001e000401685750ae202dc14d827b02da039c0df801500b100b60078005004e00748e383b9076e32042de819100ce17ac014803101922014153402b804e0ee41db8005049a00740078001142a11f401591c703c200140348499092a15c409587750a4232045149323101e13240198294805711f450a83b9076e00040928a4f24c63ff403180970d4e45440454027801e0004002904500de08440f584e3004e093409485710cb63f9414a802b142a1324931858909c900ae000800f000a01bc013821109c609348228129149e12dc0de802b0aaa168c9c391d2805715c409281e10ec216f40eb802b1621009e002800100de293c0f58f37037a) (q (ReplayFast.packedGroup 4 0x4c8407680010385001e00c80f101d2010c00680050af600d452e809f000e1894080800a800f199c002c005008600640008007007a016a003c013000a045c0659391003200a4226932f00864c8400085bb118620c43ed4005800e0014021801900024c8400a801727b2017422685d90da2099c05f82990b1a350c0978f8f0332087418c85010ec5005e89881dd0531005602180190066071438086af27090016002800780321f1472380170a6500160218005002600641de810b181600dc2c980071de5004e1c380490071001600280ed002a000400990450cce049c72380231171005600280430029005e00285751c8d0056010801900021c0c001813a801f41146cc400780f6006400a82488007003c00a801d008a006c00a801d000e003c00081e1000a000c00b857b07fe2084041853d1f2a01fa001c015001e0f8400d8015003a15c4003800f0002078400285bd190228a407b80e7000606fc0d1827f064607da001c00103c2006c2b88015003a3204002809b0736000a00dc015003a001c0078001000a41141f08667059604d41f34017802a003c1f04015800e00040f08005002a12b400d8289002e448c17282148037006c2d9800503c2005425685eb0bd2003c00f844f036a293c0b88a3a803f00040f0800f0bd217ac00a8005095a) (ReplayFast.packedGroup 2 0x30492067400280430012001c00c932101da000433393cb0b76070c6a5805e8013002c003810b01da00140008009208a199c9e585bb002210242138041001e03f407c838d0ea21b9405080750b3e059445c400b800a199c00380190086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31394 : (runProg 6 (evenMask 217) (s31394,get4 s31394 0) p31394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h68 h74 h84 h86 h88 h96 h104 h106 h108 h116 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31394 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z4947 u86 86),Z961,Z961⟩,⟨Z1919,(R Z5741 u96 96),Z1919,Z1919⟩,⟨(R u113 Z2947 113),(R Z7178 u18 18),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4282 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,Z5105,Z1315,Z1315⟩,⟨(R u106 Z2113 106),Z6058,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3175 u126 126),(R (R Z7265 u18 18) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4534 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1455,(R (R Z5341 u86 86) u96 96),Z1455,Z1455⟩,⟨Z2341,Z6292,Z2341,Z2341⟩,⟨Z3437,Z7691,Z3437,Z3437⟩⟩,⟨⟨Z712,(R Z4789 u86 86),Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5543,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6706 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4066,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1071 u86 86),(R Z4991 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1955,Z5766,Z1955,Z1955⟩,⟨(R u106 Z3005 106),(R (R Z7197 u18 18) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z270,Z4364,Z270,Z270⟩,⟨Z1364,(R Z5138 u96 96),Z1364,Z1364⟩,⟨Z2191,(R (R Z6142 u74 74) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3250 127),(R (R Z7291 u18 18) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4582,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1496,(R (R Z5367 u86 86) u96 96),Z1496,Z1496⟩,⟨(R u106 Z2381 106),(R Z6466 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3553,Z7719,Z3553,Z3553⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4838 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1761,(R Z5576 u126 126),Z1761,Z1761⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6914 u18 18) u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1218 88),Z5019,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1990,(R Z5795 u126 126),Z1990,Z1990⟩,⟨(R u127 Z3062 127),(R Z7228 u18 18),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4428 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,Z5160,Z1393,Z1393⟩,⟨Z2241,(R Z6196 u18 18),Z2241,Z2241⟩,⟨(R u63 Z3268 63),(R (R Z7615 u104 104) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4646 u126 126),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1513,(R Z5391 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2509 49),(R Z6560 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3617,(R (R Z7779 u104 104) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z759 15),Z4870,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,Z5615,Z1814,Z1814⟩,⟨Z2806,(R Z7011 u108 108),Z2806,Z2806⟩,Z3847⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4170,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1282,(R Z5056 u126 126),Z1282,Z1282⟩,⟨Z2040,Z5860,Z2040,Z2040⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7245 u18 18) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4480,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1410,(R (R Z5316 u86 86) u96 96),Z1410,Z1410⟩,⟨Z2304,Z6234,Z2304,Z2304⟩,⟨Z3375,(R Z7653 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),Z4737,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5467,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z6634 u104 104) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4911,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5708 u96 96),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z7047 u18 18) u74 74),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z979 20),(R Z4955 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1924,(R Z5750 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2956 113),(R Z7182 u18 18),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4294 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,Z5110,Z1321,Z1321⟩,⟨Z2135,(R Z6084 u108 108),Z2135,Z2135⟩,⟨(R Z3199 u54 54),(R Z7271 u18 18),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z471,(R Z4546 u96 96),Z471,Z471⟩,⟨Z1478,(R Z5350 u86 86),Z1478,Z1478⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨Z3460,Z7697,Z3460,Z3460⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4798 u86 86) u126 126),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1733 u42 42),(R Z5550 u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z6894 u74 74) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3729⟩⟩,⟨⟨⟨Z35,Z4074,Z35,Z35⟩,⟨Z1084,(R Z5003 u96 96),Z1084,Z1084⟩,⟨(R u118 Z1960 118),Z5777,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z3013 u126 126),(R Z7215 u18 18),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z284,Z4376,Z284,Z284⟩,⟨Z1371,(R Z5145 u96 96),Z1371,Z1371⟩,⟨Z2198,(R Z6170 u18 18),Z2198,Z2198⟩,⟨(R u127 Z3254 127),Z7349,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4590,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1501,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3575,(R Z7727 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z745 79),(R Z4851 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,Z5584,Z1782,Z1782⟩,⟨(R u113 Z2739 113),Z6974,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4136,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5024,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2024 u104 104),Z5808,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3079,(R Z7232 u18 18),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z334 79),Z4446,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1398,Z5166,Z1398,Z1398⟩,⟨Z2250,(R (R Z6206 u18 18) u104 104),Z2250,Z2250⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7636 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨Z1517,(R Z5405 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R Z6576 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,(R (R (R Z7824 u104 104) u108 108) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z763 15),(R Z4875 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1819,Z5641,Z1819,Z1819⟩,⟨(R u127 Z2834 127),(R (R Z7019 u104 104) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4184,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1287,(R Z5076 u86 86),Z1287,Z1287⟩,⟨(R u48 Z2047 48),(R Z5872 u126 126),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7250 u18 18) u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4506,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R u20 Z1414 20),(R (R Z5326 u86 86) u126 126),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2318 u47 47),Z6248,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3393,(R Z7662 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z677,Z4742,Z677,Z677⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5521 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R (R Z6644 u104 104) u116 116),Z2541,Z2541⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4916,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,(R Z5715 u96 96),Z1893,Z1893⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7107 u74 74),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z4970,Z1023,Z1023⟩,⟨Z1929,Z5755,Z1929,Z1929⟩,⟨(R Z2986 u42 42),(R Z7187 u18 18),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z1329,Z5118,Z1329,Z1329⟩,⟨(R u106 Z2179 106),Z6098,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3233 63),(R (R (R Z7275 u18 18) u104 104) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4556,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1482,(R Z5354 u86 86),Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R Z6432 u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3498,(R Z7702 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z723 u74 74),Z4818,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1737 u42 42),Z5557,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2664,(R Z6906 u18 18),Z2664,Z2664⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4086,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1154 u24 24),(R Z5009 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1970 118),(R Z5782 u126 126),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u63 Z3037 63),(R Z7219 u18 18),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4388,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1381,Z5149,Z1381,Z1381⟩,⟨(R Z2214 u47 47),(R Z6184 u18 18),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3258 127),(R Z7456 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z562,Z4616,Z562,Z562⟩,⟨Z1505,(R Z5379 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2466 48),(R Z6524 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3591,(R Z7738 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),Z4859,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,(R Z5598 u96 96),Z1796,Z1796⟩,⟨(R u118 Z2782 118),Z6983,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4148 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,Z5033,Z1260,Z1260⟩,⟨Z2029,(R Z5816 u126 126),Z2029,Z2029⟩,⟨Z3088,(R Z7237 u18 18),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z343 79),Z4462,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1402 20),Z5178,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2260 48),(R (R Z6214 u18 18) u108 108),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),Z7642,(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4702,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,(R (R Z5411 u86 86) u126 126),Z1532,Z1532⟩,⟨(R u113 Z2528 113),(R Z6592 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3641⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4881,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1824,(R Z5660 u96 96),Z1824,Z1824⟩,⟨(R u127 Z2846 127),(R (R Z7038 u18 18) u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3864⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),(R Z4258 u86 86),(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨Z1292,(R Z5080 u86 86),Z1292,Z1292⟩,⟨Z2053,(R Z5942 u116 116),Z2053,Z2053⟩,⟨(R u63 Z3128 63),(R (R Z7254 u18 18) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4514 u96 96),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1436,(R Z5330 u86 86),Z1436,Z1436⟩,⟨Z2327,Z6260,Z2327,Z2327⟩,⟨Z3412,(R Z7669 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z690,Z4754,Z690,Z690⟩,⟨Z1629,(R Z5533 u96 96),Z1629,Z1629⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6664 u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3689⟩,⟨⟨(R Z914 u84 84),(R Z4938 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1900,(R Z5720 u96 96),Z1900,Z1900⟩,⟨(R u49 Z2920 49),(R Z7119 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,Z4981,Z1063,Z1063⟩,⟨Z1937,(R Z5760 u126 126),Z1937,Z1937⟩,⟨(R Z2991 u42 42),(R Z7192 u18 18),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z264,Z4332,Z264,Z264⟩,⟨(R Z1339 u74 74),Z5129,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6108 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3241 63),(R (R (R Z7284 u18 18) u108 108) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4568,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R (R Z5362 u86 86) u126 126),Z1492,Z1492⟩,⟨(R u48 Z2363 48),Z6456,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3536,(R Z7712 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),(R Z4827 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1752 106),Z5563,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2668,(R (R Z6910 u18 18) u104 104),Z2668,Z2668⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1161 88),Z5013,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1980,Z5790,Z1980,Z1980⟩,⟨(R u127 Z3051 127),(R Z7223 u18 18),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,Z4416,Z300,Z300⟩,⟨Z1388,Z5155,Z1388,Z1388⟩,⟨(R Z2236 u108 108),(R Z6190 u18 18),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7473 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z581,Z4632,Z581,Z581⟩,⟨Z1509,(R Z5384 u86 86),Z1509,Z1509⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6544 u104 104),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3613,(R Z7750 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z753 79),Z4865,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,Z5608,Z1800,Z1800⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6994 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4156,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1267,(R Z5046 u126 126),Z1267,Z1267⟩,⟨(R u48 Z2035 48),Z5835,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3096,(R (R Z7241 u18 18) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z353,(R Z4470 u96 96),Z353,Z353⟩,⟨Z1406,(R Z5186 u126 126),Z1406,Z1406⟩,⟨Z2295,(R (R Z6222 u18 18) u116 116),Z2295,Z2295⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z4724,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),Z5419,(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2532 113),(R Z6612 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3647⟩,⟨⟨(R u79 Z789 79),(R Z4897 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1832,(R Z5679 u126 126),Z1832,Z1832⟩,⟨(R u127 Z2852 127),(R (R Z7043 u18 18) u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4272 u86 86) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1300,(R Z5086 u86 86),Z1300,Z1300⟩,⟨(R Z2107 u42 42),Z6040,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7259 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4522 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5335 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2331,(R Z6276 u108 108),Z2331,Z2331⟩,⟨Z3420,(R (R Z7679 u108 108) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z705,Z4759,Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5539 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2576 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3697⟩,⟨⟨(R u20 Z924 20),(R Z4942 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1912,(R Z5727 u96 96),Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R Z7173 u18 18),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4006 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4018,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),(R Z4949 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,(R (R Z5742 u96 96) u126 126),Z1920,Z1920⟩,⟨(R u113 Z2952 113),(R Z7179 u18 18),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4284 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z5106,Z1316,Z1316⟩,⟨(R u106 Z2115 106),Z6064,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3183,(R Z7266 u18 18),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z450 65),(R Z4536 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R Z5342 u86 86),Z1465,Z1465⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨Z3452,(R Z7692 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z713,(R Z4790 u86 86),Z713,Z713⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6708 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u86 86),Z4996,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 Z1956 118),(R Z5767 u126 126),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3006,(R Z7198 u18 18),Z3006,Z3006⟩⟩,⟨⟨Z272,(R Z4366 u126 126),Z272,Z272⟩,⟨Z1366,(R Z5139 u96 96),Z1366,Z1366⟩,⟨Z2192,(R (R Z6144 u74 74) u104 104),Z2192,Z2192⟩,⟨(R u127 Z3251 127),(R Z7302 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4584,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1497,(R (R Z5368 u86 86) u96 96),Z1497,Z1497⟩,⟨Z2383,(R Z6468 u104 104),Z2383,Z2383⟩,⟨Z3560,(R Z7723 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z742 79),(R Z4848 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6916 u18 18),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4120 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5020 u126 126),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2001 u47 47),Z5802,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3063 127),(R Z7229 u18 18),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4430,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,Z5162,Z1394,Z1394⟩,⟨(R u48 Z2247 48),(R Z6200 u18 18),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3269 63),Z7633,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4648 u126 126),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1514,(R Z5394 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2511 49),Z6566,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3618,(R (R Z7788 u108 108) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z760 15),Z4871,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R Z5616 u126 126),Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z7012,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4172,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1283,(R Z5073 u86 86),Z1283,Z1283⟩,⟨(R u48 Z2041 48),(R Z5862 u126 126),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3119 u116 116),(R Z7247 u18 18),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4482,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u20 Z1411 20),(R Z5317 u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2312,Z6242,Z2312,Z2312⟩,⟨Z3376,(R Z7655 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z669,Z4738,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5472 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4912,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R Z5709 u96 96),Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R (R Z7048 u18 18) u74 74) u108 108),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 (R (R Z993 u4 4) u18 18) 20) u24 24),Z4964,(R (R u20 (R (R Z993 u4 4) u18 18) 20) u24 24),(R (R u20 (R (R Z993 u4 4) u18 18) 20) u24 24)⟩,⟨Z1925,(R (R Z5751 u96 96) u126 126),Z1925,Z1925⟩,⟨(R u113 Z2958 113),(R (R Z7183 u18 18) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4306 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1323,Z5113,Z1323,Z1323⟩,⟨(R u106 Z2167 106),Z6088,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3200,(R (R Z7272 u18 18) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z480,(R Z4548 u96 96),Z480,Z480⟩,⟨Z1479,(R (R Z5351 u86 86) u126 126),Z1479,Z1479⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨Z3462,(R Z7698 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z720 u74 74),(R Z4815 u96 96),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1734 u42 42),Z5551,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2635 113),(R Z6901 u18 18),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4078 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5004 u96 96),Z1129,Z1129⟩,⟨(R u118 Z1967 118),(R Z5778 u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3018,(R Z7216 u18 18),Z3018,Z3018⟩⟩,⟨⟨Z288,(R Z4378 u96 96),Z288,Z288⟩,⟨Z1375,(R Z5146 u96 96),Z1375,Z1375⟩,⟨(R Z2210 u47 47),(R Z6172 u18 18),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3255 127),(R Z7392 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4592,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1502,(R Z5373 u86 86),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6484 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3577,(R Z7731 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z746 79),(R Z4854 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R Z5586 u126 126),Z1786,Z1786⟩,⟨(R u113 Z2743 113),(R Z6975 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4138,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨(R Z2025 u104 104),Z5809,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3085,(R (R Z7233 u18 18) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z335 79),Z4448,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1399 20),Z5167,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2251,(R (R Z6208 u18 18) u104 104),Z2251,Z2251⟩,⟨(R u63 Z3273 63),(R Z7638 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4688,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,(R Z5406 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2525 113),Z6580,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3633,(R (R Z7826 u104 104) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z764 15),Z4877,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1820,(R Z5653 u96 96),Z1820,Z1820⟩,⟨(R u127 Z2837 127),(R (R Z7028 u108 108) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R Z4186 u126 126),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1288,(R (R Z5077 u86 86) u96 96),Z1288,Z1288⟩,⟨(R u48 Z2048 48),(R Z5886 u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7251 u18 18),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u68 Z390 68),Z4508,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1423,(R Z5327 u86 86),Z1423,Z1423⟩,⟨(R Z2319 u47 47),Z6250,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3395,Z7663,Z3395,Z3395⟩⟩,⟨⟨Z682,Z4745,Z682,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5522,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6652 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3683⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4919,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1894,(R (R Z5716 u96 96) u126 126),Z1894,Z1894⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z7111 u74 74) u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4046 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z4973,Z1025,Z1025⟩,⟨Z1931,Z5756,Z1931,Z1931⟩,⟨(R Z2988 u42 42),(R Z7189 u18 18),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z261,(R Z4326 u96 96),Z261,Z261⟩,⟨Z1332,Z5125,Z1332,Z1332⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6102 u18 18) u74 74),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7277 u18 18) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4560,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1483,(R Z5355 u86 86),Z1483,Z1483⟩,⟨(R u48 Z2352 48),(R Z6440 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3510,(R Z7705 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z726 15),Z4820,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1749 106),(R Z5558 u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u20 Z2665 20),(R Z6907 u18 18),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4088,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u88 Z1156 88),(R Z5010 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1972 u104 104),Z5786,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z7220 u18 18) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4400,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1382,Z5151,Z1382,Z1382⟩,⟨Z2229,(R Z6186 u18 18),Z2229,Z2229⟩,⟨(R u127 Z3259 127),(R Z7463 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z565,(R Z4620 u126 126),Z565,Z565⟩,⟨Z1506,(R Z5380 u86 86),Z1506,Z1506⟩,⟨(R u48 Z2467 48),Z6532,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3594,(R Z7741 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z750 79),Z4860,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,(R Z5599 u96 96),Z1797,Z1797⟩,⟨(R u118 Z2791 118),(R Z6985 u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,Z5034,Z1262,Z1262⟩,⟨(R u48 Z2032 48),Z5823,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3091,(R Z7238 u18 18),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z344 79),Z4464,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1403 20),Z5181,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u48 Z2261 48),(R (R Z6216 u18 18) u108 108),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,Z7643,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),Z4704,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5415 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2529 113),Z6600,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3642⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4882 u126 126),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1826,(R Z5661 u96 96),Z1826,Z1826⟩,⟨(R u127 Z2847 127),(R (R Z7040 u18 18) u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3866⟩⟩,⟨⟨⟨Z194,(R Z4262 u86 86),Z194,Z194⟩,⟨Z1294,(R Z5082 u86 86),Z1294,Z1294⟩,⟨Z2083,(R Z6034 u18 18),Z2083,Z2083⟩,⟨(R u63 Z3136 63),(R Z7256 u18 18),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z406,(R Z4516 u96 96),Z406,Z406⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5331 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2328,Z6264,Z2328,Z2328⟩,⟨Z3415,(R (R Z7670 u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z691,Z4756,Z691,Z691⟩,⟨(R Z1630 u24 24),(R Z5534 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6670,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3690⟩,⟨⟨(R Z915 u86 86),(R Z4939 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1901,(R Z5723 u96 96),Z1901,Z1901⟩,⟨(R u49 Z2921 49),(R (R Z7121 u74 74) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,Z4982,Z1065,Z1065⟩,⟨Z1939,Z5762,Z1939,Z1939⟩,⟨(R u106 Z2994 106),(R Z7193 u18 18),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z267,Z4338,Z267,Z267⟩,⟨(R Z1340 u74 74),Z5135,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6132 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7286 u18 18) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4570,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R (R Z5363 u86 86) u96 96),Z1493,Z1493⟩,⟨(R u48 Z2364 48),Z6458,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3538,(R (R Z7713 u104 104) u108 108),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z732 15),Z4828,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1753 106),Z5564,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2700,(R Z6911 u18 18),Z2700,Z2700⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1162 88),Z5015,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1981,Z5791,Z1981,Z1981⟩,⟨(R u127 Z3056 127),(R (R Z7224 u18 18) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4420 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R Z5156 u126 126),Z1389,Z1389⟩,⟨(R Z2237 u108 108),(R Z6192 u18 18),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z7480 u108 108) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z588,Z4640,Z588,Z588⟩,⟨Z1510,(R Z5387 u86 86),Z1510,Z1510⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6548,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3614,(R (R Z7751 u104 104) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),Z4866,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,Z5609,Z1808,Z1808⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R Z6996 u108 108),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4158,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1268,Z5049,Z1268,Z1268⟩,⟨Z2036,(R Z5836 u126 126),Z2036,Z2036⟩,⟨Z3097,(R Z7242 u18 18),Z3097,Z3097⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4472 u96 96),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1407,Z5190,Z1407,Z1407⟩,⟨Z2300,(R (R Z6224 u18 18) u116 116),Z2300,Z2300⟩,⟨Z3325,(R Z7647 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R Z4728 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5429,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2533 113),Z6616,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3649⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z4901,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1835,(R Z5686 u126 126),Z1835,Z1835⟩,⟨Z2855,(R (R Z7044 u18 18) u74 74),Z2855,Z2855⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4274 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1301,(R (R Z5087 u86 86) u126 126),Z1301,Z1301⟩,⟨(R Z2108 u42 42),Z6052,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z7260 u18 18) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4524 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5337 u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2338,Z6280,Z2338,Z2338⟩,⟨Z3432,Z7688,Z3432,Z3432⟩⟩,⟨⟨Z706,Z4762,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5540 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2577 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3701⟩,⟨⟨(R u20 Z925 20),(R Z4943 u86 86),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1913,(R Z5729 u96 96),Z1913,Z1913⟩,⟨(R u113 Z2940 113),(R Z7175 u18 18),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4008 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4020,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R Z4950 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R Z5745 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2953 113),(R Z7180 u18 18),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4290 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1318,Z5107,Z1318,Z1318⟩,⟨(R u106 Z2116 106),Z6068,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3196,(R (R Z7267 u18 18) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4542 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5343 u86 86),Z1470,Z1470⟩,⟨Z2343,Z6408,Z2343,Z2343⟩,⟨Z3456,Z7693,Z3456,Z3456⟩⟩,⟨⟨Z717,(R Z4791 u86 86),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5548,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6884 u18 18) u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4070,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),Z5000,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,⟨(R u106 Z3007 106),(R (R Z7199 u18 18) u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z277,(R Z4368 u126 126),Z277,Z277⟩,⟨Z1369,(R Z5142 u96 96),Z1369,Z1369⟩,⟨Z2193,(R (R Z6158 u74 74) u116 116),Z2193,Z2193⟩,⟨(R u127 Z3252 127),Z7321,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4586 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R (R Z5370 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u106 Z2392 106),Z6472,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3561,(R (R Z7724 u108 108) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z743 79),(R Z4849 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,Z5579,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6971,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4126 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5021,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2002 u47 47),Z5805,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3068,(R Z7230 u18 18),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4432,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1395,Z5163,Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R Z6202 u18 18),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7634,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u68 Z608 68),Z4676,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1515,(R Z5395 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3619,(R (R Z7798 u104 104) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z761 15),Z4873,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5623,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R (R Z7017 u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4178,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1285,(R Z5074 u86 86),Z1285,Z1285⟩,⟨(R u48 Z2044 48),(R Z5867 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3120 u108 108),(R Z7248 u18 18),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u68 Z380 68),Z4492,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u20 Z1412 20),(R Z5318 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨Z3380,(R Z7657 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z671,(R Z4740 u96 96),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5509,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6640 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4913,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R Z5711 u96 96),Z1873,Z1873⟩,⟨(R Z2884 u24 24),(R (R (R Z7050 u18 18) u74 74) u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4040,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z4966,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1926,(R (R Z5752 u96 96) u126 126),Z1926,Z1926⟩,⟨Z2965,(R Z7184 u18 18),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4308 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1325,(R Z5114 u126 126),Z1325,Z1325⟩,⟨(R u106 Z2168 106),(R Z6090 u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3201 u54 54),(R (R (R Z7273 u18 18) u104 104) u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4550 u96 96) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1480,(R (R Z5352 u86 86) u96 96),Z1480,Z1480⟩,⟨Z2348,(R Z6424 u104 104),Z2348,Z2348⟩,⟨Z3465,Z7699,Z3465,Z3465⟩⟩,⟨⟨Z721,Z4816,Z721,Z721⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R u113 Z2636 113),(R Z6904 u18 18),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4080 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R Z5006 u96 96),Z1142,Z1142⟩,⟨Z1968,Z5780,Z1968,Z1968⟩,⟨(R u63 Z3024 63),(R Z7217 u18 18),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z291,(R Z4380 u96 96),Z291,Z291⟩,⟨Z1376,(R (R Z5147 u96 96) u126 126),Z1376,Z1376⟩,⟨(R Z2211 u47 47),(R Z6174 u18 18),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3256 127),Z7423,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4600,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R Z5374 u86 86),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6492,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3578,(R Z7734 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),(R Z4857 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R Z5587 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R Z6977 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4142,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1236,(R Z5028 u126 126),Z1236,Z1236⟩,⟨(R Z2027 u104 104),(R Z5810 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3086,(R Z7234 u18 18),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),Z4450,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,Z5169,Z1400,Z1400⟩,⟨Z2252,(R Z6210 u18 18),Z2252,Z2252⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7639,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4692 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z5407 u86 86) u126 126),Z1519,Z1519⟩,⟨(R u113 Z2526 113),(R Z6584 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3637,(R (R Z7831 u104 104) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4878,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1821,(R Z5654 u96 96),Z1821,Z1821⟩,⟨(R u127 Z2840 127),(R Z7031 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3862⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R Z4188 u126 126),(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1289,(R Z5078 u86 86),Z1289,Z1289⟩,⟨Z2049,Z5890,Z2049,Z2049⟩,⟨Z3124,(R (R Z7252 u18 18) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4510 u126 126),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1424,(R Z5328 u86 86),Z1424,Z1424⟩,⟨(R Z2321 u47 47),Z6254,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3397,(R Z7667 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z688,Z4749,Z688,Z688⟩,⟨(R Z1627 u24 24),(R Z5531 u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6656 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3684⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4920 u126 126),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1896,(R Z5717 u96 96),Z1896,Z1896⟩,⟨Z2912,(R (R Z7113 u74 74) u108 108),Z2912,Z2912⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4048 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,Z4977,Z1027,Z1027⟩,⟨Z1933,Z5758,Z1933,Z1933⟩,⟨(R Z2989 u42 42),(R Z7190 u18 18),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z262,(R Z4328 u96 96),Z262,Z262⟩,⟨(R Z1335 u74 74),(R Z5127 u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6104 u18 18) u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z7278 u18 18) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4565,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1490,(R Z5360 u86 86),Z1490,Z1490⟩,⟨Z2358,Z6450,Z2358,Z2358⟩,⟨Z3512,Z7706,Z3512,Z3512⟩⟩,⟨⟨(R u15 Z727 15),Z4824,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1750,Z5560,Z1750,Z1750⟩,⟨(R u20 Z2666 20),(R Z6908 u18 18),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4092,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 Z1158 88),(R (R Z5011 u96 96) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1977,(R Z5787 u126 126),Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R Z7221 u18 18),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4404,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1383,Z5152,Z1383,Z1383⟩,⟨Z2230,(R Z6188 u18 18),Z2230,Z2230⟩,⟨(R u127 Z3260 127),(R Z7470 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z569,Z4628,Z569,Z569⟩,⟨Z1507,(R (R Z5381 u86 86) u126 126),Z1507,Z1507⟩,⟨(R u48 Z2471 48),Z6536,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3595,Z7744,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),Z4862,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,(R Z5605 u96 96),Z1798,Z1798⟩,⟨(R (R u118 Z2800 118) u126 126),Z6986,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,Z5042,Z1264,Z1264⟩,⟨Z2033,Z5825,Z2033,Z2033⟩,⟨Z3094,(R Z7239 u18 18),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z346 79),(R Z4466 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,Z5184,Z1404,Z1404⟩,⟨Z2262,(R Z6218 u18 18),Z2262,Z2262⟩,⟨Z3318,Z7644,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),(R Z4706 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R Z5416 u86 86) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2530 113),(R Z6602 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3644⟩,⟨⟨(R u79 Z785 79),Z4889,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1829,(R (R Z5662 u96 96) u126 126),Z1829,Z1829⟩,⟨(R u127 Z2849 127),(R (R Z7041 u18 18) u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4266 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1295,(R Z5083 u86 86),Z1295,Z1295⟩,⟨Z2099,(R Z6036 u18 18),Z2099,Z2099⟩,⟨(R u63 Z3140 63),(R Z7257 u18 18),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4518 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5332 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2329,(R Z6268 u104 104),Z2329,Z2329⟩,⟨Z3417,(R Z7672 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z694,(R Z4757 u96 96),Z694,Z694⟩,⟨(R Z1631 u24 24),(R Z5536 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6672,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3691⟩,⟨⟨Z917,(R Z4940 u86 86),Z917,Z917⟩,⟨Z1905,(R (R Z5724 u96 96) u126 126),Z1905,Z1905⟩,⟨(R u49 Z2926 49),(R (R Z7154 u74 74) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1069,Z4985,Z1069,Z1069⟩,⟨Z1942,Z5763,Z1942,Z1942⟩,⟨Z2995,(R Z7194 u18 18),Z2995,Z2995⟩⟩,⟨⟨Z268,Z4350,Z268,Z268⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z6136 u74 74),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7287 u18 18) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4572,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R (R Z5364 u86 86) u96 96),Z1494,Z1494⟩,⟨Z2368,Z6460,Z2368,Z2368⟩,⟨Z3540,(R Z7714 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),Z4829,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1755 106),Z5572,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2719 49),(R (R Z6912 u18 18) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,⟨(R u88 Z1165 88),Z5016,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1983,Z5793,Z1983,Z1983⟩,⟨(R u127 Z3057 127),(R Z7226 u18 18),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,Z5157,Z1390,Z1390⟩,⟨(R Z2238 u108 108),(R Z6193 u18 18),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3266 63),Z7582,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z589 u4 4),Z4642,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1511,(R Z5388 u86 86),Z1511,Z1511⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6552 u108 108),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3615,(R (R Z7760 u108 108) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R Z4867 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,Z5611,Z1812,Z1812⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6997,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,Z3842⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4160,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1273,(R Z5050 u126 126),Z1273,Z1273⟩,⟨(R u48 Z2038 48),Z5855,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3101,(R (R Z7243 u18 18) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4474,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u20 Z1408 20),(R Z5191 u126 126),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2301,(R Z6230 u18 18),Z2301,Z2301⟩,⟨Z3327,Z7648,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),(R Z4730 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5432 u96 96),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2534 113),(R Z6620 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1844 u4 4),Z5696,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2859,(R (R Z7045 u18 18) u74 74),Z2859,Z2859⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4276 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z5103,Z1304,Z1304⟩,⟨(R u106 Z2110 106),Z6054,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3165 127),(R (R Z7262 u18 18) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4530 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5338 u86 86),Z1447,Z1447⟩,⟨Z2339,(R Z6282 u116 116),Z2339,Z2339⟩,⟨Z3433,Z7689,Z3433,Z3433⟩⟩,⟨⟨Z707,(R Z4767 u126 126),Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5541 u96 96) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6688 u108 108),Z2594,Z2594⟩,Z3703⟩,⟨⟨(R u20 Z926 20),(R Z4944 u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1917,(R Z5730 u96 96),Z1917,Z1917⟩,⟨(R u113 Z2943 113),(R Z7176 u18 18),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4028,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z967 u84 84),(R (R Z4951 u86 86) u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R (R Z5746 u96 96) u126 126),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R (R Z7181 u18 18) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4292 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1319,Z5109,Z1319,Z1319⟩,⟨Z2125,(R Z6076 u104 104),Z2125,Z2125⟩,⟨(R Z3198 u54 54),(R Z7268 u18 18),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4544 u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1471,(R Z5349 u86 86),Z1471,Z1471⟩,⟨Z2344,Z6410,Z2344,Z2344⟩,⟨Z3458,(R Z7694 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z718 u74 74),(R Z4796 u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1712,Z5549,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6889 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z5002 u96 96),Z1075,Z1075⟩,⟨(R u118 Z1958 118),Z5776,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u106 Z3011 106),(R Z7201 u18 18),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z282,Z4370,Z282,Z282⟩,⟨Z1370,(R Z5143 u96 96),Z1370,Z1370⟩,⟨Z2197,(R (R Z6160 u74 74) u116 116),Z2197,Z2197⟩,⟨(R u127 Z3253 127),Z7332,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4588 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R (R Z5371 u86 86) u96 96),Z1500,Z1500⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z6474 u108 108),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3572,(R Z7726 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R Z4850 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1774,(R Z5580 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2738 113),Z6972,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4130,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5023,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2016,(R Z5806 u126 126),Z2016,Z2016⟩,⟨Z3071,(R (R Z7231 u18 18) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4438,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1396 20),(R Z5164 u126 126),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u48 Z2249 48),(R Z6204 u18 18),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3271 63),Z7635,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4684,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1516,(R (R Z5396 u86 86) u126 126),Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3620,(R Z7799 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4874,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1818,Z5629,Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R Z7018 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3858⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z4180,(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1286,(R Z5075 u86 86),Z1286,Z1286⟩,⟨(R u48 Z2045 48),(R Z5868 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7249 u18 18),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u88 Z382 88),Z4494,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1413,(R Z5325 u86 86),Z1413,Z1413⟩,⟨(R Z2316 u47 47),Z6246,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3392,(R Z7660 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z676,Z4741,Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5510 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4915,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z5714 u96 96),Z1885,Z1885⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z7052 u18 18) u74 74),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24),(R Z4968 u96 96),(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24),(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24)⟩,⟨Z1928,Z5753,Z1928,Z1928⟩,⟨Z2978,(R (R Z7185 u18 18) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z244,(R (R Z4310 u86 86) u126 126),Z244,Z244⟩,⟨Z1327,(R Z5116 u96 96),Z1327,Z1327⟩,⟨(R u106 Z2170 106),(R Z6092 u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3203 u54 54),(R (R Z7274 u18 18) u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4552 u96 96) u126 126),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1481,(R Z5353 u86 86),Z1481,Z1481⟩,⟨(R u48 Z2350 48),Z6428,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3467,Z7701,Z3467,Z3467⟩⟩,⟨⟨(R Z722 u74 74),Z4817,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1736 u42 42),Z5554,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2645 u116 116),(R Z6905 u18 18),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R Z5007 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1969 118),Z5781,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u63 Z3025 63),(R Z7218 u18 18),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4384,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1377,Z5148,Z1377,Z1377⟩,⟨(R Z2212 u47 47),(R Z6182 u18 18),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3257 127),(R Z7429 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4604,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R Z5376 u86 86),Z1504,Z1504⟩,⟨(R u48 Z2465 48),Z6520,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3589,(R Z7736 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4858 u96 96) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6978,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4146 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,Z5030,Z1259,Z1259⟩,⟨(R Z2028 u104 104),(R Z5815 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3087,(R (R Z7235 u18 18) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z341 79),Z4460,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R Z5171 u126 126),Z1401,Z1401⟩,⟨(R u48 Z2259 48),(R Z6212 u18 18),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3295 127),(R Z7640 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4700,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,(R Z5409 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2527 113),Z6588,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3639⟩,⟨⟨(R u15 Z766 15),Z4880,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1823,(R Z5655 u96 96),Z1823,Z1823⟩,⟨(R u127 Z2841 127),(R (R Z7037 u18 18) u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3863⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u84 84),(R Z4254 u86 86),(R (R u68 Z192 68) u84 84),(R (R u68 Z192 68) u84 84)⟩,⟨Z1291,(R Z5079 u86 86),Z1291,Z1291⟩,⟨(R u48 Z2050 48),Z5914,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3127 63),(R Z7253 u18 18),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4512 u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1430,(R (R Z5329 u86 86) u96 96),Z1430,Z1430⟩,⟨Z2326,Z6256,Z2326,Z2326⟩,⟨Z3399,(R (R Z7668 u104 104) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z689,(R Z4752 u86 86),Z689,Z689⟩,⟨(R Z1628 u24 24),(R Z5532 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z6660,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3686⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4937 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1899,(R Z5719 u96 96),Z1899,Z1899⟩,⟨(R u49 Z2917 49),(R Z7114 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R Z4980 u96 96),Z1049,Z1049⟩,⟨Z1935,Z5759,Z1935,Z1935⟩,⟨(R Z2990 u42 42),(R Z7191 u18 18),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z263,Z4330,Z263,Z263⟩,⟨(R Z1338 u74 74),Z5128,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6106 u74 74),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3240 63),(R (R Z7283 u18 18) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z512,Z4566,Z512,Z512⟩,⟨Z1491,(R Z5361 u86 86),Z1491,Z1491⟩,⟨(R u48 Z2362 48),Z6452,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3517,Z7708,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R Z4825 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1751,Z5561,Z1751,Z1751⟩,⟨(R u20 Z2667 20),(R Z6909 u18 18),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1159 88),Z5012,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1978,(R Z5788 u126 126),Z1978,Z1978⟩,⟨(R u127 Z3050 127),(R (R Z7222 u18 18) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4414,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1387,Z5154,Z1387,Z1387⟩,⟨Z2235,(R Z6189 u18 18),Z2235,Z2235⟩,⟨(R u127 Z3261 127),(R (R Z7471 u104 104) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z578,Z4630,Z578,Z578⟩,⟨Z1508,(R Z5382 u86 86),Z1508,Z1508⟩,⟨(R u48 Z2472 48),Z6540,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3596,(R (R Z7749 u104 104) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z752 79),Z4863,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,(R Z5606 u96 96),Z1799,Z1799⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6993,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1265,Z5045,Z1265,Z1265⟩,⟨Z2034,Z5826,Z2034,Z2034⟩,⟨Z3095,(R Z7240 u18 18),Z3095,Z3095⟩⟩,⟨⟨Z349,(R Z4468 u126 126),Z349,Z349⟩,⟨(R u20 Z1405 20),Z5185,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2266 u42 42),(R Z6220 u18 18),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3320,(R Z7645 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),(R Z4708 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1549 u96 96) u126 126),(R (R Z5417 u86 86) u126 126),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u113 Z2531 113),(R Z6604 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3645⟩,⟨⟨(R u79 Z786 79),Z4892,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1830,(R Z5671 u126 126),Z1830,Z1830⟩,⟨(R u127 Z2850 127),(R (R Z7042 u18 18) u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4270 u86 86) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,(R Z5085 u86 86),Z1298,Z1298⟩,⟨(R Z2105 u42 42),Z6038,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z7258 u18 18) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4520 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1443 u96 96),(R Z5334 u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨Z3418,(R Z7673 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z695,Z4758,Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5537 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6676 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3694⟩,⟨⟨(R u20 Z922 20),(R (R Z4941 u86 86) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1906,(R Z5726 u96 96),Z1906,Z1906⟩,⟨(R u49 Z2930 49),(R (R (R Z7164 u74 74) u108 108) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),Z4989,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1948 u54 54),Z5765,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u106 Z3001 106),(R (R Z7195 u18 18) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z269,Z4360,Z269,Z269⟩,⟨Z1343,(R Z5137 u126 126),Z1343,Z1343⟩,⟨Z2189,(R Z6138 u74 74),Z2189,Z2189⟩,⟨(R u127 Z3249 127),(R Z7289 u18 18),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4580,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1495,(R (R Z5365 u86 86) u96 96),Z1495,Z1495⟩,⟨(R u106 Z2379 106),Z6462,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3542,(R (R Z7715 u104 104) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z736 15),Z4836,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u106 Z1756 106),Z5575,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6913 u18 18),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z5018,Z1181,Z1181⟩,⟨Z1989,Z5794,Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R Z7227 u18 18),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4426 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨(R Z2240 u108 108),(R Z6194 u18 18),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7584,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z590 u4 4),Z4644,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1512,(R (R Z5389 u86 86) u126 126),Z1512,Z1512⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6558 u116 116),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3616,(R (R Z7777 u104 104) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z758,Z4868,Z758,Z758⟩,⟨Z1813,Z5614,Z1813,Z1813⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z7009 u104 104),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,Z3843⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4168,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1280,Z5054,Z1280,Z1280⟩,⟨(R u48 Z2039 48),(R Z5856 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3110,(R Z7244 u18 18),Z3110,Z3110⟩⟩,⟨⟨(R Z377 u24 24),Z4476,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u20 Z1409 20),(R Z5192 u126 126),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2303,(R Z6232 u18 18),Z2303,Z2303⟩,⟨Z3335,(R Z7649 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z659 79),(R Z4732 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5464,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6632 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u68 Z1848 68),(R Z5707 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7046 u18 18) u74 74) u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4278 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R Z5104 u96 96),Z1307,Z1307⟩,⟨(R u106 Z2112 106),Z6056,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3166 127),(R Z7264 u18 18),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4532 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R (R Z5339 u86 86) u126 126),Z1452,Z1452⟩,⟨Z2340,Z6290,Z2340,Z2340⟩,⟨Z3434,(R Z7690 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z711,(R (R Z4788 u86 86) u96 96),Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5542,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6692 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3704⟩,⟨⟨Z943,(R Z4946 u86 86),Z943,Z943⟩,⟨Z1918,(R (R Z5731 u96 96) u126 126),Z1918,Z1918⟩,⟨(R u113 Z2946 113),(R Z7177 u18 18),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31394 ok31394)
