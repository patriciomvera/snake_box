import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s26778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 138546787123240) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 129749620613208) (lf 57729259986953) (lf 57729259986953)) (lf 16175194343)) (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745419407) (lf 1080973869248479296) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 7986896983)) (node (node (lf 1224996691971768328) (lf 13087719478) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 14966423564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846287716380) (lf 11409227818) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 114852675792889672658419772)) (node (node (lf 10537361547) (lf 117657408552976) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 14764728412) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 8707664936990316838954) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326211))) (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 9298086850338686091310) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495625) (lf 91268592222216) (lf 13490495625) (lf 13490495625)) (lf 1974511)) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 8043744296414825070664) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832787605) (lf 6936804511016068513804) (lf 14832787605) (lf 14832787605)) (lf 70926621122649)) (node (node (lf 12013723795) (lf 138549404860480) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 1004406080929234964) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 115461069619256) (lf 1827031) (lf 1827031)) (lf 9445872513900345131196)) (node (node (lf 85835946946058649289785356) (lf 7379508363183486566428) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 122606687289382) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803273) (lf 882806687940509752) (lf 136905372803273) (lf 136905372803273)) (lf 3522833))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 1333122668064743432) (lf 109963242962996) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1810635) (lf 7231952413996934955016) (lf 1810635) (lf 1810635)) (lf 16443662515)) (node (node (lf 10537246859) (lf 1116982327450206224) (lf 10537246859) (lf 10537246859)) (node (lf 33538661834773) (lf 9298140915524447191126) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426915254343) (lf 108861583835156) (lf 65426915254343) (lf 65426915254343)) (lf 141303956185273)) (node (node (lf 12147990677) (lf 1135024764781297750) (lf 12147990677) (lf 12147990677)) (node (lf 16644513974) (lf 1099000914557960212) (lf 16644513974) (lf 16644513974)) (node (lf 1892515) (lf 111063828348996) (lf 1892515) (lf 1892515)) (lf 2105583)) (node (node (lf 8117288054694580748428) (lf 8855337961075482624028) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 1004418178778546244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 909830484728037436) (lf 16846250187) (lf 16846250187)) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 1941675) (lf 136351656640566) (lf 1941675) (lf 1941675)) (node (lf 12322920488879339946054) (lf 8560172030501967134728) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16980549875)) (node (node (lf 3154239495) (lf 1335336) (lf 3154239495) (lf 3154239495)) (node (lf 134702322573461) (lf 14966390792) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 101166210285606) (lf 51133398278219) (lf 51133398278219)) (lf 16846315739)) (node (node (lf 2214764553) (lf 85771570872336) (lf 2214764553) (lf 2214764553)) (node (lf 9224227824150620029082) (lf 13154902084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008067021611204) (lf 14093582418) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 8658067569)) (node (node (lf 1564833) (lf 819754091852234792) (lf 1564833) (lf 1564833)) (node (lf 118210990497927) (lf 945866978798223434) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 990900775847395398) (lf 16980484331) (lf 16980484331)) (lf 3326259)))) (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 319523) (lf 13825065000) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 1062977062656868447) (lf 57730333745161) (lf 57730333745161)) (lf 16040911023)) (node (node (lf 109960827576454) (lf 3195253) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433745) (lf 14362001472) (lf 1433745) (lf 1433745)) (node (lf 12470404365078690807826) (lf 97865930522636) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16712130803)) (node (node (lf 1187981) (lf 963872585778118714) (lf 1187981) (lf 1187981)) (node (lf 135801968320663) (lf 1004418175020449804) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353243) (lf 103366038880306) (lf 16980353243) (lf 16980353243)) (lf 139105067245789)) (node (node (lf 14698111123) (lf 138548129792016) (lf 14698111123) (lf 14698111123)) (node (lf 139100905971869) (lf 15571083368) (lf 139100905971869) (lf 139100905971869)) (node (lf 66528037642313) (lf 9002839863767970807850) (lf 66528037642313) (lf 66528037642313)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 136351119769646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 103363220307976) (lf 58829979639883) (lf 58829979639883)) (lf 17248952553)) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 131954818023496) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482309) (lf 7748479264659274694668) (lf 16443482309) (lf 16443482309)) (lf 66527500640313)) (node (node (lf 14161436819) (lf 13423370312) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 1004411578487455764) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 129754720993336) (lf 942181) (lf 942181)) (lf 9445872510601273245884)) (node (node (lf 103914386186389) (lf 7600896313666168111132) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 1004410480989077554) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 8117477220718175928376) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490073))) (node (node (node (lf 882786900221427845) (lf 3293529) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736874783047434250) (lf 117659824472116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906463885) (lf 8117396129536604045320) (lf 15906463885) (lf 15906463885)) (lf 16846315699)) (node (node (lf 10537279629) (lf 837759151358033948) (lf 10537279629) (lf 10537279629)) (node (lf 64325524332597) (lf 131956025983066) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 127553281785876) (lf 118211661586583) (lf 118211661586583)) (lf 1121531563521933496)) (node (node (lf 450583) (lf 16107462768) (lf 450583) (lf 450583)) (node (lf 94905178124558541550665754) (lf 11409285162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 129755526299716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2056431)) (node (node (lf 8117414157133615890572) (lf 113260167282716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1876165) (lf 1004423676336767044) (lf 1876165) (lf 1876165)) (node (lf 1941613) (lf 990895278289256508) (lf 1941613) (lf 1941613)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 1941693) (lf 1116994970222854202) (lf 1941693) (lf 1941693)) (node (lf 16040714443) (lf 8117459179931387346952) (lf 16040714443) (lf 16040714443)) (lf 16980582645)) (node (node (lf 11745222795) (lf 138549404860456) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460757) (lf 1004410478170505224) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003542139091) (lf 115459861659686) (lf 138003542139091) (lf 138003542139091)) (lf 16846119099)) (node (node (lf 5973155861) (lf 9664004112) (lf 5973155861) (lf 5973155861)) (node (lf 35738222026805) (lf 13288333382) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274567) (lf 16375513176) (lf 7047274567) (lf 7047274567)) (lf 8657969217)) (node (node (lf 1564827) (lf 1080962874132037672) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 1004423676739420234) (lf 127008023044231) (lf 127008023044231)) (node (lf 1974509) (lf 9003002008747719229510) (lf 1974509) (lf 1974509)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 16107044904) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123517960) (lf 6789032397843495747592) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 70926084186217)) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 16107552912) (lf 16643981376) (lf 16107552912) (lf 16107552912)) (node (lf 16309215443) (lf 111060070252556) (lf 16309215443) (lf 16309215443)) (lf 16577880279)) (node (node (lf 3422724115) (lf 109962102112320) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 12819005460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810589) (lf 120958225186866) (lf 1810589) (lf 1810589)) (lf 141304224719037)) (node (node (lf 8043618171440365453450) (lf 900805692213231644) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 15839518828) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820872) (lf 7231970454783723536440) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 837768491032854580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 9127526408) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7852679251)) (node (node (lf 9887580933094851559428) (lf 100066497421366) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 9298276015816687157320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134155184259268) (lf 8560181039900245147660) (lf 134155184259268) (lf 134155184259268)) (lf 113643749955258445145505848)) (node (node (lf 1946329093) (lf 1135017068199903304) (lf 1946329093) (lf 1946329093)) (node (lf 66524816023593) (lf 1004418175557320724) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 111063291478076) (lf 1892581) (lf 1892581)) (lf 1056863)) (node (node (lf 103914654638229) (lf 9297996768450533867548) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 1099000916571226162) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 8707854095871248138296) (lf 7315742795) (lf 7315742795)) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 138550545711156) (lf 15772016811) (lf 15772016811)) (node (lf 1941725) (lf 7305757404690416893960) (lf 1941725) (lf 1941725)) (lf 68727597867061)) (node (node (lf 10537246853) (lf 10940022812) (lf 10537246853) (lf 10537246853)) (node (lf 11363716799950966136882) (lf 138555109113976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553853078) (lf 8707628896098669903892) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389615731)) (node (node (lf 5838921751) (lf 16644595832) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 14966734898) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852630117) (lf 127556637229126) (lf 7852630117) (lf 7852630117)) (lf 2023647)) (node (node (lf 221207) (lf 131951865233436) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 1004413780866187334) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 8560280145480326545468) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244331))) (node (node (node (lf 22541129293831) (lf 3244397) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 9298086856935755857978) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1044909887320686600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114357)) (node (node (lf 13892968591) (lf 837768497676632116) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675319574676) (lf 1004413776705437704) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191345281055680184474) (lf 129753513033766) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727732084829)) (node (node (lf 10330573028832359645192) (lf 837748699823554576) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 68723570860085) (lf 14966931530) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 129757942218856) (lf 16577798375) (lf 16577798375)) (lf 141304157634800)) (node (node (lf 1826967) (lf 1116992771199516712) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 990907373118521426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2072813) (lf 1062977062656868440) (lf 2072813) (lf 2072813)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 25841275035655) (lf 11677466670) (lf 25841275035655) (lf 25841275035655)) (node (lf 15638012103) (lf 8559919828922833928200) (lf 15638012103) (lf 15638012103)) (lf 1657395039200723048)) (node (node (lf 5033517067) (lf 3506553) (lf 5033517067) (lf 5033517067)) (node (lf 63225878454323) (lf 1135043453861691456) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361377491) (lf 127552744914956) (lf 133605361377491) (lf 133605361377491)) (lf 16577650871)) (node (node (lf 10134659219) (lf 1335360) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1004396185324437524) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 103366441533496) (lf 778331) (lf 778331)) (lf 139104664527069)) (node (node (lf 33537050976269) (lf 1134992876326158364) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 882796792805621798) (lf 1564855) (lf 1564855)) (node (lf 136904835915977) (lf 8117414170323392626744) (lf 136904835915977) (lf 136904835915977)) (lf 3408145))) (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 900818886352961588) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772377291) (lf 134149546344456) (lf 15772377291) (lf 15772377291)) (lf 7718199347)) (node (node (lf 1206980094170578948) (lf 900809545336029200) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1482805) (lf 136353267253326) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 97866467393556) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 136905775456441)) (node (node (lf 10537312403) (lf 1117005968225271886) (lf 10537312403) (lf 10537312403)) (node (lf 12416630964) (lf 1004423673115541524) (lf 12416630964) (lf 12416630964)) (node (lf 1876131) (lf 127555966140476) (lf 1876131) (lf 1876131)) (lf 909407)) (node (node (lf 121506572181645) (lf 1116978477548437532) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259681833026) (lf 1062952873400983612) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16846266603) (lf 7305793462074738245692) (lf 16846266603) (lf 16846266603)) (lf 3473695))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 113261912113206) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970471896088716) (lf 9002857859474782650376) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13724936101522781798452)) (node (node (lf 1140973579) (lf 10939269160) (lf 1140973579) (lf 1140973579)) (node (lf 101716973740181) (lf 666607518017028104) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 8707773011286746021908) (lf 8120901719) (lf 8120901719)) (lf 16980599027)) (node (node (lf 14429642887) (lf 6641530507245635469328) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 14966784056) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 120959835799626) (lf 16443580645) (lf 16443580645)) (lf 1827007)) (node (node (lf 86441664369572614215221262) (lf 9298239962830412316700) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 990900776048754758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441600868452) (lf 1044942872669519940) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359023))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (node (lf 11142328850567594819598) (lf 138550948364346) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893181585) (lf 9003001974662858768392) (lf 13893181585) (lf 13893181585)) (lf 9298276040563618513076)) (node (node (lf 10035172900632860393480) (lf 100066497396790) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 1062924286098661384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 103365502009386) (lf 1810525) (lf 1810525)) (lf 68727329366109)) (node (node (lf 3959660571) (lf 1134986279256588304) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 1564760) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 6936804525309719674918) (lf 16040911015) (lf 16040911015)) (lf 3227907)) (node (node (lf 2214830097) (lf 109955995140136) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 1098993770618060882) (lf 57729259987013) (lf 57729259987013)) (lf 7584211023) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 13422362664) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745221) (lf 129757338239064) (lf 57730333745221) (lf 57730333745221)) (lf 16040943823)) (node (node (lf 900799099506311300) (lf 3506545) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1117002666804314176) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 666609716570521612) (lf 63228026216531) (lf 63228026216531)) (lf 7986896951)) (node (node (lf 1187983) (lf 1080963977066709046) (lf 1187983) (lf 1187983)) (node (lf 135802102669479) (lf 882782499154460684) (lf 135802102669479) (lf 135802102669479)) (node (lf 191323345494044) (lf 127554758180906) (lf 191323345494044) (lf 191323345494044)) (lf 114852675792889672658288700)) (node (node (lf 12550643867) (lf 119856431841296) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 14967079004) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 7453313361573549899818) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 117659421818926) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 93467615510536) (lf 15638012041) (lf 15638012041)) (lf 16175177961)) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 117661166649416) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400389) (lf 828739303156154380) (lf 16443400389) (lf 16443400389)) (lf 66528306077785)) (node (node (lf 14161207443) (lf 963880282359513160) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 882786897200971796) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 12348751928) (lf 1827023) (lf 1827023)) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736280084) (lf 98966515908636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 1062942977796333610) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9150666052579048063176) (lf 8560172056890246201400) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293461))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8855337974269622157364) (lf 1400875) (lf 1400875)) (node (lf 1941707) (lf 7305739390291907379208) (lf 1941707) (lf 1941707)) (lf 16577880275)) (node (node (lf 10537246859) (lf 1134996725959720976) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 131955757547606) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 111060607123476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315284712)) (node (node (lf 12147925125) (lf 14631067738) (lf 12147925125) (lf 12147925125)) (node (lf 16644513972) (lf 12819152934) (lf 16644513972) (lf 16644513972)) (node (lf 1990891) (lf 13154058308) (lf 1990891) (lf 1990891)) (lf 2105567)) (node (node (lf 8117414157133615939732) (lf 9150485866255372320796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646789) (lf 107758515585092) (lf 1646789) (lf 1646789)) (node (lf 16846250155) (lf 8707773033276978577468) (lf 16846250155) (lf 16846250155)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (node (lf 12684976269) (lf 900822184887844922) (lf 12684976269) (lf 12684976269)) (node (lf 12322920488879339945998) (lf 8707745983091911983112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139104664576181)) (node (node (lf 5301985295) (lf 548904) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447573) (lf 765686709819359240) (lf 103916265447573) (lf 103916265447573)) (node (lf 50033349713947) (lf 103365233573926) (lf 50033349713947) (lf 50033349713947)) (lf 16846315707)) (node (node (lf 5972959253) (lf 9297861653864642740240) (lf 5972959253) (lf 5972959253)) (node (lf 9224227824150619963546) (lf 13154115652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 14764703832) (lf 1892455) (lf 1892455)) (lf 8658067521)) (node (node (lf 1826977) (lf 98960341893160) (lf 1826977) (lf 1826977)) (node (lf 127007083520135) (lf 111057050468426) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941739) (lf 1044943972181147718) (lf 1941739) (lf 1941739)) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 352291) (lf 14362001448) (lf 352291) (lf 352291)) (node (lf 12101532535098123534404) (lf 1099008066416705644) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16040714415)) (node (node (lf 109960827576452) (lf 3228021) (lf 109960827576452) (lf 109960827576452)) (node (lf 1974447) (lf 14630469696) (lf 1974447) (lf 1974447)) (node (lf 12470512451469747699730) (lf 101164465455116) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16712130791)) (node (node (lf 1187977) (lf 12483584058) (lf 1187977) (lf 1187977)) (node (lf 7010591510958326464662) (lf 122604942458892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 107764085456946) (lf 14832853149) (lf 14832853149)) (lf 139105067245757)) (node (node (lf 12550627467) (lf 810733698323644444) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 15838576703) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642281) (lf 7453331375972059414570) (lf 66528037642281) (lf 66528037642281)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 138550143057966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328519692063694914) (lf 107761266884616) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1974505)) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 136352864600136) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832672917) (lf 8560136003903971360780) (lf 14832672917) (lf 14832672917)) (lf 113643749955258445950943288)) (node (node (lf 7748434236364146507923) (lf 1080973872671359048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 909808494965243924) (lf 3825639465) (lf 3825639465)) (node (lf 876647) (lf 134152767569976) (lf 876647) (lf 876647)) (lf 1056891)) (node (node (lf 121506572230797) (lf 102265050841116) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 97862910935090) (lf 614467) (lf 614467)) (node (lf 1117024664621465800) (lf 990893079266000952) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3522841))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 119858847760436) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1810629) (lf 8560117987306438590472) (lf 1810629) (lf 1810629)) (lf 16309182643)) (node (node (lf 10537279629) (lf 89620667170844) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864341) (lf 136354072559706) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 129752305074196) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315186360)) (node (node (lf 712727) (lf 16107724912) (lf 712727) (lf 712727)) (node (lf 94905178124558541550600218) (lf 14966669354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 134153572876356) (lf 7315726437) (lf 7315726437)) (lf 2056415)) (node (node (lf 270359) (lf 9298086840443081441308) (lf 270359) (lf 270359)) (node (lf 1613957) (lf 1044942872669577284) (lf 1613957) (lf 1613957)) (node (lf 68727060930667) (lf 1044938474623008828) (lf 68727060930667) (lf 68727060930667)) (lf 3506473))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 109963645616186) (lf 1941645) (lf 1941645)) (node (lf 16040714439) (lf 8560181037701221892104) (lf 16040714439) (lf 16040714439)) (lf 139104933028021)) (node (node (lf 13892706443) (lf 11678277678) (lf 13892706443) (lf 13892706443)) (node (lf 846777897163571348) (lf 891817738707189768) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120410684874907) (lf 11140792358) (lf 120410684874907) (lf 120410684874907)) (lf 9298289549712696230074)) (node (node (lf 5973155849) (lf 7379508356586416799760) (lf 5973155849) (lf 5973155849)) (node (lf 35738222026781) (lf 14966898758) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 127558113624156) (lf 7047274535) (lf 7047274535)) (lf 17249050873)) (node (node (lf 1826971) (lf 1135006070465789992) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 1062960569982378058) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 8707908146763358076998) (lf 16980484325) (lf 16980484325)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 16643981352) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 6936606350433440595976) (lf 13490512069) (lf 13490512069)) (lf 13577380161132323242088)) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 16912449600) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 115458116829196) (lf 14430134419) (lf 14430134419)) (lf 16577880247)) (node (node (lf 5570207763) (lf 117658683621440) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 9932890132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 127555295051826) (lf 16980353181) (lf 16980353181)) (lf 141304224653533)) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 16376127604) (lf 516151) (lf 516151)) (node (lf 108807751456828358694338600) (lf 7305757431078695960632) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293453))) (node (node (node (lf 1409359877) (lf 3162451) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 7379535397975390371892) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 120955406614536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7852679219)) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 117661569302606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120960373522580) (lf 1044912086343942156) (lf 120960373522580) (lf 120960373522580)) (lf 113643749955257345633878072)) (node (node (lf 3557007381) (lf 963883580894396494) (lf 3557007381) (lf 3557007381)) (node (lf 8120705081) (lf 81370236518420) (lf 8120705081) (lf 8120705081)) (node (lf 1925349) (lf 115461338054716) (lf 1925349) (lf 1925349)) (lf 1007735)) (node (node (lf 121506840682637) (lf 900805692213428252) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 1044940129259290680) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 9003002001051137835064) (lf 7315742763) (lf 7315742763)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3178845) (lf 4764852231) (lf 4764852231)) (node (lf 12550758539) (lf 12214337590) (lf 12550758539) (lf 12550758539)) (node (lf 1810573) (lf 846751502642413576) (lf 1810573) (lf 1810573)) (lf 13724936103172250681444)) (node (node (lf 1155205) (lf 13087506460) (lf 1155205) (lf 1155205)) (node (lf 93091568025198314593337364) (lf 9298276037806919712880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 6936804515414115024916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615707)) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 12348547128) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 129755660517446) (lf 7315693637) (lf 7315693637)) (lf 2023615)) (node (node (lf 188431) (lf 136349911810076) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 945864779774967878) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639371844329750628) (lf 891820484265033796) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3260715))) (node (node (node (lf 22541129293829) (lf 3260781) (lf 22541129293829) (lf 22541129293829)) (node (lf 25841409253391) (lf 117660227125306) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695945) (lf 1062924286098604040) (lf 1695945) (lf 1695945)) (lf 16980549861)) (node (node (lf 7600842263877932630150) (lf 98966985769012) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520925844) (lf 1004418174752014344) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9224371956933029675162) (lf 134151559610406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732019293)) (node (node (lf 10330573028833030750216) (lf 9297996761853464100880) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 68723570860061) (lf 14094426194) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 134155988795496) (lf 15638257863) (lf 15638257863)) (lf 3162371)) (node (node (lf 1826959) (lf 102258876825640) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 1004423677276291154) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 1099005860212703320) (lf 1957999) (lf 1957999)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 109962840309806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 81372987424776) (lf 13490512009) (lf 13490512009)) (lf 1657395039200706664)) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 63225878437907) (lf 8043708267617806041160) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 129751768203276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9150697582724241866934)) (node (node (lf 10403094675) (lf 548928) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 801722103908155412) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 107764488110136) (lf 778327) (lf 778327)) (lf 139104664527037)) (node (node (lf 51129237020685) (lf 9297942725255005323292) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 1004410480183771174) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 8707709980683172020280) (lf 136905372803301) (lf 136905372803301)) (lf 3440913))) (node (node (node (lf 4630683653) (lf 3293523) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019272) (lf 12080119860) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14698504331) (lf 747672310840082440) (lf 14698504331) (lf 14698504331)) (lf 16577896691)) (node (node (lf 1206980094371930116) (lf 963859940119330832) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538930286643) (lf 138552290541646) (lf 33538930286643) (lf 33538930286643)) (node (lf 134155184144532) (lf 101165002326036) (lf 134155184144532) (lf 134155184144532)) (lf 141303956283625)) (node (node (lf 12147925139) (lf 981902377450422358) (lf 12147925139) (lf 12147925139)) (node (lf 136351858475188) (lf 1044916484390510612) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 129754989428796) (lf 1925351) (lf 1925351)) (lf 115457138689183988937637950)) (node (node (lf 121508719730837) (lf 1134992876326354972) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459205866317692932) (lf 1004411581708681284) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906726059) (lf 882808886963765308) (lf 15906726059) (lf 15906726059)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 117659958689846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 7305793433487435923464) (lf 1695823) (lf 1695823)) (lf 13724936103172250566708)) (node (node (lf 1140973575) (lf 109962102112296) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025331) (lf 1004384089891045384) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901705) (lf 1062930883168370708) (lf 8120901705) (lf 8120901705)) (lf 16980599019)) (node (node (lf 14429905047) (lf 6862891436130552741904) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 12819333180) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 127556905664586) (lf 15638241477) (lf 15638241477)) (lf 9445859000902036996286)) (node (node (lf 1319067) (lf 9298275991627431346204) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 1004423676470984774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 1098986069003272260) (lf 139104396091627) (lf 139104396091627)) (lf 3162419))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 9298239979323086733370) (lf 11745452199) (lf 11745452199)) (node (lf 1974473) (lf 8707908112678497615880) (lf 1974473) (lf 1974473)) (lf 2023543)) (node (node (lf 1224988445433233416) (lf 900819991971561526) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 666609717040283660) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 107763548586026) (lf 68725718605853) (lf 68725718605853)) (lf 68727329366077)) (node (node (lf 6107144219) (lf 109960827043856) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 778328) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 828753596807315494) (lf 16577781959) (lf 16577781959)) (lf 3260675)) (node (node (lf 4362346525) (lf 524328) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 1099000918718709842) (lf 40136939708425) (lf 40136939708425)) (lf 7584210991) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 10805805200) (lf 1080973869248479272) (lf 10805805200) (lf 10805805200)) (node (lf 48933166948361) (lf 134155384815704) (lf 48933166948361) (lf 48933166948361)) (lf 16040943791)) (node (node (lf 900799099506311300) (lf 3539313) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452239) (lf 1135017065582231616) (lf 16040452239) (lf 16040452239)) (node (lf 63228026183699) (lf 8559955859918876213260) (lf 63228026183699) (lf 63228026183699)) (lf 7986798647)) (node (node (lf 9731940489) (lf 1135007172595253302) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 909804096918732812) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810651) (lf 134151828045866) (lf 1810651) (lf 1810651)) (lf 114852675792889672121417788)) (node (node (lf 14698127515) (lf 131951059927056) (lf 14698127515) (lf 14698127515)) (node (lf 12685058205) (lf 15570821224) (lf 12685058205) (lf 12685058205)) (node (lf 62129454243881) (lf 828755795830571050) (lf 62129454243881) (lf 62129454243881)) (lf 3490055))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 119858445107246) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044945627757707400) (lf 97865662087176) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1974509)) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 133602945179827) (lf 119860189937736) (lf 133602945179827) (lf 133602945179827)) (node (lf 14161584277) (lf 8117396131735627300876) (lf 14161584277) (lf 14161584277)) (lf 66528306077753)) (node (node (lf 12013756563) (lf 13423108168) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 1004410478975811604) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 120958627840056) (lf 843877) (lf 843877)) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736280076) (lf 9297969746852769595420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 1099000916034355242) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465828) (lf 891813887195267128) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326229))) (node (node (node (lf 13221601413) (lf 3227993) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 9298059832039456702516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663117) (lf 7453313342881852227592) (lf 1663117) (lf 1663117)) (lf 16577880243)) (node (node (lf 1155211) (lf 89620666974236) (lf 1155211) (lf 1155211)) (node (lf 64324987412501) (lf 136353804124246) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 9932832788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445854497302812360888)) (node (node (lf 810733704834072708) (lf 14631329882) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 14966636582) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 120959433146436) (lf 1990851) (lf 1990851)) (lf 2105535)) (node (node (lf 8117414157133615939724) (lf 9298059818845317169180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369576645) (lf 122608700555332) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 9002920938456868274236) (lf 15772246187) (lf 15772246187)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 15906349227) (lf 12482773050) (lf 15906349227) (lf 15906349227)) (node (lf 12322920488879339913230) (lf 9002893888271801679880) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16443662517)) (node (node (lf 9731956875) (lf 1597480) (lf 9731956875) (lf 9731956875)) (node (lf 134702859493557) (lf 860288693024784392) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608357357961242) (lf 107763280150566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846250203)) (node (node (lf 3825377289) (lf 810727101253877776) (lf 3825377289) (lf 3825377289)) (node (lf 9224227823600260169882) (lf 14966882372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 15570108504) (lf 7449944167) (lf 7449944167)) (lf 8658034801)) (node (node (lf 1269911) (lf 900818886352863272) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 122609103208522) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 1062958370959065158) (lf 16980517101) (lf 16980517101)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 417827) (lf 1117010363385823272) (lf 417827) (lf 417827)) (node (lf 12101532526851584983048) (lf 5460866824533992112136) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 8855513644349823500462)) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 16174669969) (lf 1080983764853276736) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 103363488743436) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16712130775)) (node (node (lf 1319057) (lf 13087752250) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925158) (lf 990868890211549196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 108863597101106) (lf 139103053766813) (lf 139103053766813)) (lf 139105067049149)) (node (node (lf 14698111115) (lf 837755296490520604) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429913244) (lf 15839256684) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 62129453998121) (lf 9003074050948594499626) (lf 62129453998121) (lf 62129453998121)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 819754092523339828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 108860778528776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105585)) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 138551887888456) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443482261) (lf 8117450174931155845132) (lf 16443482261) (lf 16443482261)) (lf 113643749955258445950812216)) (node (node (lf 1220629) (lf 1117002669690388552) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 1004413777510744084) (lf 8120639541) (lf 8120639541)) (node (lf 942187) (lf 107764756545596) (lf 942187) (lf 942187)) (lf 1056887)) (node (node (lf 121508719730843) (lf 8855274910680699322396) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 1004423675128807474) (lf 680003) (lf 680003)) (node (lf 1117024664621449416) (lf 1044936275599753272) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375389))) (node (node (node (lf 1006706695) (lf 3440987) (lf 1006706695) (lf 1006706695)) (node (lf 12550791339) (lf 131953475846196) (lf 12550791339) (lf 12550791339)) (node (lf 1941701) (lf 9002839845076273135624) (lf 1941701) (lf 1941701)) (lf 9224480056519836713138)) (node (node (lf 1187981) (lf 900809546141335580) (lf 1187981) (lf 1187981)) (node (lf 64325524299797) (lf 136355548954736) (lf 64325524299797) (lf 64325524299797)) (node (lf 999917328870719638) (lf 134150351650836) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153058410180968632)) (node (node (lf 5838659603) (lf 16643981347) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648939) (lf 12819251250) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 13288276038) (lf 7852597349) (lf 7852597349)) (lf 2056383)) (node (node (lf 270351) (lf 8043744272225569259548) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1062957271447494724) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 1062952873400926268) (lf 68727060930661) (lf 68727060930661)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 15906349197) (lf 9298059835337991585850) (lf 15906349197) (lf 15906349197)) (node (lf 13893165199) (lf 8707754990291166740488) (lf 13893165199) (lf 13893165199)) (lf 16712114405)) (node (node (lf 11745222791) (lf 13087653934) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675520925874) (lf 1004411577682149384) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003407790235) (lf 120957419880486) (lf 138003407790235) (lf 138003407790235)) (lf 2072701)) (node (node (lf 10330428900450144256008) (lf 98965710602256) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 68723839311931) (lf 13557555274) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 129757136912476) (lf 6912794663) (lf 6912794663)) (lf 17249050865)) (node (node (lf 1237135) (lf 100059853537320) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 1099000918181838922) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 8560280153176907939914) (lf 16980484325) (lf 16980484325)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 16912449576) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 7305541231908302716936) (lf 128106595147973) (lf 128106595147973)) (lf 1657386792662171752)) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 1117024657037197376) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 9395961868) (lf 16309248211) (lf 16309248211)) (lf 16577781975)) (node (node (lf 5570256915) (lf 119857706909760) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 14966489108) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 129754318340146) (lf 16980353181) (lf 16980353181)) (lf 141304224653501)) (node (node (lf 15944730714125) (lf 1080949679992406044) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 16375513183) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 7748479288848530505784) (lf 136905372803303) (lf 136905372803303)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3195219) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 102266661453876) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698537163) (lf 127552476479496) (lf 14698537163) (lf 14698537163)) (lf 7986896947)) (node (node (lf 1206973497100812292) (lf 819744752043212816) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061900174174208146) (lf 119860592590926) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134155184259220) (lf 91269397528596) (lf 134155184259220) (lf 134155184259220)) (lf 136905775554793)) (node (node (lf 10182836931262867980292) (lf 13825761358) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120639529) (lf 122605479329812) (lf 8120639529) (lf 8120639529)) (node (lf 1990885) (lf 12617187388) (lf 1990885) (lf 1990885)) (lf 1007727)) (node (node (lf 121508719763613) (lf 10469507100) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 909830485197799484) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 8707908139066776682552) (lf 7181262891) (lf 7181262891)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3244381) (lf 4765048839) (lf 4765048839)) (node (lf 15772115115) (lf 1116992771199598646) (lf 15772115115) (lf 15772115115)) (node (lf 1941645) (lf 8117414143935113560072) (lf 1941645) (lf 1941645)) (lf 13724936103172250681396)) (node (node (lf 1286285) (lf 1080953531236483100) (lf 1286285) (lf 1286285)) (node (lf 11363716799950966136852) (lf 1826879) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 66526426882121) (lf 846758099712180244) (lf 66526426882121) (lf 66526426882121)) (lf 8389615675)) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 12819300408) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 134153707094086) (lf 7852564549) (lf 7852564549)) (lf 1958111)) (node (node (lf 778263) (lf 138548935098396) (lf 778263) (lf 778263)) (node (lf 98530627489893313900199942) (lf 1004418178912763974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441600868458) (lf 8560181070686570725444) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3309867))) (node (node (node (lf 2751537157) (lf 3309933) (lf 2751537157) (lf 2751537157)) (node (lf 61026049810471) (lf 119859250413626) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974479) (lf 1098953083654438920) (lf 1974479) (lf 1974479)) (lf 16980549813)) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 74773166751752) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 97867943788586) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 70926889558109)) (node (node (lf 10330573028833030733832) (lf 9664200720) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 35738221977629) (lf 14093639762) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257831) (lf 134156257230956) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 12482723880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646665) (lf 1044950569250971730) (lf 1646665) (lf 1646665)) (node (lf 7584211051) (lf 9003056064037875679324) (lf 7584211051) (lf 7584211051)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 9150485876150976970798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 8559955857719852957704) (lf 128106595147913) (lf 128106595147913)) (lf 132507192107241)) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 113263120072776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832787653) (lf 134149814779916) (lf 14832787653) (lf 14832787653)) (lf 2039929)) (node (node (lf 12013707411) (lf 1597504) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 1004400583371014164) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 108863999754296) (lf 778319) (lf 778319)) (lf 139104664395965)) (node (node (lf 51131384569877) (lf 6862999529118679597084) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 909818390569893926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789388489) (lf 9002857885863061717048) (lf 132506789388489) (lf 132506789388489)) (lf 3457297))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 1333122668064743462) (lf 1116991671687970868) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8634058124478159274122) (lf 6789167505832317108232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846332147)) (node (node (lf 9731940491) (lf 10939924496) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579221) (lf 119861129461846) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 103364025614356) (lf 1761367) (lf 1761367)) (lf 141303956283577)) (node (node (lf 99516339626117) (lf 14362632278) (lf 99516339626117) (lf 99516339626117)) (node (lf 136351858475188) (lf 1062930883168428052) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 134153036005436) (lf 1990887) (lf 1990887)) (lf 2105595)) (node (node (lf 121508719730829) (lf 8043681221830785957916) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940559313576148996) (lf 909834883244310596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 8560172059089269456956) (lf 16040943819) (lf 16040943819)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 1548459) (lf 119858981978166) (lf 1548459) (lf 1548459)) (node (lf 61028197556295) (lf 882780299661443080) (lf 61028197556295) (lf 61028197556295)) (lf 139104933028083)) (node (node (lf 3154255887) (lf 119857706909736) (lf 3154255887) (lf 3154255887)) (node (lf 103915996995733) (lf 12818907144) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549304248486510664) (lf 93469628776486) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 16980599003)) (node (node (lf 5972877333) (lf 702640711002193936) (lf 5972877333) (lf 5972877333)) (node (lf 7010609527555859234970) (lf 12617244732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443613413) (lf 129755928952906) (lf 16443613413) (lf 16443613413)) (lf 2105473)) (node (node (lf 1319063) (lf 900815587817930792) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 1044943972181205062) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177963) (lf 8707908145663846449220) (lf 16175177963) (lf 16175177963)) (lf 3227955))) (node (node (node (lf 4899282953) (lf 3441009) (lf 4899282953) (lf 4899282953)) (node (lf 11745452175) (lf 9298276008120105762874) (lf 11745452175) (lf 11745452175)) (node (lf 1646737) (lf 9003056017858387312648) (lf 1646737) (lf 1646737)) (lf 8121147479)) (node (node (lf 1224996691971784716) (lf 981884785264377910) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 12818939916) (lf 101717107957911) (lf 101717107957911)) (node (lf 191323345494106) (lf 108863060230186) (lf 191323345494106) (lf 191323345494106)) (lf 68727329235005)) (node (node (lf 6107389979) (lf 9150485859658302554128) (lf 6107389979) (lf 6107389979)) (node (lf 12685107381) (lf 1826904) (lf 12685107381) (lf 12685107381)) (node (lf 16577781927) (lf 7453331373773036159014) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 270353) (lf 131948912050216) (lf 270353) (lf 270353)) (node (lf 57730333745223) (lf 122610311200856) (lf 57730333745223) (lf 57730333745223)) (lf 7449731119) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1117002666804314152) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 1062970465587028060) (lf 57729259970569) (lf 57729259970569)) (lf 16040911055)) (node (node (lf 109960357789828) (lf 3178869) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 13825065024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 91268860657676) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 7986667575)) (node (node (lf 9731940489) (lf 102265520652346) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 945832893937762316) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 101167015591986) (lf 14832853149) (lf 14832853149)) (lf 139105067245805)) (node (node (lf 12550627475) (lf 136349106503696) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 15570108511) (lf 16980091061) (lf 16980091061)) (node (lf 62129454227497) (lf 8117396148228301717546) (lf 62129454227497) (lf 62129454227497)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 131953073193006) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 101164197019656) (lf 1663051) (lf 1663051)) (lf 17248952553)) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 133603213615283) (lf 9298140907827865796680) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443400341) (lf 7453331359479384997900) (lf 16443400341) (lf 16443400341)) (lf 66528305946681)) (node (node (lf 14161240211) (lf 13422362691) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 891794096455729172) (lf 4362543157) (lf 4362543157)) (node (lf 876645) (lf 127555697705016) (lf 876645) (lf 876645)) (lf 9335178535360133824700)) (node (node (lf 86322065875085) (lf 837755296893321244) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 882803389875388466) (lf 565315) (lf 565315)) (node (lf 1080992019110461640) (lf 8560181064089500958776) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3277145) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380318601250) (lf 113261777895476) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15906611403) (lf 828737104132898824) (lf 15906611403) (lf 15906611403)) (lf 16846315731)) (node (node (lf 9731940485) (lf 819744752848519196) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286613) (lf 138552827412566) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164807) (lf 120956211920916) (lf 135804116164807) (lf 135804116164807)) (lf 1153058410315284664)) (node (node (lf 1237015) (lf 1117012562409111587) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 12819185706) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 127556503011396) (lf 1990819) (lf 1990819)) (lf 2056439)) (node (node (lf 8117414155484147122316) (lf 8043708243428550230044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490495621) (lf 990899676537126980) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 9002956967253887303740) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 1548429) (lf 1080966172667019322) (lf 1548429) (lf 1548429)) (node (lf 13893198023) (lf 891787498916200456) (lf 13893198023) (lf 13893198023)) (lf 139104933028069)) (node (node (lf 9731956871) (lf 131952334995496) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 882780300131205128) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357895706) (lf 111061815083046) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846250171)) (node (node (lf 5972860937) (lf 79169132494864) (lf 5972860937) (lf 5972860937)) (node (lf 1548349) (lf 13289119814) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 15838576728) (lf 7986815079) (lf 7986815079)) (lf 8658034753)) (node (node (lf 1269903) (lf 12080021544) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 990902975072010314) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 8560280150977884684358) (lf 16980517101) (lf 16980517101)) (lf 3424565)))) (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 14630469672) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534344) (lf 76974940848136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1974385)) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 1974417) (lf 16107044928) (lf 1974417) (lf 1974417)) (node (lf 14698602707) (lf 107761535320076) (lf 14698602707) (lf 14698602707)) (lf 16712130743)) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1062926485121916940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072797) (lf 11946098738) (lf 2072797) (lf 2072797)) (lf 141304224719085)) (node (node (lf 14698373275) (lf 85766202261532) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 15838576735) (lf 532543) (lf 532543)) (node (lf 66527500509225) (lf 6936804531906789441586) (lf 66527500509225) (lf 66527500509225)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 9150404814656219037748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 115457848393736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1990771)) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (node (lf 6863008549520194945170) (lf 9150666034429723279432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443285653) (lf 891789697939456012) (lf 16443285653) (lf 16443285653)) (lf 113643491687329514818043960)) (node (node (lf 1946329107) (lf 1135017065582231587) (lf 1946329107) (lf 1946329107)) (node (lf 4362543145) (lf 945837291984273428) (lf 4362543145) (lf 4362543145)) (node (lf 106994141370981130044981282) (lf 108864268189756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1056879)) (node (node (lf 88521223348365) (lf 9150422815860589019164) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 1062947375842844722) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1062950674377670712) (lf 1925227) (lf 1925227)) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 136351522422836) (lf 11745452171) (lf 11745452171)) (node (lf 1613965) (lf 7231970428395444469768) (lf 1613965) (lf 1613965)) (lf 2007157)) (node (node (lf 10537246853) (lf 963859940924637212) (lf 10537246853) (lf 10537246853)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1108007568553951382) (lf 6789167512429386874900) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056315)) (node (node (lf 5838659591) (lf 16644333688) (lf 5838659591) (lf 5838659591)) (node (lf 103916399648923) (lf 11946156082) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 120959567364166) (lf 7047258181) (lf 7047258181)) (lf 2023663)) (node (node (lf 778273) (lf 117658213859356) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 1099000917779185732) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408036) (lf 1098981670956761148) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195179))) (node (node (node (lf 1140924423) (lf 3178861) (lf 1140924423) (lf 1140924423)) (node (lf 129754989936780) (lf 113262180548666) (lf 129754989936780) (lf 129754989936780)) (node (lf 16040714383) (lf 990866690986934280) (lf 16040714383) (lf 16040714383)) (lf 136905641205941)) (node (node (lf 13892706439) (lf 819754099167117364) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319124) (lf 909801897895477256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 127554489745446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727732084845)) (node (node (lf 10330573028833030750228) (lf 9297969740255699828752) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 33539064504349) (lf 13556768842) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 134155183489116) (lf 16040927463) (lf 16040927463)) (lf 17249018097)) (node (node (lf 1564823) (lf 12214255656) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 122609640079442) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941733) (lf 1044956066809086040) (lf 1941733) (lf 1941733)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 630578720528236552) (lf 110514274869385) (lf 110514274869385)) (lf 1657395039200723052)) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 32439150206995) (lf 1135039055815114816) (lf 32439150206995) (lf 32439150206995)) (node (lf 14698569875) (lf 120955675049996) (lf 14698569875) (lf 14698569875)) (lf 16577781943)) (node (node (lf 5570453523) (lf 524323) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 747678908379611156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 134152364916786) (lf 1826911) (lf 1826911)) (lf 141304224522429)) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 16376389748) (lf 1564859) (lf 1564859)) (node (lf 132506789404873) (lf 846777890921480248) (lf 132506789404873) (lf 132506789404873)) (lf 3375377))) (node (node (node (lf 1409392645) (lf 3227987) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 9297996781644673400884) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 129751499767816) (lf 13893197963) (lf 13893197963)) (lf 8255332403)) (node (node (lf 1206980094371930122) (lf 89619861864464) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061901273685835922) (lf 131955220676686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134154513055892) (lf 93468420816916) (lf 134154513055892) (lf 134154513055892)) (lf 136905775554745)) (node (node (lf 99516339626131) (lf 13826023502) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 990873288258060308) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 120958896275516) (lf 1876163) (lf 1876163)) (lf 974959)) (node (node (lf 103914386137229) (lf 1080949679992602652) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 990895278490615868) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 9003074058645175894072) (lf 16040960235) (lf 16040960235)) (lf 3440927))) (node (node (node (lf 79187223900077411688054791) (lf 3277149) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15771984011) (lf 109963377180726) (lf 15771984011) (lf 15771984011)) (node (lf 15906611397) (lf 8560136001704948105224) (lf 15906611397) (lf 15906611397)) (lf 13724918087124272316468)) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 14965997631) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973401673) (lf 8117450179329202356244) (lf 5973401673) (lf 5973401673)) (lf 8255135803)) (node (node (lf 12282159239) (lf 1117024659922944112) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 12348809272) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 13556711498) (lf 15906709733) (lf 15906709733)) (lf 1958079)) (node (node (lf 778255) (lf 9150666010240467468316) (lf 778255) (lf 778255)) (node (lf 98531217785703672605851654) (lf 122608834773062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517284) (lf 8707755023276515573828) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3326251))) (node (node (node (lf 2751602697) (lf 3342701) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594852366) (lf 131953878499386) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695889) (lf 8560280116893024223240) (lf 1695889) (lf 1695889)) (lf 16443547829)) (node (node (lf 9346855575561) (lf 13087703092) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 1044909887320743944) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 101166478721066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 70926889492573)) (node (node (lf 1269787) (lf 1116971880478670864) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 14966997074) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 7453250308979743342630) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 270365) (lf 1135009369000722472) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 1062964968028889170) (lf 48933166964805) (lf 48933166964805)) (lf 7584211047) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 113261375242286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012101) (lf 8707529810309797806088) (lf 15638012101) (lf 15638012101)) (lf 16175194345)) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 9150512912042392404040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482323) (lf 6936777489418304241676) (lf 16443482323) (lf 16443482323)) (lf 66528440393817)) (node (node (lf 14161191059) (lf 136350381572160) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 828743701672427540) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 111063023042616) (lf 1827035) (lf 1827035)) (lf 9445872513900345131228)) (node (node (lf 51131384569869) (lf 810733699129049116) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 91265841168422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899593) (lf 7305793459875714990136) (lf 136904835899593) (lf 136904835899593)) (lf 3490065))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 1135006070465888308) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1663173) (lf 6936804508817045258248) (lf 1663173) (lf 1663173)) (lf 16443662547)) (node (node (lf 9731940491) (lf 13087408144) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864371) (lf 9150566962934502342742) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 107762072190996) (lf 48934106587207) (lf 48934106587207)) (lf 136905641238713)) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (node (lf 136351858475188) (lf 1062972117538930708) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892547) (lf 108864805060676) (lf 1892547) (lf 1892547)) (lf 2105591)) (node (node (lf 6936696433977169445004) (lf 109961632350236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940559313576148996) (lf 1004413780731969604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 891816086218522684) (lf 16040943787) (lf 16040943787)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 1400973) (lf 131953610063926) (lf 1400973) (lf 1400973)) (node (lf 43435743043599) (lf 8117450172732132589576) (lf 43435743043599) (lf 43435743043599)) (lf 16712114419)) (node (node (lf 5301739535) (lf 327715) (lf 5301739535) (lf 5301739535)) (node (lf 134702859460787) (lf 9127583752) (lf 134702859460787) (lf 134702859460787)) (node (lf 1794139) (lf 97867675353126) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 5972877321) (lf 7379400270195359711248) (lf 5972877321) (lf 5972877321)) (node (lf 9224227824150620029098) (lf 14966816828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 134153975529546) (lf 16443547845) (lf 16443547845)) (lf 8658067577)) (node (node (lf 1319055) (lf 11677319208) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 1062958370959122502) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 9003056050843736145988) (lf 16980484331) (lf 16980484331)) (lf 3309875))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 13422362688) (lf 16040452267) (lf 16040452267)) (node (lf 131955221397648) (lf 81373255860236) (lf 131955221397648) (lf 131955221397648)) (lf 8121147447)) (node (node (lf 1224996691971784712) (lf 12215148598) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 9396019212) (lf 135802102669491) (lf 135802102669491)) (node (lf 191321265094684) (lf 111062083518506) (lf 191321265094684) (lf 191321265094684)) (lf 68726792364093)) (node (node (lf 10537361555) (lf 113259361976336) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 14765514844) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 1044926379995103270) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 532513) (lf 136347495432232) (lf 532513) (lf 532513)) (node (lf 48933166964745) (lf 127550328922200) (lf 48933166964745) (lf 48933166964745)) (lf 16175194347) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p26778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dee3bd80108ef31de400847738ee600421a4c39106910d2e1c8834a89cb146427244c38a36130a262c51b0989118628e846088cb1474232442d875610b2218c3ab086110ae1d5842a891b0eb42464ebb872e3b4275ac20f1d693abe1088eba9d2f0e5c7574e798afe39e273ec5b51d2d39be3258e7c9c830e9c7204e3f842638fa735c3911cd5398e1d48e629c5f147c7374e0d872e38ba286c50d1c190a1e1cd828688e3148c23844ef8a3e13ba21ec3b30879381e1098e06861b0e64186431187320c42189c39906250d961cb836486bf0e5c1af435d872e0d72117c20f045d08ae107822a8463083c11842af84260aba159c2130565126e1da849a8453083c11443f187620fc2269c52109a5134629084d0899f1484267430b87320c2a187c399061d0ade10982b68563084c15842b584260ad212dc21104b50fce1d883f287df0ec41f743eb87620faa1f6c3b107d9132e29084ca899b148426644f78a3e13da279c51f09e513c628f84f089eb147c27a4ed587623b5271dc5211c75072610981c89c970e6472545d9841e1762778c03f1d6e0512777c5590cf11e9e44b87a69ddb3824117857508491ed63da81d89dd700ec1df4ee9826a3a4c1df4ee78ab2169429e86788fb70a743ed889d110e195a772c7fd04761f2644b87c88fdb225c3f64e2b9c560a72771c24d06b93b860c181be9dbf195c1df8edd901e223a76dc7a3111d3b662be85750d893b5e02e806908493b56034857f07e503a607680e900590efe1d383be9da7155c2d447b1900a1ec2768c6df06bd18062ba85a88bff18042ff8548912b225c44a4ecf866a0ccc19189ec983b315c60c819918393b362ba85a49d970174764c03f01013b1e39f87470e3d3b161da83af096d3b0e3b685e70e413b06290869507be134275fc07712f93af6212846707e53aee1d985c50a913ae65098077130d0d861cb836094ab16cc049852f0492219c3ebc7f70fad27c652a832f063e27c252ac9ff06422952011c01b0046020275bc01f01013ad602e822e9d6715f42bc875a9d6309341af429d841a0a72757c6df06c121b62d9820b1cb51e2643688590f113ab6107857504553aae06e827886c70e5c1b14ea9872e1b7c1b14ea783060712752c0930b6602c4751cc3d1bb13a862a78592848b082c04982449bc7182430285489bb3082c049824a9ba7378c6ec84011ba5380e70184249bc7101c1fd8de29d3f136c5514d8589b2135c5554ccf880e153c1df446988d210f261ece230f1528f661e8ccf02ce3612517ce05147a28b41998a2e947b0c7c1918a3c9d3b1d1c39e86ca9d3700e41e04e99872e18f4320835e9d2f082c04c824a8783154c1e047758aa616cc1d3820b012600e43ba480f90b2203a3d1c8590f453a561d3819b1c823994749c8110f4b1fdc3d24e918a7614f43754e098afe3822747c5fb072a037413b4e8d8ec60e8272ec5511cb93a2e36d876b0eb53a261d885230a420fca743c6b90d821d6a742c09904913a0e44e87da9d03346c1198ce49cff35242a88d4a9cfb04a424d42f987260be23c3c78710110ef601a83bc9cf70ec403180f107e539e617d8e089cef1fe43ecc8ab0fb138a630c8e29105d1b6e36d86d90a9108b6107822c9c13083c7044e758ab219a42d24e738ab21afc2d24e718bf61862737c6e1092a13ca736c38b0e4d39ae36b817d069139a61cb86e70bfe1d6a733c51f072e1ba43ad41c98c9604a415941c7838e076c0e44e5b8a5e396c2eb4e65858a044409a4e638ada01541ec4787913e1e1a366c42301091b26366873f0d91398637c85d69cbf204c40343b9874e0ee272ec6fb0bad396e437889d10b9396637c86589caf16c42e94e55874e0f02729c5b30ba539461de8e4f8bae39364058871912221c2723c6fb0cb11f3672387cc8efb1df444686588eeb092c3e68775100e0f02725c69902b60c3a724c10b0109208e4118e47913a201a722c01d002a390e08380829c83155401d83c09c7f192437482b49c7b044c09a4e3b8d32056c2674e39875a18c4089848c8f331c0c07f88a3114a1e6271bc6b50d761d6a71ac14b0cfa05cc44cc6b101171ea442d88988113022c00980888bb315d41808065045d17562ec85270ba938ce71681449c6316c42eb4e2f8dce0d7a3e2c007000a1f12716c11b023207d2715c7db113a221a394c5230c1611c2393c7270e7a1ca2700c21305c238023e2c63305391e0e3c187c49037216440d4e1d9c3a1f32714c8ab10f5389e44e882290271dd44094e258b6616c467f4e23913a1f32710c6ff0bad21ae00380030b66092241cc77d10711dde3bb886a902b1ddc40a4e1f8efe1f5270ec89d10dd386e3b086188f83227c3e04e198ab2156c6a5482b8c56169a3bfc77f1055385e65f8d1b05c634b23dfc89d0f7d38563ee87d191221f42709c56b0b251e76440879c9c2305540ac802c9c1f055c0a9802c9c1b1b740c284f29c17037407f4e0980d208ba450c7ef115622821d1c38f0745381e16c811d05653816196832706322952701c3f108e60fca700c11d0c820aca6ffc1dd03ca07126fec1df03ce0712633c3f9080e100c6334dfb841e14f415582309bf337e46fd8dfd1a7937e66fc82c90576345a6fec2bf1a1137ee68c8df99a560b0c68343bb874e0eea6fbcdf71bf200c463f4df9983637de0198037181d) (q (ReplayFast.packedGroup 6 0x101c5754fdf9f222d0a7eec1170ee53f6e1cb83991fb3047415b408b811605ba7cbc399111a0d045aa49e19f2e27827ebc5430cf13f561cb8399073608a400f82b70a7a08aa04ec09d04b53f4e04980b49fa31714054825a90bb21742c94fcf8b661ef27e6cfbb16853f2e3d181349f9316d42174fc785720ce27d9c54d058a3eca7e2c83910313f0e26c89809f7f1d141cc87531f7d3f0628e80e303b13efe1a083390ce21b0a7d9c6331f653ef61cc839b046315fc03482309f770e641cd8eac8b4316843614fb98ad20f4a7dbc0990b6a10c27dac80f1ca93ece35186569f630e5c1cc8faf8252192c15b4fad87363e627d5c64105613ea61b58a369f4f024c05c49a58b6637624cfc405077d26764cf899d06da26927d2c69d06793e8e200856900a20f627d0c7450ea61b2a7cfc57307e13e7631c811709153e6e1cd810b1f3318ac1484f9786420c7c4f14f9587320ce27c9c7450ea61b0a7c8c399073601741144f2b8bf6185a531c3910daa2182519ca6314720db45194a6386e20ddc53146498c923caa7c7c6d50e093e3633086731bc53e2e065820303893e262018ea09f0f063c37484f29f0b1dac33486c69f070394073802c9f033bf41d24f7f82f21b541a44f7d8d2e0c4a7bdc5f90c2d3de633f83230d553dde2c48a109d3f361474f8ac49eeb056c2694123824e048c0fa4041884201040434f73891e132a7b8c4230b553ce60ff83770ec60c9c1d04f37872e060c0fa4dfb80f23ce20bfcdfb1e6d034628880d102fe00b27adcedd0ca53c0e0c08e9781d63c0a0a8c1511eb50d2e1a58e778fe21fea13bce7704ed16b60c18e968b5716ac29885ac9edf09341b14f6d891e133a7b2cf6503120aba7b5c55d0cf10876027821c9ed301e40b94f6583923d941584f67826607dc0d147f58fea068a7b2c64909e5020e01f80829ec703541bf8ea682ff05fc09c81c09ec30a541a44f5f823a0aba7aec15b09a13d6e34382f89eb3007c0a2478582f21e127abc18903e93b8e77180fe8e5f141439747f58f5e1fd23c2c7a70f093d561c887ef0f020d240a38293061d3d4e40f87f490bb1ddc42e4f51891e38ea7a7c215047d3d3605a8f4b8f2a20427a4c77710113d1e01f8eab00593d1675580809e871e9c3fe83a49e8307f403b80fe9e7f0e8c0d28f3d8f5e2002791c1791e453cee0bf818100593c8e1b98f229e7305240b94f37860e0aca79ac58d00f63a32799c3cd0b0601b42124f318e7e1d1c39248778f2a21da797c25b04dd03f63b1836d01f93cb6348875a9e5719143ad4f29807202e2793c05f01053c261bc8f089e4b1d3c1434f238daa0d2a790c7631e3f0e8c3828f1d90ce1fea431c863107e131278dc07901fd0346068813f03813c663ec87969e2f09442e34f1587421ea40b94f139c1e0c42063c0e308c902f606380bd00593bee2fc8efa81fb0e8c77e80fc914f17ec78087b19dee185a36bc7b1114d05f60be86d706953c462888f0f878612c2786c57504593c2e0a581729e131d8c1d144638bf2118a783c57f07e13c160bd84fb0da6139a781c43701551cbe21a84f5831e1ba427a461b8e9e134230ac61b0e5e1852780c1fb1dff1da41d14efd8f3e200277dc0df08c53be643c86189def200c4424ef5865e309a3d4c7a910013bce1e7840e9ddb16342fc86189dc720bc3cb4edf8216022213cc5fd04f13b462ba8eb49d1b03fc74686189d9f20e44064ebd8da61392758c0cb03811eee3eb87ba9d57016402d81f49d2b155c2d2473b83b21cea746c7a111093a1600e80809ccb155476f4e618aae3b3272cc4f90975394606f80fe9c6b056c34c8e3b09220c4c09482b49c1704a4667c64b0569295638185510e0927c61d98ebc915f082c52a4469876611a2456c3a71ca122ae1078eec9153136471a48a58aa23962451c5511cc1227e1cb8ee2913b00d46674897872a3aaa448c39b1d61223676789f091030e3c74643c1874e0f021dec3a7077921fe01d8e9490b716d47424859807639921d2c38f074909de1ca8276848f082c123424b8416092a124c20b049110ce1d5843290a3080470543d387520f4a1ecc3a907b10876104821c8437082410d421f8412087a13cc39504f110be1d5842e853f083414f43a1871e0e821cfc38f073d0e761c7839c900b00ec1dd448b875a122a1eac3a907a90f5e1d483d687b70ea41ed4487875a121a244c3ad0911139e28c84e688c7147423147b3900a1eca401c80510051eae40287aa8f4320143d041d990b6076202bc85b00ad1ebe42d87ae9063216c418481f90b621423cfc85b0f3d1fde42d881e8f53216c3d440118fee00423cac7f70f291f863fb87e090932164424479390b21e4a41dc859107521e6440887e8fcf225c3f3483f912e20fa40ec8971039219e45288a29097229442547f1914a1fc23f2c8a50fc9218645588608f0322ac3c0483d915620f2417c8ab105d1fbe45587ee8fd322ac3f4486590f2223242bc87910ad211e43c884690ab224442a48279122209a3c7c8910f1d210e44f88428f7b22743de4773913a1dca419c89d10651cee457873a90c722b439d486191521cea297c8630a5d217e430852e90bb217c29747bd90ba14ba3ddc8670a5d1ee6432852e83b31eec0ec47b78f7207623d9c7bd03b11e163db81d88f031ecc0ec40578f0a015a008c7810021) (ReplayFast.packedGroup 6 0x3dd47fc8bfa84cb00e42a78e55100e20344328265096121be08e82b484cb153c290851f076a39bc08f849b0c5e194c37c86fd0a9e0e9c5b88b9116a22d7c10687bd0b6a09945a547d7815a2e240f181eb175a2ce459681c1012a1f5c59f886f09462c942a780391caa20443ca80b9033e09a4590486f889a12ca416c4e108911f5e04a8b890a9616c43eb8b3109462c9401c8e55100e20444058e270f2a2d0a3ebc5b1171213847ba882d1052389c3eb883910de112458e8bc91632152c71886ff04ba2c825e4cb890a96269471883450dda1bfc59082df07192eb65c484af094e409c5a58093041640ac5fe8bf317d22f241d685b50a9e00e472a88071022388c4198dd920522eb408b8639091600443de84bf0096158c7448bdaa0572e2425784a7204e2d2c5b885b520562f042708f75105a20a43eb883908922ea46ec9028a05716d42a780391caa201c7138f7516ed40a6320811d05c20ad26ecc3451bb1409e25780ad04c21162812c19f0171408e4088795017127367d38f4b0781271e01e8107010126f627089c7139a0f3c4de477b90721dea810c779104e10ba454c3351151208e41183c0a03f106c7f844178a42148c20b477d8efa203220bc05f082e0fb226ac3c309aa2a9280ec5430935406e2568720a033147c29190178152171421e50158c820ad2809c0d50381404678e8700a01f148428f8ff2a01b148428f852307d60fb429d801d0879402e2f887249db73b6c32c48439086202213bc0e30bfa09da804c7690bf20804803cef9074940163b4839e9df33be43ff50039e3a1c0a800c69d1fff148474f4ffd80ba00fc7fdc10b01013fe608f849a9fef0bec19c4ff589b229227f9c3b51cdd3fc602f83ec9fdf131420086b09fd71ba40c783628f8b1554443888f1d06203c3e283be9e3f1d8c3698f1e9fb7154c7f54e6b86d20b147354f0780d23c1a7eac76f0d953f0e201854f0d5208d42c94fb59f86261a7d8c05504352d1e2ba8b469f2309ec1164f75812a3e4279fcc25058a306a723c345134938f62b983ee9bcb1b742774b8d8a7a08ba5b9c6a30b212db604a80b4822b0eb408a80910ee50d361a682b4885f025421743d78ad2100402883d6885f16c42174b67859a391c0cc888f0f4638f25a6c4011bc92d1e17d822e94c315ac10e4a3785f60aca4e9c6991ee921ce129818b06b91f7e26d89d28f073c243c087f88b7707ec79f4449822e18e424642f7801a0a7a0dec803113502760de8b6115fa0bdc3c1809d1f2a2d5204ecb5b16aa2d3415c87df16220b9c5c985550c6611245a385bb013a2e342d78a368fbb2194439444996aa0b9c5c986330aaa0ae45ad8449000a045c5b987dd0cb23ed444747dd8dfa12845bf4449868e18cc14f87dd1d061f4444386590df62e3473e844916d91f7e3ef8b4c90eb200c1d247e18ece0e923efc11105721f7c29685291fea3ec45ad47df96b60ae40888875168e0d1c01d829f0fc21f7a43ac5bb013a2e342d785531f611f7e40883c11fe91e0e1338afc8ba3138424642f7969a3fc457e8b110ba20a6c17b83150e8a0e643a9878317262de436386a714c11e0e14d82f70732129c5b98b790c72045c0b5829d15ba1f7c41d848b09ae12fc5b3841b14ad174615d85d081fb037410080fc856f1e0c40841bd9faa2d8457e81bd057221d45c982e105be2c4415b826b16222d6c12f8b47171a16cc7d8c03b072e3954408880b0f4a21c409a85d706f20dcc532487595fa3fd47d88b731faa2bf40de82b916c221d47ed8b111fe6391c2e848759fea150c04e8b470b663ec45b98631057221d458882dd16b628de37d8659111621c472e48759f622dcc31882b91fde223c32c86fb0ba3099c5ad41bd9f622d841cb839907360abc7af82b1021e0094588853d0c5e150c29a864104b62e4c5a38a3710ea0e340de826d0ba22dfc37c8b8c90eb2e4c5b08b110dda17461368b8d0b663fbc1d3829b041221d444787b90ba2194c2b6856b0c1e1a745b38b851f9710642d14a3797262dcc5b08b1116b63f2c51b8ff584d62e327e5c74d0e8a09ac3904a3780760e5c16686fb1c8e28dc51f888f06d63f2a7f9cfef111d3f567ea855516c13f561cb83991726190415882e116223f545aa8ff182d22de27f7c80f1c813fb629e85350b513fae72a8e4d0ba53f9e767848a856f043c15b4fdf8a36122a7eac3970732190416d82b09c8f18c47234fcd851e169a04ec397073602727dec017003e3922721c03d1c8516ee1cb839b0b7602725a1c8711685228e2d988a29f2313842184b43886202e427d8e3095d70e6c148429b96863e44575829b15ba00c457e4aeb9fbe0a6c5fc844f16c10a6e5758b61089a0e5c1cd8b43073208ac29d8229003a096c5758b4700963f345c28fbd16ce2d847c88add0802113c57e80931faa2d3410683a90ac62e342a585b30536183c23d85d31fda3faa14dc20d07360a447f3847d0f160a6c7f54fed90de0a6e3b9829b0f793fae1cb8a6a95d73f345758b849fd30e641a04aeb872e0e6c5a18399045614ec114801d04b6158c2a78fbd1f222bac1df88090eee20443ca8b471fce183c2c8869d1f2d3f9e1cd829101ea03347e98afc97f300d456e42b782260e5c1cc8fb1056e19045fc4fe5969a3ec45b94787806a0efc3c3807e9fc7204c40383be9fc31f341df4aeb87f2))) (q (q (ReplayFast.packedGroup 6 0x1bec6d94fb18ada0f6a6f5c113091537760ad831098f731ec6ee83fb1bd5212e2b68fb0839707ec1bc888082eb212c3fd417182ea072c0b84f1580ca08ba1a6c2df069935560ff8f149a1b0b1465b4cc19aaa33041628d0ca09f382c189504d892600b2825c5090e3d41060c783649e7f01a41164dfb80ca410244cc67f113237ea633cf3f187131766388c6718b94126282848f0961411e33f81490e75411602e805b0625410e1628cdea0830c04117503da07a410461583f7185941061ff84051a7d40fe235806907dd40f66188d4307f6353281dc033185540e605b8f4b077140de08e82b2a06b388c42d4dd78802101c6eb40bb8246126a05bc0bb000602da20ec41d00be38f2819c423011140c644a887ca05f15a4457502d8c663992815c63302220a7a14ec11105391dee106877a905b153c41644698b7a11a2456c5531159151e3488546a04f024c81248638aa2218a811c03b1ca92d9e2a88b6682ff01940bf4dfb83fa37ea453c769114d3f9e2a983b88de3153c3784ba1858a2e827e1c56b1f853f3e01c8e549f830e547e04a61846e29827bfc3731efd3c260fd8f089d370e9c74d485b8416216a286c51f0a19243e7e78fe7121e0dac46b4fe786da0de44644fcf920e24841b988ca89c7153c2714f9181263e262d98248933f15544cf45478a8e1514708802d07c213427aec6991eb93d5e2b785710eb53d262ba8f909d4319fc17c4e89849a3faa737c18509e5239e2c7858911cd38ae03383ec9bb307940ee81c0981716f421e4c058aee0fba601c06303e92ff666282c11a1d2fee19b822a97df192415a416f83fe05ba5f2c855106d0b4e14a82d29617037c2fc846495e71d043a4871e95e31dac3614abf8a3e3d5a4dec6710d910a76319829c913b0b145a846f187f23baa020cb2103c607ac2c186f1094622740208b0b17de004409684a90382160c0088bfd0336148428f8523078610fc4de8be480832c841fe86f1008212fc29083c31545010644e86f109462d142c18b0900222afc02e8040957f059c579489d889e1bc22e8c1130ba11bc65be85830de200445808abf0b061bc458a84a716422d945a283cd113a2bc4212489d962a2c845a283a9165a2d445bb889d097e18e408b8fe697e712fc7ce489d913a2b8255fc5830de2004458086f1162a2d1470082fb16b22c842c186f1162a129c5a28e0105f611145be87510e861b2c5bb8b71157e13845f6c4ad17052fa616d82b297b7148428f8bd78c7e126a378cb4517ae148428f8bdb0c7e126c00b86f097b72df45908bdb097e2dda5edcb6516422b5c2a7803b077e20344238521154613745ed847b15852f6e290858b14152f5e5be8bd582ce2b825e8c6410cf1224e7498134907b20f44494bc985ca0d0a5d8cb83033a2d7a5d6cb5105822d7a5d2c001077d2e8608886331c563eca5a1c27b06c52d061b58134967f104c23f4b398a22070259ac41b16312cc602e89c69653126c25b4b198a42148c7f84abf8a42147c35484bf157d2bc60828eca95af0ff41fc8bc48faf204c73144498416152c7e740118022110c58a8b91002240645c48b4b08822e0c2248b65094a2ddc5be87d7095e2e5a3ebc54b0d4618c445187dd10c511265be87d7172e00e42d980930a96100c45683bf0eea201c408834510661e5481480b916a213ec22484a716ed2b562e58590928f3d2475048638df2194a416c403029e3e223ebc3a71146393474d47ad804a051237ac36704dd1bc602e8ffa89ab04740a2414f9e920efa0a6d0231ca900460a68b1509422e240088b910a96053c5b885b10de212ac5cb8b6509aa2df420188ad0df609745af46f1829a15962568b14882f105c5b544e3880e0ef210dc56b009e08dc10d414f807212ac5b24011829a2c542558b89029e00442a78b64829f00e45b24011829a2c543788811095615944038b65101a21944198b890f2a12b41d384a109f2145c5a88b9716ee2b545b8820d022e18e4224809509c6004424580b9016a036c0a781f90f022df43d686a303460b0c32b46f1895639545b2456589562e2480784ad04c21356290852316ca2e5c5bb8b7116960e9c2a780390c62395410585b5100e1ef42b58569163109967a583be829b1f5c0a684bb16822e243a18751166a1b0c351882d08120ff456d8417165105363eb8b8304ca159426a84a517121d0c3a886c3029a129437884e10dea20b61e18aaa8deb10241fe8af3082e2f52378c51f1595053628b851f15ae30145f784e1128e1bc40a644d597061f5c1328565094a2e2426a854d0d462fbc3188b89105a2cc42b586f4905b15a437ac00f0de316c42268c0289ab148428f8c0517f6138426a8abc8acf0f0c552456597122fb42b385650d462f922b3c7430ea21b0a2b2cb8917ca0f0c555840907fa2bc420b8bd0801f13841d58f7510521dfc41c87b9001e12320a6c4e10c6215341d58f7510521dfc43288390f72194c243848d0aca159c2b486f10dea0534431477b875620b408b877a84cb2d943eb8b8317122e5c13286a316f909965928264966314842918ba11daa2f5a596c03f010f01740434b258ad615a4590c5210a462c665a28ed516d5099601c854f074e148428f826517da39544038e27163212c41da8e6f176208343de85b10b6a302c1308ba4963b148428f8ff89633148428f852d0c5e) (ReplayFast.packedGroup 6 0x191c321875a89a71a443ad864709a545ce2ba822e8c7718f431d875aa2e30cbc13cc76922c904f609c813f01d104de09b813d01d1038e0718278a2df1cdc358516d8d161a242a4516b874a074c3fe87a71ed1433e2f090ce9f0308047c051698402037c3b485f91d1919f633e84d90d61459e34686c2a2cb080403b8f819f0203fa262c14b09b213127b4c1fd1ed11ea63d490e8a2c716642cf86daa2c31dac38f4f2788363c9a8afc7370c31343663f82c5191133d66868cf4a2bb1a34268515b8bf6037479a515987d642bc8abc57b0eb545567ab85a294db28cc536400f8c62003a4f4c58913d1454e1078286a2a3080488c4f259e4a0c4a5ebc4bb17ae12ca031c06307d9453e10083a294db2a141b48a6ca1db1d9487650978a82425a8a6c5f92231452e1c585f10e4d452639e87470d8d451e28987268b3b165c2ce86daa28b056c7ae8e3b0b5a413a8a1c6750e4d19ae33583870e4d45063348af0a27f166c2ca86da808301045c447b18ed21ec41cf498d86da26324f9c98f14020dcc4f950c186da27624d5c9ab218144f64da913b952613ec54550ef95922b3c27d89d0a1a72ab453f8379137d42de2c6861496cf00dc5b3417f824205fa848c5c921dd419e0fe90d29e7f1a448484e038eca42da2fec69120cd031e2fe80c6933f00d44cf4ddd8d3237722d6c57f1e7d0e0e1c185ac980b4374701446b88d6301287cc61d21f144e66b2823519d544de72683b8a26b08d46765133929e136449e5131847e44be3e487fca143428471d512d94261364505456f8ade1832895c1730f520e72894c1e509e51f5e42a880a843f1f5c403405580aa087a87bd0f7140544468888c32a24f15e41155125849a4342891c32114a51eee2da87bb10b5439e8738a90a24327e41998a069def3bdc87448758c2e1da40ff88751109447e0a180489b0716c42d98d82a23b0b6c189511b9a5230dc1198cf09b97442c61b4c5798ae372a88ccef71dfd445e03e81729def3bdc30b4fc981323f2288ac23319e5444e64c8237190d44466b5823719d9443e1108340a20f441c1a0510d8aaa35ca885ccf1046e35c2816c03520591f4e43287d2a2130bcc883c2fb05e144166778c35184208d46134cefa20a08e41198ceea20b338411b8d26a207154c2a78d70a20300d473250ff9a8e339411b8c2aa1fb30a469c823719c543ee2c68ef8a1f315bc6d6c5570b4d35ee6bd8dad046e311a87bc4db142543d6681823719b943ce66281651a4543c601d8e64a1df154c73f50ad83fe42b277cc7691df23c02045c32301151abe3b386af074943b62c48618a1d72b0c0a88a5ea1d31da41d250e789b22a2230bc7690c2d43960a082f2a1c7136c53f50e18cd61b12309c7690c26437e77b8efea1bb0ec41d78424935743741b683791355437653c836b13a9436e09484b694fb09340c1837f06c5276e369817b09f613924d7c9db06da0de44d749db93b60dac53e50b38aba2f424bcc95b12f11d5e3ab87550b7e096c85980a103e9074675081d106911abe0de86aea1b3382c4e9500b87161d243a08515201525c60a081c692bb0504843473b8cfa1cea4adc95b12ba0dcc4b848a191423c8a331c66305e1435e1b783711375435606f80dd143d256e1b6837912b5434e0ff81f712b943461be8362a19f17b42a44fb180aa3ec24b7c96f06ee0de44ac496f92c60dd44b74b298a0a2ca2866c4d91445432e08f84b09967382c81484b2995f32bc2008cb2a19316cc45650c784a602aa7e0cfc11001431680a8e0b096d42ce05290b2a1871d9c1d050c1936a29941b98a9294e30dac53850bf959a136456150bd8aee0fca85dcccb058a345285cc641056542de3b38a8ea16b039c0354dbd8926133a62bcc57080610246274c579b7a101462b4dcb9b9636ec2038c52a16716fc12d50b19eba3a7a857c57707d542ae073815700d5378629890aa94cf2a5c4db837314cd31be6f08def080231ba359d07b0d6526c61b4837506ee26c2856c1f71369428e32090a2a15714cc30650a986ea0ddc4ec50a780c60fba852d0790961428e83c84b6a09b0ed482650a182b641e4189509f8422084c48a9041120d427628284ee9aab0ccc6aa48a191423e3a53ac6d314e9426e0c785051c5d40fe2bb903ea13315bc2d3509780420fba7f7c53d0a8618326aac14b0cfa136c0ff876706f222046aa87fd107e22547f7408b829219fc0455095864e293a2f2c6610bc9424e187830d02ae08b22f2c7490e821794287871ea11b423418950918922133a847c3c3097542360f28364a117010c0a2508985420d82843c511038d421610782130619420e2b785a48feb3dfc1b981790fe9420624a864ca0ff124483ec4cf099605641f7507b876a0ec4265507984260ed43258548a0ef38ec19c50759c760d02839c2c51a1d41c61f9906f80ce0c4a836cd5107f6351a835c64b096d41a60b38cb48d67384426846af8d661cb435750678922132a832c4911c751b5e369817b0e061b5c0d147f18fe21ed2356c7ed05f1022e04586aca0c7056c18950618e821d3c361505f999235cc1628d12a0bb0a84178505b9552136c5664dd383ca0c4a262c67d098931766e98c5c9a7f101c2008d3ea0b31d5c3aa874f06260d540fa50578cfe0c8c35843c5878a415633b8560a0a719dc1e48560a0a304940fa4db38dfe)) (q (ReplayFast.packedGroup 6 0x22fc4a59009126d23b61bc91d689ef114c27b46f58c72385233dc4d912a114fe3b18f8089ef13dc33d847b09ee14fc33dc4d7125114fe4a5853f075e0ec4212847d08e601b445f8937241e19ec0fc80df01fe1e743ff8f09123914fe2c184f70a7e23b42288945110621ec44288310fb2200c48e921f0dea22fa90fc47d08ee24a449b83cf018d1bd63b48e8f229e090c37a4945928a487c30c52378ed2186290fc761241f143c4aa453f8a6e14fc90788bf08fa169a907c91d241e24dc2c1900902d645a24a2c5f90bf624dc90788ec89ef24fc27b867b8a22234a27bc3b120f61d3c1d983b5099a07b40f2874709ee48dc33d92110a1e48f4494847b243e25440fb83b1076611c41c98323128a24dc4a589550a3217e436988610ff248e291ed21109b6254279ec3791ece3cf479c4ec5828219c4762523b8ff243a291cc7e1123948de1d883b513a6240291ac1fb02f6068a919c6d30ec61c0a73bce771efd400e3b181ff200548c674983baa45f07ac3ad522d8d1e0c3270ac117068e0a7c70a8e7c9f9f389c4038fce9f53060c1ae4f758f16389c7ba49b19f5226c2915ce3f09dd489628884b091cb12b47c540238046042c4724023804623964728537075e14fc1d89225105631728ecc2a1061a0c2c3a391d8a45308dc6755227896e1c74259522591ca24a28b8c4ad08b123961d883af084a18ac4a583b1075e10942c191710512247447288ed0ed239c44428803244707fc19790e8a2e3247445f83b1075e1094315829111ca483c49b80df22e148863a38720a42b48544aa4e8d8eca037c2fc858b1d19487e4a88765129548766e591110dfe43f2909c5450a6e0ebc1da84b3242612c290dcdfd050d486601583af00360ed425984b10ce20512454c7650b1622a290bc945121a0dcc36b521591a613ec4a25213828219e2908c68d20f5483e30583b1076603c423841c383ca07740e1472981e21ca2906c2a1238d3b66347830d1db2424a7d4c379133926c64ce89b11f51482e767848ca41339dc0e55207a40e33341618cb8a40f0b041668d169dc30dfc77050c785420d0a0c5c18b218d3e3e1b68f8ea40b029c21e517ba2f6352a4f6c327063227b22dbc5b70b721d6a901c32d13c548061ef90a18d3242828ffc5ef0bc615228fec385038d47ee1738342a1831cf43264a7b8d1e3e12533c76b0d9519be3378560935b299c86089ad06f229ea860c36b21813f5e2998fd6a3f305548ef4dbd8d1a36f28fbc74f0e821b2a881d1031a92152c6a346678cba199c2a451f59aca1a946b451f38d1a1a6419f51f1836e422a7a6ce9b00723d328f7c68f062547b61718144a3d70ec41ef90650a9147a669386a31a55479e0ad83f285ef0d1c17b824aa3cb3f2470f885aa3c732640cd8cc8a3c300e404980b50f161e5471188110492149c1df4ee980763ba2449c1111125477e34684cea3bb093414350638d32418a4a3c407128e138a8edc2550dce0d928e5d1cb1da9457e030915ea1b3119c83650d78a7a14d42d150258c5616aa77ecefd01f538762eb8e1d1cf9269e86c8e4a933b26744d890d7134d3cb604a9024892f148479641898312125c278515f8aea0736140822c82030df474440fb81f6073408046b18eca1ff43ff889510f2457c35847b3872605243d951d983ca0d828ebc76302f613ec2dd4ee381be3b8c5854f018d260c4418982a506850d2e1b58f0102f20d2a1a4c73306914756027854f080e1e1a0e8c37103a13c663e48240912f085c06e85fb112e3c6407f4f4385b20d0a0b8c17103fe3d0a7a5cf4b0165474e108826ea3a3150429c85a2a21b153c88651cf8a7614cc2d251cd8a8214e42d251538422454a8e5ce3b1c1147267ae85ad1bb941461cc815320a2471e347830ea38b156c2b984150b51470e233841ca38300dc0cc80b8a37f0e5c1cc82d9055d46f68678720a37716cc2eb51b98416024c3b951b7963a12c27d1cf4d07791fa613484588fc712fc7d1431b8aea18ac73942d18c6212320e8c31b052a1b5432881d10fc60b420e8c7e90fde07428dac5ad01e241b28d9c68d099546c631586caa35f19b432f8548a34f15cc1f5418d831a469a8d6c48f09e1430e3818f1d218546ae4df8133148146a60c786e906c1400e80183a0a34f06240164a1f8512287a24cd1a50932152421c84ee89331264348907ca13b10e484e4899864622628d2c6e10dca15228cbc555232d468e2b886910a91468614485aca33b147428c919ca32346448ca44338a3a146404c85b508650f7628e85190a362af41ee8ab4a30b463c8c29192a33f1dbc8b3519d902e204c4138807085a000c1df518d8a3a14648c6519b89422c1a8cccecf077d465e1df8ecf232b18c428c851b090d2f9628c851b0c62464c5f28486a327146437c84fca32320cc420518f8a3a14642d8842a9f73147428d8fb8a31b025421644ff833646245f284fea317066c27f51898a32146c0898488a30f10b48c2ce2710a5460e02883d4a29714548a551818b6210c203fc03100fd1eee10587baa2ff0e64347875a9133136c44c48a983fa01dc454506d80d246021c4c3890e4d16562cd85950a9134fe8bf8d3f20d9259603c896492d701dc4b551818afe0fba8bfcc3518560fe4616517d8d2a13428bdccbf058a342a8bcc53b0a6616a27a9cf531e4545de03b8990a2eb) (ReplayFast.packedGroup 6 0x42c882494b8426083c00c80210102441429c922d22a524fe1338072927b083c1088915a1ea308a487c1ff2255241e14d8b85046a2d5247ec1e9245d23ce109820f23dd1b5e29a86d691e317ec91b48d980720eea46bc6dd2095111e344844691970cdc90648c9823a46fa074c01b04e218d407448c58726411a45bcb2909751b5e29e90a28b9f13ec36b44478a7a41fa0d2c5530b9d01ce0d28447019201cc108893e888f111c4a881a4888f18d41388290834b24640d28213042201cc75d907a834b069447f8635041e238410b8ce2834b24644688213041e418c49e851b03f608440398ebb121605e431a85f104de02b406688bd01ba0694400914f073a1d9c18a922d129d06960398635072a084c10787af03b206940a384468ef3241c0bc88ca8b7717ec88c4447862613e4798424b89f63d9a07cc6cf0da61b5484f407391c2254c03980cd088e03e4487824b120e0dc44ae88f284970ddc1b688c481f301cc29c854101f203f623e8fcc81f3083c08590fc813307fc48c4073888e18d41388211052225442f4826f015a01cc46588d701fa2322039c9531232111c31a82710522254447082110bd209bc056890f0b76475c0398ea10b6a02647db8e1f049501ce78487f90fde20043cf87af23ae22dc1d58635040e05e47bf8f23034202647db88bd0222209c06e80f900e601c43bc48d5821209ba2ddc4470b7624644a9836d121523164ae88f08c2706142858f8a8b7724644a985bb088e184c06a80ad0c6a232406680fd81fa22ca309c5bb0ec623143ff88790c6a084413785c90c2617a479588d48c2708441378763118a1fec433861311c213e4109820f1bfe071c46c830b06261a3c46ec1410685236631a820f11fe085c2218d7c918b07fc1d146138ec616ec22386350422231438285c904de02b448588d10192184a462c6d5121516ee22385bb02f2242a2ddc9530b76200446245bb92a616ec3f787f9118b3c2448c45bb888e064c4878953123216ec48548bf929634222ddcf090ff6219c7bf8f230c6a1b543b187af042223842dd87010b9209bc05680cd0c2703f445e45bb8b76064c01480190c9e1be430988f51296051465e46138c9e07ec31a821304220bc4176812d034202b413785e923a6252410b82750c2623fc2c58337129d16ee78487fb10ce1d8c0bc82111f1e402c2dd4447888e254a22bc5b51c39111e109821106ba060c4688635042608441ae818311ba23146e988d9042e0d1410788fd23fa09bc45f844719ba339c6438e7d0faa115c3c98ce5007218d4138820f042217a414880f51fa602d404a8d76917f08441bc88bf122a13ec31a821306ba060c4628dd311b2085c1078ceca3fb09ac790c20f19e123f645f8379122a13ec10885c904de083c2298cec91b323e41bc88c6918b23641bc88c491bb18d447e91d3042e237247ec21304220d740c1835f0d9e374c45f88f911fa3c8446348dd842608441ae818306be1b3c45f88d911ba2314790c1fb09f6475c8058f20a3a7083c6714dd38426083c108835f06ba1d1c6e9500b8b9202b41374ea1842233e24e9c58d186923ae41880c68c6b24641c78ea111d6274c49a851d051222f406f8201051625243b48eff10021fe43ff879f106221e431a88e09d4323ac1b38ea1121624641b6836b12a6402c4685165846633aa8a9c5410c5616928a6c50f228544ce109820f20c6444c19b9132a227084c1079063245a44ca870c5830c3118de1e184588c6b03fc109820f042217e45858f7b08c618641d485830a96161411b90f519be1eec31a863710c10e2633a8388a017083c10885152016035490d50dd81be3e0283dc8d106d6242a803c58d03fe0cbc3f54ec5840243a2473c8e70b1a255a761c67106710cc6198858b0fd53a86109821106ba0d7c0f3874922a538568898c0e84f3037c13c4da783da0a1a56ac201229928fe197916493a703c4305915292ab14440a0908e92a303542f491d292970b1469e4945842608441bf8fa8927f17c4137434983fa01dc0b642f986920be249bc133197922fe0c788be9263181414349298ece3e023e2c6330f8a195a41ec01b0cd21d1c8b18af08cfb17e43f544c58cfa20f4262491d955a26fc27d8aa4921b08242b58ad50f792406345858091ef09741b2459580361b8c373859491d323a4461807b1261234e1b98a3e83f307ec0fc8974917f084c10886e906c922de0fd81f9116d2266312826e8fe707fc1ce47eb8ed2401a3d4c1ff0f5205ba3f2c555077d1e0e2008d9e8b431dbc2d0467b98860fe4625454587f6101c6d3453788e211fa27bc76b21c10ed61c7817b0f050ece347831087631b7c1c08ec2875f1d1c39143838eca162444c432383fe43a2169c32b066a293a015c3330395008e06a91fc8037008c1d883b50cf6133427b907b0e7e051c3a3921113a600ac1d7801b12a2240419184b10966193c0968e010766255433a814511ee0e0c48682951d421fac3f282d306ce1c941358dfe876713dc1da83af0cf60ec4266907b2422254425889d309663804096864f07661d1c27781e50a8a14dc376875f2426485433c88d305d207dc1b092168d5b1ab43f9467b927e13dc45f92190cf522fe33d891d09ee0ebc1da84b109663b14334812d11ee25540a584d703fe3ce419389290ffa1e9c0b6806d21ba11f423d84730b06)))) (q (q (ReplayFast.packedGroup 6 0x2dc480c8b4a923f18cc48f493b8d3a4092436c6590a5a397225ccb891652113c25c8b1512762c945cb8953163a2d941d3825f04d62d2c4368b90963b18bc3188b1d16ed254e37e826716bd12e65b28b9709f204b425c8953201e20445a887a510b2099c5d84b2989f21d2c3a181e303d621fc5cb8b010022066c09681c1089a1c7c5c886f913a921fe27c8b9716ca2c04008812d10fe12e44cbd00f16a1255e2c4858d132d254e2a7902292a30c4c1a0494f8ada396a4a5c291129309741434945846e2b824a0cb7109c22dda49fcb15113b22745cb493da36e12ea489c91314a124ee2a68b96927318c43198bc1201e2ea2499c50f0cd23b1a335c0d5038d17ae2f8866a8bbf177c2f58778925b0054742492b807a3d12491c5ad1eb90bde31985510df616cc32c88871c463a0c17b4921823a47c248fc5550df21df41e046918d22055426649198ab21afc5e84913934613ec525490b8f7e1ddc53082f51215092e0bd824a922313ec467490b9f4a164a470c01911c124262fd87ea920b07c40f9806a91eb142c0c288f49207019c60148ff8b3e166410348fb831e1ba41be908891f3125425840cb8406032c28888b1038123d61018eb091e70ad46fc48ef842a3acc2ba804091d303bc01648e783a605ca468c50f0e4d233e0bd8ebd02ea072a348c4cb1eba1a4415948cd85163f42463c5410aea15cc035802c9187269c8368ddc8ccf0e2c0e340218aea083c01045778aee455a00dc01b0ccd230600d91fe917b006c86748bb803646ba24cc01b093122e600d91bc916b006c8d248b38036468a0c6c01b031904f600d813c9163006c79d488b8036458a3edc01b227d1de600d916c826f006c09b473b80363c4a2cec01b0b391b6e00d8f8c8bff006c7c140d1803603422a4c01b1bc513a600d8f46817b006c05e4395803617fa19dc01b1d150c7600d86da85f3006c707427580363842016c01b0059081e00d854882df14447b140f98ffa1fe43f687ef05f102667fa8a4e810b343464e40578c8e13a424d4021803638dc2e191ae803301cc010809905ea006417283388033026417a80210682026417a802100e600641c2833880330084042805700e600a4107801923da32d2070c8a30fba218a02bc085041e0c74679869d010a084c1078cdf01320524010831500e6099c13480850c6a081c1078211022218cc66e8c8719e2024c01b85510cae221c447888b1066203c4388e9b11463394676849d19d633a40b383ad1f3a08ec3b984bf0f96038402b40998132008404280f902de09d218ec20f19e6084c107904282df24640398021067223cc0a3820f0426418c18a8267010a0d9c31a81ff073a1ff43fc87a70fb2038c0b78933063a04b40b6834900fa22ec23c8922863b01cc1b381ff073a1fe43f7831d0266233c4a2838b1bb2141c484894109f20cec49d416f810a008419c88f302de0c74099807306ce008418a81ff073a1fe43f7826700e60d9c468894507163764283890b12a613e44a1833b8daa39ac801431d841e32d20b7c635010a01cc1b38021062a07fc1ce87f90fb2038c3fe87a7067223cc0a3812d02de0d2426b8935117a11e449242758132008404288f501f31a7403982690426083c15c82e305ca3c8407c8cde8133008418a8099123e0c743fe87c9010a083c11d827519d50c760398367200a0e744ab8201051e230213ac021062a021431a82710ffa1fe43e487d9047a038c2048939125a11e410cc47b052103e665a8cf3022218cc2a887da813301cc0108315010a0d9c107809911f20cec3b3839f05ca1ff43e4823d047633cc3519228813302141078099226633aa04cc3430043083c04c8b29013202141078ce1066a008410780191182020403b8c208133084c107922d01f2026419788f881f302141078ce1063a246204cc085041e3382042c09908f6021204cc09901f218d410b8219062a0d0489988b1123103e631a8099042e14e42a080f90b4a086610c88fe81f318d41388d770521021604288ef013218d410b827100e6083c1c282910216441407c88f912220cdc1ca40f98c6a24f413a820f220a085c07c83370c6a24f413a807306ce0e54495892d119a162c77c439591ce09ce03e8c3481f301cc1b388fb118e43ec481408591de026431a821700e6083c0429105127a09d41398387070a0df414783150c6a0e54109820f116a418c19b88b31226248448f877901f2146c0a590670ebe1cea459c07306ce18d40ff839d10021e7c45988c311d22142459c763147e22ec45c88b31aaa230245ac8f9120a22d43b18a3e91df14e42a0882a8433084c1078337245902160108019051e021204cc919043223bc18a807306ce02641ce88010f3e18d445e807710a123be147894900e60d9c10c831501320e743ff88790c6a23c42c6847d124922c603983671292253c80282978b161ac210cc635042e252c4778219064a23e210cc94b0c6a085c4a888b5116223bc0398269127e08641098021040e083c10880191afa33bc88280851ba6231c6948cf71a0e322c04980af0786346c1e08775100e0a5c3b94dd38c6a22d406e8073071623e429f89049afb18d41388f9892a3252c31a821711f223bc192820f12a201cc1b388f9051e240c3b4839f0ffe21e431a85fb21c135de10789509297084c107922d12962ca614791cd12a3) (q (ReplayFast.packedGroup 6 0x2eb40d2826d16b1105e1ff875484db087c0968293041a021c5c1826d171224fc24f804116fa2ddc31c893d17aa2dac0438b83093e2ddc1d68b250a42148c20b8ff116ca0fd401d854f077e201c3de89530cf124f61fe875484db04b4149826c843f2d7c10f8b1484db241449f421f810e2e0c256821f172e06ec25082b916ee2df41338b0109562d942aa803910fe23dc1368b6a90ff004c7ac46a5810e12ac5c1426d87ee46645f941a586561a94136808717062e5c0d28b2109422ddc18a87430a421d445be86c7097e1a9c50646a58aca05a45be4565810e15945c141a5834a2df40b48b1484db2e5c1658b14834b0c543a881a50e861b1c18a875103e208541888e04834b2fb4043c6a516ca0f0c13680870e8614843a886cb03491a96352803b04da2e242a78b7d080625041dc46a584da2e242a78e55076e24f402086a510fd24f60438b5904da2e242a78e5510121ddc49e4941810e2d64404877704da2e240088b010d4a24f67e18b7c8d4b021c5ac880d10ca09b45c48041172e1a94452886308aa2e4247bc5210a4624f2136cb7d04da23dc211816b15c124f62b983f291ef021c5ac4893821640ca136c08704da2d623aac4bf0ba23f147ce426d913a09b45be8755112523be44e8b6a8eab021c3a881f106221d0c2908e9f0d8e19c425787550633290418c8a5691272df40b4816b1dbe2b6a415c44f0965201614780888eb3188c2d5475596d60fdc5b2426d8aea09b441545dd86560c9c4fc426d8ab209b22d7c03f028912e647b838c84db13e429a855b1279069674f8b7c81fb15d42d34087834a2d9407e8b7d0bba2c541e583c3010e2f520d2c1a50b5e03f410a84f9076e12ec49e862f172e2c845be855507ee0ee440688650cb21bf45af82e304d906962d780fd042a13e43ac874b0e8623bc02085590d7e16a41fa83c309722d942538bdb034a2c5408782e517621e922d7c0fd042a1d643a587430b5e1d5432788ef0082386435f8b65078616a23aac5af09f22d942ee84b50902253a2eecb7d01fa085459083c3094a2cb45bb8ae1097e0ffc4a045af85720edc25c81a5172e09b48078b5105862d7a136c0fd042a0edc27c81a5127a2c845be83f7172e15541dc880d10ca18bc2d785dd171221fc351886304da2e422eec0fd042a0edc27c893d0a6a2c845be83f7172e15541dc880d10ca18bc3aa8ecc8b5f03f410a83b709f2069449e8b2116fa0fdc5cb8555077220243bb880d10ca18bc30785af171217743aac69d10c619e61348b908bbb11ec7f645af964a2dca0d2c3b7097203f410a820f0eb21d2c3a188ef0082129c31f85590d7e2c545908b7d040e19e476683f7100a16bc2ee86ed0c1e202c5c88871034912e607e821509f21d643a58743096223bc02085590d7e16a423d8ecc83c7066c7744105a03a10f207ecb45020a251458c8b6b01fa13e40f181eb16fa1d545b283f711262e242a783b9100e204c2e88b77094e265c33490130971265e58c8b6b07ee153c1dc8807102636147314755820a251458c8b6b01fa128c5bb843f0eaa2dc24a0c5210a3e2a8421f8940928b03f45708b7d128a2d94257895182ce2c524a2cb7d15c22d1408280fd0a4225144a3cb890d7e3a7a4a2cb25128a40044a3494b8d7e409244ec5210a46469a449c0fd0d7e041481247558a42147c25f84e1157907ce56b85210a462f145dd84091fe22ba2082c1f30209087e0088996820b03f43aa869d043e2e245928b4507860fd45b28b7d0a9e0ee4403880910261ddc2c9894511262c5400884a7007e2c045bb81050ba2020402f8b6a91270f0c27c812d112612cc8078bac91270f0c1fa889d201e13e45b28b511762153c1dc803b11251d5607e81f10ea20d0c16d895083e711ec23e875503e6252a560c2870521241635f8bc8913b0f0c1fa84f9162a2d945bb8bb102261e9601d92310269087e1e183f501fa13e4290851f043e2f5c0878b1516ca00ec40288110f4a227415c82e5176204d244ec75103e213e41e1821f0966403c18980fd0d7e0cf210fc89d04d6087a44ec0fd094e0f0c1fa8b4517222d945bb8b7d0aa60ee440388131077174441d8b6a8ba312fc731421f81fa129c1e183f5083217445a28b9116d62d945808b7716fa3a6c25f821e8ba303f417386bf0ab2188c739853d0be219e225cc51f123903f644e8ac1097217442ab84f9127a14f407e489d963a2b0444e83cd097217442ab84f90a4623845949033120a09ac221847f096224f41fa900f023e14f431785a50d3a07cc0f5826104d202ac016802f172e2d945a88b5f05863992594c5d10c4612e258ece59158311342e8494f8a3e148449f8ff316ed22765b5883b09710b468c0800d05a117462e887430e9613e438f84b90a42147c5cb8b4517222c542a88b1d04121be44a9894f16e222741d587b9101e20ec5b58b2916ca12945bb894116fa12fc5604b2987720fdc5be483b8a42148c2b9883a929f2e5c5c886f9163a15444a78b6b083240324a7c9530412253a4cbc2671601174625c812d172e2d145c8855104121be44a988a50ba22dc44cb8b6b129f0ea44a7499789f2423c80645d1972e22941048b91113a1742452c6310c66265c5bb489d8a42148c2b1856d16d620ee20c83ea8ba30eac4a98b970aa21ee43de883b110e17444528b77201e22724a9c5b10b66) (ReplayFast.packedGroup 6 0x702095c1e703da04aa550d0150562054c2d14a5b8ed60c7438f4a498bf23be251bc8b5124128360f2917c932f09542e34953916a13ba4a8c53b04b5168e1d983110ae2168a4a7c6bf0b520d0c1a085712239253613a84cc928f211c26e49458d1a41f221ece2f0879250626b89cf15120de4563493f869e0d54137493d8a2e0aca3a2c7450ea61b1a276c4ed124124e626b8ac69257187c84c49218b8210f242fc933067517fe89883a486b70d6c12d4595872e1654146452f9c1613d47f942d18aa216c41d584e10c62217c297882710720b4205fc5ff005a126c05f8903831a10ec05548f7991634940cd8cba91df0a3c2d548cf830e00b2462cc5307f636fa45fc0eb01ca11fa450c8bf19791ed6247909c8e0b123c2828f86853f03a4143429d80ca01840fa41958252192c51b40538aaa00e431983a902223904162875b100e20340fb8e65032a3a0c432829d053e19640a486d50ebe1c1445088672372014c3da48a58a9a384a42ccf7d02a6126a424c5551dd51fc6162829c8eb7216474987e48eab02940fa475181be17e479a474383ea22c41e846a18836134234fc69f0d4205ac352c16719751a86613816918351a7e8798c30802300444814679802224aa010c011004115de00885768b6f00442db465780224142269c01109a519260088bee8c7700448aa4601802245d22b2c0110c75148e00891588a4300448bf451f80223d5a28bc0110c9113a60088f368247004409144c5802213a2261c0111d5512fe0088eb289070044743433b80220cea22fc0111c6d11760088e6887a30044719434d802238b2146c0110eb507d600881f4817700448ba80ba83e71de436341f18022069c71941eb8022240c1f740878a9e0efa020c641069900460088b7c8057120c34084c2802307cc44980871706114c0f8802b097e021c5c18041162a00442508b08808307ac0f883f7005612fc1468b8900822e5c3518678851b021c5c1849f16ed07c60f98b3516d500ae0f8802b16e2021c2208b8283e314842918ab28057021c5c1845f08ba0a34262850f0a22021c0f885210a2e1d4428f8ac5157a2b1c4e786d30ebe05ec0fb88c514b60f44187831515120e3c015837921861fe434f886087a307dc290851f157a05ec043851705260a8453983910fea3dfc0ae87f0851b01042908a4903e61d0c3a8867111261b0a0f5c565178a07ac0f983f51dbd07ae3a181eb0ea214841e88e9f0d8607cc3638601066e3b445cd8fbd0112148c7f88bbb0a3e2a8c52b8a03097e085c5e08a1b09360a34214c53d0a6a169a1e8c1eb03e601b43a185210ea2148c1e88ab309b22ae436386c30b420c542c18ab714122a1c3b481ff074a3c643fe43d183d62f3c49c81f30082021c5c187430ea2147c211841b17121b0c5dd854d0d4625341e88acb085211045df43d18752195c443888f0f7a21241e884dc83d707ac5b241f395c22df40b581f28cf3229487841f396fa2b845ac81f30eaa19e42628167162a0b9c5cb44c58082148404c41f396b21d5433c80410a4202645ac895105b204b445281f30082021c5c184ab0d4a2d445b28035133e399440386a30d4220cc5f984c51f39227613d826e907714d42d246a5810e2e0c5bb84a1162919e634e86790d7e07cc0208b97114a20ec58a91010d4a2d9241dc8a503e60104878841f16c919e63a187510cf21b0a3aac1f30e861d443aa8fff0d8619c4300475591de07cc0438b830a22143c04385210a3e2a8c55289bf155a12fc4678a7e8c03010452041f3810e2e0c1ff844b03e5122e00691c084db3b34189421f82221e920dccecd08f618020d2cf0d05163b32020c04116fa1d545ea8b14808301040dc821f0572021c5c1812d037621fc5a88b6b124220ea020cb7d04da01040438b83172e22945bb84bf113a2d940d288191072122c08984ab162906965be875515c20ffc1368b77043e2d440d282b90ba23fdc5a2489d96fa1d5457083ff04da2ddc25f821f16a201045cb88a50372069415c80871706267c4038813106617443f18deb168a2e2458a8b47037621fa0f9c3f503e62e2444e8aed080a2eea41dcb0111ee00423aac26d00821d540dc821f0572021c5c181bb007e13545a84755896e1596043844b170501060dc81a50572021c5c1849f0e3a15943aa81eb107624645c4804116ee2df45b2803b0a9e0efc40388130ba22dac59a8bd49077087c5a84755810e2e0c25483f5034a14845be894703e70fd420181f283d7021c2548b82837306e43aa81eb171201041368087170614842918b770aca2df42548b650076100c2a783bf100e204c2e8901f16d51d565708b7d037219e60438b83095a25420f5c1b9034a087c15c808717062d44287891883732e5c5af821f0572021c5c182cd16a22c5408e81eb00222c040dc908a83d71d545b282cd162a087c5a881a516fa20ec40388130cf22d142ba82fb1d6a07aa41dc555043e2d4415c80871706148c4cf8ae1007e107426a8b6b03720fdc580874b80720efa33ccb7d0cf21d545b2852303d610745b583f70ba107ae57086790eaa2d941668b15043e2d440d282b90e9607ac5be899f100e204c41d8b4505f63ab45a18f5e90772b84202883a8eab0b343528b148cf32ddc136c0871706120424f84a1129d06960d28b58843f087c16182c10aca2e5a10fc293043e))) (q (q (ReplayFast.packedGroup 6 0x335c656819d190126e64d789b899af067c0cc8cd6917b32346848cbd1a5a3e9469b4663841e09a4331877119b62302331c663117906d60f28dbc835b06d40d681f49fdb17c48a64feb8d92128c8d94fc58ce212ea7e1c67112a90ab61568ab897b71d3c5ed49f7824227da7dec20f06021d0a7a9c68f0d85141e0c2850699eb33d46824ebd949629444d18a3502f63d4c75e45cf93ce284450a8993141e1d840fb85ce952b3e6445d49fd952a27f2283c50717590cb619689e493db0cac4f64fa58336087a521c22312011c8609281210e420ac24f4ca4f13d227942c58a4293d3163c4f445bd8b7a170424191ce9dc3088c4604ebb9fde15925a5c5bd1695302e4908c0b0a4128e61018ee08bbb3aec2ee832f147127fe16989ff066642524ffd20313fd3e8e3858f8c972314845c84f9d823a436a1a4c7a706913e662e185bf168d3d7e29083389e773adc28885ae964b3efc5a345cf8266173a30dc6bd1e75134e30d84d28bdb17b45924a958b1e3d7c54a49fd9ebe27f27c7caaf10ea2a0a391c76b0e4537ae29d85330b4d345683588b6971700e46f540539a922e2c6a98d15171e35d464d805319953e363a3873d0d8520ee29e883a9cd70db44fa405780ae120a4ebc2d90975265647080811cd6081a47cc50511f223024abc95713ae163c4ca4f838a8e3b044604f7f88a2423a6dfcdbf22413d7e2c6858913fd375e3a38dd69eb33a4425f4f578d261cea5b9d12d0bfa15245b94eb7802e3ada7a5c76321b93d1e6858cbf058234b27a2cecb1dd9387e42d8e1f1f6d3cee35b85b711753ce631987ba9ddb24b401f80810e763d0c8224dbd83ba06fa2cac76f0b290bde16182f6876b07ec1da4bd583de2f523adc03b0eb527363b48eec8f6b00e44e646d78a861b5a153c6e3054d1b9637287b497d319045f4491985b624620aac1551b7912fe10a84be921b152c4864f37806a3e8a1dac51907693cae0858e729e4748047ae47bb87561eea26cc69922890ab626c8ab2830f061c1564f219fd63fca71bc5531c4a38da1cac8e107293c767d784b69e2712dc25d8507093527564ea8eb39d660ddc1bc89a29a230b0c6884ef9865628ea775cedb14760cac4fd4edb864e0cbc4f34ed1861e421417c4335866a3b42657ccaf041e0c2a19ac32f066a2a42768c9fb0666284a75dc5dd13c93ace51d837b136927564ea8a9306ea294239dd0850e753ac61c08e0b244d367e1ff8d9e855b01cc15683629caf44b435984cf07c241324fbc12503e90a9e153835e93e72db443b8e56931b26344f9837906d627da4c6c999131a263a755caad137e29fc9048eaa97fb2ff469a48818ec640444404eab937e3c8c5354ea389ae2a22518c4d7139d0ab612a82ad06c1234e4698a3098c709d42674395872a318a750c4b302462f5a02bc057097526864d08a3906f22912749c2931efd3a2e1ca828c892f125c1464e878fb6120a21ec43d040d3a161a882d70c91031e1e680c69cfb1d243924e73986248a46b24e6b80ba2402734c7d901c5398e614823319c5397668c8d39047230a272dcd1919c608d469c48b38e8e22ca72cc29b16aa08cc56e4e37a26e174a719ce81188138be34985809c5b085411584bf853612fa70ece2b1c390fc62d6857320de0fc270ec5ad1efa0faa491c92320c51c063b187011e3a3ce270cd1670946477a709c1e501560be2708c0391e962362707c363030e24f41af414f8a9e053c2c84e0593f60c7c4f74217842e038a269c4d322fa081a6f5c03b18fd2dce2fe82070d2a2dca390c39703e9006e039801b0e41378e3349160869b0d3409184b69baf0c4486383129b1b0be41a04d8185be2f425d0cd811b1a2e846684dd387c200b26dfc335065e2a0a6c2c76f0d861d4c3b786c3233e1d1c2914d7da3923a7a6bbd06d07d638ac7be4d55a0c641b47ae4d0d9d3e42c4836906299df359411c8c3080af015c25b4cdd80d622c266dc5650a2e0bc266ad0e3152132be349830e98f716e43754c6d8d260c4a631c5c7040d314e37386e311fd30868668a28983f27d436a8a14963315d414e8b18982f15548488d7496d71564385863a86cb0d943718b6a982b159430084b698071d3c3a086c696fb15cc8be445d872e0a3422e8b7c9167171c4594bef827600b25edc74717b52fb63bc86c297b7171c3494bd5824224f25e7c6e920812f162c082069783061c0fa812106c92efe2b28f6a977700441f84bb1853a08a25d6c20303811c5e3868716975334ac68382c519752e6e188831305ae0d0a5cbc76b0a412e4625f822e97130c0c146469183921a425c1c5b916fb1b8c1034497892e1a541034b77998a41cc6b44b7387be16025b8ccaf182d2dae373820696cb0e6c2bb8e7a82cb059460f816918e51c5e38b828c96bf143c22c4b59a0da3172349c6970d26081a5a8c2710c6a182430288bb20c12d2e2e0828c968f1adc35e828c968b30c46b284071a852d0e20483fd18292cd66a586a31a8d2cb628b8e06964305ac59041359db604d2594cc7b1bae318c1fc8c6c964b1de4362416582d6059466d4b2182ca335258ec76b0e412c6611788b105f207d258ac7470e7a1b120d9c225005906ae0d981ab03e92c268838342855b0ab41034b018ef20cea576c70f0ac92ba669c840718512b861658d3c95b704740164ad79d463f4a562c2030306) (ReplayFast.packedGroup 6 0xeec63f821f19110eee1dd88110f2a368c0cc848b0f49368e65b9027198d362e7d380b919ff02546c54c99812a33fa640cc8117160eec40887951932330c63f8f2d198d367e1bd836f14f134466888d6e858735a41618d0e9aff1d1c3a78753092d1c8639082b29a0b290c7048728993306640ce8c96988f303c11c8c988ba734142e94755847235aa050c0a10ea9268681b8bce8f070474324467b8c8248b22a2c7830a8a19ea3c2c785188e26846d045018df214026becdb31b6e1bf46d84d7b86ae30525b9c68b16e516563b788e10b2a1922620c1ed223e384a4d0c3fb1b4905ce0b989a08f07368c3c18c409abf00e47ed4d5b80f24372682ce4d077d340e0f68e1299cb077c09e81c0999f04e40d38011005931ce01a8c2698bb3a8c53f423398e608cc315828b0b5a333c6818ce518ba36fa681cd2319cb18ac119828b199e198c6398e9e999f1dbc8fb8e9d0a4238b2639c2330c5610944f6c28b0b5919863308673040d08ce63982330ede18ac8fb8e9d0a4227b43644c73846618ac69191050ede18ac365868d08f628da119c62b051631cc23d8233111a36fc87b8c5d08ea2a52119c2331afa2232639c62b08f6441487b8d2298b748b41904c439a160afc6a54a3185da3f6417947858f0a367c62048c5918a36ea4f6c6710641278651889be86430c844f689e088bb23841cb845d0e8e0e5428b835e9877007c0c84c158b861baa54ad06d15292fbe4fb82b2979319d44ff4bc58812316a5cbc4af22e12dce3a3868907292d362b98bba964b147c10345a18b42348a54cc69306212a566ee83eb1c5615ec18842339af608cc54a8c3a9487182c5214233846a08cc6384a95847208cc6bf4a7199de348a534cdf1169a31ca528cc3108023532521c0f1050d1a5e6ee81ed1cf61a5c1884a379406135c505425984b236f234dc28d0aee1a6a0c8c01d03220a7251ac693061928b68498eac940f15642d249b991fe16fc2e1845e935f3d74486499583ce0a1a1aac3550321251e03b81fd1d19196e40686a3128d195632d85290ca90cae0a18bee86430cac19783211459255676d8ef8921f0a74786490d9c123c548ae48b789f6260a196c57d1e0d0b4e169832c8afb38ec70484cb099a15f478a4785880a0fdc6214663a39208a42d6822b02b245f2196c32d140d16be2b985a68b43459461844c593ee0ad2122c98d135a26bc2c58244889343a41d28e0315990e4e51a836d14a109f6629835e848b26e45348373153105ce7fa8a8506f626ca029c05307320ce41a0867100a60e641a0810b0ea60e6c04485a10521014e0b9834300a619dc33282db179247ec1a0810b0112106c470889308f60a44780827d0a92178c46086631c5d014e0b9810b0112014c23d8bc480a705cc1a083430216022421084bb09f212dc15c841b1eba0bd41fa8eb711c2224c036847b1e8a255445b8d150a1e114c220829122064154856862f0a86190c17890450ee209c41b3825d01023054017824507260ee402988071c6e3a0c713844916e63ed42c58e8d1ab63f2468144499ad2343c3f88cc48727440c6724245a20633941dc8e65100e341481a8d5e82e7042c044841b125a2384449847b08e60a445a881730ce2197c334866d164a0ce47f88a43007a186c45d8a95146e1b9c13786370a220e320b9c8930216022423d829116a2106c2108eb7062a3e340b9833905ea1a3c7ae8b97048a3b242d78f3b208a29f466784b0848b09c420d842107ea224c84784b71efe22dc68a85050a22114c24091030c5e0e4c12e838d068a268c5bb8cc122f6417c1d485690772201c7118245089233d21c9d08f0a22141427c889104de22841218ebc82e7224c08580891f1a11ec1488b510836108475b892d11c20c5419b8fc3040a05cc01f82d905c63ffc262889104c209440c8866f0ef242044ca4173821602247e188931f1a11ec1488b5104e211cc34e841b08420fd475b88e100da423c25b8f7f09f2114c22091030cde243425e868d0bfa13440a381e503da44947d782f106ce097453882070ac605cc1c983b9128e20321c9ccfb1a82342c79c8d4a82e742b44878a53150e25d453289b5072605cc28e80df0f09243688182b904e222dc68a853d0c5e0bc475a836704ba0a1c074802f00a6389467283a7077239944568807101235cc6798777121933966a38cfb1a8233942b587ba978b0d0c1a0810b0112108444982911dda3e94130856084fb09bc13e827b17893ffe0858eb7112600fc1738ecb01d241841434a819506162c5404f779eee284a7fac37706ea2712536cbcf04ba46a2522c9bf154a2444556437194ca0dc45494a33946629b452249af931a26b42c589ae8cc7088c3314ff18102017475b80e90d7e23842a48b47050e170c4ca4c1585063b2c60a4fef86fa41727f6d0d51f013c0659882911d6e24b4470803d04be0be40748f010a920a1a776c291068223847658eed1f4a09443494bc58a920a1c128869317893ece1c38fec9f4b3adc49688e1007e3b2c16c82f901d23c927a2c269052223842f785e30d263d141789109054a15242c088c09b7b03a4498434d869a22da66dc911141d2e86361860111fd29c629d8eb51261292e1bc8a70848b2e841228c9a9347268c5258a3b1222294266bc2fd069e07d23e9cfb30fa63e42656c2d90dad228690388a09903)) (q (ReplayFast.packedGroup 6 0x423c0df84b1028a37f46ff89b11f0602642978df89533340c54c4693854a1a4c1888b838a92369a56bc1e503da2b5a5bfc3c300e92d960498fa7187a09225acc0d512b91eb600a87ac962304fc09c802c95c3334c6cc819b19412b560698048943b340c1874a0d8bf221d2092c2b3056204947544a059bfa37fc66e81c492f325e45028ae11979281616482c7199925e668c8d2b059a32ea4b9c73f1afd258e5c1836292b70f7c265436b92f2256c4b9836b12c5277673d8ed5050d0d263b483a5147e1ff40e9834893af113403a49b1830202aa0cace090e5206520c6c95309e2089c0c648db9f3a345200cc01911b50d3e1a7838c933b06c40d484c292e32dfc0cd8b1092330bfc1a8828c91d30e5c15748d98c86087a469c2a11bae0d7a453d0631c39216625881bf09351e960d78cce8ef714446ff463b8e0e1c3c31d41bfa19612ea09bc137037d1d2e0ad85b71c751d0e21284b10dc63b52380c5f912fd1b8e26485b68dc314f47f988588ccf00d401d8c1a8c8f0304067802c8c87010c84584d502360d7230dc0510ef5173e28986668b6f3b0424888c0837f079c0ef81be8b6b3a647b5435985fa0bfc1ac88fd03e915de69c8d350d4634f21ddc4a10091087e2bb864280eb01d41fa8053043e16bc81e421f84d609a413080530be2087c03a84510776257462b86711f8a3e344d582d906bd0eee19c826b04d2014c10f807507ea16d4144810d0be20eec22880730bde178c62b83990b6e197c30d89d50f4a1d0a2dbc0730ef212c44ea816f1bfe413a1ddc3f50776155c07e43bb8b5a34fa0cac5ad0452449c030847080eb01d410f85f100a609a4130826b0b92065435f85570b5e10a407e8451088616d425884bb0512043408f85b712ba434c69b8d35123a41241dd45b78c8e0ce407a80731eba42ac05f8c8d1a5a00bc2e788d8832b01d410f85f100a609a4039826b0b92114422185b5051211dc08681950ce20cdc4ae86e1088e41247c988c10b6e2ec42bf8a0c8dc3434c69a83bb877631720cac28904d201cc10f85ef0bc61de42f8805304c209ac2e483150c8e06544ee464794663d8c0b94195842a0a6c07a80730b92065432786bd0c36131c367833905f61d0c5208173155a1c0453f43bb9552286c45389be832b3e34258819506be28cc6468d2d0072323469683bb0b9f20443ca80b51fa633fa2dac44304d201cc130847f0522368c521872904463c1c83288c080eb087c34e85f100a609a4039826104d6172418a85cf0ce21b842cc8fc308a2110c23e8473118223e425d862f054e32b409689ab1a6e01d450a8647132501d615c8c291a7a01dc03a8e650b691b8610f85cf066e19c40298261084a4184704845108fa12c425d8291023e050c14f45cf88fa173a321c9b111a626722e7c643043e17c4029826900e6098413585c908a20a442f785e3088611cc1cd85cf0d7e1b042cc88ff096223e431784810c96180413e828506721a7403983151e4a37fc709802f13461d2c2bb8c8d1a5a236440887951b163894323c4fb15922a2c55a8ad51305173e5a8828703ce07b46fe833900e61de479183130a5e12c4278864f13aa43f42e7464388fa085414d821f00a609a40398291050617bc2f1845108e61de432184250d7e1b045d084b08c8738248f58ed4843f087c029826900e6098413585c9068617bc2f184510886191c144847706821a4c62083150c861a6e16d89d68c8716ac686831316b2190a323c647043e11fc22182611b45191e10f847f068609ac134895d08a2178c2f785f100a601cc13083990d261dc42d582911486182c111828d11821b8c37086471356315a323c5ab123a369469b4643940628746b285b98b162aa22dbcdbb140515de6cf899c843f11f42f8805304d201cc130826b043e398474a857108a2110c2bb8ee712320d0462083128aef155c8418e6104c212c425d811f0686050c14f8290898f3504146430581d623a210fc451052217c43b88053084a0fd4134807304c209ac182855d098e3dac2a482b905b60b9c4b885770b72081c221857f043d15de148839b00a6109413480730aee2302263c66506850c161488053084a098425884bb023e0c143a484c7053e050c1a144c78c8e09a4039857f11810c16148839b0be21dc4029842504c216dc3a78643098e1a6c5b282ff06060c1479245b780a61094148839b0be21dc42bb85b7051a0a0c2f79079140a0d02458c0731f1604fc4584e259a5a344c69e4e179e42382a3a1c073038e37fc6fe813f1efa089c3a14dbd8e8216021d7c73f075d122e2458d349b7724748884db79ce6279a502d0a10626055c60249dda1fa277450289f90f6317ec3d84d138fca15547ad4cdf9a26337c11b8c248b5f155c2d74d41897e183256bc0ab04e901ae20c806a8b6b35046858e17191e33ec2da834715ad2abe11b8adc943b287455785fb1f1d0d660fa8359098936ce17c83129b633d64116426d8d2609b26d2c2451ad5368e682829094f338fc73743719b460da61b8837706d229e224bc73f092d368e1c98a3a9a23285473589fa97170614278499585b23fda29bc4430a6d22f603982a706ba15244ca44978e8e1d3c24b47a5838e3a9c437474b9a2234da37acc391ae608dc679448b9ac234046ab86f51a1d0eee886874a843f0a1c0f3835d117a32041228d471716) (ReplayFast.packedGroup 6 0x3a7c31b8473202e09ba4d3cddd0b5a269a1c4c3890be20e2c8a3866913fd0e2628985f107112b0668d90391915231e35984931ba522c60ff83a480eb035403a45cf84be2b022cec73f24410ebe0398b1c80eb0e2c03a85570ab2451a03ac59d0716144c2e78dfd1bfe04fc09c8075021622c400e88c70b4a39d45c140758716144c6d38dbb0cd2451c1d780751f0936ee2e7838b0a2604e409f8dff1bfa16742d585a5032209bc148824f1ee2231a6d3c44f0b9e12bc8a547db85163c32392c7670d551676289859c8bcf179c6d2459d8bce1db41c580730e4a1f6c2ce90249b4b0e2c8a34d73824e1ca2592c55b01f91f5e3eb8e54940b01cc50248779f4e21dc8dd46a99a4a44d46b546a7a3d21aa43538d7295db40b468447219ea60ce230ec18f179e05fc0fa41c583820b8c0e2435986b21c822edc76d0ab21c1c2ed861d15da2c92001c631001a000c9058e549b3f07247c38f649b17370c37c8dc4988313a462041358c66044409a4d7f8296135c7b44d7b8296135c88b433383fa01e426d8767066645ac7c04d6f883e169a6a8c4191c79351e842830d0c82081a6a0c39911192c764458b1c98b7316c4ff47458ce21d1268ac38512b9099601c82651e5133fe50a89f5132639dc7844cdda1be23c2669c4d71de51d063a08e7c999f264c50a8a0b091e23a2313c6c10c4e16aa664c2c5205501d62f380748107017c0414c6b880a0fdc635422b860608aa4ebc62500e91f762f489d68a1308dc83444c78df219543ee8e3086ab04241a084c705e20a8c15082fd05fe0a3c1378289020604343ab81f5014a1dc4393914b0a120d52263c2d7068211dc23e8d0d051e324a218c301060607d421884c699430f1c0244c9393223592453c5ad114d324639f90c0990330d40b38cc898ab12045224c41898a0c4a61ecdd11b92102462a4c2d8a2e35ec1464b5fa02e0d72007c5b1001d1c7e5af88d712421c7a4c8c9131322280a4e1c56117d9270623b8e2a91fb10142018c348e33418c7be83f28bc30ae41c6435b8e321782052c0a511fa170c1ad499192263dda4abc9571322270c2c589c08a73150429c85a6982f42ec6ba4bef982e39fa5dfc20f00d200b24b1c07312c5131e5a584c69713378484c436986d234925c1c073063a1c8a5bfc283171104963208124854f38341534b6b8aa2175c7268e40963319a44684ae18a0a10ec22c4adb940616e45554aa192663e12540cc2b0812351a53ac83d1639283610f90fc8efb1cfc3a3901b1e6113ae4999140824f3c1c1438a43215d04162aa877c80af1afc02b40a7824e029c27581048ca728e4506454d8a9a194a528ca511ae215446b94a518a9a152c6ba4a39927a30d41ff8d50941b24f46b249b18afa44421aac0a506a91ac62c486b0854f0a9c103495b93fa2a02489c5b912262b322dcc58f0b7124f6528840907fa30b2329c6a30ca5244e2c68aaa91f307fc0fe897491d313ec50748cf9cce0bfc8d448738c522d2a249c0250926318a348cf5d0d211d562a783b88d2f23a449e469383520512332c50f0975026e04d80f28c97146c28e8ab2832309a40c8463f95ae4572311c385068517b6354882c8b031cfc6de44d38daa29d2245ce3b20e10a161ae8873119d06460c885e916fd06ce03b836a832306442da88e104c206cc13585e90bde134c33288c10b020bac142888d07ea0f0c4ae85c908a2110c239848b141916d62f482908b0319941e188e1028604ec1488549053e3b2c1118225115506460d9826111c219c44de859905e60bb43118c030e8a05040a1813b0786230447c82a7054a0814148829f032245ca2a3c32f2245122e6408ae086d31d5461942858bde178c34982a51dc106ce2f485f104d609840d984d313fe0a1484385ed1a310a162698f6b0c7e16d485989ff05220e6c2218771177e0a1468c85ed027204fc4d8854706d20264245412b850e04ac14f41b38c9623842f785e30ef217a414885f104d60984228865f117623fc2a48e9d0366421c102908712260a1c34b85809227421c1cd828104460c845f7835f0e7906ce1e188e1088606cc77884250afe0a1c34bc1e70d2e0d8c190873c836704e409f8dfd136206cc14f464b91c217bc2f185e90be209ac13085c90d9245242c1859911fe0f0c47c84510962192c6fc835f12b6087c4898d3692b737e46ff8caf064225b45268615110a200c7628a3a8e7b087c68c42c99a4a34dc1648d6e8e272b5c26646959a060eca2f6c5b5043d17862f087130bd9076e0f481da826f01cc09b45f58e7a17d2061c0c31e0513b634a895a891b032451c4431814e13b2003c031006a323c0368df7095e32742528c930c62001421f8c910956325c270848d1072000c003844d19360b44295882908612a661098ada9463395c87b494f841e2c6245cc641154122ce2ac894e8f8b0e1c758474b8e9e22ca0f8c71116d5076e0ed81f08e8715543e246e380e622e22fac7491d09006e3b5801a8b6f17d42fb87bc89a70984135845109a60f0c258807505da192c84781430bde178c4708473088616dc7f984f514622a647308ecb0e8516de56b85b689a7114413088e105220f0c03a89ff1a460e6c258908f0bde178c2f88771187a3104009803f0e961b8c24884d311562e0a620c0991bf2192c790886e941b26d44e88a0d139130f622a844d0886))))) (q (q (q (ReplayFast.packedGroup 6 0x2b960448c40892f022424b461d811218721acc08906b110c6044843095bb022466b4abf811230b2557c08916fd2466044891880af022402b47a581121e923c1c0890f0506ae04481aa898b02242624a2d81122d324fec089187527de04489f6835b02240d649b981123e624c7c0891695262e0448eba92e302245c8495b81122e824acc0891d0d253e0448ea08e2f022438b41f1811207c2487c0891775241e044894e919f02245a3485f8112217a462c08916010a76044829c8177022405d41eb811207aa008c0890021008604480208c9302243244601811218022b2c0890ac9148e04485229167022455f451f8112147a091c0890245120e04484828677022419d445f8112117a1e8c08907a10a36044828c83eb02240fa48a5832209ba052c30304f6029242dc10b1de121261c68cbc905b10d439447f19eda123c894475780be390a108c089042226e2050c0890142096a34bc1fd1e3503ae0758b108b2b256c4fe89f888df3d0c08e82d90d2e165436087f108de0434148446f84ba3d0c416811d05b21a5c2ca856f0d821fc423787571c0e11cc214482d81121b0416c84830f061b7c416475785fa0bec82c8756905b022416c811d0d2e0eb43c188cf18591656044861f0b291fc6044824d04fe1e0a3efc68d1ed91ece8e391728db3378c33486dd0db221623c4c44b09691d4e16686fb16591d36462874d07fe0fdc627474d9b72101462847459e0e05545df46a78aa63f8442d45ed8ab6263a203c2831e190e6633890e4858f011c26a42bb85760b1c65c439788fa05ca129c25504a63d5a14dc6a723ea348a0f7cdad08fa1e3a035c42300d507a6039825f01a60a120f0c21f034d02267cb81e101123e820f0c0891f7d02763ef89be811307842f68fad051e0e6420381ef0e8a07a40448f95038a027414d8215116616ac3a68397089a12d46f1878913562d6a203cf9b1cb21d141cc81ef0ea6101a3a2c5ed013a2de40f480891f5a1d145d687b3051e156c1cc81ef0b4e2df44b889e08f67022457e4745894a02722f6c44b0139101e5bc84cf146d0e6e1d5809520410e663a9809d082607bc2688b79083e108414d83991f4235045d98ae5046e44b21ccc09d083e3efa04ec399170a17b45b0829b073602743a28233052203d42038adc8e8b17b47f48b6117f20a6c2b5869d16f22abc41645ed80a60e645c28399120e2d8404e8039053615ac5bc85ed16a9101e11b840687331ecc5aa839906421fc43d987448fe31ecc6a08b548f672d8404e803907323e541a082b90d3a1afc0298b7917262b742028e650c6218cc7f2478987320b8c19c47739f76243a3afc57514591b2e28f86ca8eb71a4470b4161878611fa088c97318c504164c5807712b101fe02784090d4601fc3c4804d846e2292019c3a70c6600cc088820d0eb62124878810502c2059c403875f1d0601343f88cc902f21eca1aac28f0b560d5222bc55308ad025e082852d1159013602680970ee526a65b986c286db272c1b689a898cb37246e68dcf1b82131e2a884c69763116423a90168f671ecc44d905696d71164239901690db1bec2a8886c965b19642968b6a820b04143f2495fa2ee257a32cc5510cb23b7474d4af186022ec253ac66914e9240e7638af09193108476f4027804e240a1d6c8c916590c2e1d6830a8adf16fc2b740038aaa000a0edc08903b52f060788d7289270e5c5e04017802e124a34bc74f0d2d073603081cc8beb1d342fa476d91c2085414d876d1d1530fe1cc8fbc91b30d9c46c48b98ab222e250ed08514390636107818c8f4b010c3d245d38aa6174a575c3971c1d240e00e890284fb01cc13e4a01831e1ba486849eb9cc634624ccc8e9132514362868a0113d60dd44cc43ef899e13342bd83ee90ef2a547ae484b95561d9c53f44c38df221da15bc3fb10960adc1de4407880e153c261492d807a3c9a439c47d052116f643985bc92170ae41a1480988821ca233cc3e52365077e8f18d6a824f079c0ef81c080c73c1c5218063024d105e0ad833c861708347ee4219900e242c40441af9d9a473c51a41a79b2e363c61f8d791b2a105c6c94089815a113c04e408182160864039803f01120204496819100b609bc0d781a70cf22bac3a98893120e3f545188b788433097c256810b1bfe02247658c65061640a4126821898cb042c044821904be098425784ad0216224c0448ecb083637fc1c4824d08e6116480b84a71cde133474e888d1a4644b40a083711cb51cfe6be8d9d1b321be46cd463ba352087c28581c6829b00e40a645db8aba176c31d46938aa63882269c4d320050c5e192831713dd15be13f856e8a2f309c6938d1b23aa338208dc11b0d2502fe09180be86b3145c1ac422b8e8e1cfc25f822a8d2f1cfc17f8696970708546ee461b8062186a24bc4970995278e6818bdb0621269611985aa931f15cc20a85a68fa30174721478f832236b23c3c41f1649130e3c380091e6d076e43f80590026076c0d784c28173024c3e8878f10e2269405c83732375145628a8c7d18ca100c63a45158a2a10142038df28a2b377c2048dda8a1b14341bd837913c514364c58377131d0e261c485f11b4e1bb40c9850d1b5e368406a8ca30a2a36ac74d880d10ae140a286c0d50a192c7677e8ec48a1b452c2f880750716144c7988dff038e299c253850d099e) (q (ReplayFast.packedGroup 6 0x74628c851b03a2462408b8489090e001429483bf07ea0fec043805116662bd45d580431c8a0b840ed8a9883a320d440a81cf969a10845bc8111810e2bd45cf8bff0117108c3e8400b801614a47f183d4810f1464043808b154a147455a8739039e075c398847708ea0742045c5190116021e28281d50c1e044404384fd15fe147428c851b08ea27242f4831f06e63a6c6af88070a5a20cc2438b2f03362fc21b9c1d508ea210a0eac37308ee07521b9c37307be11fc21a81110e72073c0eb873107d60f841c189bf12c2274479a899287d713f41db84350fd10f860438aff176a32f41f58bb687bf04441fa849d03220c7a1c1c08707062bfa1b9c4fd0b920edc1b98458870706640cf8b36863f021c18f8afe86e710d40ea431f967a066c60341d5810e13f41db884309650446043811108a22cb2088c511022211dc23a847309fa0edc39c8519039e075c3988459086a2a940e8cac913063cd450741118222146428e8ab50c96021c27e83b70882123c25941118a32147455a81850c96142c8d640878222021c02887390a3612b425384f51bca13bc2788b8b0e8e07947b6864b139e2b1c539847708ea2e5c1b98981158617248a88a888223021c028851d0a322ad4088847708ea2e5c56480510a32260c253851b157a38ec52e8aa50a3a2ad44a183831596197c33c88c082231464045c51d08e62ad2043c3f9025a01443278519039e1cc425381111c76021c23391b3099613343a381e509e62974565808b08e6136c552408787f2110c02884a7022238ec28e851914b22ad449a8f870dca29bc0e88087092d074602885590ce5021e28e83f900a2129c0888519156a3e1c537843b0dca24d471d8a59010e0f841ef832b117619840e8408780a2129c043812d0222147455b8e3b14b213f454e8a87063e1ce40e781d50f52100c3f54087810e044637884350c95021e4708051094e0fe428e851908f611d455a86e5010e156424c8573092d021e28e847500a2129c1fc8519156a3e1c537843b0dca38ec52c847b153a0a3c4bf88e10c1e110c32d84fd15fe021c2a98e9b101621c47298673022200fc03c88cd15c519ce028851d20a619b433981d1948e2ae40e88aba8de3146428d8abc810f2bfc27e803917ee2ebc6008c09022e3b3c04344ff80a2146428d84ad09fd196e0288555895a01448148e010a32146c27fc4a71f0e38ec55e44fd95fe2d8c02884af095210fc25184fd0a322f9c59584ff17c113f68c6882910722c4c1f5918917e1127628e89bf08e62722025c51d0a3613f41ea8ae7009600fc5ad443396c612bc02843f9895a014208bc639022e3f7a043c403010d098e1fc8b5d0de10146028855516922c3c1318b9508662c1c24e8b0d230a10fc5824433972a1464028855508662bec71c8837104e01445a48555161e098c21f918f160910ce0288b490aaa2c3c1318b9508662c1c2558be516191556227826289fb147428d918288671294131c7550cb6211401a88230866111413144338cb621143aa803510462d243f28c0684c72e542aa8e55101a215c4038e27169214643eb84fd17d61bf42198bb904c62e8a422cb9516922f3432d8bc7230a2ef4028844516051d5632d805116922e543aa8b03179a2f1c8c2844517791d5632d875517011f963f2844517cd1d565bd8b49171e2e542aa91930eaa214c42b8e27101a463c1dc83f7170e2b7c5b791c316d11f5e2aa87d690472e542aa805116922c3c58687d78fae464a40cc03500762b623f2c823231d196e0288b49172a114c2208b0f16062c148c788291c4e20e44038e4115f646548cd4051972a014432d80390aa23954406885723261f942208b808fcb15445bf8b6e8cb7196c5b1843f16dd196e5ca805116c6112c28e842f1052215c8c98b808843147428d8fb087d7025428e8519230e2e12028cb4900a22f3421f8beb012a2d240288bcd172a147428c842d105220e442b919517ee129459e8b85093a301a028c05116922e542aa80391802196c5bf8c0917d610845ef91c307d62be45fb8405232d10865a48b9507ee1f944038813169a3b7c57c43eb8a3a14648e1857308ce2be41f58405091e2a6a028c05116922e3a028c3f5172a146c5b08413083e10845bd805110321a8c26e8841108a204c42a8fb923262e4a40ccaf7094a2e42028c51d0a362e8440c8bb300a22f725d9c51b0d463ee426e919117a52e8628d8839108e465426e86a317e92e4e24e8bd897232ffc0b38b3a96c3147428c847316c22ad2421c48f0c9501461ea805115ed1d5628d86a30806137442187548cb7146c32d4b858a32462a5bfcfcf23192df64b98f7296bb397c7dc465b8806196c3f24b4984d62e54134826108a2113457f8b6316922d745c085550126067c0a64b7987f23ee25b0d0490c952d5601c8b5496b7108c7244b558aa60efa5a6c51d0a3601441fd83d4969718ac2f64b478642471c4ff4b2d84d2071a4aac9550193032468a4afd812632621d4c3a9205d148e57e83eb0a46060c7484b019602100c6354b0196020ffc1fe8c6096032f146ea4afd80220fb22edc71b00e6176a007ccf1190e33b46798ce719d215440074a4f8536293a578c14b141508d66b8823519e102260448af086ab02241aa46cb81121b2a05fc089017d16f604485bc869b02241a645db8112176a4cec0891339) (ReplayFast.packedGroup 6 0x696266806522e60194203855900ca0bac35d81a485d70bac184828d0aea083c00585c3131e054c28b80650c8e146c68142eb86120a342ba820f0016170c4c7851d1a060c241468575041e002c0f2830723b6156418e85170bb2099c17585188a3b1564107857506120a3418e800b03ca0c1c8ed85170bb2146417582670a37224c0244519871a1cf228bc57500ca08bc78682831e9204640f681dd041e0a24145878f0a2e281c35d83eb0a32340c02391708a33010c323867107a1145e0328f0d041e07740f685d9023215d4117830709ba010c323826705da0f4227fc4a1192113f6416847e89e7083c2ba8065045e0c1c0f28f0d04f617640a982b909e613fc2ac836509fa39d432382670e7913fe15c8ba923e237e227ec0650fb513ce2ec80651e1a1376645827b19ee09c42ba828905161e3c6948f910faa203c74d87871a3513362ba80651e1a156c1458d6e897f06a40d881f4896700ec81d449d84ba171a24cce910a3d078619081e089131dac46b44878ece1d8c569446d80fa259222ec28f0bd90146236805088ab09740e34433956e038c513442d851a0d44324442b8b5a4442210c2b911e5107615a8b4688072b1c4548ad087f71d2c26543f983ce33920acc4cf099605646a843f784a20a420c8c47d03210fbe387828c87d71ad44c7800a87c300e401a8c0e87bf151c70241718ece136c0b843dd84ba290a02ac56d00a90f56404847e844f10fc23841c381ea2bf405a412388ee0a3c1448b88813712c43008858807b035423d844f007a1dbc31581230d1e1b0c7ea809b00a6070a04dc1230d1e099c12f86210c560354222844f044e026a091c25f0c561114227826b0ede048c2b089a8824718ac06a847b089e00f40918805038719a469f86710385048e31584450ede09ac7618122844f1dbc146826b051e2384113820507aa14cc45d856087ab238422e88b513f9026e147847504d60a2c04d80c501a60354229876f11c200b41ea826704520c0417d820503d222cc6d886690e4d0f5613584450ede048a04dc0610135048e1ea828b02450f563368fd504be2dca091c6c5162a03ce3478e2c807b11ec3ab803d08f611d4079403d807a11ec23a844f024619a4338906d01aa070e0b98a0304ce43f2091c6bf083a08ca01ec47b08ea00f4079c62b1b0900f6338828b089e11d423d828f125a41b411986bf0cd2188435b876f01e6229c06980d5007a0814853835881e7113c147892d067208ca01ec92d11c203cc222826718ae114c133825f0ce20ce409184b3007a2362091c6e1094e14bc5368f7d0386087a079c8e107d20f9406a80c5040a318c01680f302450f4e47e8a8087072d0c65883ff18310dce2bd83e9002e00b218fc66322090aa63c484b6819f033c024426392c222dc4c4425b98be0fdc6344213804a0aa412d41db8d7e0d0a0e7c2130786073a0ebc10b084a043408184790022479c0fa41cf8e3a1c6c3858de305be075c0e7808705fe076c16f82199d3e27fc6914213870240a43e241cf8e22190416f870b04260e043a782b5003e04840e78b9a8427084c36d41db85be38ec1c08e0a83b3441428b41d787023eaa0e8c5590a3e169a0e7c4bf045905ae1a18388806709c431a85488003000401941178002298a088c0011ea9043e00087b6820f00040ec40c180021e02045c00110c1021e388870b0519020e2b5821880bb2c54391405187de0fb2025ca331f5205ca01ec0c10f49002e2ac8565040d00162b98945234d00065bd800502ce2b7c043800b00022da2005c10712590016043800503a210cc002c051000a129c04381090016000459383dd000a11cc421400b80162b6420285190a362a8c552848f0009002e0008b27125a021a002c001010e0014593805d125a00145978001164e146c40c8ad90016101459d803d083224ec26e400b800a2b64597800b02d62c7a005c0510a32146c27188070f7e20cc2448117021e2c6c5f482f505f6073a004c5590ae63f2a002c0090002146c5c38b6916ea10642b9800b15be00d4202803d09ba05ac34e80051da620e45c7880d078100f628c851b1082211c419880d090e14a41df40098012002e0008087020e2da420d808280132b7c201854f006a0efc403883302d6001602885190a362dd45ab8489022e043c5a7902909fe2fa2000c00516ea000402884a716250006004800104c62e1a004c1db178600045e583fd1f72205c413800a8003076c04380011786002c41288150842012c5cc8b2302ce022c5734001810e111401e8001102e209c00483f71802463c5f140099026201c0048817104e147428c919d0a4e10aa004cfe717d5000604384450b06147428c851b169a108408883f707aa0f4c00480010a4a0efc4038e27085a2bbc0458b9c83ab176c383845e80bb0424043403d84d6021a005c08708aa11145e6918f17790016043844f001600145e1400b800a021c0058835102a10840eb81db16462e640b381d515ce3ee401e810700ba1b345e541db889e021a0ebc835102a001402884af009710845cc81d51f72012c5e541d5810e0fd41ff87d115cd002e0029189022e021c00581d1889e2c8a0e7ca61162d002e02884af0aaa2e9a002c51d0a32146c0e783f703a2122424380050015074628e851b106a20e440a880d07a60f542928ba4839f07444038813039d))) (q (q (ReplayFast.packedGroup 6 0x4ac0d3802103221904108826e804306fc0c886b5061a0a0c010826e834f04ac13383c30d76156435a82710c6a16640ed8269034e06fc30b8459084612b456a825d1a06278c50e81cd050625c416f8351035a0e320d3c2710c6a1ad435d81bf0ab20fac4c782831a8d04ae1388635037e0ad40958c53034d04ae449812a834f070422f412b856a0a240958283004245cc2cc8f15039a06fc33883211a46309c352887f0c760354452412b856a06fc2ac86b504e218d42cc81db0ce214c445d81c106423eac5218931184e07b417089dd060604ac09e821f071a069a095c12b078e2b52181cd23094e1a92170c41922b90ad62ac828901fa0ad4304847e857b19c445c42b5837e1aec35a8f850ab2169c2b9828909fa126214ac67f037909b61708bd083f722ec4c78b9683b71974019833a837b1c940de87e0837f252c23e862b03b60b9c16d894b120a01cc35f85591d9a1694841857100a60d04148826d03da173c143824f194236ca04cc0bd04dd002e4a586bf0016281c48281db239e11f418d809905b61f742ac8583037e22f414841bfa35211cc20386750786097c1218459093e13b48968fb5217e06fc1268c20837f17ec74787d9080621ec70d400b920a076c16d80991296165c039851d001502660ed80990cea26ac02981db05ce24140d1ccbd0343059c614409983b60b9c17280d5210d01862fc806080eb037c2fc8e2908c501962598cbe80c31d9430c4057841e15d418e85a901fa25642f2876c8037018403281fb070e0d0c2cd859f0522048c03081fb070e0d0c0328f0d00ea21fc00f855b1d5a006c26c805680cb07ec1c380610a6a14cc107806511fe0d0a032c1fb070e01842ad85570a6a15d403a806506060a2c14185ab0e2e06fa032c1fb070e0ce4030c1a300ca07ec1c3809903423c34030863a83430a540d0409983f6099c04c81a18346137204cc1a30342083c29a853311fe07ec1c3801b1e1a3ab44d3801f056a08b404c41a18c56068214ac26703f506862d5876b0aae068476386c6834307ec1c385ab03421dac38682bd05120a5215ece09207e148214ac1fb070e16ac1ea81a0834707ec1c381a3204a1dac107850f01dd068e29a8533041e068a0fdc55711a1068e47f89fe803715d436f85570a660e0400d83b10b561c9c229847d0579068629a85750ed63c347568ed9003e0ad436f83810dc503de07b81a081df300c36391490a323b1a073c6d30ec607fc0bd837909f605d447680ef01ce068a07cc179064e07ec1ba8149052a03e41d0872b0e5a1ab41b7411182221fe233cc2e5010e0e321d6c919075919ce16c878281df05d44ed84e11e3d03ae07780eb024d198662e88810c5324e4556437b9bea31e42008de886b727ec3d889de801718a400541d586f624da02ec76b00ba36b487c868b03aa1b1a02ec8e104d20d6c02e45138be2144c3348e6c8bcf19a42f34609849a290a303c58d121104a62ad81f7204a169c35c892515521e1c21f85830ae6280c303847f12f6089c3948077004a04a450d8db3112e295a303c31508ee29fc33e8a9c8c0b30346418409190907063028c030c1222ea098c1910c0d039e0988a5513e5039610181e701ca039c58881c08cb701943d9461780260074110873a821f03fc3ce810e8b7700fc7fd899d10fd13de1478a1113f617240c88289051e16bc0ff84f706ce16ec4ef44f78b5a07fc4ef85fb0b763bdc19a8edb0c2e1a3c27b91d91a21185e2fd8617110a200c1ef83228c970a0c118463b897e21fa307c5731da5151e147905a857b15d4148827b0a8d08b65d482bd045905d678481751e09181e287883d1bc5180e44683411a4508be11789fe84db473c136460184ba0bca280d1810a0237b222bc9d704dd0d1e6658cb7197a32e4661834708ad17a623384588bb707c41f745d98dd60a32203d20516bd0d26197834886df0dbc20345bf8dce265a125c37b049502260f280888af71a2c365456f80e629d2013c015004d14be2a0852e8a3b1b9c28e44878ed2121a244c669091115b60e78d808053187c2b740178052005a1e9c3670c7506be8e681ae869307fc1a44235846a34a21c1c31518b50b2e1c18b70854f01cc153428580e60a1215fc3d316890af615f82cb197108b66668d17057a2ea20dfc1bf0976422c43f8459045a436414489af09fa21622aac2910e520582294cc8b0a5232722a7c38516b111b6236896b13c915262fd81ff06461fac40083fd11d5151e13788a51da514ee2df85c3090514c632f82108a5f14c429d8223146914b61fa90d9160114a615f8c888a4f11dc80b452586ce087c28fc24d04dd147612a835e8017187c00544158a7614c42c08bec800b105400243e187c230ac0188c8e8a373abc13745198ed6177c1464517a0c2180c30388ba844f2384113847e89e73a7c69144cd870a0bc2238c0f515fa02ca203c1791ec10fbe86b8eee87672f6c50e4365a3ee2402184ccbd1a320af4684430588fe10dc2384227860a089a0c4c18924550be688290f685d71c1c1f7422f87660c8202ec66900b906960b38c2680cb0194786828b0f0e17640d2857500ca08bc1758517060e0bbc786828905163d240f2820f05f2167c25d8a7b06ca144428c42f983ca3b7c56a82f908fe031474b42eb8bb201942798575045e056c1838517034a0bbc04cc0991a45) (ReplayFast.packedGroup 6 0x113c21f844d0206043425184ef02ca07946ec8239057a0ad467789bd1862143425c8b20857b042c23e847710ee112c1b48a371ac508e623e86c9087e11dc226868f021a040c2af91f7152a0c1c32083651a8e16fc4de84c482cb195c36491c703ea190449f89bd0839001e226847708fa042c0038315047205944468a95216229a46df4165800e0c5411c86c9095e042c2268164856b2784314891d09f6135c55e423988fa160c0038315051e2c9411c8ddd064211f414785390b5617b4227843f079618fc147847d0b5619c429c855b1bd61de423b8159094a180211cc239051e284430a887d103a11dc23e83b7146e280c5048a0b079e102a11cc007062a113423e810b051e08e4592911a847311346b8810b089a001c11c8c36800f113423b847d02160a3c003869d057a16ac17583411b960bec686891305690bae147847d000e1a7415e85ab089a16e46da42bd800e1a7423e828f21ee264415ac28f08fa001c34e85ab089a37c2003c007051e284423b80b313f63bdc2fc8a08816707fc4fd4007889a042c61b82bd02161134003810d020611dc23e8dcb20da0ad4225844f087e03d464d80311ae235746b68d5314a2025417580b30326066c0cf8ccb1a76011c181c2e307a10bae2b484010f161e34409877707ae16442fc887514fd001e227844d193611340858c37056a0af40e2844b089a001c6b641c58ab60a3c23e85a70a7210a447786b9164a189c225844f087e07141758ac511ea452c24c42eb840605040728ae50671071610181e51bb237fc0e2804704ba0b866818338859b113c0ac915d094a079459c4007889a0ad46ba847d057a42b4227855b051e169c29c8b250c4e048c15a844b087e113400383390206043414483591efa0b3412e83cb1a050b3639382c11a75001e15e847d11de112c2f590ad089e001c2ad828f0b4e189c21f844d05120b0469d82e306fa097424c81c309be1e2c71382cd033633647db8cd0859b11f403e89be8583067c37e899b138a276430389ba857b113469442b5856a12bc085844d1996059c61b42b5889a359a156c5f90bf6287a14ac63110c509b62c4858d1425095e5f781bd220508461aa8342841f0b8c1a141f19bf612948ef41e18afa28da02bc20f1d8e45848a0888b0ab6015a0edc57f039907460df87490c3e193401982908383259c03c89f8834f0b7416341a5988e322a077c76b01dd04ae61c91151a5501866148c1b059a30e2010c073008e129463184cf0ef61eb2009c1c1038d00260d281a7004218ac00484a70bfa004c0e881a502560644030855909da146a009c1a7094e076c00a8013025606440d38559004218ac0d2806100e6002424b84cb03c21df47eb41e180e60caa0edc1d1034e1564010862b034a01840398009094e1c4c4a68257092d07460d281a7025606440308073004218ac004855904be111425383fa834b008409581a5034e160c3158191083e0744084812d21ce42fc7da83492259074625690e7217e1da423e847308b23ed421380750559070609f8a04837b11f409541a5837e348c0108bc9037e348c2ac8021034e09b40d241a7837e224c34f4061804218ac00485591d9a06fc2b6806123a245e42d481f1034e28d43b881bd1d3e2df41be8498837b2234691406188fa06fc2ac80210c563b340e08ddd0c9e160c47c888d08e601845478a5f052a2b32030c8f900c206f438087ea837b01843f590090e6e06f455c4061950e2a445298e0300c240c47bc41c1804207042ac856d034907061b380210c5606fc32785831a46439c85f8769200a1ff43ff889510f2186439b85f90d5611cc55c41a78c5600842ed4067897e019c58841a58c5600840df8559035e22320c3c24f053d04ae81280218c56008205ec38504dd02661608d06810f069465d402180420a4423e85590b4e00a435a892b010e1aec0e8802104ba09a413382910216026475681bf08ee19c41908c271a4602f41bf8e670d4a2e5c3d68920817b06fc691810b184e19c42b986b50d7612647b9838d0326141c51b84af223633dc64587b51d0100a6010829101321ad435d81bf0ab200a423e892b0b4e074421485730d9e02f42e482eb18f6184c856864f0ce23dcc190821f0cc2348a05ec55900420264148802908fa169c2b986bb02163ab40df80bd025612643098671094622e40f0412b8d6a06fc7c240bd80420a442ac802908fa169c35d81d1019a02f422c87090a0a126205ec02900420a440668fd104dd00a601082910216026435a86bb037e1564014892b0b4e074473385730dbe19c41908c271a4602f41ff8d1c817b033469180bd22ba46cc0f281dd094e127c59c8173094604aa05ec62918ba29041bb8d18805301cc0108291013215642cc8c53030e117c0148671217100a61af84790051026601088730ce2026435a81bf0ab203f4188815302ae07749168edf0d76074449590850042472445c842d1c7e0d5c14880bd0ab2169c0e886df037e15cc137845102de04ac0b9850d12821682095c74d123a17746cc40998d6a06fc2ac80fd0622054c0ab922d0d7607444959085004219c445c842d06ae0a44226809880431ad40df85590256069c01080fd245a0c440f68287049a0af20d3c033050619ea010c12b004206fc35a861705121664138863501a60354062873b005a073410286568043)) (q (ReplayFast.packedGroup 6 0x128c33485230c5242d437b821503c20e7c3fe87e7038628e4520816705a9070e31486f71dca0e7a0cfc44f0896071c1b38bad030223d423e8013017e3174072820300520f2c18a8007089a05941548339038a28dc05d8ff30d1e13ac3ae8db30c520e7c10a86f90ffa33343e48167047500c602b80130216003c227844b01ca02fc01483cb08fa001c21f844d01ea12bc25281410672071427586290dfe1be40948d8b1b8e316401882ea825312fc12e8d0280af003c0098057094a050483b405780521a3423e8477088e003c1e483cb0896113c21f844d1bb2032c0e391df09a20fa4251845d040e05947c6849c801f02fc014847d0026112c21f800f095e128c338866900ae41dc4f082b5033e066c27a884880af00a4007865f0ce2128c009847d017e193c1e48315089610fc23b828f00ae41dc62e89e1071e1d8c1bc81cb0ff21fec43392330e061ccc3678735119e13bc15e8033156a2b242a48a2480af003c00980bf0016094a007c0bf00520f2c009844d08fa059400781c30d82015c094862909122c64081810d017607aa094c013021600a435c80bf089611dc0ac84a51866059c6634057802611f41478deb085200a4360845d0d72059424180bf07920f2c227843f08ee1bb4094815916fa18fc7ae84a500ae0ce2094c01308fa0f2c2258c5d13c20de469b8103021a04a40f5c303055104a623e8c5d07960c5423b828f051208e409441c388fa00a40b2800f0026042c05f8315000e112c227843f1f1a087424084a51bee094c1088c5d13c207ac488825d15fa070c3c58e2723023562108c2530052004c18a844b0d1a1fc4108899319b627ea129c029089a13ac05f847d0c522854108c01300520f2c225844f087e11dc23e810b222204348368210843b00a47c6844d09d6042c05f83cb089611f4154821d0c5226c450a421d802611f4225810b020604341e882d905c607ac2be91df222207945018361131a30f20f5cc5d13c20de469b416582464182007c013017e00a41e58007089a11f4081810d001e120c360816513c2067c0cd821d05520f441718b1903d634f210ec4a50176333436e81eb8df218a20b2c3c900260a3c23e800f1bd610a401486c108ba1ae42418477087e113c22583cb02b22df431f8f5d094a01fe19c85eb00af1bac55f835305e1003e23e8477089a10fc227844b000e004c1e583c9005202fc085810d00ae0a3c2758f8d02ca12f434687f1123a43bc00784cf094a333c2c68c80801f00a47c6844d09d6004c08580bf08fa112c227843f08ee03d40f2815b067228e40f584c90ac60aa400782d905c60d844d590fd1a7234f403f8c2880af0a3c83680fd00ae3e340b28211a2ba18fc13d808882cb278415a8629033613bc37c84a5199902fe2258d63021a040c21f8007002611f401482110246252c1e581c50d821a740b283d106b202fa0b2c1651ad102fe0868103021610fc2278007002611f401482110246252c1478b2507960f242d3842908ba120c34e82a91ad2059419c8f5d21561b8405f86dd07a6097469a4211887e112c00380290422094c13b847d0026112c21f847702160ce410e906d05f60b0416642eb8b623dd45b642cd9ac6355c6188d4d1a1e358404a861a858312942518b76843b004c19c82f5087e042c07a8e73186200c46ab8d6519d615ac10e87c30f262db213bc44f1929094e6b2847d08ee042c520893d20da36da108c69d0ce235a46b181658572131c6ab402988fa0a3c01485ab192500a6009802908fa41d474f402988fa113425284a30421004e23e80131a4611dc0b2887718ba07fc22683c90796444c227843f051e094c5548a9d005243a44f182890ff208547348a1a84a7004c691847d08ee059443b8c5d051e135c5598ac30a920a24511416582ca004c691847d19aa094c62e41658026348c23e828f04ee135c0b2854704a62b0a0b2c0131a4609dc26d84d7059a07fc01480070896113c21f844d08fa042c87488010ff220c42a482eb02ca17e41608aa104a618a20b2c0131a4611dc144816485d70a2450b42cd88ee2ae41298ab2858317343b4838f1a461524160808b0d061a1416686f905d61eec62283ff08c10bae6c484af14790b366528da91b0e0eac45742c18de61b4c6d48e1f1b0d09de0ff838f0026112c21f844d08ee11f41478aa9153a295c3b485f904ee2a841298aad15461a1c91d82bd822e022c53586d309ea159a13bc47d051e2aa423b8a9d0bf207fc55583311405094e014844f087e11dc23e828f07960f241298541212e3f347f5425395ae18fc8ef84a30bda1b220b2c4db04a500a601482890486004c691847708fa03bc26d81650a8e094e55c85491451059614784770026348c144802908fa090c07781650473135c5598a230a922b0a0b2c44d154211f423b8013048603bc08681ff1a46042c147825d02ca28444ef854914110596346844b089e0c7c03e8c8b1a3217b40048c4d18920b3416040298512004c691844b089a11f4085828f19aa31745508a9304ba27ec331910500521cfa077c28f14fe286c5548a9d04ee0c8a009c3df079610fc227833502ca0a3c23e8b2502161a3c8428477152a112c00480ef0ab6168c0a981dd08521a7443b844d0d2a09741298013084226ac7318a3718c90596085847d066a1b24257868f08ee21dc5338e9d0896) (ReplayFast.packedGroup 6 0x1dcc0a3815b05fa1b1c3ae80bb1a46317451b838f03fe0e94719911b19161fe47a68091011e030205dc10d001602ac084804b051e11f42148103098a24fc81b81f502b628b4003810b207a1772055c47d001602fc1a180ab0d820ce4144810d0206048c05d8359124502ae00580bf0672042c18a8007097602ac240810d0206015c23e80c91c16123456e85051346032c4ea8c568197291454281d51365032623e800b017e0ce40858315000e12ec05584810512015c23b85050a22229c69f8a4514fd02fe144800b021602fc36489ff018f11f469186c909e60c7c87b40bf800e12ec055848100ae002c06381c9064202fc2478511045a268a063c289239202fe23e80bb800e040c086828f08520d32055c007096d015e005805701560d0a02bc2890156015c00589ff000e042c07a81bd0176198c0ec40bb88fa13ca055c66900ad01fe2798f071a7e0b4a02bc00b00ae02ac4ff40578096002c02b80bb08fa11dc03f88d109e60e04461800b051e16ac693859513d2255c05f8a7701f2297a05fc26d15b502ee00583430157015c03fc04b0ed6002c0038477019a143c38f87ad0975015e6d2804b8096155c0c882610fba002c003810b051e269421480fd00ae08bc1c181e503ba07b4262800904d245241b1405783220a3c02585af00ae042c00387dd0f09015e0c882610016001c07a810904d21f7468c8cf71916346c04985f11c22064c0b9404b80160434081826103221f74003810b01ea09a4144807f0156015c68c804b03b1015e3ee80070216015a055c07f001606443ee80070216177427b8d3e80ff002c0c887dd000e042c88291a100fe34fc2ee407f80161f740859105234209a472e8289021a040c1308191000e1514025c5f1009605cc519817f09d1015e27b8544801f2d541de8c1080173ecc23b800b150e015c549876113f60a2450c800f062a0f7c23e8a7f0b1a01f4738887d10f620743ec8cd301c62e0c544400f94321d8423e8a7f0b1a01f47388f1910f9002e144800b142a015c06490ad065e28ac303847d1559002e02b80c9215a001c085800b13260de400781cb100220c414489df19ba160c23e8477140628240638d3e801f0f7c18a80c90016264c1bc8057000e042c23e847714062a545048a490b0634fa005c47700ae488c3ff88790ff21f64197847d001e002c54e400f88fa015c00780c9215a042c2fc89cd0fd6160c1448a1b042e038c52b8215066e4412007c057001e11f44fd8a910b16042c14785ab04e629fa007c0c900ae0cd4856828f001e1fac136847d15b5003e856833521d217e42fd800f051228a2007c33508fa003c50190f70d61003e14b84db001d015e1478a8f019242b414780c913a22b3c508832f03961fec43387f90fde200440f87af0ffa1e9c00380f501ce2b2423e8aa900ae01f46bd8ac300fe297c47d83371c963a4c53b407f83ee05240b6812d0ce212dc240848f13b62b2202bc28f14222aa403e832f019227440fb810b159a151c2d585b90d5e05c4625864f025a1f741aa40298d821ae429d895a804748b40d74013917e02aa007c4771539002e1569006800f2384225844f001e325c011800f017e00a434e83c9079611f400980070896113c21f810b00ae01fc00584a30ce219a405d80cb09ea254c0c4821f071a158c6538cab193e32a460983ab0b62152c106863908122172065c47d089e10fc08582b5123a477c302816715ae275412e8c1281770ce470a8e3b031a0ad203fc0570046003c05f8029000e113c226847708fa042c154807f09d602ec25e848f199e247470a906d059501fe227805700260aa423e802902ca003c05f83cb089610fc14784830d72117436084291bd6032c7ae848f00fe18fa065c3c9051e11f42d38b25000e112c227844d193a1be431484890dc217ac19c40578046003c05f8029079611f400980070896113c21f844d08ee042c14784af094a015c59286b902b2327437c86291632069c17187ad1b660ce202bc4eb1f1a02ec277857d1c2a00c64cc8a148047003c05f802908fa004c003844f089a008c01884af094a050419c81c51c7613ac05d40318046004c00780bf00520f241e580070896113c21f844d08ee11f45d68dd9038e06040188165038a13ac7c68057017718a437c8c9c8063113c22581c706ce2eb40bb88f51bb2008c0858203001e02fc014847d00260c54003847700161af43348e190a46317431482cb05121bdc5518a9d143607fc1cf814b1f81008e225844f192e003e05f8029079611f4009844b089e10fc226800f040603940118031095e12940a08339038a38ec275812918ba18a469b8ea706ee0e4a018c023001e02fc014847d00260c54225844f1bb223d40e38ac506ce00c4327800b0d7a19a470c8c5d09a618a2018c44f001e112c0e38bad030205dc009810b1bee2b1447a8dd9004603941018193017e00a41e483cb08fa10fc226847702ca0aa40e284eb1f1a00c402bc4470d1a13441b9849d040d00c6240836708fa0c54003844b087e11dc085828f18ba28dc05d862922221d74269821504ba0e7c3778afd08e220043fc878b0f22207c3ec82891c4e215c2728433154a16342804023801e112c0188023089e003c2258031038e0d9c009810b11ea0f2c0658dd908fa02fc02b8c5d040600a418a800708ee067c327800b0d7a)))) (q (q (q (ReplayFast.packedGroup 6 0x661c8801881c74414004812a819b1a4446d40cb84f60a42064c76f1faa3a7414580f281830c941948a12817f113c11940b194fe001c05f83150162419c501897b137e01dc060879d0ffe0e741d2837510960cdc52040b19406001c4bd8077017e0c5406483430bce2ab4058853e8193280c003897b00ee02fc18a8337155602c449440bf817e031e3b38007140625ec51f80b181ba02c2060ce5108ea2a7205fcaab017e1dbc8d840bf8d1e36fc34c84f28177001c509897d15623afc7a58a9e81630a2c50d40ab8a9634ea052c6250a6d01ce3128007032209842da8a4308fd013621a8175141d0016002844d1a75001669a88c918520294699804d07fe10242278d2f1a7232348e2843f08961a740028d311a6e116c21788290012219414a8d3c809b01342578cbd1a6a23240d0404d814a34cc1e185c900e634f42258d370e4e1be4497804d0ab610fc69882d109c2158c4a98aa6809b34f42258d370df2029469a83c3096a17243938d330c6223246148d390aee1534558888711121b2440987770fc601346978ce30afe07c478340a59a6a232461484a502ce32f2050c00d0299026623d880481131bec32c405793da3772025c3090576026465d4015804a00540c3401982f2041a005c38d1e5d001e08681030212002c003810b014206f40448057030a07d4025833905fa056c0ab847d08ee184c6bb825d1a7e009c00c80d08097015c0448193014206f4084804b000e042c07a850b08b2095c052895514e244142968ac0814b001c23e80a1037a042c05d40578016029414480570cc6377419080a1037a001c08580f503b1015e23e80a5011202840de810d0206002c003810b00ae34fc8d080ab0432197c26283831a46441451b4057814a02240c982890212015c0058007051e03d42ee8d23146e317431481ff0ec60e943ff8879155202fc2c38ac0815712341bf818311c90296044810d02de042c00380a1037a043423e800b06861af402b808908ee012c084810305120ce406585231a7e280c23e810b000e02840de810d00160d0c35e8057011211dc025810902060a2419c80a50196148c69f828f131621bc5cb8c0b011a006435b81fb0ac610c42938a4107c2095c0c980f51c2a24546e580b71c22082c2d98ea50f16342c14c89270f790296005833901120a240868103000e123426c8511129d022605081bd05120434081810900ae002c003810b014a02ac058847d071a097450180890dd229b430e849321720bf488240898bba0064501825d123a46ac04484ad009232ec22082e081130da404491108163001c08580a1037a0afa055c04b000e029402b800b071a02840de810d0206042408581f5127e02c4055847d01770afc50140b180ae002c052838d021a040c0fa818f02ee02840de8289000e042c8d084251a7e247452091ab017602c433191f309a102ee0508cc5095a358a058cc5d0c523cf44f040a5814206f408480570096002c003810b01620794052850d043e24fc05591a1084a34fc0b940aba20a0d0c19c86b70625029605280a1037a042c87e80aa814b001c05081bd0216315c05882890096002c14791a1084a280c46a8e5d06860ce44dc86bd014a15e423b860c816302840de8289021a040c02b800b000e042c0fa80b1234202242128d3f140605cc72e40b1821a040c0fa80a1037a0a2402b800b021602c40ad833906420c7c2868d18816302840de80570016042c05590fd1ce625041cb40ab814206f402b800b000e042c2868c5708fa280a050c2890096002c08580ab0176031c1a183391f1a1a3c06680b1014207940ad82fd01820d840718dcb11aa1eb44a880c88183002c025810b019a02c405d80c105120a3c1b38dcb06b62842071c00b018e0d0c05583390d1e03340508109000e37fc2509224819b002c06380bb021602ac144810d0206015c00391a1132a02242128d3f03ea05dc06684bf071a29b448e8a4114fe2ab479e89be819b0a2400591a10216001c05d8d3f084a012c06088d5048611dc07740b18162002c06383390176012c1a1868f01560a2408681030212032c05081e50192150420a847d1381032600580c7067202ec08680070216075c4878d3f14050286144810d0206042402b804b001607d418980cd127e23544378543014102c6064847d0161032605d8f2a8163012c085800b018e0d0c19c868f01763e340558289021a040c0848057000e03d41f08e15019618a406490fd04ba245404980cd03ca0bf425c8193037602c488887950df220446a5851516a903360fa84bf069e0c4a065c92302b6136449f81f48193317431483770df6145452040c7801602ec06082890216031a060c3150d9227fa05dc28900160a3c23e85ab0176030418a832107061a3c3af40c18176002c14480070216030449183391a46032468d8405184d0326085800b051202ec0608923067211f4025800704ae042407a8a41191637e468d8c2704ba3cdc0498cf6818302ec147847d0b56042c003800b0b060a2402b80c11a460ce435c83f1207a286c52082c3155a2aa43b08e71110a200c8028a7e818311f4003810b018211dc8d3903c818311f462e80570c521d8c1478583051207fc1d287ff10f202fe55488f1143502ee147847d085216ac00580ab0512043408181090096001c08580f5206e1314347893f03ea) (ReplayFast.packedGroup 6 0x9561599110846b05541b38edf01920c54315844b08ea10fc018866905ca0e3414584f503de10ac158823518dd07be856913d04ae09541ce88010f3e07bc4288e51144107be3b18fec82ab017400289d50ce2017476f80c90c56112c21f80310ede18947c686c3233e1a243458155079207bc1608e73243a18a2160c27b17f505563b7862b1f1a001402e8621043e0f240c040c98c5600c476f809981924412018c62b0c421dbc04c843f0896055416282c10d923a742b2855f095e128c2bd81ef09de0b34501850d04ba00c44648c3c859b00f422a42c182aa0ac41628475062a0b2a0eec6c304ba07720aac62b0132112c312815504d719a448141dd879207720aac47502aa0b0204cc099039211d41358155862a0b2c50140999dbe08cc04c862b1a7e0ac204cc76f0c4211d48368edf04660ce413482c50d1e007c8318213013205542fa4213957e170c71f828b0425007e1f68d77003e17d4324835701310b2e50a89fb0ec628246ad8102858b014450142c18c5626f215ec6fb0de90ace145822a856302c419c428980f631c211bc1e7097108d611b82351bcd09ae76f823284d33d7c1a1426181b603fa04cc899007b0264315803c839f095401840bf81aa13540e7403d807a113c23d80bf08a611d41a08343016234fc34d8d551aed095648e807b04ad04d60cd86f90269061e3348186846f10241fe8c68846b31dc1ff8dee84633a240a3422f84ba33da01cc0391915016e613809904ce309c4e3805900b6348c76f83f51662114c222822f0452097c105874f23ee1a841db8073220644b41dc82350d52396c4058d8310e21a4a117c893184d08a668d88c9184d00de0cd80371f4d080e36a8798835f32f442d8c28830f064402e9161030e3e8a0c7c42701aa18da072c5890eca136c0728885113645bc87640e58f421eac34b81d31ed101460e480510fba0fd428986690912143c275818f04062bcc19c80e507960f2459285ed035e3d7437082c1096a073e3d6820681cb1f74334850f15e613ac02e876b0cca1b640e780e520c501460288aa0840701741c3862b0cd21dac39086c883e304ac21f872883930e1c02ec1c916321f74312805c830314841468aeb04aa06020f7c625072907ae57482ba839f0eb43394125839e04920f4c191075d07763128b72839306442b7418f840624ca041c237010504d6162813480030b1400041599196234a090c26703d102963128bb0810f22fc144407380a20294130826b0322178c2f78edf03d603f4039818f09223cfc043907c80e7064476f826b00a201cc07e80a504c218942bf917d010e04aa052c625014a051a07ec14301cd02960c88625088604ac1308bc0810f079474b815880ff0a1410f40518322014431285af014a051a028c07f0fba1b2402882691bf2293a03fc5f10c4a051c312826100fe064415e407f80a21f74725855d0322178c0f88caf1e0e07b4043862503220fbc3ee8edf00fd021e0c886250fba00248fb822e80a306440ee805121721f7415985350c4a048407e86c9010e04840ee80510566191429a853d055e07243128691099e08c432581e517aa09ec4b187150ee104860ee8051056614f485c86250fba04840f786c88243077402882b30a7a1f740c88edf1da60be45178d22810f28bc27940518322014400f81dd04520ac4312824d05790146226826103ba04840c88edf003e07243128087059634fc2358051050e051a165c12103223b7c00f81dd03921f7416587850c1e477c7cf42cb83ba0c82043c11d0fba064476f81dd0632021c69141dd83220772160c4b1058e12d20eec2c10c4a1f742f782cb01fa168c6ee81e503ba07b45168759180608ba165c5ef0bc60b0476f86250fba1b24165822320f238ec03fc44d00fd0b2e3ee86c90587377410c42c18c4a1f742ae80090c8217c41308bd11d3a47dc290818f044637742c08063028d088e1118146857b04ac521844303290296095860b01e2029215dc0051a590ad631e86e702190ac615782b1003e2e32141c1b31319032e141814680cb199c0324007800e032a052c007014903ae47080ea80532384014406791c2019a0e0c00703810ab647088c683a3001c0e842a9800e11b2098c8e102610a6647083b2852b23844e1429191c2145a147c0070aa9089e00382268513001c18241f391c207ca13bc8e107f109d600383f684e7001c1ea4263800e13f212bc00704c50586003816084a723843234239800e2292117c0070a6d08764708c6c820b001c0824217800e257a108c007167d082e00385ce840f23846d9420591c2296a101c8e10bbd07ee0038f3a83f3001c47c41b3800e06ca0fbc8e1162107c64708a3483d723844b941e1800e368a0ecc8e10655075e003836a83ab001c75b41cb91c228c20e2c8e10879070e4708d8c837b238462941af91c2217a0d3c8e11189068647088fe833f001c0fc418f91c223020c6c8e11175062647088b4827b238409e418791c2222a0c0c8e10ef105fe003896e82e3238435940d191c203420b7c0071d710596470833a82b3238413a4147800e0a42095c00708fd04a600382048247001c4b6402d91c200b2086c8e1040d042e00389868213001c4bd4107800e2612081c00712d103e6003897481eb001c4bb40f3800e2622077c167181d039e1e58ad481cb03f400dc0090035)) (q (ReplayFast.packedGroup 6 0xc206bc1d9006102e6177822d006102de1788030814301cc22c83c90796089c08683e51e0d02464bc82f30061023e0e4803081173ecc018408181da094c09b406f81be17e43b48201071e20043fc87ff0f3e20c443c8e5108ca3dec03785690b9a172c42e85930da221a404588130d020f62038ce9d00124522036c07104c1016e197823480633bac091811913ce28ec3b4803100ee43742398a4680633b7c520811913ce163409182a900b628ec02c8769040243747c087eb0bfe291c06b85f3042a25243048c2907260144018833e80b7016c51d405f806e309a02dc12313ce3b6c03b8057984e00dc76f4041891e1f7c0f284f0807f07b40e6831080771d3c13f908c8073163c118403780da00dc02d8c8a806f01b4114803919760644694803b07ea154c1df880b100e388c40887951a4600fc020864f0012349c01b8cf716a6015c01d83f50aa60efc408879500da053405b8091011e058c0ae810e80af32ec0cc825d1a3100de4388553007616cc3ba8e53006e1ed405c8fd30bae18440cb80570405010665d8d29008233dc09987b4808309744bc403f832200e41fa8d29007e01b41148cbb0aa600ec1df88071a561d4c68c8e23045e0a347c8403f832201b411481d5007232ec01d83f51a52154c1df88071066348c01f849f1a42044c77481991a3201046838bf308363472020c2df202a01041a2877519ed00fe0568cbb1a52154c69288f70142078a01ccd2300da08a40c883f5007e0a542a98ffd1ff6017c6708d1d0772201c406880b1026219442b88710ba2020469084a71a5607ec01c886d1a3216ec16e84a11a0e247c69241fb84ce21b468c40818572216c0fd85bb0326020439f850305910a560c88d28851f059c58e410780ee041a0aac53b02a904d62a8813484a30944498428d84e20162088c1111dfd03de3d7817901ee0062145c45904eb10d409540d18a22034421b845884e707fc1d287fd0f4e239c7c0414f8ba617542958651029d09a64a4805884c711cc504423184da08d2005c00b0461032e00580ca8447002c11141f1801607c2003c00b000d09560058aa88027002c0094245801643aa011c00b004508d60058a108467002c14742278016089a043c00b010d08ae00584868433002c13a4213801609ca108c00b04c5058600581608417002c10841ef801616520f0c00b03c1077600584488397002c12241c7801610a20e0c00b21510676005883a82ab002c8e74147801626b20a2c00b20b504ae005812a820f002c0834125801626da08cc00b149904160058a8e81c7002c54640d980162b32063c00b152d02ee0058ace80b3002c0a3404b84ce034c287807300ba450c1a180c500b20e24039872722863cc412f805d018e036402580bb01c61d6c41540e3a36a2efc09489f68177017402c80731e62450c393838904be031c06c86ed078627fc0328cf71a3634a42d980ba80973b440258a2f184e32ec0828d25033a346206cc4af094e13540a2887f023215f418788ab0431031e03987270c9e450c798805d01c61cec0928a2f018e00b44f3804b0232072c69140c790fe012c4f3405980e6271c59880590016143c3a0820a8177154c72783c080af037406c8f88807b04a41e8401f80a61b22005c47b003e3ecc23a8155076e015c01e800b111a180c1148cd50192031c05d41559dbe00f4119405782aa00f400584f302b61a64268803d00ad0556005833481630af46e5403d801600f41a0409984ba32da01ec01f001600f431284750c5a188404c836704de02c46868e9f1f660bfc7a88abe816302c400580531862032603e8a1303820ccc0814099816218ac02981eb016211d400f8053062a002c16b8d0d070e084c165401f803e0a2c04c800b0cc6086204cc01f0132348c00589fe8133007c76f800b0c560be2018c3430585007e1a1800b803e00f4312826f1dbe00c43158099003e002c01e80c902aa18ac13d81c708ea41b476f862503ba2ca20e3c76f0c4208ac146801f001618ac01e844b038e12bc7c641dd803e002c76f862b03d611d40aa906d007a077437d86ff1a7e112c0e384af06f50776018800b1dbe055413d851303de0ce417d81dd042701f461841dd924618a20aac01f00163b7c28980310c5618843b7910502aa07740f7826906721d1c10990630c5239ca0f7c01f001600f44ae41dd8c4a487422582be82ab18ac0058edf0062007c01e9105019302c44ae8338803f002c1c2800b1dbe18ac3b7862108ea0dfc0aa80c904d20ce40ee8e35003e194a0eec62b02aa3b7c23a906d0ca5055631580b11dbe00c419c8098814b0e34506400b8c56055476f82bf0c563b7c018800b014a19a40ee90fd0ce205ca0eec0a502aa3b7c11982e50561002e31080a50c56055476f8233119e1b3c18a86690c9e002c23a906d1a7e2ab453f90d320050296315876f0d86055476f84751b0a34fc36483151f1a002c01886210c4a0a5427582550882171c2df82431d55002e76f86250c5613e413581550c4211d40058d850466233c0ee803d0c4a11642e0828b014a10ec3748f2e814b00f431280a504dd077631086b7062a00c423a876f06ce0b941c68e67051607ba005c62b02aa34fc058803d0c4a13e422c891d05162b8421c81dd0ce2367c536800a83bb18ac0aa876f0c4a0a520aac62b0ede10fc0aa823503b9) (ReplayFast.packedGroup 6 0xc9c059823521d2200402d80570206264c4fa813301ee057c691406f8062005c193805d0686016c4c983751a31016e1c5805d02d500fe76f8109140601dc77a401d80de075200ac0090162007400a8385180600c41bf825d035206c40db80590326009c0c88bef07ea04f409f8f11050e241c705808d0a520994091401d802a00242cc8c030832016400e915d135e07b44a4401d804e06442cf800901620054038825d03f2005c1338c0306ce16642c18473007e06840f981a70eba0e8c3fe88010ffe1fb440f8879003a116427f801705260b74018838d05560c5c122867d1566054452c401d801207cc3ae8c03034e016400b825d00e2009c2c18427088212c408f80a720f212e40a181c5092a0a7c00e865b00ea016c0ea89c91e0a2ad203acabb01e601d405d403f8322150c2e3843908823fe4787401580b2005413d85990b3e064401f801500b2064444e403f80e200246018027088a114c08985c72149008e525836c802b01c40048c03017210640138423002a01740c88023007d02e602c81d903ce3dba01fc05904e20f7c6138283184e366c6c88d931af2154c4f582b68047108c0048c03002a016400b805d0b32167c347803f004609440ec829303420a9410f89eb19fd005605c80b100b200240388c0314fa0054089811d018e0abc347813f0e7502e602c81910171031e0a080b08173035444e40b181620024013809101720df420c88db23663d747d740b1801202e40138419019902860f0812a802b005402c4089985630e46078089186d027605890fc810f33ec6a28d490986323a03dc07704ad01b677d8a0880bf0704071812509f6031a020c27b220900e61fa8edf008200e481280c9186901061fa806d00f6010413681448083017c50983f5204a3b7c03e8041189501ee1fa805903f201b450990251dbe01f404e814504da04ac00b87691426042c19a85ff163a0d2410a80ad025a0f7460e406d80b203640fc807b00da284c197801680f70fd40fc8a1300f609ec812913880f709b450980170ed20e943fe810b0f9201ec120406d84da284c0728769074a19f43fe810b15721f2403d8f4f148501a6126814680bf005c06081968083153c1a1402b8672056c7ae8e3b006201cc0568edf097e0dfc7058c6709460462012cbd7004a11a42ec4027887e2d2c119401f80e61414145401781ca01cc4fd80f9020a045c0c9819f003e29fc028807b15261d843a8915b150e286400b8027086a1cbc282821113560104031825d04be30a44648458804f03e4082819f15261d848ad8a190ea22a1c03d858d1236245c545913b02f61b4c01384e713b6109c39483cd081e208440e87a110fa01b407d90b71c3602bc21785cd0b9617dc1cd877f090a1ee2013c7610ea201ec2c6884d109e207441f879d10f2103c208806d01fe03ec85b8e1b03a6173474d85f7100e204c2db802b07b5005e00f8edf01ca03e400f8a7f00a22a4c08b8193004e3acc4fd819f020a1d843a88a8722b6286430580f100f601cc614838d07ba1cbc89d826700be119c783832d0afe01a42df818b0d1a005c248810d005a02841e483ba80bf084c0f8825a804f27ec08b819f01f2007c53f810501ca014454987610ea22a1c8ad8a190c163b7c75180fd0d1a009c0438170804f039407c8105022e007c53f8051152627ec03d819f0ec21d44543915b143203c47518edf01fa1a3400b83e708ce00b412780c51a0a009c0c583371c9644ec5328c27052605a43fa401f81ca007c0988a92803f017c01881050ec227ec072811708e603e454380df0bf2067c03b8f411dc61e7c1e688830c32160c33883c3003e109202fc14b057227ec77580f900ee017a0a5c315057203e42398a8701be045c0cf810513f601dc0998f4106723b8c3cd83cd0f4e3d740b6814b1511045e4da811702fa3f0c072411782fa04144da80f903fa27ec03b8073022e2a1c7288797105e3bec288818e822f045c0be80f913f601dc775805f0672014c07289b50a26060c02c411782fa03e44fd80771dd6017c19c815701ca26d42898a9303fa0dfc53281b9022e2a1a0dcc47302f9045e082876101f217e47288ee30f2e0f3408b8f5d09822a220bec157020a03944da851315261d8407c81fd13f601dc53f8edf18ba16343a8915b150e28640dc83150a9e0ce47ae8f51079a2a2c0c1836706fe0f745328215047e1f2c3e387c90fee1e7c3f7887d081a03ec0be87b5216d060e6148371030607ea0dcc0e501f226d44fd8edf00ee309c77583850731055e07c89fb00ee055c76f8c3082af03e44fd8077136a055c1c28eeb0372017a0abc0e5136a144c07c89fb00ee055c775805f00a60ce46148371030607bc02c81fb913e0bec30441ef81f207f40828a871ca23b8c3cd83cd0f4e3d747858a8882af26d407c89fb00ee055c0dcc0531861055e1cc80e482a7054c0ab8253036903964fd81051522039407c8947150d039623980e48037006c0dc40f5849a0162072c1051dbe33540f7902513f6039407a82891505039607c833501ca29fa0f1c0590196088c44e8aaf056a19e20ecd1dd00b107562fc8e1a8393167c0d080331e2d06661c28030826f035409b41978a9e00c20b1c44b0849057644e8058829b00441f941378a2218da01cc69d0071048e6218d1a823317a4095411385da37e4018410f8282))) (q (q (ReplayFast.packedGroup 6 0x17e69c805f057501d615c808522f6305c67a800b16aa1bb4403838d1c46391a02fcc2919c6020c1df400ba2f6305c8648cf4800b016400b8005000e0ae418a809d0016017400c90fd014a0ddc1ba81c102fe182413c89ca8017002c002801907ea372c1338e1500b209c412e89151f221f544078b5521fe0f741058162805f2d444a4400b800a001c15c8059005e002c00c8343030e029487e824d0c861492005c02f000a001c15c8343030e006402c8017000e0ae418a80a51ce6444490e90fd0016182402f837502fe1da44e58c810a124372017c059002e001400382b9062a0d9c12e87f30ffa1f9c017812d05aa0b3c32782930686061c8308f8d046e0a1a017c25d04ce016413880051bee00646e591111c2a24542d98f9116ca1f3c0ef819b0f82306c10d8cb4800b001401784ab084a128423991ca805f00141fa800705720c5400b805904e209ec017815d015a027402e8ff711422ff425480651e8e11140228377038205fc1478346805f016413d80cb000a001c15c8267013a3fdc01786b7119e12a433c84250dce15fc0c6402f80b209c4003905f00f2319a002c02f04be099c1fa800705720164138809d030e0ce417d82230442001403a908b023e47e46024075857200140328f47088a0114090821e808b34ec67c86a71a610016022807f000900be0ae821507ea001c15c831506ce097400b87f30ffa1f243f3809d030e0e3403a812d059e0b5410682930c9e18cc5e78f8d0972006408d823b047a00bc023809300f635b203ac0070572027402c827104ba0ce417d868f00ea1af433681e2813b242c00340938c9e294404983a709c6201c4058871029e16142c587bd0b96344a049c64f1a862cd46a280e119f501d682f8c1700ea01e61fa8085182e33d47c887d51036203c5aa917b082633041eb845b02c101d66fb8c391836303c6128135186501c666686f9198d01a6150824d02b2079444f4007800e006201cc0ef18fd003678e82f0800f014c0188079001a0b64173803904be001c6e58e1519be027437a86330cb243fc00390fd025a0164126807100ba0504034801680e30164003824f049a050402390fd05ce0b641a08071014d00e6018800d05ce0b6403c80391b9643f448a8cdf05ee1bd201cc00d00f200c413780d5015a0b9c16c831500b200e434e833700ba3e3470488910ca601d4046c2bb18522bb469e40758162005a01cc00d00f200c4137804301aa0b9c16c8039068201d417a8285011a012c053408d8aee0aec69e87431a1100360468031001a097c003807900b208641268671006219d401882db21fa029c33b81b5043a0d02046c00d04be001c6e58df700f2027437a808d057e025c87f408d801a00c403c800700b2093437a809d05e2097c70a90fd1b963ecc04983371f5e02342a781b2812700e41e18aac811b306c5b38c2e801b00c403c800d05b60234028826f015a0c5400b805901aa024c02e866f015e02c60d981d7163a051a057c121054e089445e409384de035416d80931f66029e0d981cb1869024e06980c503860d04090807502b101460d18d34801b01e4028800d18510146018808d00ca0afc03c82f100b2024c17d80cb16123e340284093a1fe442c04e90c91229023603c844f04dd003661b8c351862306c61c8c230d461bec32a8887111e388c3d1828d0b660924123886b001a2d0400b407980620b5c17182e500b2099c12e82711bee02bc03c808d014e024c7c887d50f2601dc05a40af981e30e46188c37186a309460d87d31845029e6808167196d02366b38167199501e663f81671929007602c8a43003901d68878058803b06cc00e402383ae402401140739e4a03b438c40718b3a081a034c0690692075a036c07d0031019e25b850518a9004e21f813907860584009806d01d6019a037c22b074901b6023822680a30b6416d8f9d096e1b5c7d78101224a02e424d81e51cf24572026c19d002a071a015c3dd0255007600b81d7028e008c0e591688033005c0ff8051046a00ac50a810313263c2440087ff0f3e20c443c801914260ccc50183c304c62c2c7288f3303a90066028802b142a005c4c98f0910021ebc1bc810303fe01340188edb0266092c507801913de00744fa838d035e03dc7a88af0803b1a743ff88790ffa1e9c46f88e3020608d4382872f141628246bf801c803301440158993142a005c78488010f5e00c41258a0f02663b6c0ff82f502920ce400c8cbb01ea426c4d0404d942a005c4c98f0910021ebc1bc88df020607fc02689ef0292006407a8a0111d2283c4768175246a0ed478f80af025e036c06f839a803328547848801020608d460f89f50696006412180dd01be01648f28a0902ea290c0ca8a0f08e609d2026ca15002e264c1bc810303fe08d4347833700da33fc60f89f5052605e41a58e4b0222090c06e80df00b601648f28a09009a2f02036c37d01ea0a8446581e506b900ae039805100560d9c68880d50a3e0162015c235002e07fc77f880110621da4037802b020609cc03c806d140500ae06a806f002e08d42a7851100b209dc0388edf005628da038c235002e07fc77f8801106201b6039813708e6109c11a806d020500ae0818a0300f230a4613802b163901be00b8327032d016e00a89bc80a33ecc02d834300a204c4501405b80de0e041b38031002e) (ReplayFast.packedGroup 6 0x18bc00d81b30111006e6148d3d22020aea008c0370b3e1b042cc81bf004e0574065890d09060624229809a801f242c1468011001a00041a08031003201140c883f5008e003c03c801b04be012c00e807318520aec0e180350049006e000800f000e011c03c8011001a0644137802f001e035c0e1806a8023001c00b83150b06085400d90ad003201bc897823c801b00040208367000e009c0c881bf17de04b418a858307ea0974133828d002e0f840068193035206ec1bf81b11f8e188c00c82f50b3207e4008839d077e1ff4403880b0f921f9c3df8871047a0b5402a8215013a02ac0a68d531a9e228c67e400d800e005c000804106ce04b40df831503221fcc3fe87e7059e0a4c00686b90b32167c0168749019607447e384a1007608142f0402d8b3e166435c8165090606f42f0400d841e0006003802d037e0004450890b0d8200ca000c02d001a001c0df80010146009c067802d0682067402f815305fe02040038027032212ec78981ab055a00bc052402d800e009c00080cf04ce06640c981bf032209747e386230b32167c01c8c1722f602143da8cf48003001c0df802d00921b0400088a10067001c2cf80270dae3e740548033037a029a024c007037e009c01680650b3e1664000819107ea0974133807500923f1c01cc2fb096e3e74054807f20f100b64858001802e00b4000800d800e06fc05b80370b3e166435c8027032212dc006808720f206f42de80ae8003001c0df802700320c542c183f506ce018c3f987fd051a097413387c90482000403b8038800333146a18d691a1e00046804039800e009c1fa803902ce32fc8f08098805b00b41a08007037e020c00c90ad002e0c542c181dd0ffa1f241208051011606ca016c007037e00640138017062a160c0c8836704ba1fcc3fe87c904820a3403283f5097611040168167196e332c66186a7197d00b60fc8017005a0772003c191000d00f615c803c806301640348030801b003401840af8392016201dc03b00b10206018808100b102b615c80be81570ae471a40a985724312053c2b90301029605e803081471334018409f80b20ae429240338066016204ec3dd00b1024e5218058810f32b401840839fde00c203fc25900b101ee7e2803080f303a402c40739e4a0162038c2b910dd018e16b803080bf0a8c018405b84fe0162023c13b0061011616c803080830b8c0184037866e00c2017c24f00b1003e0a18030800f00140078006805b00640b78297020d001e0028059003201040038019002e0cbc11c827107ea33dc694802d1a3631cc35384451a3d00b62278238804b027c02240218182005a003c007000a003e01b800b802e0cbc00c400784ba099c003800b22060fd4002801700b2006413881a5064a346c694800f19ed002e005825d04ce001c00286c90946005c02c801904e206941928a71184e349c6948cf71a423e4420987d51a3a206c3f140139a5233dc6458d1b001f3e443e6800e8017001c133825d00b20fd40028271002e03046138d271a5233dc6918c8b1f221f5440d880f16aa346c2098d1d0fc63484252869e800f00c4002805b0062001c17480050d3d001e12e826700b2001414d8a13220a069434f82dd000e392c2978221078a050c14c843f13e1001e5288271111a38246938d2919ee34ac6838d1d0c660ea2002c0530016144400382b9000a002c0098025057e027401681eb00e61bfc289833900da0354335868f186200843144025813a0014009800b000e0ae40128d390156017c06a815c804b144c5568377002d004e0058511000a002c04e8267004a0afc12e8013024e194c09580e701860a443a28268804b0014133800b013a09740128013037606c40d4812b01a203ac14e802e802706ec0d484af20c2004a012c00b06fe099c002809d0a262ab400385111bb2011c03186b70d7a197c08c8459003e45744c7802480c7099c0058dd9000e001404e8513155a09741bf804709461adc267812b087e2f0402c4047857212d47058c1718ce2ddc0b380708017002c04e805d000e011c0f58017003201b44e981c0808f002c04e805d000a001c15c825502e62ab461482bb1a76173401a805f02ba097c02c844504e20112005c0070572002c04e8063057e12bc16384ab008e3e34135811b0971018e04e84eb00f1002e1b3800b00c60014015c02b00b1018e18a8215002e00640368ee50fe5002e04e80790dda1dac3349167000a001c15c805904ce0ce412e8df70056018c17d81f1001501e6002800704aa2ab43b082b904ba0e340948367062a005c02c8019067222c401587fd1002085414082fb06021f243d7823b03ea2f3c10b8177039e3d9a02fc2bb185200d402f40739ac630cc2048d6a805b30dc6b884091acd001602980048023021c6a54005800a035400880050a220f0c22c8473084a01cc03c813f0272001c15c845716d602a42e28185005a0f8c0e28561094e06347378a79067a1d1c2454011800a0f0c212807300f2001c15c81a9036206ec00881f708e6116405180a9097e01641438b51082e42f203cc13f000e0ae476b8e0903b616b461f81b1113901ce03c83c3084a00142889087211e11cc6ec8007057209741bf8cb300b201cc19c40798786109400280071c1215fc0ed830105720d0c065815d035a12ec467818d0b8204da017c02f00b1)) (q (ReplayFast.packedGroup 4 0xe743fe87c9047a085401540038fba00140009025006e000c12f84450141000e00187dd000a0004812808f000f071c013826f00b603d4241801f1829000e3ee8005000240940478019002e00240138583062a0d9c0cc80410fe61ff43e4824100da019c03d40018002108c0034001800200340074001800e00240018001004e064400b8019065e0fd468d8c730015003e003800900060004048400d80060004003800902260054013819107ea005c010804d1a52346468d807106ee31cc07a88ad0b6633da005cd191a5234ac37d80968007001c004826704ba001c013819117de00041fa828d0016004a000c0070846003400380270322000400180d508ae0574237802f001e1ae40878fc7027e081a007c00311ba0002001c0070002003c35c80110036000c02180ad1f8d000e00d8011000e06fc006800f03d21a7400b8001062a009c0c883f504de0f8404f846f00b630a469d8d3d0576338c3f98c8d1a1234d40148483133e082402788010c6634cc3678807103e344c18581150df2000c04a84e680370044003800f0b320034000819102ba0734021803c8023001c0df800d001e07a434e801700020c542c1819107ea0114008801b04be024c13e808d0046051a00dc00f0032001c0df800d03d21a74013819107ea09bc07a81550342) (ReplayFast.packedGroup 2 0xb8003000200fc00b8019000601f4197805680071f740028001204a1ae40018fc70012001c06a8043015a457c01e40078fba001400090250016017400340098fba00140009025001601740018053002e0024030806d155a0ddc028400b8fba00140008019002e160c18a836703fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26778 : (runProg 6 (evenMask 217) (s26778,get4 s26778 0) p26778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h12 h18 h48 h76 h82 h84 h86 h88 h96 h102 h104 h106 h108 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z5267 u84 84) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1828,(R Z6683 u108 108),Z1828,Z1828⟩,(R u127 Z2837 127)⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3830,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R Z5714 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z6891,Z2083,Z2083⟩,(R u63 Z3030 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4456 u48 48) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R (R Z6036 u18 18) u82 82),Z1375,Z1375⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z7197 u18 18) u82 82) u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3199⟩,⟨⟨(R u79 Z646 79),(R (R Z4890 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1535 86),(R (R Z6219 u18 18) u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2645,Z7421,Z2645,Z2645⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5487,Z960,Z960⟩,⟨(R u104 Z1857 104),(R (R Z6748 u18 18) u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u104 (R u88 Z2895 88) 104)⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,Z5774,Z1262,Z1262⟩,⟨(R u106 Z2169 106),Z6971,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3083⟩,⟨⟨(R u65 Z446 65),(R Z4550 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1402 12),Z6128,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7232 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3225⟩,⟨⟨Z692,Z5105,Z692,Z692⟩,⟨Z1629,(R Z6276 u108 108),Z1629,Z1629⟩,⟨Z2690,(R Z7647 u108 108),Z2690,Z2690⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5547 u48 48) u112 112),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6819,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u86 Z281 86),Z4042,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1294,Z5856,Z1294,Z1294⟩,⟨Z2197,(R (R Z7044 u18 18) u82 82),Z2197,Z2197⟩,Z3115⟩,⟨⟨(R u106 Z504 106),Z4690,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6168,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2533 113),(R (R Z7249 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z719,Z5154,Z719,Z719⟩,⟨(R (R Z1737 u38 38) u42 42),Z6548,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R Z7707 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1998 u40 40),Z6845,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u106 Z2997 106)⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1324,(R (R Z5964 u18 18) u82 82),Z1324,Z1324⟩,⟨Z2300,(R (R Z7176 u18 18) u82 82),Z2300,Z2300⟩,(R u127 Z3162 127)⟩,⟨⟨(R u12 Z576 12),(R (R Z4764 u48 48) u112 112),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1496,(R (R Z6194 u18 18) u82 82),Z1496,Z1496⟩,⟨(R Z2593 u82 82),(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z745 79),(R Z5222 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1800,Z6607,Z1800,Z1800⟩,⟨(R u86 Z2788 86),(R Z7787 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1838,Z6703,Z1838,Z1838⟩,(R u127 Z2850 127)⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3843,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5739 u48 48) u96 96) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2105 u42 42),(R (R Z6904 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4490,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1387,Z6080,Z1387,Z1387⟩,⟨(R u102 Z2382 102),(R (R Z7216 u18 18) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3209⟩,⟨⟨(R u79 Z657 79),(R (R Z4900 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1545,(R (R Z6224 u18 18) u82 82),Z1545,Z1545⟩,⟨Z2664,Z7433,Z2664,Z2664⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z5504 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,(R (R Z6753 u18 18) u82 82),Z1885,Z1885⟩,(R u88 Z2903 88)⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5783 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u106 Z2179 106),Z6986,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3091⟩,⟨⟨(R u65 Z452 65),(R (R Z4576 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z6136,Z1407,Z1407⟩,⟨(R u49 Z2511 49),(R (R Z7236 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3229⟩,⟨⟨Z703,Z5130,Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u84 84),Z7663,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3437⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3730,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1046 u22 22),(R (R Z5573 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1960 102),Z6825,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u86 Z287 86),Z4142,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1301,(R (R Z5863 u48 48) u112 112),Z1301,Z1301⟩,⟨Z2230,(R (R Z7050 u18 18) u82 82),Z2230,Z2230⟩,(R Z3121 u108 108)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4710 u48 48) u112 112),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1470,(R (R Z6175 u18 18) u82 82),Z1470,Z1470⟩,⟨(R u113 Z2540 113),(R (R Z7255 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z723,(R (R Z5168 u48 48) u112 112),Z723,Z723⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6556,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2753,(R Z7723 u108 108),Z2753,Z2753⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5661 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 Z2006 104),Z6852,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u106 Z3003 106)⟩,⟨⟨(R u79 Z340 79),(R Z4250 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1333,Z5992,Z1333,Z1333⟩,⟨Z2327,(R (R Z7182 u18 18) u82 82),Z2327,Z2327⟩,(R u127 Z3166 127)⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1501,(R (R Z6199 u18 18) u82 82),Z1501,Z1501⟩,⟨(R u49 Z2597 49),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z749 79),(R Z5232 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,Z6616,Z1811,Z1811⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7793,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1844 u40 40),Z6719,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2870⟩,⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z5748 u48 48) u96 96) u112 112),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2112 106),(R (R Z6909 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z414 1),(R Z4514 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R (R Z6102 u18 18) u82 82),Z1392,Z1392⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z7223 u18 18) u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3216⟩,⟨⟨Z669,(R Z5063 u84 84),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6228 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2668,Z7633,Z2668,Z2668⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5521 u96 96),Z969,Z969⟩,⟨(R Z1896 u38 38),(R (R (R Z6759 u18 18) u82 82) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2920 49)⟩,⟨⟨(R Z268 u22 22),Z3923,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1283,Z5788,Z1283,Z1283⟩,⟨(R (R u106 Z2183 106) u108 108),Z7006,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3096⟩,⟨⟨(R u12 Z470 12),Z4586,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1412,Z6148,Z1412,Z1412⟩,⟨(R u113 Z2525 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3235 63)⟩,⟨⟨Z709,Z5137,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6448,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z7683,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R (R Z5583 u48 48) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6830,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z2978⟩,⟨⟨(R u102 Z291 102),(R (R Z4174 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1310 u18 18),(R (R Z5871 u48 48) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2240 u108 108),Z7080,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z4716 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R (R Z6184 u18 18) u82 82),Z1480,Z1480⟩,⟨(R u49 Z2546 49),(R (R Z7262 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5187 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,Z6572,Z1782,Z1782⟩,⟨(R Z2775 u22 22),Z7727,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3521⟩⟩,⟨⟨⟨Z147,Z3813,Z147,Z147⟩,⟨Z1129,Z5686,Z1129,Z1129⟩,⟨Z2029,(R Z6875 u108 108),Z2029,Z2029⟩,(R u106 Z3007 106)⟩,⟨⟨(R u79 Z346 79),Z4374,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1339 u82 82),Z6000,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2343,(R (R Z7186 u18 18) u82 82),Z2343,Z2343⟩,Z3183⟩,⟨⟨(R u12 Z589 12),(R Z4838 u96 96),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1507,(R (R Z6204 u18 18) u82 82),Z1507,Z1507⟩,⟨(R u113 Z2622 113),(R (R Z7290 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u79 Z753 79),(R Z5245 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,Z6659,Z1815,Z1815⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7846 u108 108),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,(R (R (R Z5460 u48 48) u96 96) u112 112),Z923,Z923⟩,⟨(R u104 Z1850 104),Z6728,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨(R u1 Z213 1),Z3863,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1242,(R Z5752 u96 96),Z1242,Z1242⟩,⟨Z2121,(R (R Z6914 u18 18) u82 82),Z2121,Z2121⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4538 u48 48) u96 96) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1397 12),Z6112,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7227 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3220⟩,⟨⟨Z688,(R Z5072 u84 84),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6255,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2681,Z7639,Z2681,Z2681⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z5532 u96 96),Z990,Z990⟩,⟨(R u102 Z1905 102),(R (R Z6763 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u49 Z2932 49)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4010,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1288,(R (R Z5833 u48 48) u112 112),Z1288,Z1288⟩,⟨(R u106 Z2187 106),(R (R Z7040 u18 18) u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3106⟩,⟨⟨(R u106 Z492 106),Z4642,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6156,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R (R Z7245 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3244 63)⟩,⟨⟨Z715,(R Z5146 u96 96),Z715,Z715⟩,⟨(R (R Z1733 u38 38) u42 42),Z6527,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z7688,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R (R Z5628 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u102 Z1975 102),Z6838,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2990 u42 42)⟩,⟨⟨(R u15 Z302 15),(R (R Z4210 u84 84) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1317,Z5959,Z1317,Z1317⟩,⟨(R u12 Z2252 12),Z7150,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z556 79),Z4754,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R (R Z6188 u18 18) u82 82),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R (R Z7268 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z741 15),Z5191,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1789,Z6587,Z1789,Z1789⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7760 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3536⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3823,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1154 u24 24),(R (R Z5704 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2063 104),Z6880,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z3013⟩,⟨⟨(R Z374 u24 24),(R Z4426 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,Z6023,Z1364,Z1364⟩,⟨Z2348,(R (R Z7191 u18 18) u82 82),Z2348,Z2348⟩,Z3194⟩,⟨⟨(R u15 Z621 15),(R Z4858 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R (R (R Z6214 u18 18) u82 82) u108 108),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z7332,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3321⟩,⟨⟨(R u15 Z760 15),(R (R Z5258 u84 84) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z6670,Z1821,Z1821⟩,(R u63 Z2814 63),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5273 u48 48) u84 84) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1832,(R Z6684 u108 108),Z1832,Z1832⟩,(R u127 Z2846 127)⟩,⟨⟨(R Z189 u76 76),Z3831,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1162 88),(R Z5715 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,(R Z6896 u108 108),Z2095,Z2095⟩,(R u63 Z3031 63)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4458,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1376,Z6063,Z1376,Z1376⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R Z7199 u18 18) u82 82),(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,Z3200⟩,⟨⟨(R u79 Z647 79),(R (R Z4894 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R (R Z6220 u18 18) u82 82),Z1536,Z1536⟩,⟨Z2647,Z7426,Z2647,Z2647⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R Z5495 u48 48) u112 112),Z961,Z961⟩,⟨(R u104 Z1863 104),(R (R Z6749 u18 18) u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u88 Z2898 88)⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,(R (R Z5775 u48 48) u112 112),Z1264,Z1264⟩,⟨(R u106 Z2170 106),(R Z6977 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3085⟩,⟨⟨(R u65 Z447 65),Z4566,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1404 12),Z6131,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3226⟩,⟨⟨Z694,(R (R Z5111 u48 48) u112 112),Z694,Z694⟩,⟨(R Z1630 u24 24),Z6343,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2694,Z7649,Z2694,Z2694⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5548,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6820,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u102 Z282 102),Z4046,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1295,(R (R Z5857 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2212,(R (R Z7045 u18 18) u82 82),Z2212,Z2212⟩,(R Z3118 u108 108)⟩,⟨⟨(R u106 Z505 106),(R (R Z4694 u48 48) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z6170 u18 18) u82 82),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z720,Z5155,Z720,Z720⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6551 u108 108),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2744 113),Z7710,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1110 86),(R Z5653 u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2001 u40 40),Z6846,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2998⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4239 u48 48) u84 84) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1326,Z5971,Z1326,Z1326⟩,⟨Z2313,(R (R Z7177 u18 18) u82 82),Z2313,Z2313⟩,(R u127 Z3163 127)⟩,⟨⟨(R u12 Z578 12),Z4767,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1497,(R (R Z6195 u18 18) u82 82),Z1497,Z1497⟩,⟨Z2594,(R (R (R Z7283 u18 18) u82 82) u108 108),Z2594,Z2594⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z746 79),(R (R Z5224 u84 84) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1801,(R Z6611 u108 108),Z1801,Z1801⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7788 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1839 u40 40),Z6712,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u127 Z2852 127)⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3845,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5743 u48 48) u96 96) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2107 u42 42),(R (R Z6905 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4498 u48 48) u112 112),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,(R Z6084 u108 108),Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R (R Z7217 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3210⟩,⟨⟨(R u79 Z658 79),(R Z5059 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1546 86),(R (R Z6225 u18 18) u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2665,Z7436,Z2665,Z2665⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R (R Z5505 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1892 u38 38),(R (R Z6754 u18 18) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u104 (R u88 Z2904 88) 104)⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1274,(R (R Z5784 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u106 Z2180 106),Z6989,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3093⟩,⟨⟨Z455,Z4578,Z455,Z455⟩,⟨(R u12 Z1408 12),Z6139,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u49 Z2514 49),(R (R Z7237 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3232 63)⟩,⟨⟨Z706,(R (R Z5134 u48 48) u112 112),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6431 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u84 84),(R Z7678 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3439⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨(R Z1048 u22 22),(R (R Z5577 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6826,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u102 Z288 102),(R Z4146 u96 96),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1304,(R (R Z5864 u48 48) u112 112),Z1304,Z1304⟩,⟨(R Z2236 u108 108),(R (R Z7051 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3122 u108 108)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4712 u48 48) u112 112),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1471,(R (R Z6176 u18 18) u82 82),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R (R Z7256 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z727 15),Z5171,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6559,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2755,(R Z7724 u108 108),Z2755,Z2755⟩,Z3514⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5668 u48 48) u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2009 104),Z6853,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3004⟩,⟨⟨(R u79 Z341 79),(R (R Z4354 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1335 u82 82),Z5994,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2339,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2339,Z2339⟩,Z3175⟩,⟨⟨(R u12 Z585 12),Z4816,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1503,(R (R Z6200 u18 18) u82 82),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R (R Z7287 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z750 79),(R Z5234 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,Z6623,Z1812,Z1812⟩,⟨(R u102 Z2796 102),Z7794,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1845 104),Z6720,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2881 u24 24)⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R (R Z5749 u48 48) u96 96) u112 112),Z1235,Z1235⟩,⟨(R u106 Z2113 106),(R (R Z6911 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z415 1),(R Z4530 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z6103 u18 18) u82 82),Z1393,Z1393⟩,⟨(R u106 Z2393 106),(R (R Z7224 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3217⟩,⟨⟨Z671,(R (R (R Z5069 u48 48) u84 84) u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6230 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2671,Z7634,Z2671,Z2671⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,Z5522,Z978,Z978⟩,⟨Z1897,(R (R Z6760 u18 18) u82 82),Z1897,Z1897⟩,(R u49 Z2921 49)⟩,⟨⟨(R Z269 u38 38),Z3978,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1285,(R (R Z5824 u48 48) u112 112),Z1285,Z1285⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z7028 u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3097⟩,⟨⟨(R u12 Z471 12),Z4626,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1413 12),(R Z6151 u108 108),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2526 113),(R (R Z7242 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3237 63)⟩,⟨⟨Z712,(R Z5138 u96 96),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6482,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z7684,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z5604 u48 48) u96 96) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6834 u108 108),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R Z2986 u42 42)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4176 u48 48) u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1311,Z5872,Z1311,Z1311⟩,⟨Z2241,Z7107,Z2241,Z2241⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z4718 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R (R Z6185 u18 18) u82 82),Z1482,Z1482⟩,⟨(R u49 Z2547 49),(R (R Z7263 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z5188 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,Z6579,Z1786,Z1786⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7736 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3522⟩⟩,⟨⟨⟨Z153,Z3814,Z153,Z153⟩,⟨Z1141,(R (R Z5694 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6876 u108 108),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u106 Z3008 106)⟩,⟨⟨Z349,(R Z4378 u96 96),Z349,Z349⟩,⟨(R Z1340 u82 82),Z6008,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2344,(R (R Z7187 u18 18) u82 82),Z2344,Z2344⟩,Z3185⟩,⟨⟨(R u12 Z590 12),Z4848,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1510,(R (R Z6210 u18 18) u82 82),Z1510,Z1510⟩,⟨(R u113 Z2623 113),(R (R Z7291 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3317⟩,⟨⟨(R u79 Z755 79),(R (R Z5247 u84 84) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z6660,Z1817,Z1817⟩,⟨Z2806,(R Z7847 u108 108),Z2806,Z2806⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5469 u48 48) u112 112),Z940,Z940⟩,⟨(R u104 Z1851 104),(R (R Z6731 u18 18) u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5763,Z1254,Z1254⟩,⟨Z2135,(R (R Z6915 u18 18) u82 82),Z2135,Z2135⟩,Z3068⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4539 u48 48) u96 96) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,Z6119,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7228 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3221⟩,⟨⟨Z689,Z5101,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6256,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,Z7641,Z2684,Z2684⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z5538 u48 48) u96 96) u112 112),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z1906 102),(R Z6774 u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2940 113)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4026,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1289,(R (R Z5834 u48 48) u112 112),Z1289,Z1289⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z7041 u18 18) u82 82),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3108⟩,⟨⟨(R u106 Z495 106),Z4674,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6159,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2530 113),(R (R Z7246 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3247 63)⟩,⟨⟨Z716,(R Z5147 u96 96),Z716,Z716⟩,⟨(R (R Z1734 u38 38) u42 42),Z6536,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R Z7692 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R (R Z5639 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1977,Z6839,Z1977,Z1977⟩,(R Z2991 u42 42)⟩,⟨⟨(R u15 Z305 15),(R Z4214 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1318,Z5960,Z1318,Z1318⟩,⟨(R u12 Z2262 12),(R Z7165 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z557 79),Z4756,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R (R Z6190 u18 18) u82 82),Z1493,Z1493⟩,⟨(R u113 Z2570 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z742 79),Z5192,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z6588,Z1791,Z1791⟩,⟨Z2781,(R Z7762 u108 108),Z2781,Z2781⟩,Z3553⟩⟩,⟨⟨⟨Z160,Z3826,Z160,Z160⟩,⟨(R u88 Z1156 88),Z5706,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6881,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,Z3018⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4430,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,Z6031,Z1369,Z1369⟩,⟨Z2358,(R (R Z7192 u18 18) u82 82),Z2358,Z2358⟩,Z3195⟩,⟨⟨(R u15 Z622 15),(R (R Z4864 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1519,Z1519⟩,⟨(R u113 Z2634 113),(R Z7338 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3323⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z5264 u48 48) u84 84) u96 96) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,Z6672,Z1822,Z1822⟩,(R u63 Z2815 63),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5274 u84 84),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1833,(R Z6688 u108 108),Z1833,Z1833⟩,(R u127 Z2847 127)⟩,⟨⟨(R Z190 u84 84),Z3832,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1165 88),(R Z5716 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2102,Z6898,Z2102,Z2102⟩,(R u63 Z3036 63)⟩,⟨⟨(R u88 Z391 88),Z4466,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1377,Z6071,Z1377,Z1377⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7201 u18 18) u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3201⟩,⟨⟨(R u79 Z648 79),(R (R Z4898 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1543 86),(R (R Z6222 u18 18) u82 82),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2654,(R Z7429 u108 108),Z2654,Z2654⟩,Z3347⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R (R Z5499 u48 48) u112 112),Z962,Z962⟩,⟨(R Z1868 u108 108),(R (R Z6751 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u104 (R u88 Z2901 88) 104)⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1265,(R (R Z5779 u48 48) u112 112),Z1265,Z1265⟩,⟨(R u106 Z2171 106),Z6978,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3086⟩,⟨⟨(R u65 Z449 65),(R (R Z4574 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,Z6132,Z1405,Z1405⟩,⟨(R u49 Z2509 49),(R (R Z7234 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3227⟩,⟨⟨Z695,Z5114,Z695,Z695⟩,⟨(R Z1631 u24 24),Z6348,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2695 u84 84),(R Z7655 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u22 22),Z5550,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6821,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4122 u84 84),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1298,(R (R Z5858 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2214,(R (R (R Z7048 u18 18) u82 82) u108 108),Z2214,Z2214⟩,Z3119⟩,⟨⟨(R Z506 u76 76),(R (R Z4696 u48 48) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1447,(R (R Z6172 u18 18) u82 82),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3252 127)⟩,⟨⟨Z721,Z5156,Z721,Z721⟩,⟨(R u106 Z1752 106),(R Z6552 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),Z7711,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1111 86),(R (R (R Z5659 u48 48) u96 96) u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2002 u40 40),Z6847,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u106 Z3001 106)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1327,Z5982,Z1327,Z1327⟩,⟨Z2318,(R (R Z7178 u18 18) u82 82),Z2318,Z2318⟩,(R u127 Z3164 127)⟩,⟨⟨(R u12 Z579 12),(R Z4770 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1499,(R (R Z6196 u18 18) u82 82),Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z747 79),(R Z5225 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z6612 u108 108),Z1808,Z1808⟩,⟨(R u102 Z2793 102),(R Z7789 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1841 u40 40),Z6713,(R Z1841 u40 40),(R Z1841 u40 40)⟩,Z2855⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨(R u88 Z1218 88),(R Z5744 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),(R (R Z6906 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4500 u48 48) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1389,Z6087,Z1389,Z1389⟩,⟨Z2384,(R (R Z7218 u18 18) u82 82),Z2384,Z2384⟩,Z3213⟩,⟨⟨(R u79 Z659 79),(R Z5061 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1549 u96 96),(R (R Z6226 u18 18) u82 82),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2666,Z7488,Z2666,Z2666⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5510 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1893 u38 38),(R (R Z6755 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u104 (R u88 Z2905 88) 104)⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1280,(R (R Z5785 u48 48) u112 112),Z1280,Z1280⟩,⟨(R u106 Z2181 106),Z6997,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3094⟩,⟨⟨Z459,Z4582,Z459,Z459⟩,⟨(R u12 Z1410 12),Z6140,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2518 49),(R (R Z7238 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3233 63)⟩,⟨⟨Z707,Z5135,Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u84 84),(R Z7679 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1051 86),(R (R Z5581 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6828,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z2961⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4150,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1307,(R (R Z5869 u48 48) u112 112),Z1307,Z1307⟩,⟨(R Z2237 u108 108),(R (R Z7052 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u15 Z525 15),(R (R Z4713 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1478,(R (R Z6182 u18 18) u82 82),Z1478,Z1478⟩,⟨(R u49 Z2543 49),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z728 15),Z5178,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6563,Z1765,Z1765⟩,⟨Z2764,(R Z7725 u108 108),Z2764,Z2764⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R u86 Z1122 86),Z5671,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 Z2010 104),Z6854,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u106 Z3005 106)⟩,⟨⟨(R u79 Z343 79),(R (R Z4356 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1336 u82 82),Z5996,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2341,(R (R Z7184 u18 18) u82 82),Z2341,Z2341⟩,Z3177⟩,⟨⟨(R u12 Z586 12),(R (R Z4822 u48 48) u112 112),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1504,(R (R Z6202 u18 18) u82 82),Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R (R Z7288 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z751 79),(R (R Z5236 u84 84) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z6628,Z1813,Z1813⟩,⟨(R u86 Z2797 86),Z7812,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z5309 u48 48) u84 84) u112 112),Z917,Z917⟩,⟨Z1847,Z6722,Z1847,Z1847⟩,(R (R Z2882 u24 24) u40 40)⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z5750 u96 96),Z1236,Z1236⟩,⟨(R u106 Z2115 106),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z424 1),(R Z4534 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1394,(R (R Z6104 u18 18) u82 82),Z1394,Z1394⟩,⟨(R u102 Z2394 102),(R (R Z7225 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3218⟩,⟨⟨Z676,(R Z5070 u84 84),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6231 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,Z7637,Z2678,Z2678⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z5528 u48 48) u112 112),Z979,Z979⟩,⟨(R u102 Z1899 102),(R (R Z6761 u18 18) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u49 Z2927 49)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3998,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1286,(R (R Z5828 u48 48) u112 112),Z1286,Z1286⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z7037 u18 18) u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3099⟩,⟨⟨(R Z484 u42 42),(R (R Z4634 u48 48) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u12 Z1414 12),(R Z6152 u108 108),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2527 113),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3238 63)⟩,⟨⟨Z713,(R (R (R Z5144 u48 48) u96 96) u112 112),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6503,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z7685,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R Z5606 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6835,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R Z2988 u42 42)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4178,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1314 u18 18),(R (R Z5886 u18 18) u82 82),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2250,(R Z7123 u108 108),Z2250,Z2250⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4720 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R (R Z6186 u18 18) u82 82),Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R (R Z7264 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z737 15),(R (R Z5189 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1787,Z6580,Z1787,Z1787⟩,⟨(R (R Z2777 u22 22) u38 38),Z7738,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3816,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1142,(R (R Z5698 u48 48) u112 112),Z1142,Z1142⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6877 u108 108),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u106 Z3010 106)⟩,⟨⟨Z353,(R (R Z4406 u48 48) u112 112),Z353,Z353⟩,⟨Z1341,(R Z6011 u108 108),Z1341,Z1341⟩,⟨Z2345,(R (R Z7189 u18 18) u82 82),Z2345,Z2345⟩,Z3189⟩,⟨⟨(R u12 Z591 12),(R (R (R Z4855 u48 48) u96 96) u112 112),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1512,(R (R Z6211 u18 18) u82 82),Z1512,Z1512⟩,⟨(R u113 Z2624 113),(R (R Z7292 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3318⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,Z6663,Z1818,Z1818⟩,⟨(R u63 Z2808 63),Z7850,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z5471,Z941,Z941⟩,⟨Z1854,Z6745,Z1854,Z1854⟩,Z2886⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,(R (R Z5764 u48 48) u112 112),Z1259,Z1259⟩,⟨(R u106 Z2167 106),(R (R Z6916 u18 18) u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3071⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4540 u48 48) u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z6120,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7229 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3222⟩,⟨⟨Z690,Z5103,Z690,Z690⟩,⟨(R Z1627 u24 24),Z6263,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2685,Z7642,Z2685,Z2685⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5540 u96 96),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1923,Z6781,Z1923,Z1923⟩,(R u113 Z2943 113)⟩,⟨⟨(R u86 Z276 86),(R (R Z4034 u48 48) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1291,(R (R Z5853 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2189,(R (R Z7042 u18 18) u82 82),Z2189,Z2189⟩,Z3110⟩,⟨⟨Z502,(R (R Z4678 u48 48) u112 112),Z502,Z502⟩,⟨(R (R Z1443 u76 76) u96 96),Z6163,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z7247 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z717,Z5152,Z717,Z717⟩,⟨(R Z1735 u38 38),Z6539,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2738 113),Z7694,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5643 u48 48) u112 112),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1989,(R Z6843 u108 108),Z1989,Z1989⟩,Z2992⟩,⟨⟨(R u15 Z308 15),(R Z4234 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1320,(R (R Z5962 u18 18) u82 82),Z1320,Z1320⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R Z7173 u18 18) u82 82),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u12 Z569 12),(R Z4757 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1494,(R (R Z6191 u18 18) u82 82),Z1494,Z1494⟩,⟨(R u113 Z2572 113),(R (R Z7270 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3264⟩,⟨⟨(R u79 Z743 79),(R Z5212 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,Z6591,Z1796,Z1796⟩,⟨(R u102 Z2782 102),Z7766,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3557⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3828,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 Z1158 88),Z5707,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6882,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,(R u63 Z3024 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4450,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,(R (R Z6034 u18 18) u82 82),Z1370,Z1370⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R Z7193 u18 18) u82 82),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,Z3196⟩,⟨⟨(R u15 Z634 15),Z4866,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1531 86),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2635 113),Z7345,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3324⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5265 u84 84) u96 96),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1826,(R Z6676 u108 108),Z1826,Z1826⟩,(R u63 Z2826 63),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5275 u84 84),Z811,Z811⟩,⟨Z1834,Z6695,Z1834,Z1834⟩,(R u127 Z2849 127)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3842,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1181,(R (R (R Z5728 u48 48) u96 96) u112 112),Z1181,Z1181⟩,⟨(R Z2104 u42 42),(R (R Z6901 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u104 Z392 104),(R Z4470 u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1381,Z6079,Z1381,Z1381⟩,⟨(R u106 Z2381 106),(R (R Z7215 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3208⟩,⟨⟨(R u79 Z656 79),(R (R Z4899 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1544 86),(R (R Z6223 u18 18) u82 82),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2660,Z7430,Z2660,Z2660⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z963,(R (R Z5503 u48 48) u112 112),Z963,Z963⟩,⟨Z1871,(R (R Z6752 u18 18) u82 82),Z1871,Z1871⟩,(R u104 Z2902 104)⟩,⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1268,Z5782,Z1268,Z1268⟩,⟨(R u106 Z2172 106),Z6984,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3087⟩,⟨⟨(R u65 Z450 65),(R (R Z4575 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1406 12),Z6135,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2510 49),(R (R Z7235 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3228⟩,⟨⟨Z702,(R Z5127 u96 96),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u84 84),Z7657,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1045 u22 22),(R (R Z5562 u48 48) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u102 Z1958 102),(R Z6824 u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u86 Z285 86),Z4138,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1300,(R (R Z5859 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2229,(R (R Z7049 u18 18) u82 82),Z2229,Z2229⟩,(R Z3120 u108 108)⟩,⟨⟨Z512,Z4701,Z512,Z512⟩,⟨Z1452,(R (R Z6174 u18 18) u82 82),Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z722,Z5167,Z722,Z722⟩,⟨(R u106 Z1753 106),Z6555,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2750,Z7722,Z2750,Z2750⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5660 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 Z2004 104),(R Z6851 u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3002⟩,⟨⟨(R u79 Z331 79),(R Z4242 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1330,Z5991,Z1330,Z1330⟩,⟨Z2319,(R (R Z7180 u18 18) u82 82),Z2319,Z2319⟩,(R u127 Z3165 127)⟩,⟨⟨(R u12 Z580 12),(R (R Z4773 u84 84) u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1500,(R (R Z6198 u18 18) u82 82),Z1500,Z1500⟩,⟨(R u49 Z2596 49),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z6615,Z1809,Z1809⟩,⟨(R u86 Z2794 86),Z7791,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1843 u40 40),(R (R Z6714 u18 18) u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2859⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5747 u48 48) u96 96) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2110 106),(R (R Z6907 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3051 127)⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨Z1390,Z6095,Z1390,Z1390⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3214⟩,⟨⟨(R u79 Z660 79),(R (R Z5062 u84 84) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6227 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2667,Z7567,Z2667,Z2667⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨(R Z967 u84 84),Z5519,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1894 u38 38),(R (R Z6758 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2912⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1282,Z5786,Z1282,Z1282⟩,⟨(R u106 Z2182 106),(R Z7004 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3095⟩,⟨⟨(R u12 Z460 12),Z4585,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1411 12),Z6147,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2524 49),(R (R Z7239 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3234 63)⟩,⟨⟨Z708,Z5136,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z7680 u108 108),Z2700,Z2700⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R (R Z5582 u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6829,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z2965⟩,⟨⟨(R u86 Z290 86),Z4166,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1309 u18 18),(R (R Z5870 u48 48) u112 112),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2238 u108 108),Z7070,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3124⟩,⟨⟨(R u15 Z530 15),(R (R Z4714 u48 48) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1479,(R (R Z6183 u18 18) u82 82),Z1479,Z1479⟩,⟨(R u49 Z2544 49),(R (R Z7261 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z730 15),(R (R Z5179 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,Z6568,Z1770,Z1770⟩,⟨(R Z2774 u38 38),(R Z7726 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3519⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3810,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5683 u48 48) u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u104 Z2013 104),(R Z6874 u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3006⟩,⟨⟨(R u79 Z344 79),Z4370,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1338 u82 82),Z5999,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2342,(R (R Z7185 u18 18) u82 82),Z2342,Z2342⟩,Z3182⟩,⟨⟨(R u12 Z588 12),Z4825,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1506,(R (R Z6203 u18 18) u82 82),Z1506,Z1506⟩,⟨(R u113 Z2621 113),(R (R Z7289 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,(R Z6656 u108 108),Z1814,Z1814⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7843 u108 108),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R Z5439 u48 48) u112 112),Z922,Z922⟩,⟨Z1848,(R Z6726 u108 108),Z1848,Z1848⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1241,(R Z5751 u96 96),Z1241,Z1241⟩,⟨(R u106 Z2116 106),(R (R Z6913 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4537 u48 48) u96 96) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,Z6107,Z1395,Z1395⟩,⟨Z2401,(R (R Z7226 u18 18) u82 82),Z2401,Z2401⟩,Z3219⟩,⟨⟨Z682,(R Z5071 u84 84),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6232 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2679,(R Z7638 u108 108),Z2679,Z2679⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5531,Z980,Z980⟩,⟨(R u102 Z1901 102),(R (R Z6762 u18 18) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u49 Z2930 49)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4006 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1287,(R (R Z5832 u48 48) u112 112),Z1287,Z1287⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7038 u18 18) u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3101⟩,⟨⟨Z491,(R (R Z4636 u48 48) u112 112),Z491,Z491⟩,⟨Z1424,Z6155,Z1424,Z1424⟩,⟨(R u113 Z2528 113),(R (R Z7244 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3241 63)⟩,⟨⟨Z714,(R Z5145 u96 96),Z714,Z714⟩,⟨Z1712,Z6519,Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z7687,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3463⟩⟩,⟨⟨⟨Z113,Z3746,Z113,Z113⟩,⟨(R u86 Z1059 86),(R (R Z5613 u48 48) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z1967 102),Z6836,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2989 u42 42)⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨Z1315,(R Z5934 u108 108),Z1315,Z1315⟩,⟨(R u12 Z2251 12),Z7133,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z555 79),Z4722,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R (R Z6187 u18 18) u82 82),Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z739 15),Z5190,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1788,(R Z6584 u108 108),Z1788,Z1788⟩,⟨(R (R Z2778 u22 22) u38 38),Z7739,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3817,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1153 u24 24),(R (R Z5702 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6878,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u106 Z3011 106)⟩,⟨⟨Z354,(R (R Z4408 u48 48) u112 112),Z354,Z354⟩,⟨Z1343,Z6019,Z1343,Z1343⟩,⟨Z2347,(R (R Z7190 u18 18) u82 82),Z2347,Z2347⟩,Z3191⟩,⟨⟨Z618,(R Z4857 u96 96),Z618,Z618⟩,⟨Z1513,(R (R Z6212 u18 18) u82 82),Z1513,Z1513⟩,⟨(R u113 Z2632 113),Z7299,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3320⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5257 u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1820,Z6667,Z1820,Z1820⟩,(R u63 Z2811 63),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5484 u48 48) u112 112),Z943,Z943⟩,⟨(R u104 Z1856 104),Z6746,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u88 Z2892 88)⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,Z5766,Z1260,Z1260⟩,⟨(R u106 Z2168 106),Z6960,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3074⟩,⟨⟨(R u65 Z441 65),(R Z4546 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1400 12),Z6123,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7230 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3224⟩,⟨⟨Z691,(R Z5104 u96 96),Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z6275 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2687,Z7643,Z2687,Z2687⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z995 u24 24),(R Z5541 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6818,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u113 Z2946 113)⟩,⟨⟨(R u102 Z277 102),(R (R Z4036 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1292,Z5855,Z1292,Z1292⟩,⟨Z2191,(R (R Z7043 u18 18) u82 82),Z2191,Z2191⟩,Z3112⟩,⟨⟨(R u106 Z503 106),(R (R Z4680 u48 48) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6164,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2532 113),(R (R Z7248 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z718,(R (R Z5153 u48 48) u112 112),Z718,Z718⟩,⟨(R Z1736 u42 42),Z6540,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2739 113),(R Z7700 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5647 u48 48) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1990,Z6844,Z1990,Z1990⟩,(R u106 Z2994 106)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4237 u48 48) u84 84) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1321,(R (R Z5963 u18 18) u82 82),Z1321,Z1321⟩,⟨Z2295,(R (R Z7175 u18 18) u82 82),Z2295,Z2295⟩,(R u127 Z3154 127)⟩,⟨⟨(R u12 Z574 12),Z4758,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1495,(R (R Z6192 u18 18) u82 82),Z1495,Z1495⟩,⟨(R u113 Z2575 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,Z6595,Z1799,Z1799⟩,⟨(R u102 Z2787 102),Z7767,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3560⟩⟩,⟨⟨⟨Z164,Z3829,Z164,Z164⟩,⟨(R u88 Z1159 88),(R (R (R Z5713 u48 48) u96 96) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z6884 u18 18) u82 82),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4454 u48 48) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R (R Z6035 u18 18) u82 82),Z1371,Z1371⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z7194 u18 18) u82 82),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,Z3197⟩,⟨⟨(R u79 Z645 79),(R (R Z4879 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1534 86),(R (R Z6218 u18 18) u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2636 113),(R Z7389 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3326⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5266 u84 84) u96 96),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1827,(R Z6679 u108 108),Z1827,Z1827⟩,(R u127 Z2834 127),Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26778 ok26778)
