import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s16074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297978763947629002798) (lf 57349) (lf 57349)) (node (lf 12349391012) (lf 1098955282677071880) (lf 12349391012) (lf 12349391012)) (lf 8389369885) (lf 3522847)) (node (node (lf 3020136461) (lf 9298167932724164952142) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669479) (lf 1062939679261065252) (lf 135802102669479) (lf 135802102669479)) (lf 16040911015) (lf 3342675)) (node (node (lf 85771907383428) (lf 909808494965243924) (lf 85771907383428) (lf 85771907383428)) (lf 125357547602052) (lf 1135043461982863588) (lf 11677491246)) (node (node (lf 778273) (lf 990896933328093234) (lf 778273) (lf 778273)) (lf 120410953375891) (lf 1056863) (lf 9297942723055982067736))) (node (node (node (lf 872488965) (lf 138550679928886) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 828739301008605196) (lf 26941055131661) (lf 26941055131661)) (lf 1827023) (lf 3522863)) (node (node (lf 9731956871) (lf 105014366601224) (lf 9731956871) (lf 9731956871)) (node (lf 16711688377) (lf 945863679390810160) (lf 16711688377) (lf 16711688377)) (lf 16040943819) (lf 3162467)) (node (node (lf 10330320810210796666888) (lf 105014366699556) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 129207314800843) (lf 70926621122665) (lf 702640709660016656)) (node (node (lf 8191210140627507527822) (lf 107759119622212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 12544308438262509879316) (lf 1958079) (lf 819740897712635932))) (node (node (node (lf 1105927) (lf 16643981396) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 8117477196528920117260) (lf 96218744414351) (lf 96218744414351)) (lf 1876131) (lf 3473729)) (node (node (lf 82209907356971112272592904) (lf 134148203995144) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980123805) (lf 882806687403638840) (lf 16980123805) (lf 16980123805)) (lf 16040943823) (lf 3375481)) (node (node (lf 10537361555) (lf 1062954526426628132) (lf 10537361555) (lf 10537361555)) (lf 5436383245) (lf 8389615675) (lf 105562780467216)) (node (node (lf 12953329817) (lf 111057050402890) (lf 12953329817) (lf 12953329817)) (lf 136354475983000) (lf 2105569) (lf 12885426220))) (node (node (node (lf 5033271307) (lf 8265105217603160948794) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 81369229557780) (lf 102816619585683) (lf 102816619585683)) (lf 7852564549) (lf 3195211)) (node (node (lf 12013723795) (lf 990868890211549196) (lf 12013723795) (lf 12013723795)) (lf 1581121) (lf 16443662515) (lf 3473791)) (node (node (lf 86322065875085) (lf 107758515421232) (lf 86322065875085) (lf 86322065875085)) (lf 999912930287337614) (lf 68727329366109) (lf 8265105194513416765456)) (node (node (lf 10773348923200854310916) (lf 115455701016658) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 53332555817045) (lf 3195157) (lf 138546787287084)))) (node (node (node (node (lf 1138821) (lf 9298023799943902789678) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 129749620490248) (lf 1400875) (lf 1400875)) (lf 139103322218653) (lf 3260709)) (node (node (lf 702640716170477700) (lf 1117015860944044116) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651826838) (lf 1098968476817162276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1621361843598311524) (lf 3424599)) (node (node (lf 5838675991) (lf 945837291984273428) (lf 5838675991) (lf 5838675991)) (lf 12027664488512300269574) (lf 138555110105316) (lf 16643981379)) (node (node (lf 778263) (lf 882810542673657912) (lf 778263) (lf 778263)) (lf 1089988771729391762) (lf 974943) (lf 10201235480))) (node (node (node (lf 1409392645) (lf 113262583201856) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 1062926485121531916) (lf 59926403964941) (lf 59926403964941)) (lf 106390194929471084095471648) (lf 3359031)) (node (node (lf 13892706443) (lf 105015306240008) (lf 13892706443) (lf 13892706443)) (node (lf 32439015923739) (lf 990900775847247920) (lf 32439015923739) (lf 32439015923739)) (lf 1941613) (lf 3342691)) (node (node (lf 12416393367) (lf 882810541331480612) (lf 12416393367) (lf 12416393367)) (lf 1053962173196812426) (lf 16712130805) (lf 864770297587662864)) (node (node (lf 6509830173) (lf 1098986069003329604) (lf 6509830173) (lf 6509830173)) (lf 12618104422856248573974) (lf 8658067553) (lf 136349911810076))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 1062926485121794060) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990891) (lf 3178821)) (node (node (lf 9731948684) (lf 860280996711710732) (lf 9731948684) (lf 9731948684)) (node (lf 138551351525532) (lf 1098979471933636664) (lf 138551351525532) (lf 138551351525532)) (lf 17181819116) (lf 3539321)) (node (node (lf 12550627475) (lf 105014769352746) (lf 12550627475) (lf 12550627475)) (lf 7315628101) (lf 16980599027) (lf 123154966773776)) (node (node (lf 1335331) (lf 111057654505546) (lf 1335331) (lf 1335331)) (lf 104576584825608357357961242) (lf 3187075) (lf 15033172012))) (node (node (node (lf 10403029131) (lf 8043744292016778559552) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620322978) (lf 7748515297854340235284) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15906676933) (lf 3408207)) (node (node (lf 1220629) (lf 1062926485121916940) (lf 1220629) (lf 1220629)) (lf 96718788228421268019740704) (lf 16846315699) (lf 878297594512916496)) (node (node (lf 88521223348365) (lf 120959097602096) (lf 88521223348365) (lf 88521223348365)) (lf 5436465169) (lf 14020102025498824900700) (lf 783709901133545496)) (node (node (lf 1368103) (lf 120959097700444) (lf 1368103) (lf 1368103)) (lf 68725718605909) (lf 3375385) (lf 1135043453861691436)))) (node (node (node (node (lf 1138823) (lf 1008901980485746734) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 6789068428839538032652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1826911) (lf 3211559)) (node (node (lf 85771571798148) (lf 9150593984532266614870) (lf 85771571798148) (lf 85771571798148)) (node (lf 66524816023607) (lf 1062942977795948586) (lf 66524816023607) (lf 66524816023607)) (lf 7449976939) (lf 3318163)) (node (node (lf 12282175639) (lf 81370840555540) (lf 12282175639) (lf 12282175639)) (lf 14430101703) (lf 16712130803) (lf 1008919579315667022)) (node (node (lf 1319055) (lf 909834889686761540) (lf 1319055) (lf 1319055)) (lf 51132995624981) (lf 2105583) (lf 8265006119719660945432))) (node (node (node (lf 4630683653) (lf 136352327729216) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 8707691942095406694412) (lf 59926403915789) (lf 59926403915789)) (lf 843877) (lf 3359035)) (node (node (lf 7600842263877932630150) (lf 111063492804616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957843482) (lf 6979977264) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 138554371817700) (lf 3342697)) (node (node (lf 828750302635278484) (lf 909817291058266148) (lf 828750302635278484) (lf 828750302635278484)) (lf 5436432397) (lf 141303956283577) (lf 1116971880478507024)) (node (node (lf 4362346513) (lf 108858027147334) (lf 4362346513) (lf 4362346513)) (lf 9076798001593970114710) (lf 8657838145) (lf 11677319212))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 1098955282677825548) (lf 35737416622097) (lf 35737416622097)) (lf 1876069) (lf 3342661)) (node (node (lf 1204243) (lf 882782499154460684) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 1062958370958999622) (lf 532543) (lf 532543)) (lf 2097388) (lf 3391869)) (node (node (lf 1286173) (lf 909832139498405930) (lf 1286173) (lf 1286173)) (lf 12249124504285802479628) (lf 16846315739) (lf 7600923328666862616592)) (node (node (lf 417827) (lf 1098989367538212938) (lf 417827) (lf 417827)) (lf 138003542139083) (lf 3350935) (lf 1135007169977434156))) (node (node (node (lf 13624270987) (lf 963883575726997582) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 8117513229723985657876) (lf 1499191) (lf 1499191)) (lf 15369543845) (lf 3244369)) (node (node (lf 10182981044251920580612) (lf 860280997248581652) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 614467) (lf 66528306159701) (lf 1008895936929988632)) (node (node (lf 121506840682637) (lf 129749620613168) (lf 121506840682637) (lf 121506840682637)) (lf 1728595) (lf 17249050861) (lf 1008889885857513496)) (node (node (lf 10847144907794593103878) (lf 1098999263142862940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 68725987057749) (lf 3375389) (lf 113261375242286)))) (node (node (node (node (lf 1597579) (lf 105565330604086) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 738667307924226060) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 778319) (lf 3391789)) (node (node (lf 5301723147) (lf 129755190755423) (lf 5301723147) (lf 5301723147)) (node (lf 106115288719513) (lf 101160438923312) (lf 106115288719513) (lf 106115288719513)) (lf 16040960235) (lf 3473761)) (node (node (lf 1253401) (lf 1098983322371915796) (lf 1253401) (lf 1253401)) (lf 1622212) (lf 16577880247) (lf 684626311150501904)) (node (node (lf 1564827) (lf 945863680263340100) (lf 1564827) (lf 1564827)) (lf 64327672045637) (lf 2056431) (lf 8265069170114444247064))) (node (node (node (lf 13221601413) (lf 136353267253326) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 8117450174931155845132) (lf 26941189349415) (lf 26941189349415)) (lf 1892581) (lf 3350935)) (node (node (lf 26939175837705) (lf 6980100104) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227823600260169882) (lf 120953259130928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1958123) (lf 3178869)) (node (node (lf 3959660571) (lf 945846088077295652) (lf 3959660571) (lf 3959660571)) (lf 6241738765) (lf 2056315) (lf 8264925050528321617936)) (node (node (lf 10805813393) (lf 1062958376529264710) (lf 10805813393) (lf 10805813393)) (lf 1761433) (lf 17249050817) (lf 1116988373152940076))) (node (node (node (lf 1188963496839159814) (lf 8265069186607118663734) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 32439284424723) (lf 8117306064141126238228) (lf 32439284424723) (lf 32439284424723)) (lf 7047258149) (lf 3260743)) (node (node (lf 10134659219) (lf 909804096918732812) (lf 10134659219) (lf 10134659219)) (node (lf 1581247) (lf 129749620686928) (lf 1581247) (lf 1581247)) (lf 7718199347) (lf 3539325)) (node (node (lf 10478164982626875818004) (lf 1062954526829281322) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 100949364644900102929432590) (lf 16846119099) (lf 9298023783451228373008)) (node (node (lf 1466531) (lf 6980100176) (lf 1466531) (lf 1466531)) (lf 9224371956933029675162) (lf 3326217) (lf 1116998268757737516))) (node (node (node (lf 1155085) (lf 9150548944137946316878) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 765702101975515172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 3195219)) (node (node (lf 702645114753925252) (lf 882810540257738772) (lf 702645114753925252) (lf 702645114753925252)) (lf 1663171) (lf 13724918087124272316500) (lf 107214597963820)) (node (node (lf 14832345237) (lf 891817741525762098) (lf 14832345237) (lf 14832345237)) (lf 102158438002440724053245970) (lf 16980484317) (lf 7084333434206809341976)) (node (node (lf 15503581351) (lf 134148204068959) (lf 15503581351) (lf 15503581351)) (lf 68725987057693) (lf 3522845) (lf 136351119769646))))) (node (node (node (node (node (lf 155655) (lf 864786791604420654) (lf 155655) (lf 155655)) (node (lf 1360036) (lf 5369102344) (lf 1360036) (lf 1360036)) (lf 139103322218715) (lf 3178789)) (node (node (lf 86321394720907) (lf 981902372551442516) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617327796375) (lf 7748515306650433257508) (lf 100617327796375) (lf 100617327796375)) (lf 16577781959) (lf 3391829)) (node (node (lf 85772108734596) (lf 105013293219860) (lf 85772108734596) (lf 85772108734596)) (lf 1630279) (lf 138555110105330) (lf 878307492130979886)) (node (node (lf 221207) (lf 105015306682418) (lf 221207) (lf 221207)) (lf 133605092909203) (lf 1007735) (lf 100065759117336))) (node (node (node (lf 1409359877) (lf 12482936890) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 882782497342357516) (lf 59926672416811) (lf 59926672416811)) (lf 1843297) (lf 3178801)) (node (node (lf 11745239183) (lf 90166329114632) (lf 11745239183) (lf 11745239183)) (node (lf 16711622809) (lf 990899676335603760) (lf 16711622809) (lf 16711622809)) (lf 16040943787) (lf 3195235)) (node (node (lf 10330428900450345598996) (lf 90166329212964) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1053962173398212802) (lf 66528306077753) (lf 85771570872336)) (node (node (lf 1318945) (lf 1062957277017636932) (lf 1318945) (lf 1318945)) (lf 12544308438262509764628) (lf 1827007) (lf 1134992876326191132))) (node (node (node (lf 1006706695) (lf 16912449620) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 9002920912068589207564) (lf 131403384971431) (lf 131403384971431)) (lf 1925351) (lf 3506497)) (node (node (lf 82209907429036952849072140) (lf 860268902083624972) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12886425756) (lf 9002902921859335503928) (lf 12886425756) (lf 12886425756)) (lf 16040911055) (lf 3424633)) (node (node (lf 10537361547) (lf 1062939679261450276) (lf 10537361547) (lf 10537361547)) (lf 7315628113) (lf 8255332411) (lf 113259361976336)) (node (node (lf 12953329809) (lf 945866978798223434) (lf 12953329809) (lf 12953329809)) (lf 1794139) (lf 2105537) (lf 13825065004))) (node (node (node (lf 2885804043) (lf 8265069192104676802624) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 945837291111579668) (lf 133603213631667) (lf 133603213631667)) (lf 7852564517) (lf 3244363)) (node (node (lf 14161207443) (lf 105012756545548) (lf 14161207443) (lf 14161207443)) (lf 11806208975238511067168) (lf 16577880275) (lf 3506559)) (node (node (lf 10537361557) (lf 5369225264) (lf 10537361557) (lf 10537361557)) (lf 1071978770998050958) (lf 114852675792889672658419804) (lf 9298140877041540218896)) (node (node (lf 1315106069256880132) (lf 1062964968028889170) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 6510321755) (lf 3277077) (lf 1008923970718318636)))) (node (node (node (node (lf 1204357) (lf 8265069182209072152622) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 134148203872264) (lf 32438747504683) (lf 32438747504683)) (lf 138553499295962) (lf 3309861)) (node (node (lf 79174300680324) (lf 8265123247394833252438) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 8117513238520078680100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 197919140266084) (lf 3359067)) (node (node (lf 5838921751) (lf 990896931314827284) (lf 5838921751) (lf 5838921751)) (lf 12027736546106338197510) (lf 8121147479) (lf 1008906383028650038)) (node (node (lf 86441664369572614215221262) (lf 101161445752888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1089990970752647314) (lf 115457138689183988937637950) (lf 119856968712216))) (node (node (node (lf 2483134469) (lf 12885590080) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 7231952416195958210572) (lf 26941055082509) (lf 26941055082509)) (lf 12987084341976450596896) (lf 3424567)) (node (node (lf 11745222791) (lf 107758515421192) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949035) (lf 111056043720752) (lf 67623924949035) (lf 67623924949035)) (lf 8389500973) (lf 3178857)) (node (node (lf 10805780629) (lf 882795693293994020) (lf 10805780629) (lf 10805780629)) (lf 5436432453) (lf 136905775554745) (lf 927820693310373904)) (node (node (lf 2214797329) (lf 909835989198389318) (lf 2214797329) (lf 2214797329)) (lf 14430134471) (lf 8658067521) (lf 7896134290838605381660))) (node (node (node (lf 11208351879) (lf 123159932829786) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 1098955282677628940) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990851) (lf 3195205)) (node (node (lf 87970662170764) (lf 860285394758287372) (lf 87970662170764) (lf 87970662170764)) (node (lf 16912957596) (lf 909834882237677636) (lf 16912957596) (lf 16912957596)) (lf 1949932) (lf 3187075)) (node (node (lf 14698111123) (lf 860285396771553322) (lf 14698111123) (lf 14698111123)) (lf 6241689613) (lf 16980599019) (lf 136349106503696)) (node (node (lf 303139) (lf 1062960575552520266) (lf 303139) (lf 303139)) (lf 104576584825608357357895706) (lf 3219847) (lf 16643981356))) (node (node (node (lf 11476770955) (lf 9298140903429819285568) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 8117450179329202356244) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906676901) (lf 3457359)) (node (node (lf 46731190542357) (lf 1098983321835044876) (lf 46731190542357) (lf 46731190542357)) (lf 1153027620231119008) (lf 16309182643) (lf 9663963152)) (node (node (lf 10805813397) (lf 120952655151152) (lf 10805813397) (lf 10805813397)) (lf 53331750412305) (lf 16980599021) (lf 10200907800)) (node (node (lf 30239724199943) (lf 120953259155548) (lf 30239724199943) (lf 30239724199943)) (lf 8389369947) (lf 3408153) (lf 100067235512366)))) (node (node (node (node (lf 1204359) (lf 9150593962542034059310) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 666609716033650700) (lf 129205167055019) (lf 129205167055019)) (lf 794719) (lf 3309863)) (node (node (lf 1171471) (lf 9298167937122211463254) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 1062942977796210730) (lf 66524279136281) (lf 66524279136281)) (lf 7315742795) (lf 3375457)) (node (node (lf 12282159251) (lf 1062954525352886292) (lf 12282159251) (lf 12282159251)) (lf 127008023109831) (lf 16712130791) (lf 123156241842260)) (node (node (lf 1564833) (lf 909834883244310596) (lf 1564833) (lf 1564833)) (lf 64327135158341) (lf 2105567) (lf 9150449835259330035736))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (node (lf 11068262641749675245580) (lf 9002839847275296391180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 942181) (lf 3391803)) (node (node (lf 1187857) (lf 12818448392) (lf 1187857) (lf 1187857)) (node (lf 12550824107) (lf 129749620490288) (lf 12550824107) (lf 12550824107)) (lf 1957999) (lf 3211631)) (node (node (lf 1269787) (lf 105014366961700) (lf 1269787) (lf 1269787)) (lf 6241738821) (lf 16712114361) (lf 1134986279256424464)) (node (node (lf 6509830161) (lf 945864779774967878) (lf 6509830161) (lf 6509830161)) (lf 1843415) (lf 17249050873) (lf 95663149137964))) (node (node (node (lf 891803995751956615) (lf 138553498501216) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 35737416605713) (lf 738671705970737172) (lf 35737416605713) (lf 35737416605713)) (lf 7315726437) (lf 3162439)) (node (node (lf 3422724115) (lf 891817738975625228) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 990902974870585418) (lf 516155) (lf 516155)) (lf 1990771) (lf 3416479)) (node (node (lf 51129237020685) (lf 93464864358442) (lf 51129237020685) (lf 51129237020685)) (lf 12249124504285802430476) (lf 16846315707) (lf 8043645186436697161744)) (node (node (lf 1351843) (lf 115455096930384) (lf 1351843) (lf 1351843)) (lf 121510733373595) (lf 3178761) (lf 102260219002924))) (node (node (node (lf 11476885643) (lf 1008919572671791182) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 9002956945263654748180) (lf 31339772796967) (lf 31339772796967)) (lf 1892455) (lf 3293521)) (node (node (lf 10182981046450943836164) (lf 105013292957716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 680003) (lf 68727597867093) (lf 1335340)) (node (node (lf 14832378013) (lf 134153237332016) (lf 14832378013) (lf 14832378013)) (lf 50033618231379) (lf 139104664527069) (lf 1116976278525018136)) (node (node (lf 10847144912192639614982) (lf 129755190755432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 53332555767837) (lf 3391773) (lf 11677630510)))) (node (node (node (node (lf 1597587) (lf 12214501430) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 8707601870102859120652) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1843423) (lf 3359023)) (node (node (lf 5301723143) (lf 105012755791880) (lf 5301723143) (lf 5301723143)) (node (lf 12416639129) (lf 990893079265738800) (lf 12416639129) (lf 12416639129)) (lf 16846266603) (lf 3490145)) (node (node (lf 13745439023113) (lf 1098959680724262932) (lf 13745439023113) (lf 13745439023113)) (lf 1663051) (lf 16577781975) (lf 6420151563962208682000)) (node (node (lf 1237135) (lf 990899682979577924) (lf 1237135) (lf 1237135)) (lf 51132995510293) (lf 2056383) (lf 1008889885857841176))) (node (node (node (lf 11074183301) (lf 138552290541646) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 9002893890470824935436) (lf 61026049777679) (lf 61026049777679)) (lf 1925349) (lf 3375425)) (node (node (lf 44531361882121) (lf 129755190755336) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953542813) (lf 1098999263142838320) (lf 12953542813) (lf 12953542813)) (lf 1958119) (lf 3277173)) (node (node (lf 6107144219) (lf 990896932388569124) (lf 6107144219) (lf 6107144219)) (lf 7315480589) (lf 8389615731) (lf 9150368766067990708240)) (node (node (lf 12953329821) (lf 1062958370959122502) (lf 12953329821) (lf 12953329821)) (lf 2040033) (lf 2105593) (lf 1135002771930857516))) (node (node (node (lf 1188963496839159812) (lf 1008906378532257846) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 63225878470707) (lf 765693303735009300) (lf 63225878470707) (lf 63225878470707)) (lf 7852630117) (lf 3293511)) (node (node (lf 10403094675) (lf 76972189941772) (lf 10403094675) (lf 10403094675)) (node (lf 1564859) (lf 134148204068944) (lf 1564859) (lf 1564859)) (lf 16577896691) (lf 3359103)) (node (node (lf 10478164982626875817996) (lf 1098983323848310826) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 131405532717255) (lf 2072701) (lf 9150512881256066826256)) (node (node (lf 1351717) (lf 129749620613200) (lf 1351717) (lf 1351717)) (lf 9224371956933029609626) (lf 3375377) (lf 1008919572671741996))) (node (node (node (lf 24740957921293) (lf 9298122896727891165262) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957927) (lf 8707628904894762926116) (lf 101717107957927) (lf 101717107957927)) (lf 7449927719) (lf 3227987)) (node (node (lf 702645114753925252) (lf 882786897200971796) (lf 702645114753925252) (lf 702645114753925252)) (lf 1728707) (lf 13724936101522781798484) (lf 138549404860460)) (node (node (lf 14832345229) (lf 909832140035276850) (lf 14832345229) (lf 14832345229)) (lf 102158438020455122562727954) (lf 9445872513900345131228) (lf 7600842268271616311320)) (node (node (lf 12282290311) (lf 1099008064269221996) (lf 12282290311) (lf 12282290311)) (lf 8389369941) (lf 3359007) (lf 138550143057966))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265006131814288850990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1507494) (lf 120952453464072) (lf 1507494) (lf 1507494)) (lf 123709890977949) (lf 3195173)) (node (node (lf 86321394720901) (lf 1008923970718318676) (lf 86321394720901) (lf 86321394720901)) (node (lf 135801968418983) (lf 8117450188125295378468) (lf 135801968418983) (lf 135801968418983)) (lf 16577781927) (lf 3424597)) (node (node (lf 1237015) (lf 81370236452884) (lf 1237015) (lf 1237015)) (lf 56630151012359) (lf 136355885498596) (lf 1008901984982138926)) (node (node (lf 221199) (lf 1062954527366152242) (lf 221199) (lf 221199)) (lf 1089990970954113218) (lf 1007727) (lf 105563317338136))) (node (node (node (lf 2483101701) (lf 123157785346106) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 76971183046668) (lf 24741897609229) (lf 24741897609229)) (lf 12986944728738600452128) (lf 3162419)) (node (node (lf 13892722831) (lf 105014769303560) (lf 13892722831) (lf 13892722831)) (node (lf 1116998273120780440) (lf 1098986069003108400) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16846250187) (lf 3260771)) (node (node (lf 10330428900450345598984) (lf 860285396368900132) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 981897982089117834) (lf 13872528070710259515448) (lf 7084252365015470014480)) (node (node (lf 2214830105) (lf 1062957271447494724) (lf 2214830105) (lf 2214830105)) (lf 1761367) (lf 9445859000902036996286) (lf 95667980976156))) (node (node (node (lf 2617319431) (lf 119861129461846) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 990868890010124300) (lf 855780147877691534) (lf 855780147877691534)) (lf 1990887) (lf 3522881)) (node (node (lf 87970662170764) (lf 860277698176778252) (lf 87970662170764) (lf 87970662170764)) (node (lf 16913006778) (lf 909828285167910968) (lf 16913006778) (lf 16913006778)) (lf 16040714415) (lf 3449251)) (node (node (lf 12550643867) (lf 1098983323445657636) (lf 12550643867) (lf 12550643867)) (lf 6241787917) (lf 8255266875) (lf 9664364560)) (node (node (lf 15100813457) (lf 990902975072010314) (lf 15100813457) (lf 15100813457)) (lf 51133398278219) (lf 17248821441) (lf 688172))) (node (node (node (lf 5033517067) (lf 9298086860234290741312) (lf 5033517067) (lf 5033517067)) (node (lf 133602945163411) (lf 990873288056373268) (lf 133602945163411) (lf 133602945163411)) (lf 6778560549) (lf 3391821)) (node (node (lf 14161436819) (lf 76972794044428) (lf 14161436819) (lf 14161436819)) (lf 11806492703664705568800) (lf 16577880243) (lf 3539327)) (node (node (lf 121506572230805) (lf 6375997488) (lf 121506572230805) (lf 121506572230805)) (lf 1071978770998018190) (lf 14020102025499227619420) (lf 9150593946049359642640)) (node (node (lf 10773348923200854310916) (lf 1098993770618060882) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 68725987057755) (lf 3293461) (lf 1135026961187029036)))) (node (node (node (node (lf 1335429) (lf 9298086850338686091310) (lf 1335429) (lf 1335429)) (node (lf 32438747488267) (lf 1098999263142838280) (lf 32438747488267) (lf 32438747488267)) (lf 138553297944732) (lf 3326245)) (node (node (lf 85771571798154) (lf 9150566962934502342742) (lf 85771571798154) (lf 85771571798154)) (node (lf 1515577) (lf 91264834207782) (lf 1515577) (lf 1515577)) (lf 1621361843598311524) (lf 3391835)) (node (node (lf 10268893331) (lf 990873288258060308) (lf 10268893331) (lf 10268893331)) (lf 12027736550504384708614) (lf 8121147447) (lf 1008908582051905594)) (node (node (lf 1319067) (lf 990896933730746424) (lf 1319067) (lf 1319067)) (lf 51132995625029) (lf 2105595) (lf 136349643374616))) (node (node (node (lf 4630618117) (lf 117660629778496) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 7453313345080875483148) (lf 59926672416805) (lf 59926672416805)) (lf 17248821469) (lf 3506487)) (node (node (lf 13892706439) (lf 108864469516296) (lf 13892706439) (lf 13892706439)) (node (lf 11584834533905444192282) (lf 115454224498736) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16980484331) (lf 3211625)) (node (node (lf 12416393365) (lf 891802892548751396) (lf 12416393365) (lf 12416393365)) (lf 6241787979) (lf 16712130745) (lf 79170474704912)) (node (node (lf 4362346521) (lf 909835982755938374) (lf 4362346521) (lf 4362346521)) (lf 16577650887) (lf 8658034785) (lf 8265069172313467502620))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 9002956940865608237068) (lf 35737416622125) (lf 35737416622125)) (lf 1990819) (lf 3260741)) (node (node (lf 10738606222) (lf 860288693293219852) (lf 10738606222) (lf 10738606222)) (node (lf 16913006748) (lf 8117477227315245695044) (lf 16913006748) (lf 16913006748)) (lf 17181819116) (lf 3219847)) (node (node (lf 14698111115) (lf 882810541734133802) (lf 14698111115) (lf 14698111115)) (lf 7315431437) (lf 16980599003) (lf 138548129792016)) (node (node (lf 319523) (lf 1062960569982378058) (lf 319523) (lf 319523)) (lf 121510733439179) (lf 3285391) (lf 16912449580))) (node (node (node (lf 13624254603) (lf 9298167925027583557696) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 9002893894868871446548) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16443547845) (lf 3178833)) (node (node (lf 10182728842672787832836) (lf 1098955282677751820) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 565315) (lf 9224480056519836713138) (lf 9664225296)) (node (node (lf 121506840682645) (lf 6980100144) (lf 121506840682645) (lf 121506840682645)) (lf 6510223377) (lf 141304224719085) (lf 864774695634173976)) (node (node (lf 56628540203047) (lf 1062970465587028060) (lf 56628540203047) (lf 56628540203047)) (lf 68725718605853) (lf 3424537) (lf 102266258800686)))) (node (node (node (node (lf 1597575) (lf 9298167915131978907694) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 666609717644263436) (lf 837765199679471754) (lf 837765199679471754)) (lf 778331) (lf 3326247)) (node (node (lf 3154255887) (lf 105012756471820) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 97861903990832) (lf 66524816023577) (lf 66524816023577)) (lf 7315742763) (lf 3408225)) (node (node (lf 12282159239) (lf 1062930883168428052) (lf 12282159239) (lf 12282159239)) (lf 8486466157489704943750) (lf 16712130743) (lf 123158389325908)) (node (node (lf 1269911) (lf 107758515519556) (lf 1269911) (lf 1269911)) (lf 46734814781461) (lf 2105535) (lf 9298023787849274884120))) (node (node (node (lf 10000375941) (lf 13825114190) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 7453367388276404027404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 942183) (lf 3440955)) (node (node (lf 26939175854093) (lf 6375997448) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550758555) (lf 134148203872304) (lf 12550758555) (lf 12550758555)) (lf 7449731119) (lf 3285391)) (node (node (lf 1946378259) (lf 90166329475108) (lf 1946378259) (lf 1946378259)) (lf 7315480645) (lf 17249018041) (lf 95667175669776)) (node (node (lf 6510092321) (lf 990900776048754758) (lf 6510092321) (lf 6510092321)) (lf 16711950551) (lf 2105597) (lf 981880382318559276))) (node (node (node (lf 1188959098322862084) (lf 138555109113976) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1369129474381414416) (lf 7231862348601457147924) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 7852597349) (lf 3211591)) (node (node (lf 5570207763) (lf 891789698409218060) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 1098989367538090058) (lf 516151) (lf 516151)) (lf 7852679251) (lf 3441021)) (node (node (lf 10477894764999764770828) (lf 990896932791222314) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1695823) (lf 16846250203) (lf 8265006115321614434320)) (node (node (lf 1368227) (lf 120952655151184) (lf 1368227) (lf 1368227)) (lf 120410684874907) (lf 3211529) (lf 105558753935404))) (node (node (node (lf 13624369291) (lf 8043744299713359953998) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 9003001981259928535060) (lf 65424633258023) (lf 65424633258023)) (lf 7449944167) (lf 3342673)) (node (node (lf 86321931657363) (lf 860285395295158292) (lf 86321931657363) (lf 86321931657363)) (lf 1614019) (lf 66528306045013) (lf 1597484)) (node (node (lf 10537312397) (lf 882810542271004722) (lf 10537312397) (lf 10537312397)) (lf 102158438020456222141603906) (lf 16980549869) (lf 1134990677302935576)) (node (node (lf 12282355879) (lf 129749620686943) (lf 12282355879) (lf 12282355879)) (lf 8389402717) (lf 3440925) (lf 119858445107246)))) (node (node (node (node (lf 7158066364012550996100) (lf 123157516910646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 765688905688498188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1827035) (lf 3408175)) (node (node (lf 5301985295) (lf 76972189384712) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 1098979471933243440) (lf 16711622839) (lf 16711622839)) (lf 15906726091) (lf 3514795)) (node (node (lf 31337759285257) (lf 860278799299035172) (lf 31337759285257) (lf 31337759285257)) (lf 6107553867) (lf 16577781943) (lf 83572547584016)) (node (node (lf 1564823) (lf 990899676537126980) (lf 1564823) (lf 1564823)) (lf 64327672045589) (lf 2023663) (lf 8043744270026546003992))) (node (node (node (lf 13221666949) (lf 14630469716) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 9002902897670079692812) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1990885) (lf 3408193)) (node (node (lf 44533509398541) (lf 129749620613128) (lf 44533509398541) (lf 44533509398541)) (node (lf 16980123835) (lf 1098976173398556722) (lf 16980123835) (lf 16980123835)) (lf 1958095) (lf 3309941)) (node (node (lf 6107127819) (lf 990882084351082532) (lf 6107127819) (lf 6107127819)) (lf 6241787973) (lf 8389615723) (lf 100065222246416)) (node (node (lf 15100813469) (lf 1098987173548294214) (lf 15100813469) (lf 15100813469)) (lf 1843353) (lf 17249018081) (lf 12214255660))) (node (node (node (lf 1138699) (lf 8043744286519220420662) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 9002776801278559600660) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315693637) (lf 3342663)) (node (node (lf 12013707411) (lf 945832893937762316) (lf 12013707411) (lf 12013707411)) (node (lf 1564855) (lf 1099008059235991632) (lf 1564855) (lf 1564855)) (lf 16846332147) (lf 3383707)) (node (node (lf 10478164980977407000588) (lf 105015306240048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 113813078204559) (lf 68727732084845) (lf 981863889644453904)) (node (node (lf 1315075282931302404) (lf 134148203995216) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 9224371956382669815962) (lf 3457297) (lf 1135020364117164076))) (node (node (node (lf 1946296333) (lf 8265123242996786741326) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957911) (lf 90165322580004) (lf 101717107957911) (lf 101717107957911)) (lf 6912794663) (lf 3277139)) (node (node (lf 85772108734610) (lf 891794096455729172) (lf 85772108734610) (lf 85772108734610)) (lf 1613893) (lf 139104933028083) (lf 138551552344108)) (node (node (lf 8117288054694580748428) (lf 97862910869554) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102158438020456222074355730) (lf 1056891) (lf 8264925054926368129048)) (node (node (lf 8486322024707295297670) (lf 1099008059235991647) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6241820701) (lf 3440927) (lf 6863008546213539004462))))) (node (node (node (node (node (lf 1106053) (lf 9150449847353957941294) (lf 1106053) (lf 1106053)) (node (lf 1507492) (lf 1098979471933243400) (lf 1507492) (lf 1507492)) (lf 139103053766813) (lf 3227941)) (node (node (lf 702640716170477700) (lf 1008926169741606996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651925142) (lf 1062939679261327396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15503777959) (lf 3359063)) (node (node (lf 3691192343) (lf 945860935041040404) (lf 3691192343) (lf 3691192343)) (lf 12027736550504854511682) (lf 138554908754148) (lf 16643981347)) (node (node (lf 778267) (lf 1098983324385181746) (lf 778267) (lf 778267)) (lf 981902380672499858) (lf 1007711) (lf 113259898847256))) (node (node (node (lf 4630585349) (lf 136351925076026) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 990868890009862156) (lf 59926403964965) (lf 59926403964965)) (lf 12987084341976450695200) (lf 3195187)) (node (node (lf 11745222795) (lf 6375735304) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 108857020432432) (lf 1531963) (lf 1531963)) (lf 15772246187) (lf 3309923)) (node (node (lf 10268893333) (lf 860288694903832612) (lf 10268893333) (lf 10268893333)) (lf 1053955576127045770) (lf 13872528070710259417144) (lf 9664036880)) (node (node (lf 2214830097) (lf 1098986074036666436) (lf 2214830097) (lf 2214830097)) (lf 12618104422856248672278) (lf 8658067577) (lf 105563585773596))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 76972793921548) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1892547) (lf 3547567)) (node (node (lf 87970662170764) (lf 738667311078342668) (lf 87970662170764) (lf 87970662170764)) (node (lf 138551351525532) (lf 8707773031077955321912) (lf 138551351525532) (lf 138551351525532)) (lf 17181819116) (lf 3506553)) (node (node (lf 14698127515) (lf 1098968476817285156) (lf 14698127515) (lf 14698127515)) (lf 7315529741) (lf 8255135803) (lf 119856431841296)) (node (node (lf 15101075617) (lf 111063493050442) (lf 15101075617) (lf 15101075617)) (lf 51133398278171) (lf 3162371) (lf 14630469676))) (node (node (node (lf 9597722763) (lf 1135012667535818816) (lf 9597722763) (lf 9597722763)) (node (lf 837769598262853778) (lf 1098959680723877908) (lf 837769598262853778) (lf 837769598262853778)) (lf 16443613413) (lf 3359055)) (node (node (lf 7748434236364146507923) (lf 1062954524816015372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11806492703664705503264) (lf 16846315731) (lf 123156241842243)) (node (node (lf 10537361549) (lf 115455096930352) (lf 10537361549) (lf 10537361549)) (lf 6510223439) (lf 14020102025499227553884) (lf 7084252369413516525592)) (node (node (lf 125355399856260) (lf 1098993765584724050) (lf 125355399856260) (lf 125355399856260)) (lf 6241869909) (lf 3326229) (lf 1135030259721961516)))) (node (node (node (node (lf 1597573) (lf 981880382318870574) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 666609713886167052) (lf 58827831894059) (lf 58827831894059)) (lf 138553499295900) (lf 3162407)) (node (node (lf 85771370446980) (lf 9298140915524447191126) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953558553) (lf 93463857463338) (lf 35737953558553) (lf 35737953558553)) (lf 1925227) (lf 3440987)) (node (node (lf 10268893319) (lf 105013293416468) (lf 10268893319) (lf 10268893319)) (lf 98531217821735768159698950) (lf 7986667575) (lf 1008919577168183374)) (node (node (lf 1319063) (lf 891820484734795844) (lf 1319063) (lf 1319063)) (lf 64327672045651) (lf 2105591) (lf 7600923333064909127704))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 828739302619283468) (lf 59926672416781) (lf 59926672416781)) (lf 1153045214564941984) (lf 3522871)) (node (node (lf 13892968591) (lf 108858027065352) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957909018) (lf 120952453726256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16980484325) (lf 3309929)) (node (node (lf 12416458905) (lf 909832139095752740) (lf 12416458905) (lf 12416458905)) (lf 7315529803) (lf 17249018101) (lf 1008885487811002384)) (node (node (lf 6509830169) (lf 108864469598278) (lf 6509830169) (lf 6509830169)) (lf 14430036119) (lf 8658034753) (lf 8265105201110486532124))) (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365777) (lf 9003001976861882023948) (lf 26941189365777) (lf 26941189365777)) (lf 8929278100447367282850) (lf 3293509)) (node (node (lf 10738606220) (lf 882810539720867852) (lf 10738606220) (lf 10738606220)) (node (lf 1564735) (lf 990899676335702084) (lf 1564735) (lf 1564735)) (lf 2097390) (lf 3375485)) (node (node (lf 14698373275) (lf 882798991828877354) (lf 14698373275) (lf 14698373275)) (lf 7315628045) (lf 16980598971) (lf 7084387473004291375120)) (node (node (lf 352291) (lf 1098989372571549770) (lf 352291) (lf 352291)) (lf 121510733439131) (lf 3293443) (lf 100061195714604))) (node (node (node (lf 11476787339) (lf 9298276011418640646208) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 9002920916466635718676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16443547813) (lf 3211601)) (node (node (lf 83418980732527781374738436) (lf 860277698713649172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 581699) (lf 2007157) (lf 878307490117713936)) (node (node (lf 10805813389) (lf 129755190755376) (lf 10805813389) (lf 10805813389)) (lf 1513262256791076880) (lf 141304224719069) (lf 927825091356885016)) (node (node (lf 10847144912193109418018) (lf 1098999268176199772) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6510321749) (lf 3490073) (lf 105564793733166)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422562) (lf 6272631652368769122316) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 778327) (lf 3162411)) (node (node (lf 5301739535) (lf 107764958093380) (lf 5301739535) (lf 5301739535)) (node (lf 12953526455) (lf 882806686598234160) (lf 12953526455) (lf 12953526455)) (lf 7181262891) (lf 3440993)) (node (node (lf 14429905047) (lf 1098959680724000788) (lf 14429905047) (lf 14429905047)) (lf 1630405) (lf 16577880279) (lf 1117015863829921888)) (node (node (lf 1269903) (lf 945863686705791044) (lf 1269903) (lf 1269903)) (lf 64327135158293) (lf 2056439) (lf 7896134288639582126104))) (node (node (node (lf 11074117765) (lf 123159127523406) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 882782498147827724) (lf 1433647) (lf 1433647)) (lf 106994141370981130044981282) (lf 3506491)) (node (node (lf 26939175854089) (lf 12818645000) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845856939) (lf 1098993765584617520) (lf 16845856939) (lf 16845856939)) (lf 13503516619794991923246) (lf 3482023)) (node (node (lf 1946378251) (lf 945860936114782244) (lf 1946378251) (lf 1946378251)) (lf 5033730061) (lf 1153058410315284664) (lf 7600842263873569800208)) (node (node (lf 10805813401) (lf 108858631249990) (lf 10805813401) (lf 10805813401)) (lf 2040023) (lf 17249050849) (lf 1008901980485435436))) (node (node (node (lf 1188963496369373188) (lf 837769591886659638) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 7748371182666264117268) (lf 1466419) (lf 1466419)) (lf 7047258181) (lf 3227975)) (node (node (lf 5570453523) (lf 909832137485139980) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 1098993765584617552) (lf 516143) (lf 516143)) (lf 7852679219) (lf 3506557)) (node (node (lf 85837127537679366701088780) (lf 990885382885965866) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 100949364644900102929465358) (lf 16846250171) (lf 9150449830861283524624)) (node (node (lf 1400995) (lf 12818645072) (lf 1400995) (lf 1400995)) (lf 9224371956933029675210) (lf 3293449) (lf 1008911876090232876))) (node (node (node (lf 13624500363) (lf 8265105228598277226574) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 765702099828031524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274567) (lf 3162451)) (node (node (lf 86321931657349) (lf 860288693830090772) (lf 86321931657349) (lf 86321931657349)) (lf 1630403) (lf 112434676557187077582389332) (lf 100066497314860)) (node (node (lf 121506572181645) (lf 882803389875388466) (lf 121506572181645) (lf 121506572181645)) (lf 102157552558725185994768402) (lf 16980549853) (lf 95667712540696)) (node (node (lf 11745419399) (lf 134153237332072) (lf 11745419399) (lf 11745419399)) (lf 6510321693) (lf 3490077) (lf 123156980039726)))) (node (node (node (node (lf 1089541) (lf 136351656640566) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 8707628891700623392780) (lf 26941055131685) (lf 26941055131685)) (lf 1827031) (lf 3506479)) (node (node (lf 9731956875) (lf 81370235961352) (lf 9731956875) (lf 9731956875)) (node (lf 12953526425) (lf 107757508788272) (lf 12953526425) (lf 12953526425)) (lf 15906726059) (lf 3539297)) (node (node (lf 84626873552489231146975240) (lf 860280998322323492) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 99740291233317385788735498) (lf 16577650871) (lf 7084234350616960499728)) (node (node (lf 1564815) (lf 107764958167108) (lf 1564815) (lf 1564815)) (lf 64327135043605) (lf 1958111) (lf 10469343260))) (node (node (node (lf 13221798021) (lf 15033172052) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 909804095912099852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1876163) (lf 3440961)) (node (node (lf 44533509398537) (lf 134153237331976) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980074653) (lf 7453367412465659838520) (lf 16980074653) (lf 16980074653)) (lf 1958063) (lf 3252619)) (node (node (lf 6107389979) (lf 90166933577764) (lf 6107389979) (lf 6107389979)) (lf 7315529797) (lf 8389615707) (lf 102264245534736)) (node (node (lf 10805780625) (lf 1098987168514957382) (lf 10805780625) (lf 10805780625)) (lf 2039961) (lf 17249018049) (lf 12482723884))) (node (node (node (lf 2885787659) (lf 981886979388637242) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 882786895388868628) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7315693605) (lf 3162443)) (node (node (lf 14161191059) (lf 990896930777956364) (lf 14161191059) (lf 14161191059)) (lf 1564847) (lf 16443662547) (lf 3408255)) (node (node (lf 10478164982626875768844) (lf 107764957872176) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1071978770998051014) (lf 70926889558125) (lf 1134986279256752144)) (node (node (lf 1315106069726666786) (lf 990907373118521426) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 1810525) (lf 3490065) (lf 119852807913516))) (node (node (node (lf 3020038157) (lf 9150593980134220103758) (lf 3020038157) (lf 3020038157)) (node (lf 101717107859607) (lf 990882084149395492) (lf 101717107859607) (lf 101717107859607)) (lf 16040911047) (lf 3293523)) (node (node (lf 83572884127876) (lf 909832138022010900) (lf 83572884127876) (lf 83572884127876)) (lf 11953940565910645915652) (lf 1135043461982863588) (lf 11678277678)) (node (node (lf 270363) (lf 945860937054306354) (lf 270363) (lf 270363)) (lf 133605361377491) (lf 1056887) (lf 9150368770466037219352)) (node (node (lf 12416508069) (lf 76972793364488) (lf 12416508069) (lf 12416508069)) (lf 68725718556701) (lf 3490079) (lf 819750795330633774))))))
set_option maxRecDepth 524288 in
private def p16074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f211fc2d7047d078e0e581e283bf072c0ef425f83a2097a322c2d115bd0b9616882e485c70b44171437985e60de2184c2ef06110c2e177830a861f0bbc187437585e60dd21bec2f306f90dde1798376879710541e5435788320d5a2fec6470bf918e632386448c5f191c31746218c8e18820c5c69d031517de34e85f68bbf1a742ef45ef8d3a17ba306c6390c19176631c85d8800b1a4400246738d2219ca33fc6910cfd19ae35b866a8d0b1b1434246898d8a1a2235dc6d30da11a36369868c8d071b4c34146658da61992319c6d30c65186636986188d4b1b7435245cf8dba173a345c6dd0d151a1e36e86868ccf1b7433346318dba18c2314c6dd0c511ad635a86ba8ce31afc33846638d7e198a25bc6cd096d19be366866e8d431b2c35045c78d96171a33bc6cb0ced162e370858a8d671b942c546a98dbe162a353c6e30b151a9636d858a896f1acc25b44378d4a10da351c6a3086d1a8635084368c031aa421b45ff8d4e10da0c5c5ff031517f6300818a8bf717f40c545cf8bf6062a002c5cf0009171e2e3800496cb00f420f42ad85a60ab2157c2d3055d0ac616982b0879310541e443a7882e0e9a1d4c41707510d6620c835886f70bcc1bd4b638826109a212c41308492d2617a8b48820710740814b39836a2ce2175c1c705d52b8e17a8ae296670bd45994b3783ae2cda598c2fb16612c362d88b0c8423125c108432585f20c92588c2f916212c2e1698b0a962f0be458b4b0185de2c02576c03915d9134616f84d0943b101c50e424785be091a10ac1d7042908660eb8218842f075c10b442f85f22b8a1ebc41d07ad107e17a830086470be4191436188420d821afc42106bd0d96210836485130b74144428b85ba0a2a1c2c2fb07090ae616d82b883fb07540fe421b83ae086a133c1d904cd09ae0ec826a870f0bec1c343b1883e0ec2143c2dd050d09be0ec826e84d30764134426d83b209b210ec1d704390c5617b8314864f0be4193432985f20ca21c5c2fb07150f7620e83dc87b310741ec43db883a0f6a20dc41b085d2d1e17b8b46959b075c5664b0783b22c1a577c2dd15dd2d8601e86ac96bf05ec0644b5d897e133a5adc1230d2e17b636285ec95070fc45414b5982c606825abc03105fd2d560798b5396460bfa315c6c50c552d460df80cc969f13e417f864f0d792d360698b3c9697121429b4b4988d20c020a6c4ad095e113a081c14d02052d1e028848706292d1605580a700390bfe17682fe9673104c2d8842687130bec1c44a858b5a0fcc59f81a90d3e05642fcc6470bf12a0e0da8b3894af04fc2a383730791295652b8a8314aa0e44542442b882610aa5a1c4bb0972113a5a0c6970d871b143614b3f882606a41f98426967b0bb401880f116460bfa1c4c4eb07112ade5528a67072a2ada1c4c0e507112cee2da8b090902113a59cc4130b62109c58782e6966f0be4253844e966b06340ca8130966700fc1804b3181be0e2a240c4850902169212ec1d104b92a2e0db813094b30bec06f838894af2a2c52b838d14b12a2e1cd839515152c262da8b08965f0bec1c446af88ee011c24680570baf1abc34885d6965b025411e4acd894e01dc10d424b85be092a0f3c1d308de079a175c5c505d5206622b82fe8f070d141a0833115990a3e3c1828f10320a5440f428f851e0a4c41847838f1a1e0c148878496570b6c26e84e1057108460e7806504212ca60e98b288c9f1a4432745e58d221792594c03703cd2c9e23385750a012c962bb8502964719442f3c6390bcd0d8e20d80a506c52c8605180ca8b6716ac17245498a9216cc2d24625838a0242067c6cb0c4903260678191019109de16a8276963f17543254b0d85a22c32026c2f7009a02bc18a432580da0c9258ec63b0c371b7430d4b1b8326067c0634b198d2a17ce36985f28a93152c2a4844e8123028c066408d811a00240484b1780da0c9a58ac2d905d52c4e0c280c28cbf1084057865e962301b41944b0f8c861a6e34e869a961b06d41744b0b8a8e04fc1574b0989721692583c4eb01ca09aa26dc4db089e144c2824b05873e034c0794b0388b2078a580c47d00920c3257fc6050bab1b342ea4afd897e133257dc1cb0c06078a57cc54f0b492bde0bd808e95eb17243244af3843e0782578c561073a13ea2e6c5cd0d7613ea577c51f022e0a1a576c44b087a0c020f2c46303c92b9e07985e38c121ad42f14a918bde1a7436344d1897e092a265c2d5020e143413c85270c521b7436041038a9a0f6207ec103001603f206dc4cb0b22134206cc0db01b2068232fc4c506c5092616f82488c2b10841b145d18ba2185232dc6910cb5194e365865e8b93172432946ad85ea2a4230bc6cb0c2d19f62e6867c8cab11dc18545cb8b961ab227bc48d086a13da313c5cb0ca9184630886cd0c4d2a462368300848b0b7c122460f8d96183a540c1d303cd29de06f81008bbb1adc2ee4a1f822a044c00e410d821e043400e4a1d8a9a051c1ec45098c621b7436742e785a20b9a281c509087a140a50cc447143a08c45484447845a08ac10f8a1e84532864540822914ed05b60a2814315cd05962ca859302ca05b40d0401583aa005422381fc95d709ec15241e183960782574c1d5088a098c0fe4ae781ba0074225826c95cb012c02781a095c700e41804ae1806a040256fc1b505c9) (ReplayFast.packedGroup 6 0x1d6e0038011011d0bae16e829705d51d2e3a5876506ce1d6a3a5c36d06d221fa316c2db028a06822fdc58d099d0d4e5748352898b131405783648be301ac0d3450f837221020d3c49f0431032e10c806f00d6032a08fc4e10a09042e085850f031618b413b40b582720b4c0d385f102aa02d405c85fb0bda047a2f8c5f50be217b42e780b7023d1c2623385008e0f01140f946e184d210f459446bf80fa17e21abc3570d1b19ac34c456587e206bc2b2468781ba099a2b2cb6314ae1592334c65f159a15fa332c693085119062fb81588c63171420d46258c6618722fcc1390a8218940ad45db825a03f22c2c5f90ac915fe0578b028afb00e45a4454794ae2d8a29ec1970199139621d84490a0913462358a8082af03ac0ab44258a8e0bfa1e4c5c1099d0dce3438693085505060a0814300390d4e141826a86a31a34334434f863a0abe25a8356851f13942d2423380762a020dec5cb0c0904de1fc85a9085104d609c85410561024e0498135037203240bd81bd026e024c09a81b906a504de049813503720a3c09b81bd90a2170420d4137837a20c4049813503721f2c1578855057e16d441380910ff209341058233151e04dc24f8216855f1f2c0de8831036a16c41478093026a06e42ad868b07ea12ac16285390a7e2abc2148145109a093434a83db0ff2199418d8b2100f20d42147c09316be04d20dec093026a06e416085c305762dcc42a87cb104e1e342a0828f02f6106c0de8850851f032409a42358a8206f60d7868a826b1d2c09a81bd10a217042c241bd8dc204d20c2c5c3099d04d63a58093026a17040de8185106206c420d8b6f07be101442a884d0b5614fc3e5825309560b9c2b386bb0c79061604981bd0b820b0415d88550f96209c20d83df080a0dca09ac74b10a2061409a883104a61f2a104c0f701ea00720c2c209030a2152104c135106216c40d987cb041220e404b807f046908262da86d2830b04d441881b307ea2da209ac1b301260b0415d86bf10a9030e2db8b6e812704d404980c310a20d3c3d440c3826a030c2da83670a79030e3d481a901261f2c09a80c3106216c41fb83c90852093434f87f90c72028c268864503ea2d4414740c3826a1ea40d487cb057a209c09c83f70102030a082c3f701022cb2049c1350e96024c42885b70b0a04d404988510b6e1f2c3a5810504a6093c41887f9038e106c2bc8afc820b1ea43e5874b00f6023451240938e960db409a874b0f521f2c03d81a707ee024c1298831057a209c09c80c382b617cc34a842481271ea41fb87cb00f6069c09a83c901862da42be8093030a025c04a883102b620e43fc82bd0be212f41048826818704d42da84130f521f2c03d81a70186176c2ee86310d3219045b68831057a2dcc413878d05a604e42e781050212041c424881f0856147c14b82870afa095c15745478c1a1942062c1bf018a13360cd81308797151c18e83ca869f16dc1a7413590aa1ea426688510f960b342e1857f0e96070c09a835386ce2dc209ac7cb07f216a40d487090e0e10a434a85f30cca1aec04084ab06a6057c2b4803108c204d22bfc3f90b5215fc1b5853c8aff01ec0d484290d2a1a642f985dd162615fa5b9c1c1053e2c525b8c841107103160df80c48a77044414344cd8a761ea42e087cb059a020416c81c705d60a5c266874b011a2894589c24f16ba1fe2266c5c101b6033405180a1099e12e425d84cc95bf00d4044423585ce08d406146d981420332060c097018118962b385f98bf21b6229dc5c10a761d2c2c2c3690a7b1b4c41c453b859a036c16c82eb052e07142e084cf0c4a033425c84bb0142133625881fd060b11ac101413795662bf426682270972085c54741358b5206a41fc84290d2a1aec33285f30d26199c04084ab0d160d4c0ad815f06a215a42c2853d0a7e14ec0c28135026e0e7c27c86b90ca61a842e3831f060a0d62420c0a501991afe3e588270d1f1504345c5a907ea12ac56f84288aff2c4c0ad4373909a21042558541077a0ecc3c6884902120dcc35f868f0d161a2436783a70afe159a5b3c14707b50826124863104112c2618883608c3303ac0ac45df8c861a6c21543c983520fdc2148b690d2a20c42f98b66869f0ef458483c90f1908d62ef8642846706d42d882e70c7a18641198235069e0d1c5b44b6f881206f420d4b6d8b620b9a5b5cb1902b52da62d882e7161e10a25b3c2bd0f96209c040813902b52d3e5518341144d2cee036808e965b056c58c842896130ff442043c9834a071420d83b308062104424884d01d6042409d837302b217d42f886890d160e9c2c183c8960b12fc1244b03898a0922579c4b504792bc633e864c95bf159c52bc6bb0d29206616c82ea8dcb190c34d8b388dc7193c2ff46e186da1d2a36fc18b0d4d1b7625e83648db711845a744378d6a10da369c4bd099d1b461c98a5e8d9b12fc123420984120ac2365c1d5167513de22a84f6884f16b421346c588b62bc2265c293099505b60ec816c8d7f105452b46b7804e20622a5c54b16110c0617c83008b670b5c59642d185a216ca32ac2ef0ca9079601781e48d3b072c581469180622c12323c45915e507760e581dc85d30b44174431f85e20c7a214c41308510c1e1778306861b0bbc186427985aa09e20f9c1cd03e507be0e681ee83e307340f8423d85ae)) (q (ReplayFast.packedGroup 6 0xf1611c88f286ab14cc282430d8a66140a164c6390d9106660c989251252066449388c505b60b64164891d11dd0b26462830d01a60d5435e83c5128a135c16443c585b60b641e2435585b60b642f28355128a0f1616285770aea24ec1a4894086ab0b6c16c869102a20b0a164c46100620b6c16c84fb0ab60b240a88b54861b0c341ca839311de2c4c4a2430d926e0b6c16c830d127605ec161430d873623bc01a817514ed06660cc88c484d31744328426783de10d412e4199924224cc0cc833f12810666492800504e60b7416f830d123e08e43f541938332064c46286b305b60b7416f82d904ce1a1c13480170892138410e891f058a24dc49488ef072a166c16d85a30b2a0b7c16c82c302f6287449d857b16f624bc1e2885f101e082c3ef419385b60b744cf8269087a064c59488ea83270b6c16e8269087a26e40c98b291185064e16d82dd04ce09a421e844905be005c10e84d303260d543708b29119d1b861cf8b2905da00140e688c9092a226c47186b708f21b8a0c9c19311ce0b6c16e86e0832726e416d82d903260b1222ec11d16790d560cc835508c2116c49488cf16d6268a1aac199137a11744cf894511d62dac4fd419984ae0664232846306a9124e01981e287d7002c00b80888333124c01989b90d660b6c16c8997120e230c4cf8919072613540f1860911e61ad427d855b059200142cd819905be05ec10a83d9121623c41f58239043e1ed24cbc49300661acc16d82dd03c6182c3278b6d12f20e544cb49d78af212c24e3c39f0ca9267e16d82dd1599124e249899e937b095c1aa49b985b60b74343499183da083c350449385b60b7434389910d660b6c16e8493120e26e41c98acd123126e601982db05ba0b7c1338269002e112410e88f105fe1944306864711e51a76212869c89272644019869d0c16193c5b680330d3a1acc16d82dd0926265e56689e493231acc4cb82f3119e001423c8257039a0b6c16e82df04ce1a1c134835501a2005c47c84d3089200bc1cb821d0d3a253430186770d420dec24a84970786268c5bd8990935f25344afc23912bd0c3616d82df093e0c324d5c5d70915260e23b848a92ff137c597497b804e0bfc58f805492f300cc32a495982f204022ffc65b0bfd254621c8b2892971c9c481c7b104a21f0246bc1fd11a7001c54041db82f629da020c44309610016002804103b522ee2d08595099d22de54881229167119c2b984fe91530e7c5a648a5808e015a450c2db05b2209a32ac42503c5174e023811d00ad124e1ca84248027004c0fe435585b60b744d38acd12e90c36035821c84df05ec044404196fe0c62002c1db16fe0b6c16e82df000a10e4228843b087a11c4236846903fa01040088013043a09bc4508355137a27dc4c3894513f6256c177847703a2009424a822703c2180c2e486a1061a13641d28b2f13c90d5616d82dd04de0b7c10e835512f224944c1894b130a0bbc23b81cb004a125411381e10c061724350830d09aa174a1aac5a1033e22a41aa89f306ca275c193832f138d0d5617784d703a20b6c16f821d08ee22cc2e486a1114a19544ac835509260c9c4a848b38d56122a456c0250d39229623b82ef114922a62d0819f135e26e41b28327065e26aa452c5c90d42195424b849506aa0c9c4e548a1917e22ec45688b711422294454849505de11dc0e5822709ae1a8430181de9163002c20f467f8b8e2bea002c00503b511ce33e865885e3118c0f141dd883202740c5400591622dfc16d85a1033e0b7416f8b33083e001c004800b003e00f401c81fd08861114239821d000a0d9419340618cfe182a002c2db05ba09bc469800505e2018448188b3135e24cc02382db05ba09bc0e581dd0b92171c18680d501a6174e1d28b2f12fd07762e9860300aa01fc0ee48b196fe0b6c2d0819f05ba0b7c1b28b33083e001c004800b003e00f401c81fd0886111410e832704de234c198800591fe26ac4a888b1125e25ec17781cf044a017c02380d3000a0772469c8e31186234c46588d71136231446482ef03a2034c02380650d3a0016002860a96ff0b7416f8b7d890e01440fe4a8f805e04745474b7b893a2c425bcc01101112dde01a817716752dd621281e0860f11dc1834b71879a2c425b7c57902f60b225b6c39f05fd2cb62368ae28d670b6c16e80e509d609ba310c6210d65085616d82df042924760ba82c283b72cb40ed85a10b2a13220edc2db05b20b140ed819312392b36270826883272dac16d819303320b642bc8acc96d711ac5944b2d965a2da616d82d905852cb659682db03b6247401d859b0b2a0b64540846b02f215ec1624b2d83b62474590c03b03cd2c4e16e82d9025a2c0e29982a495d305dc57041db83b6080a566c17d058508560358214951f03c42f1869c90ab11dc428c047061921361d58a589093037c07f48398d6a1822418c4d709f1209e2ba82c485a70b4c2a086a48acf170c5b944e98b761322147c4e9051d0ea62a0856683bb00bc0ee43578b82071420d42af813a0aba084c50b02120ea204bc1b3012e0d5c215481f95fe078a3fcc14f0ab20f6204fc09f01420072318c1c70c611f2e1f1831d06ce2b4a3d4c1c30b7f0a842df43a78212142c1d345bf8b7e2c52317c42b04f218bc34f478d96d62d8a13cc293020e143413c4117822e0ec23b2c50b0a49) (ReplayFast.packedGroup 6 0x149a40fc3fb0ad111f60528b5087f30b04281404988fa0122122c17b104505fe40f805482bf244c1ed415d82ba05fc0af413787f204dc58c815e809b2d1c0268244920f024c38e82930e79088e01a89068443088c110491f829e0ae2117c039011d088653d82211435088e1178223142d2466543822314f1244e0a7814705951b7e28681070dbd243e2d681af0855242e0038b788cb70d9c2ef46138c26196c580490780d2059c047415b8272056a2efc1ad0bbd23fe0bc80fc91f30af413648f7836a177a47ac0b90e4d23ce59c8b0f0c89177e2d885df0c89175e2eb805491e3070c58a48ef89e61f12475c17b0119239e286852691c7028c0dc80cc84bf135c069825e874f034c1d346c18d82149235bc0110431117622b845c8217105c08545fb8b3217ea171c1b105c510c60198430884f169c213409786d6025a1a9c04f06a515962d485648b6700bc0f1443385b610ca1e5c4531305077616b81dc869f02741a7413f827e0f2a08ac1150b650b3e01282ce83e304440f84137835204da0f2c2ed0d6d072e0e581e48c8b16c4322441d883a287246fc2c5119f0b340a282b8919b00e459d48cb879a0ca2464c03b12b109de2868276918b01ac03382488d1b10a434683589187051c1ec48bf8b3a16642768b42916306540c7817c8b6707ec14442e384a20b8c58e85b2913706e405081a08843108405281a09123104c20b88908f4f1e9c41580eb0f09217e267820310af12ec0fe483996d6036a413c4c1089d208e2c885990af504360db80c5010a020c086813082b706a40ad467f8cfe0e1a1d3c4d704b90dce2d681af06e60e9a407c6c30a49199635286648fff138428047df805e2b9c0f147b582ee03f21aac46f06a91c1e32d860a8ba7008c2e9465582ea2b7a0dec459091606f40f1427980620bfc32480cf01a6097413c8b3c886310c432a47019072078a07cc03502ea03e2372c449087a12c2371c5d90cb9122e22c848a8bb705e42ed46af80421aba015c02b08b208ac0f046e188e22cca10dc49f04350bce17983930d6d1af60da85b10dca0ba234ecb4706311a1e06e826c8cff10f445845cd8b9a1932020c439008103be2348b64813703545a980ee8133026404d85c68c2313e45b5817c8c0311bc59445938b3e164c26745d1889212c227cc46b0465124e24e832288f716a42b4420183aa074c100442788260fc4279842716821492219c5b515f107c614d8288809301240f84401893a275a1e2c49f09610c2e28d844e859f11640f042c7893a0c9a097c12f02520682155c40b028e103a13ac40b081e099e0a383dc84b711e402281f084b311dc023830a847311e4383421584f609aa08bc51f022d08360808017011d07be232849283330b94164852483270b6c16c8b6e80bb06640c9800500ba25d446788f9042a00bc069894d041a257c0f7421d84ba033c30141ef843a180c0f184330862097430881ee843b183c0678266841b066410688cf042a25340c98975005e225c00281cd05b60b3c16f82d904e609d44c4821d0472269c29987010fda1fbc28180930556096c2ba85af1346149422f84950d82078c352860308f61a8211cc39d133605ec5b4421d800a233c10a89ae841b233c10682df0fe5083610a894d12be001202ec199032600140198465043a232c46180d300ba08e4466405d80ba0e6c1cf88df055223aa02ec1931196083446480d308ca00cc17682db05ba0b7c40d88230fe6096c0f186030c1a0172106c0d304b2001416d82dd05be206c411820d0fe50966069846500660e6c1cf88df11d6096446682a98a662c9212cc005047309cc0f186030c1e033c12e843503e6011444d421d843a08e447a839b073e260416389868473087411c825905520e6c48742a9843a08e412c890f13d20e7c1ca80d30472119401982ed000a07342d0819f03c6180c16389e5117e01142e38065139e0f345b8832508920e141d5836484b3001423c82590552242c1e282c712310f16232803305da00140e684d70726078c48386030d42123c24b8b7111fd0aa6002847908ca00cc1cc838d1232241c26f82a911ee09cc0f186030c1e0f140f742a98a662c9c1a4891284b3119401982dd05b2034c1cd839f03c6180c305860f0bca2da40a8817b01da27bc08c8b03000a11e44c682730c0207ba11cc21511e20e6c1cf8955058e256a10ec21d042a0b7c16c882b0fe61f141268948843b08744ae800505be08e43f9421d88ca00cc34e825905520874232803316ea087c4b942a988ca00cc00281e309ae034c301860b0c12033c2f286b504ba097c34880f109f613e413982750552069420085a702b6149c36185f484b3096410f88f284b31a1c00282db05be1f4c3d98259041b083433f421d843a1744163833312151746032800505be0cd42e880d30d0e1fcc33fc46500660bb40e681eb0cfd1a1e16d82dd05be215c3ff820b0f9d174616d82d9104e261210ec21d08ca00cc45089cb044e2dd210ec6870ba226142328033043a078410f896e843b0bb410e45d18aea1742359c46500660782343c22708ca00cc17682c70d0e078410ec21d0c051a1e1a48980858f0b6c16c817b0aee0b1a300c23912d1087600281cd05b60b7416f881b10461fcc12d899080bb00140e682db05be07b40f586010b8e123c02e821c8ba3119c2d1c49d0961))) (q (q (ReplayFast.packedGroup 6 0x1db425e876f06ce196a05bc0930f9202dc0aa8011897e01242c8863d002105563338155089715d406d4155816e199c0aa85470aca1f040248645089a112c0dc85990b3a23cc1ef882301920334042857d013e0c6413283c1075613b2322c4bb097207da0aac5470aca1f0405b8929035e191431f86430bda17dc0918183019201e40aa879e8ccf012425c81a28bbf066c0664547816e0d3e25f80490b220c760648b29069d068e25880da82bf1be437b8b4282430d9c3e140c18df61bf422740b7897e048403d81a3016e0304090815e816f02dc38c41a38a8e1f62060c729097a03042ef41218126164409081bb162a0aec16084b30f921dac2d6828d052e0c72090c0930f92199c3b5879f0b5a164458a81a30f8a0fcc0758b3f150a1a5c34a81830bda17cc09088f502b9199e14682970f92024c3b587c50f3e1ef42d6810703590316594823301891996075814e86a323bc3e6431d8f9a104c477831d0f9e0d443e944c3813e068200cc4c3104d003e0078019011d07de37a86f3089d014e0fb80528cb7159447b463d9652032217dc1d905f613ac22741ad835e03ac5ad8b3e8143137c2824049835a12f405080488a8f1cc412887b880f701ec397421f843e2462175c2eb049e20120d6c1ad0a8e0934129807c835b012425e80a10a8e06b425f87ef0bbb093c3a04547809212f405081ad0f82151c12887268847037446440c188460302050c43901b60ee42348b510632028418a43518a1a19920d6c567009103061b680c08093036c2ee8351035a012425f859108d612bc3c0824d069e1e522eec351035a1dd425780da86b301bc10c43518bba06b425e84bf0966036c2358469095e081c18c828d06060b4411a83590c7a0934432886f10ce0d44436463d9012203432d881486b31eec3f487e70fba1f841a8c5ad035e02741b383ef0d190d3e4788297002104fe09f8351069d06561ee81950761087e1168a93043e2a1a0d6c1ad097a036c23584690469087627987f2835b087425e84bf035a17742b483590c5f18bc12683670f1d18be1b3877a86b312fc10e81ad0bba036c2358569040e0a3447b8784835b12f40d680db08d611a416840118192217c2c58007002206e404742d1876e1a7410141ad8bba087425f862f01b612a40d6824d105d06b64028813035a0b4431e86bb06b22042317c5dd043a12f425981af01b611a4317824d07ea16a418c8303105202741b3868c8c5f12fc1fa81af0b522d8c34f863901261fbc168c29505a1177602481c30b2223c425f829701b611ac2c5c0cd0142217a2b4c77d049a1e4210ec21d097a036c23584690632080c5a383b7012515963e082950ed5111e06a87de843b12f425f859101b612a42358469063208d4103820300a22d1c42f83ab04e209ec477821d088e1dbc1b38770888f1f2447785a706e50876235846715b62a245058ad7157a0b3c26c80d704390dce1fa81af08f50d662d384f3103d08d649082028443111c1104049897e08d40248727049a1cd2024c049046a1d0218ec1af084e13cc2c1856485d71d54169c24d0e710abe38d824d0e3d08d602484bf046a094c12787ee846b01240afc4bf1205056e2038b66816f1da4128876c80f71f5c12887b68093012405b80db095212bc4a0815b05d62064318828d07be1cf4049874d0a1a169c3a284f300f5056e25e874306ce1d2209bc73706ce1ce2060c72b06ce1cba05bc9410126030405b82d7009212f42cc84b3026e0bac3a1873d083214340ad82bb05821cfc3a685410b4e12ac352858b0d9e19ac1d482af069e0f7c18d815f0e8d056e02480c1011a1c8c04087230e3a0b4c49941378182012409b82bb05821cfc3a6871d046a1d2209bc0c100921c743918749026e06bc360808107ee1d3434a85f302b60af439f41378e921c8c0d78081026e0b4e0758744829f22dc29240c180921c9a05bc04900fb12fc39a404980fa093c25e84bf00920da43f8409786da0da4405404980fa093c25f80490eed01ee2b4880f0da9012603e824f097e012403d8093126e1fda03dc04900fa093c25f87f7103218c403f80db11d60aa425787f3149613cc3fd4049809225040494049835601f412784bd097e1b0434c85dd012e01243d287f100f6030204bc6c10d2616b420984bf0b2212cc15d82c103762c5414b80970a1a1fb416987fa812f1ff43478800809302e405b81ab0d821a542f986930cce1a5c34285ad084601f412784bd097e10f42cc84b3011a1e943f8809706b20fdc18d831d02b61fd43f6814f07b60f741b88373009218bc3f980fd081e1fac07583a1142a148c34346c18b5a10aa03ec4bd00fa0da43e1466585a61b0203ec76b0a8e12f42c884b3035601f415d82c103762c542df82970cca1f0c3e487bf0f9a024c3de84190b4e143406d863105a612a41ef86cf0751199616b84130f7e1f3404987bd0a8216a41fa850d0cc901f6046807d0f3d2506309893b88ce036a03ec07d125224ca49bc2a110311a1e2c8859d052e2c5450882bd031e1a1c143493381fa284a2a3c4bf0f6111ee2a3847a925f15e431849298f3e03ac3e24927808e2154371c6e300a9249652385231495184e2c8859d054214da024c6130091177e14a85de82970f6c1eb814b165d248618c83b3168d10de21b84fa9227100c1ed45d78bae260a293c50d0526) (ReplayFast.packedGroup 6 0x1521d0c5c90d56260a1c1c4bf05a10dc602484ce86a72b940fe435189e6024a1a7c4e709c61692174c5c316b907c624d84b0836306c42d781f105d10cce2378506863b153c15c42fb813a2bca173c5130a22113a172c31109890b5e14a8b0c80b716d42a585a50a9a2c4202cc05b000201620a1c0f701ea0b7c5a281a10286082211ec1b105cd03b620c82d7096a188411e402f805e078c2f180ec85c32a7c557839b14c1052e0a58aa315760e7c53242d18b76133a113c04708a6175a070c0e106a50886110822682ab16b40aa42cb8a9a244a0adc54d02b508a61a3832f1459089e114822714320894514427f866628fa11fc27f047e2ada164c34506962a7a0a5c14b14ce0e6452f414b873a0e6c552410382960b1c00b8b2f02050abe22c804702fd089e114822714310ab608182c6854f1acc2328033084909fe55b8397073e2a82121c4d509f503162608b11018901f6121807c82ff00940bf427780620e7c36d41bb89d606ea132c45f03c509565188331158d0936538839314d508fe3688a62846b119c3ff421f866e2b12108c83304a21fea09ac3ff0c3104160828134841710145b341558b5e05520fbc20704fe080a0f8c2c90ec907761c183c0838f1aec2b141bb81ca0e2a0d6c0930e820a5438e41a38e82024c148873c832b1a6c099416d831a106a0aec5990b3a06520aac5a710d9032e23f8314818b02941b040c1831e177a034c4a1064d019e0348067034102de0038009016101f62518218802b0c641dc8314801f003c1de84bf0b22003c5b98011009216842cc859f0b3a199c060801503e20a6c29d80c500fa1b2c131859116e602dc0db82c2818b12e425d859d0a760bec12b81e9097a16842cc859f0966093c12687510dde027436582630e9e082c11f861d0c662c2c1568753027210743924015897612fc25e859116e6004402480cb002a0314146815504a61cdc1b388f682ab12fc2c88b730fdd032e2c88b7302a9031610288d7040d03060078049018a003c25f81bf0b22012414d80c080fb1c0c12986e8802b1ce412982ea801f004425f800f034606b425c84bd00fa01242cc866702da15a4317815d037218f406580c9002a2c5c0ad87870f961e2a0aec011097a18bc2d681bb0ece06a404083f708521a542f987a702b906ee1268776835b1dfc12687928347164402484bf063a01f20c1c18d0a79056625c84b0801f024c007866700fa056416080490c7a032406d8203040e15f40ea8aeb06320f0417b81a2802b15e410f400f802a199c03e80490c7a060c1ab83c10192080c10380db0afa07545758319001e068e1d58575117d060e024807d0c7a0054333816d07820324101820701b62b8c0ea8aeb0ae60c6400783ab117d05b6024807d0c7a12f40648ae30469057e2bc80da82b310241ab407d80fa00440ac824f0e39056625f807d0eed053e157824f04a61de2082c509075101f625f8011020a053c03e82530fdd01f603e814f802204140a741558022053e12685dc827704ec39d8253100d04ee127824d0ead041604980158cce005449780da802b0d3c0088105049e1d2425e86670582156c0088105049e12cc20981af0b5a053c15e8723120e005437586ed0e861cfc39e820b0272041c09d414f897a0b04008824f0b2212cc2ce82bd052e2c540c7828705121d0c391873f04ae07a404e820b027208fc31282ac8277143416b809d03ba187c36386a7047e239c29285430a8a07b422a843681830304064413186ce1a2a082c4bf0fee199c16084bf0f4a12fc33385ad035e004415e84bd0fe21fb409c8367020900562d680148037128c10b4015835a060c0758a84802301240088015097a036c064857d16520b4200ac049097e00444a584bb09720a842df818f0b3a184c100801b050e00542df81bb031a184c15084fd040a0b2c0fe86b716550056100844f002a081200dc4e10a0e113c00d88f8822b16a41f8847a81832ca42c540b782220a6c0988233040d02d62b984b0802300441de80b48023024c3e480b5016e12ec25c84bf009203044a586f30dea07dc00881b70b42167c2ce811105360a1c545811504ca03dc0b684c2818b0314103413383660dac21540c1816a02dc3e284bb097212fc024859d0f82252c0fb879f037e0fcc479828d05221ef4088853b0262099457080c8816f159c05ac76b012602dc05a80c116be0d5a060c4bf129602d402484b90582068a05ac79f016a159409980b701820694494835707be100c3e085af05ca1f1c321813b0c8103060d28929097e03043e085af05ca18fc32185ed0bee048c0c183fd02b104ce05a82cc81831f543d982510e5902d63cf80b710320a5c494828d034a02d41ab83df019201e40ae85f50bda048c08387bc816b02dc40c8297018224a415e84bd051a1f0c3de87bf0e4e106408380b4818302dc0e384bd09720b8425f80fd1252140c1a882cb01820a9c05980cb14ba09543118617042229bc58b80c8818302dc16583510a0624a407e8819051a12fc024829701821c843d187a103560552060c917123612e42cc859d034a03040a787330f761f843e88095020e048c2f485eb0c52173c3418277026604ec12b82b90fca13b410c807707b60dc41ef83a0829f06942d3814f0f79030625d84b90182057c0aac5a7029f041c286814e816f151c05b87730ee2)) (q (ReplayFast.packedGroup 6 0x6f626a8415082e0dd41be839701a22ba447d41bb862e00aa02dc02b062e007c19f899d0686007a015c01f067e00ac260801f0056022401fc343068e107c01c88e08057007c19f8089007e263c1a3802a807f007c1978055067e1154044841908260bbc23b83070cb2195c2e486270cfa19c4355836f09120d1c059803f005626644c988d100da12ea01fc4550056264c46883cd16e206ec226848f12ee13c40e886a280572b8c370822c803f016c0de808900aa00fc20f86e10afa03bc00f8317045a072c1cb839d005508b644e88d5118e078c456402b862e022420f80090afa1b8401541cb882e227c47e80bb124d00ae137830b060e00ac32e860d063500fe04480550396107c0048039007e0c5c116837504de11dc18385c90d56122c185431b915a229a185c8c7127224f41988437126109be4da88d513660cc421b89ac845b1a0433c860d0c4e0c1c23e88ad1259072e044841f007200fc1a288c7113a072c456420b868a23a20dec05b01121b845718943074223a405d88bc80b706f41a081bd00b6015422a820b087e009c45e420b84160cac4e6420b867a0c6c4f189ed07e60f342248b3108fe245202dc05501120d0419e832b04de016c4e289d70416106420984e284171154336866f0b9219dc3258307045a0dd417f8031041508b61cf83930415016e22a841105f212745bd8b17096212f42da822d001a007c01b8035087e017402d80bd06162dc41a7893d089e120c251430b882e104c4ef890908060e7c442426f91b21004470422d967601b458b850f0115082e224849d138626b44268900837b02244d281bd11a20cc41a28993080226720dec089037a082c25885b5045a1b4c20c841508262c5c0ad887c845b1064209808d01660dbc33686750ca618345ae85f1129e01944c98b3b006e22ac456892a80cb106420a8065092e0c7a105c419082a123c24e849f1326253c032831f0cc219bc4c9841908260dbc19680b311d626720dec08900aa106420a8417037a123c221849b0932127424f8993129e019418f86610c4e0c1c4c7822d0186082c22683b30776223c279888c845b02343ad836303bf0ecc18a41bd8832105420b84b1018602341ab83b3080621d45bd84bd06c502f625884bd0b6a15342d285170615022605e847108a2022421281df045a248c2288471084a077c1ed88ad084a0cbc0de80390832104c301860b0b9219cc183836f016609bc18b89ac84df01b413743db868625aa116c0bd045a0222132c419082e104c43b8891097a13a2116c45108e2109445381df8832104c0ef88a3017e09941b741df845a0f6c0ef86030b920c1c23ec317115d0f6e20c8413017e0f6c167442588d211c420c8413128625c421288bc8743105c18b88bd1376009449341bd88d211c40de8943068e231a132c66d0b920c1c18b892c837b11a40de88e9113a009413281cb8c061724183831711a906f6234802b068e25c2044c0bd01122394234834713e9022605e846913ea02241a1817b13d5022605e803908e224fc23489f50876015420c8415082e104c4b6822d037a0224059836f0cda19d433b860d039624441a1832f13d627245b88b1713c211f426a837d01a203ea0dec06d065e272205ec43b00aa106420981bd096a02f44d28347065e23444c9806d16e22c5c588899907a60e8433c866f09c7138c1b740bd934211ac49584e711a22584015c419082600ac05e83da89cf15e40bd896106e2170420744bb82f60dd404483970975138e05988ea898710b426344b5837a12d44d044c18686267225dc03511f512d60de899d06862694235892b12c2106420988ab084b02fc1b786750c1a22b20f1c707060d06f602a842503c606f2218c33f13d906f60de833f067a27b20dec43d087611442358341067a0cac49e89c511c200cc58b843f13be128c426890d073e10c40de44a3806626d426283070be219744ab860d0c8e25aa0f1c34103c6015422884a3087e009c19f88a308d622f2251c1e3094610ec25a846b12722dc41958930896b0f7c21d833f06560fca251c8c708d60cfc47441e380aa0d041958451006610fc21d81e3096a02340bb84a30066271a25ac451006610fc21e843b11ba236446583cd002e0e2a0f1c0330832104c059836f0cea183422881e2894724045b8890888ff0e7c226447b879a0cac4e4442580aa0cfc212444d882a105c20988830766221a212c451089a00cc21f833d084910fe1c9843e889b27d4235893e884b0d041958424887f0bfc5788374884b10ec47289eb13922dc44f043f393da23a44e68b7113c50dd620a841709aa0dd21d0c4d5112e110421f8415082e0df406880d511f600d40bb801d011203ec087812b084101561f9891b082a105c02a89a900620d0419e833f065623b44f889fd13a212745b889e701aa0e541bb867d0c9a0bfc2328b6b128d015646089f9062e10944df865d0742011c2ec841f007223b405d8054874311441d04437893a232a183c419082e0c1a215c65d0bb2174a214caf1082a105c06a8376884b105c18b88c110aa26fa204c04706110fce1f9840913a10fce1f989a9065e1092204c429081223b2214c3f313520d1c212440987e626a4036840902ee27c41a1842581de27f2204c3f3135200f404743f386820cf419588ed13e22ddc4e843db86de19c430340558042) (ReplayFast.packedGroup 6 0x6f613681c1053204440de82868173293c50680b9157502062da8040803304e41fb80810031073e24c849b0b49072625f8198837b163c58a41bb8aee0cca0c6c49f031904de1b48862812f025c09b41a981b6003c25881998b6a133a0c9c58f0b3a133a0c6c21b042e01bc125418988ca25e20c3c4bd0195029626b80a4811300840444181879a0e2a0bfc1f5049505c616d82d91239036606c80ff0202049c5ac416d85aa041c2fe415796c60e8c34186948247115c4bd4103820628ac517832b1459040e0818ac106622afa081c341043d033628a8286814b11e4139848d0d56183c06781f30006097202fc1cf00be171a044c0b9044d01d623187010485015606a839709aa0dea01fc5c30991007e5a184ce803306a43c6400d8832003400c8415003e105c1d98874801b022400f800d007e030c281403f80ea007c00c800d007e16dc2a6841b031a0f6426f80a500aa0ecc08140a589be11b420f800b07662cba01fc01f0032003427785870832061c0c08581082e00fa044c01f00320ed40524075803e006400684ef0b0e10640c381810b02105c2028403007f0ecc1de887b0f5621c403a8796803f006420c8413082e21dc1db84170826106400c8877007e1eb400f800d0b1206040c4858110fe21cc04484ef09c20ee43cc81230cc9022620b8413083221dc1db8504807f022420c84130032105443e803f080e22041ef801f082e21dc00684ef0b12161c2c083b7077213fc43f87ff0f32112426e84df04ce2c5c06685630daa1b0c2928123851a0a4c5778858819b0d1c06640898032106420a841310fa00fc203801f082e21dc006841f00120edc27f844909ba137c1938266807f055c00f8ae3001a055c20c84130032105443e801f007e0224388870f0245055e006801908321054209887d0112007c388870f00aa048e2ba8501017b2d0c168401f803e0034233846d0876006458b8123001a119c23680bc824723a4066c33f11a1006600686d30a5e00642da893b09fd006636985910b1e003427784e109be03340ab85bd0b8a00642c78589082a06042c0841710d222340cc8417082a21a41468123052214ec42e41578826033420a86d30b1e164400684df082e006444540cd82da1b4c2c68591001a137c0ab87f911860f640c6819706ca06042c0841708260c5c02a84a90ada0c44066888511261ebc430876107fa1afa0b6c6d3001a05762de85b70a05055e369800d0ade14bc2814019862200641b241358ba213fa091c415082e21a414a879c817b0d1c1a089a48113137426f88c2807f00fc10589ec80ab0154218899c80eb0ffc2c2813480ab0cf41a189a4803f0034233846d003e273419589a4803f0cbc19f8992801b105420980bd001a212a00cc19b07610036006801f00aa022400c807506be0d842cc819707b90066044800d00320d7c25e80888033006400f8055062e26841cc847b13d5022605e8413083220da00cc0bd001a02240ab8419082a104c4398713110e1c54188812302ba0dfc00c4157817a105c2098884817b0ecc20a8417017a2112092c5b7024902f600680bd02ae05b44c9833d138905b6195832d1339055e006801f0112055a05ec3b30179055e57188e50662272205ec055017a00340b6831702ad05b625e835e82af007c02a807508f62682092c40302da0b2a091c35f0c2a0eac189819707ba15442aa844e822f12f430a400d801a007c04489eb067a0d144d0842f11c9029620b841308320eec43b405b814a0d92006c01f0112015400683cd00b502f620c8417082621dc1dd840310e221e4279887a80b7278403a89b70832105c18c88b900b6011c1ba8473061101d618b88b913422784013806d88c210fa006c00d082a105c422400d801a105420983b3109500ae03a8328801b0ecc02a800d079a00ac1cf8393121201b41a088dc80db05dc1dc80fc805701b4044801f0056003417c841108261c4c19f8341022e02f44fa4117912a064c44c406d803e00ac0068b1706822392006c3b30019016e5b289e1072e2442006c05b0056007c044805507720edc03683d307a20f3417c8581082e104c1888117098a1b740cd83b10a2e146c59b844f001a07240ec87170dce1bc4382870b06020ae427a84f10996253c4c7870d03da2c0410785fe80db007c044832700120c044d0405b879a0ecc1db8419082621cc00f808900aa06040c4858111120ee4188879b022e131442d88110996149c14981eb0d8e17bc092805b15c61b8449f88e508c602ec0bf405b882e26644c7837508e62c02015c4a5093a128401583cd0642016c1d98419082621ca02dc05b068e0f7c1d983b7003e015420c8411030e06040c48581082621fc2798881083a1eb41dc879901d6055c2fa85ed0d86048c293829510b2218c16e851f0b72169202dc01f13e900ae1d984a1093a131c2da840a803f0154208801f067e00ac02d81bb112e0cbc1a3899311a201b40e58999037a08b41d68171094a12842d2842d062210642088413076e152c439874b09e622020b8c3af112e104458b8b1106ba0f4c0d08171011908b64c984a9045a2c5c1ad84170826130c4428265098e13cc2da8892845b106420b8413088612841168321062a21dc202890a845b105420b84130986222a0e5c3ab079a232c2248384837b0cfc0598419082606f433c866f06dd)))) (q (q (q (ReplayFast.packedGroup 6 0x93c04987f70b5a0a8200cc74901261c8c00c873e8093044c009c073095a004c2358a81000e1b8402481a880e70b14166804d002611ac5408009034e001c27c86e101c200fc0ca8073040a010425881eb03fa126424e88cf0506073c54585bb027608d408181ad00fe02fa039c2c5059a0134009846b150200240d3800b0dc212a401f8195051a010425881eb0892126424e88cf04d60f2413e829d053602f409d814f02aa06bc18c830300ee0c4430a807307be23cc5b186970d12042441640778632013401f80bd029e0b141668007016e0c541a183ab02e60f5c0a48741014e093c10e80c480930b4425e80ca8027080c0f48005040e013400985b50ad612bc0cb834116fa07f4003841f0631004e1038203032a01341628041009211a412684b103d61124467821504f6004a024c2c5059a081c146820301c200fc02685fb00920c642c885c107422df405e88cf03ee0a6c03b849f078a0d641a184670c2a05ac0b98b4716ce0eac0a4821b064204c20a4c253045503860268b6b0406081c0f4800501c216d42b5819705460d040b7816706a50386026803f059a0b140b78b6b0406081c0f480050be217ec46780e10742019c12440bd85d6094c169403f81b6032401f8167010a01342f88b6b010606e4101820703aa07a4002804f003a07a400281d5009a17ec05e8353052e065c0a482c48093012426741138b860614024c37102b100fe064875b054600fc024800f16521ea408982c2807f132401f85b50599044e0268203040e044c14b8281053a0b34007834e822707f442b8485007e044a151c75b009a2dac101820703d2001415185b50ad6065c1bf42a384060b34020828503f900662d6801885431fdc3f680190f490a3e15082e6850b0a5c1034191840606441a9423784062df418c41978ad615c40cb422786820d4a0cbc1e9000a0a0414e800f055d064621c841e829b12b42da84af0ad60e8c15740cb86320edc06540a790da21943e5886a809b12fc0c2804d03920b12039c191032e1842026c0730d9a07e45828197097e08dc11382df009a16d418e8afd051e0532026c0db056a01cc58286cd0096029c11b8227059a08241bc82a303ea07e415b804d08d22d24005828503510ade2fd88ce856b0ad403986cd03ea07e45828197046e089c23581eb05722a0400585d104d50ad603986cd03f22c140cb84bf046e089c16f8207056a07ac15c83bb15d507ae24d855303d50ad610380730d9a07d40fc8b05009611a402641318eb21d4c3aa853f026101ce0e480db00e611ac1e24073897e06141018241040e07d415b82a5097e0ad42da807315f90ad61018241040e07d415b82a505be0b1415a812e856f07e425f82df09d2127c18482c5056e0eea184c4bf046e089c16f84af0611093623483c4845723cc18f83e107ca1d7a098c131035e1c7a098c7510eaa04c43ac421b94aa093411583d3043628ea1ecc55703d50f4e1ca839f14990e8e28e851903d509261d18318848f14ac29882ae831b0634123421b873a28e2039c2df049204bc15a807304350f462b58571055d01362bf804d002a0a921ddc52d0a6a0aba058c06f01610b9e1738536876b049c09581a0814b148c22a80a4875f0ebc18c4285889209aa05fc925017e27fc2918a00809b0c641db804c839f07a4002828f050a073c0f5408b807212fc462808b11c6023a1d8c3ab168d02d623380b4875b11a4258430985ce0c221d1c039011502f621c8443088a02f40d443a184f62df21bfc34103f90df60a081a081d71d1438e80eb0e450dee23185b282270d3c16640e786ae1d6a063c11301cd027e04f80c686f3064426642d7921e2c3c16b437383720d0a027c04f009606821b7c0e509d608521b4c4d504310d8e2308b5686bb0e7c3488b2304150d6e00b80fe82c305840d0424d849a0d6c539839914d10d6e1c6838f14d909361268a74841f164c10741cf8b26073a06cc59301b104be2c9812e8287164c0a140678b26019a1a9c59306a50d5e2c9889a869f164c219428f8b260a3a1a1c5930c590d062c984808613164c18442af8b2616920d0c593034102ee05d82ae867f118445443318dc20c6209ec13d02150c861278802863f1d741f88762843303541ca8378832b074c0ea8202815b065430f407780ee129c10c4003815a0072000c001000603c218dc0d506f5087e2ce85910a6d076607a821e807b00f442440bd83b202f200fc1d9003d05060ec814085cf0764173414383b2050a086c1d902190c4e0ec88be813f076404f420983b208220a6c1d902990c2e0ec8b42861307642a4430183b2136a10bc1d9143d00760ec801c83d7076422740ab8b5607aa029c0ab00a505260a4821682ff12fc0bf42f988b216ca006c00d12090bde006896485eb00344ca42ef801a22d216ec00d13b10b6e00689d4859700344be4299801a262a149c00d12a50a1e006893484e7003446d426f801a276a133c00d1381099600689d284c300344ee425d801a26c2125c1d9046e089c5a2422d85aa1b7a062c5a906e5016e062805a82170b54085404d8afe0132113c6ff03aa075c366421f83b206fc07b8209013e020c063421784c20ae2107c5290a5e169204dc0310135082e23082fe83e7094417d41ed8b522d8a0f5c3a914ae2ce20ecc2f505ee0c620e3c1c70d29070620b841506f9) (ReplayFast.packedGroup 6 0x10e22d84d7004602bc07f82770abe157432480430c9500c6018839f015d005e0b980170395010e073833f034a033c12f8139074e135c06981d1073e00c4176809905621254350804302ca11d411640438086018c2e340998a1a0b5408380d303a200c417686350c6e18cc31586c303161aa413c8527013211d4248823b096d017e09c83a90bf2041436b805f0086062a0b2c16d0d92149a0b0cad515ba0cec52540af815e082a063c0c7083e002400581968293117c34086770c1a1ae40a481e082b3180c30485c90d6a0c3c21a86c480d701ac57b41498956090a00cc171003104fe25f83c88163012c0584087806a021c0b4817102c102de0b880b6819312e402780c8827711a42d1411f84221d32054c2a503fe02a204fc58f0b2e167404f410f8afa00aa086c09310420a4441940b5893a02d207fc39f06c5032e26f81ba80b30be408e8aff00b10066095801881930eb4015409f855e083c272830081231e240498295105502160018b0880f314cc08f406f953628841a58a9680bb0fe407e401d81ee03d40eb801d028201ba00acb7d042607f2002c00500ba00540ba8b1a80bb0054002809100f2021402e8015033a067c16c8005013e032a02ec1e70d5a017204fc07916d60522048cb1b002b00140df80150402024407b80f503b2027c087822306ad02460868004802b0a6c00281bf019202440c186d91082021400a86e10321005600a8951046d006601a8018800b06fc0028207040a0ee44208b470661001606481bf000a1b845948439108204ea002c1bf0122080c0df8129019207a40028067053608dc11780c8819705ec0b3816b0b2a166c2bd40af88c21732040c121010100ae01585bb0da602bc257831903920b4406588d3044d02be01583b70b761b4c0ca86e506322d1c182801e805700ac25780af001e03fc09f82031652085a09fc0af063200ac25781950aea12fc1d08051030d03fe2bc802a815f066401540818f861ec43e3813f0f7d00ae04086e5008207b42c685950b820c643848241040603fc01583b906220eac1528aeb043608d40ac81f1034e237a015c20300a20f0418a80af044a08ac334802b07aa1fe207fc58d0632165412086e50e120104155840f015e0ee41d7831107560a9413a821b01fe059411a8158815f080c02883c1062a02bc11242418dca11ac59484b1150212740058073047f102c1558275075604c20f6c0810dca06543698319003e133c2fd837108d6119c25f8203044a0e845a383b1076605640f8807d11bd056611f809302b207b211ac013129502060ca86e50b860c6400f846b0101056641a81590e8904d62338134830f0c4c1d58186817702ec55741eb8d26186c0f941dd846a20ba040c185097e02020eac1d5107e0fec42941d587de0fd442140b1848202c2097c12f03aa214c1f4884a8183004c06040a783ae029a097c1eb107d02be057812e839f073c0ee883e846b06cc3a0422b83fe0a6c32f822506be0d8402588568177289c55c8a7f140a02ec5544229956a2abc1c78aac81730fc405c4081852e0202113c203053a2df2112c20305362df210ec3ab0711086e0fa8202842f085c5a78aae842f0b24511833d14490856134823881ff01c416340a983e203fc10b80dd0515000e05480028427012c1b241f7855a124a0f8c00906b507b63c4882b05ae20fa0f5c84307ca20f20eec3e3107907561f083f1109d073e1f783e7109500ae24e802a838f0b1c03941c3812620bc148881c8373024c4158291103501be03783b4835f16a40e381ec8343062454f416f80e20ca20acc36b107d04de1d182888147028c1b683670ea1028e09b875480e701cc0518159069609fa0b3c16f02ce06820d6ca9f031229f20d4c013054d065e4658449030105ce1e6838682b328dc19c8aca829f28945558339155d050e54f8a95156a039c530409b872a026a076c1b70285039e018835c80a7043c02940c7879a10ec1948017087a0e2a062c1e902b103065298a5b044a283a008c013002102fe0aa85a910dd028e0398ad3148a0cdc5674073829e01ca047c1ff011d02065be820280e703b43c18072809f013c04080da810716d426780db0aea087a040c20716d60322027c17303d2001404181bf009e0a6c5a8818301b617ec051837f01020d4a027c1e9000a060c027408382e607a400280830b86070c0ff82850122060c2fd8226810705cc0cb80db018a03240c185fb039217c457582b9058605cc06281a9032e2bac0c180db019207a400280c101ce0a940ea80bf010607740ba80c6835307141d980db108203242be869c832f05cc06d80c90bf6031457582a503ea17c446f40c582e617ec0608183019207a400285bb07060a740624173840620e406440838106021400e412182421f220b5c2cd06e60b120acc005068103b656787831471027604e80ec81c3119c45080e1048d053e1a2832d067a28d20a4c57d00b904ee36c801482632cbc1ee4113944a2a7c1a58aae821305ec59d410384520952070c56b03e10316073837e817f16d4257801e817b26ac02c40b780ce1952053c2130566023e1d1828a80ef0ae42a983d88033049c00c407386562902026cb4b0a6e14540fe40498ab2247a01fc5b509910066033808e8027036c00985c3007e065402484ad095e15d4147800f057a0f2402682c10032)) (q (ReplayFast.packedGroup 6 0x50c06984d7009a0cfc12f8031001a148408d81a5003501160f286510bb2192433b860f051a009c176825703fe01b45468aad039a01ac022825b01aa01541b481230b8e015c04a81ab027900de02f8001153e280c0f286490cee017453080630ca21764307828d004e2abc01b825703fe01b45468aad00d6011412d805506d2048c02b8095078e06ac0854037955e298454f8a950226135c01b805b006101b658381ff04e208e45464063953e2ad40738aad08ae0d542698219074a0aa40738aad00c6046404d86010055018e29984e508de01e40e983c10c6202a4152818f011d017602f800100c6017455a4063953e280c02f800108ae079432686b50076037455684d50bb62abc02d84fa80bf0c640e98a9f00be298401d8b21156a0e641c98aaf155a03741d580df070e0f3c0b9821d152a2ad454c80a5151a0ec400181650c2a03ec10f84050781017e18c8a03153e0e7c1ca8ab5155a039c0318a9901ca017a000ca9f1406009c54c81e50ca2179c2ec806d14c20474000805680db2a645018a9f03ca192c2e5864d0d6a01b45908ab480db00ec22b852309ee20c402d8a9508462aba035c21503c900ae074802b00d30aa45574065851a081c370806480cf0c5c55340659562280c02fca9501a62a7c22e80e905c2047419f8ab5072a032c556405b8ac21344559402b8056289202cc2510479013626b8276808700ec199800f02010066093812b00ce065400c80870096082201ecaeb040500ae0a98a6080530654185400f8896003a006c00d0085006e006805e80272a64530809f14062a9c2158850801f057c00d8207007a0724007801b0ae215ac2688007018a07f4102400f832a00f437082bf001e00440a6400f801e052c01e846b0392006c0ca82c116d6134401588b1000e002c2b8802904da112409b804d0122004a014c14b019a02440374013803601ba007c1990036020c061800f104600a425e84af16ca05d4009814e807f13e4103402b836e2cd40be401b80b6016402780c3003615e40c98167002200a40ad802b062e073c05d401b857e016c02c80c3007e208c25e84bf07be101c00d82210101016e02d8061809e043a02dc5b5048a132202cc6e1009e00ac06d403d904600fa01cc0f7020900d6027802a806706dc07b80d8805b044408240298b2200a4016402f81260efc01e40138242004c10b402d893a013c08384b0805312742578579099e004425e8069162e002420f8216802f16342da88de801b00e412e82ef00b600a400b828705ba0a6418b82f5005e00b4132806d071a00340358005024e04ac05b402d862e0bd4016809900c60034068839b151d00be16e82ef062e0bd402d828708b2005c14c8029005a00cc132809900c60034068811d00b200bc0598064806701b4006803503de01840194017802e0c5c17a401785de016c016828705ba14cc03d800d00da099426f818907360b6c00b88b304ce0cd4137407b85de0b7402d8287005200b4096809900d61ed4132838d05b501b61ca842903c901ae22b802705fe192433b8029082a105c0d4896706ee034407c406582a20faa02dc02d0c0200a201cc18b06060c6201ac029059602bc16d402984e600a4016834d04de00d419b80b504cd00d601482fd030d00a601a82f504e60034014841905de1b8418b828704ba0b7409f865d02d2183403f82ce806b00b45b082f48067136406b81c0805b01b4130827300f600b4019826503160bd41cf800d006a076a019c393072e0bd4006803902ee0832016c07b00da09cc130802d05ea00e4019826506ea19ec331806b02f60a4c03288cd04cd00ce03d806d04e600b417a80390832105420b8413018e107c220803310e6221c4428381010900ce01682f500f601b41398419082e00cc1d9887080672bb41d9816d165e05c41e780e3038a04e2016c07b04c200b4137806d04e60424143803304ca016c0bd833504ce2dc422483eb0301016e19a8267079a0c9400b805a806700cc0a48374821301b4139807b005a09bc01b83350212099a03dc02d04de0b6c03d834905e901ee16d802d04de098420c841700f60034370828705ba0c5c177825d115a011c0ac407b85b605bc13082dd030601ec1324183882e0dd433c862705de0c5c42a825c82df09841c78399073a099417a800d00f72d9421e8a59077200f2036c02d04de0d3417a86e105ba0bbc143831700da078c12e406d84620b3a016c26100f6062c17a8273005a01b4132833704ce127416e818307320b6c1e68017064605bc36e4183805a060c12e801706960b6a0c5c31705ba0bbc12e83070cba183445686e1050d061e13982db06960bd20c1c20b15ea0c1a09fc18305dd01ee17b807b0b820044267407b85ee04fc009804f0832104c00887db0afe061403d413f85ee17c409f85f10026106420b84130fb60b943f141838832105c2044171870a2cbc20283ea82db19fc1c2416b825a081a0b4c259008e1b8a00ec8bb0039053645d814c82cf22ec1e8416591760ed206cc8bb01b1019e45d806682bb22ec1a9413991761082083c46b08d200ac1034105917606dc1be40c5818a0812073c4df06a90376096884880bb22ec02e40af81ba2ba2054c15d08350176237805c813f2ac423b8aa68133137c4264063875625fa02ec03b03a604b4299805d013e02a200bc3ab002d) (ReplayFast.packedGroup 5 0xce009803186a22b0c5038ac91466022454e4027801e20cc00783bd10a6006425482050066004c0ca804b041201c408188f6804b008c07a80f7032a000c36e4019840a07a400780f501ee0ef40028195004e07d40fd802d0006009400c8852805f07ac0994019803200ae08f883b0e9a1fec05682fa804b0654102802703f6082407b802d00e2004c0fa8023001e140c1de802b005e00640ca80f501ee07ec016800303ea00940188351105500c60ca81fb041203dc0168071002612a41a38160804b001401287430fe220d41288a82804b06d40748005004a1d141a883f1069a055a012c01303d204cc349861b03e600943f9402f800a065407a80f7004e08140fd802d000607d40f4800f077a1d240498837105e1fdc0aa81f30c3618ec02c402b8a060ef4015883f06a2290c1978a4a8057140c1de800502320064015874506a228f45288a0108ee114c05e402b8a0603a40d9802b0fe600bc2b08b630d3e18e402c882a805f0fd40bc8a4e80570d441f88a43066a055a013c205001e140c1de8005034606e40e1810d002600960bc83510171008e1dc8205024e03d407b819500a22d1c00180388037065402980ec803316c405f4013800a0062006c2c5001e0b0a000c02b001a00040b588fe801b008c530800d153201941c483ab074a004a006c00d00560c5c018400d94c200ac53e8a9f03de182c327800d01fe2ad2006c2a900030004370801b0003081c000800d153e0b84013400d801a2ad4299802308da0282006c031062e00045308a7d155e0e740d04001955e00040b58207001a2ad40188317153e0e6401240019562008c0008037156a00ec54c8523005d00ee01d80dc806f037c26f80428063280c5588a7d115a18142e5845913062a9a012cab1000206b2011caad1406008c55a84d5005629f401284630062298406a8397006e180c30586090cee179435a831b01e6090c1e1815107da156c2068aae806f00c4530802b14fa008c1bd8ab48063280c0158a7d004a008c55a82f11562008c55a8aad1406182c327803105e62a7a018c031155a008c0158a0314fa009455a85db155e08a403a856101de2aca018c20700572ac4370800080472ab4011802b006229841ca86e1153d00c65b0801a8057081c0118aad005629841c880688047008c5308b61153e06245908a7c805704b40064023955a0354501802300562a6408e80f10bc21754558845d114a019c54f402b955a2ac40138a9f0dc229f422c8447165a00aa013c2fd031229f400dc0011561003607e800f0619000654f8a03004e0bb44b1805f03ca000432480cf0cee0174530806309de00dc1ef8045152a))) (q (q (ReplayFast.packedGroup 4 0x12cc008800100fa215c14d827b003a0ecc092816d000a0c4a00ec0970242028c06082e301d5006e01a86e108d2107c10185b5000e0a5c0c28b5d10ad00662348034802707dc03940058aea12c424c857501c204d2001c12d01ea03dc0db800304960362001c00501ea000c15d816b046610f40de4005836e058c0b58233087205741024003877e03d407b83bd000a06540078023040a07a400c81270036004c0aa8021004a00cc3a4882f0fee0d441dc8251108e142c0d881c303f600b40a08209003a000c0388837013a14e429f8541109620940248263026100961de8005004a20ac0ee8026804b0ef400281b5004a00ac3f9874504a2075435e402b86a20fc42138583035d00960da83bd02aa07a407a80f7000a06541488025000600ac0138744805700ac3f9802f106900ae0da802786a20452012c12701ee0ef40db819502ca04141a1814703f6205c09780aa80430ef4007801302aa008c093801b040a07a40028853004a00aa009c03f00460064102800f0a06004c07a80f7077a06dc002819502320364001874b15ba2b645248a0915a211543574019804e00641028023001e140c0098021006200ce1de883e8043081400980270032008c0078503023200cc41580210ac223ca010cac3140e2b2451980470042015c2ec86b10795) (ReplayFast.packedGroup 3 0x16d43698001040a0c5c02783b1001e02342bc8012800b11a45998003840e0006000800f000600641e2400380c2000400786e5006a11a40148185001a065400f801705a20104001829b0079000e0c282d1054a000c0028015040500363708034800b00d4000800f000a11a41e2857e800b0014370808b040607e4001c00100061b8410181b7053e0ef4007813b08d2013c0ca85fb025200340a2834302fa02c413a836f00ed00161c18469097e0ba4152817f03ea066c0c680a70d990006000800501920612002c2cd000300d4370804f011a11a40ca828d0b6a12b420f8b650da6001c0048327040607a400d84cf16ba)) (q (ReplayFast.packedGroup 1 0x13443708205000e0024005848703be17ec37282c7047e071a007c00f0da616ec2e080010622003402781070962127408b83790781003e000803e801b) (ReplayFast.packedGroup 0 0x36c0028319001e003400080031072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16074 : (runProg 6 (evenMask 217) (s16074,get4 s16074 0) p16074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u120 (R u100 (R u84 Z2692 84) 100) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5442,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z6730 u68 68),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,(R u38 Z2368 38),Z3467⟩,⟨⟨(R u38 Z267 38),Z5834,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1376,(R Z7213 u88 88),Z1376,Z1376⟩,(R u113 Z2633 113),Z3706⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6139,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R (R Z1763 u102 102) u106 106),(R Z3013 u90 90),(R (R Z4315 u26 26) u90 90)⟩,⟨⟨(R u15 Z730 15),Z6434,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2122,(R u63 Z3235 63),Z4965⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5520 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z6947 u88 88),Z1079,Z1079⟩,(R u127 (R u79 Z2447 79) 127),Z3543⟩,⟨⟨(R u79 Z331 79),(R Z5962 u68 68),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u84 Z1438 84),(R Z7525 u88 88),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u113 Z2738 113),Z3765⟩,⟨⟨(R Z587 u44 44),(R Z6178 u88 88),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1911,Z3082,(R Z4752 u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z6559 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2159 u44 44),(R u127 Z3261 127),(R Z5075 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5570 u26 26) u90 90) u106 106),Z88,Z88⟩,⟨Z1167,Z7012,Z1167,Z1167⟩,(R u113 Z2529 113),Z3617⟩,⟨⟨Z375,(R Z6027 u68 68),Z375,Z375⟩,⟨(R u94 Z1542 94),(R Z7645 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u127 Z2846 127),Z3858⟩,⟨⟨(R u79 Z645 79),Z6226,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1937 38),(R u63 Z3128 63),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R u79 Z790 79),(R Z6603 u104 104),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u108 (R Z2291 u106 106) 108),(R u127 (R u120 Z3298 120) 127),(R (R (R Z5329 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5694,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R (R Z7088 u88 88) u104 104),Z1273,Z1273⟩,(R u49 Z2549 49),Z3663⟩,⟨⟨(R u65 Z446 65),Z6087,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1606,(R u113 Z2947 113),Z3884⟩,⟨⟨Z702,(R Z6363 u88 88),Z702,Z702⟩,(R Z2025 u104 104),Z3194,Z4890⟩,⟨⟨(R Z887 u20 20),(R Z6663 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2349,Z3413,(R (R Z5402 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z6867 u68 68) u104 104),Z1023,Z1023⟩,Z2390,Z3493⟩,⟨⟨(R Z295 u102 102),(R Z5848 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1392,(R Z7277 u104 104),Z1392,Z1392⟩,(R (R Z2668 u36 36) u56 56),Z3719⟩,⟨⟨(R u15 Z519 15),Z6147,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1787 u36 36),(R (R Z3017 u90 90) u106 106),(R (R Z4415 u26 26) u90 90)⟩,⟨⟨(R u15 Z737 15),Z6454,(R u15 Z737 15),(R u15 Z737 15)⟩,(R Z2133 u106 106),(R u63 Z3242 63),(R (R (R Z4972 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5534 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R Z6957 u88 88),Z1086,Z1086⟩,Z2478,Z3572⟩,⟨⟨(R u79 Z341 79),(R Z5978 u68 68),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1464,(R Z7535 u88 88),Z1464,Z1464⟩,Z2753,Z3774⟩,⟨⟨(R u108 Z601 108),Z6194,(R u108 Z601 108),(R u108 Z601 108)⟩,(R Z1922 u102 102),(R u108 Z3100 108),(R Z4788 u86 86)⟩,⟨⟨(R u15 Z762 15),Z6567,(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2214 u44 44),(R u63 Z3267 63),(R (R Z5113 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5575 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),(R Z7020 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2534 113),Z3632⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z6042,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z7686 u116 116),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u120 (R (R Z2907 u88 88) u116 116) 120),Z3864⟩,⟨⟨(R u79 Z656 79),(R Z6294 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u38 Z1941 38),(R u127 Z3151 127),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨Z811,(R Z6619 u116 116),Z811,Z811⟩,Z2318,Z3318,(R (R (R Z5336 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5738,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),Z7131,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2573 113),Z3682⟩,⟨⟨Z459,Z6095,Z459,Z459⟩,Z1631,(R u113 Z2956 113),Z3992⟩,⟨⟨Z708,(R Z6386 u88 88),Z708,Z708⟩,(R u38 Z2034 38),(R Z3203 u30 30),(R Z4937 u86 86)⟩,⟨⟨Z917,(R Z6690 u116 116),Z917,Z917⟩,Z2354,Z3432,(R Z5417 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5490 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,Z6889,Z1048,Z1048⟩,Z2401,Z3500⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5858,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1401,(R Z7409 u88 88),Z1401,Z1401⟩,(R u49 Z2701 49),Z3756⟩,⟨⟨(R u79 Z544 79),(R Z6159 u116 116),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u100 Z1796 100),(R u127 Z3045 127),Z4636⟩,⟨⟨(R u79 Z744 79),Z6538,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2143,(R u127 Z3250 127),Z5008⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5540 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z6980,Z1095,Z1095⟩,(R u49 Z2509 49),Z3589⟩,⟨⟨Z349,(R Z5998 u68 68),Z349,Z349⟩,⟨(R Z1471 u30 30),(R (R (R Z7549 u88 88) u104 104) u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2804 u86 86) u102 102),Z3800⟩,⟨⟨(R Z612 u68 68),Z6203,(R Z612 u68 68),(R Z612 u68 68)⟩,(R u38 Z1928 38),Z3110,(R Z4797 u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z6575 u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2241,(R u63 Z3274 63),(R (R (R Z5313 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5582 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R Z7035 u116 116),Z1190,Z1190⟩,Z2541,Z3641⟩,⟨⟨Z406,Z6063,Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7780 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u120 (R (R (R Z2911 u88 88) u104 104) u116 116) 120),Z3874⟩,⟨⟨Z671,Z6318,Z671,Z671⟩,(R u38 Z1948 38),(R u127 Z3162 127),Z4851⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6627,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2329,Z3328,(R Z5351 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5817 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z7159,Z1341,Z1341⟩,(R u113 Z2577 113),Z3691⟩,⟨⟨(R Z483 u26 26),Z6110,(R Z483 u26 26),(R Z483 u26 26)⟩,(R u49 (R u1 Z1678 1) 49),Z2968,Z4106⟩,⟨⟨Z712,(R Z6395 u88 88),Z712,Z712⟩,Z2083,(R u94 Z3218 94),(R Z4948 u86 86)⟩,⟨⟨(R Z940 u20 20),Z6699,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2360,Z3451,(R (R Z5423 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5510 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R Z6903 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u63 (R u15 Z2421 15) 63),Z3528⟩,⟨⟨(R u15 Z315 15),Z5947,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1426,(R (R Z7505 u88 88) u104 104),Z1426,Z1426⟩,(R u113 Z2727 113),Z3761⟩,⟨⟨Z565,Z6166,Z565,Z565⟩,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R u127 Z3057 127),(R Z4735 u86 86)⟩,⟨⟨(R u79 Z749 79),Z6547,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2153,(R u127 Z3254 127),Z5032⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5564 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,Z6997,Z1130,Z1130⟩,(R u113 Z2525 113),Z3613⟩,⟨⟨Z365,(R (R Z6019 u68 68) u116 116),Z365,Z365⟩,⟨Z1499,(R (R Z7561 u88 88) u116 116),Z1499,Z1499⟩,(R u127 (R u120 Z2834 120) 127),Z3842⟩,⟨⟨(R u15 Z621 15),Z6211,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1933 38),Z3124,Z4809⟩,⟨⟨(R u79 Z786 79),Z6594,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 (R u100 Z2277 100) 108),(R u127 Z3294 127),(R Z5325 u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5628,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1247,Z7049,Z1247,Z1247⟩,(R u49 Z2545 49),Z3647⟩,⟨⟨(R u65 Z434 65),Z6071,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7830 u104 104) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2932 49),Z3879⟩,⟨⟨(R Z694 u30 30),Z6342,(R Z694 u30 30),(R Z694 u30 30)⟩,Z2002,(R u127 Z3166 127),Z4858⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6643 u104 104) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2344,Z3359,(R Z5371 u86 86)⟩⟩,⟨⟨⟨Z247,Z5826,Z247,Z247⟩,⟨Z1366,(R Z7195 u104 104),Z1366,Z1366⟩,(R u49 Z2598 49),Z3699⟩,⟨⟨(R Z506 u90 90),Z6130,(R Z506 u90 90),(R Z506 u90 90)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2989 u26 26),(R Z4264 u86 86)⟩,⟨⟨(R u94 Z716 94),Z6414,(R u94 Z716 94),(R u94 Z716 94)⟩,Z2107,(R u94 Z3223 94),Z4955⟩,⟨⟨(R u84 Z950 84),(R Z6707 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2364,Z3458,(R (R Z5429 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5457 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R (R Z6799 u68 68) u88 88) u104 104),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116)⟩,Z2377,Z3488⟩,⟨⟨Z275,(R Z5838 u106 106),Z275,Z275⟩,⟨Z1381,Z7251,Z1381,Z1381⟩,(R u113 Z2634 113),Z3708⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z6142 u104 104),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,Z1765,(R (R Z3014 u90 90) u106 106),Z4328⟩,⟨⟨(R u15 Z731 15),(R Z6438 u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2125,(R u63 Z3237 63),(R (R Z4966 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1080,(R Z6949 u88 88),Z1080,Z1080⟩,Z2454,Z3545⟩,⟨⟨(R u79 Z334 79),(R Z5963 u68 68),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u84 Z1440 84),(R Z7527 u88 88),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u113 Z2739 113),Z3767⟩,⟨⟨(R Z588 u44 44),(R Z6179 u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1918 u102 102),Z3086,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨Z758,Z6562,Z758,Z758⟩,(R Z2162 u44 44),(R u127 Z3262 127),(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,Z7015,Z1168,Z1168⟩,(R u113 Z2530 113),Z3618⟩,⟨⟨Z377,Z6030,Z377,Z377⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z7659,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,(R u127 Z2849 127),Z3860⟩,⟨⟨(R u79 Z646 79),Z6227,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1938 38),(R u63 Z3137 63),(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R u79 Z792 79),Z6607,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2295,(R u127 (R u120 Z3299 120) 127),(R (R (R Z5332 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5728,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1274,(R Z7089 u88 88),Z1274,Z1274⟩,(R u49 Z2550 49),Z3665⟩,⟨⟨(R u65 Z447 65),(R Z6090 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1627 u30 30),(R u113 Z2952 113),Z3885⟩,⟨⟨(R u94 Z703 94),(R (R Z6373 u88 88) u104 104),(R u94 Z703 94),(R u94 Z703 94)⟩,(R Z2027 u104 104),Z3198,Z4897⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6667,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u38 Z2350 38),Z3417,(R Z5404 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5484,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z6868 u68 68) u104 104),Z1025,Z1025⟩,(R (R Z2395 u102 102) u106 106),Z3495⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5853,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1393,Z7279,Z1393,Z1393⟩,(R (R (R Z2670 u20 20) u36 36) u56 56),Z3733⟩,⟨⟨(R u15 Z531 15),Z6154,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1788 u36 36),(R u63 Z3024 63),Z4454⟩,⟨⟨(R u15 Z741 15),(R Z6467 u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2134 u106 106),(R u63 Z3247 63),(R (R Z4974 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,Z6972,Z1088,Z1088⟩,(R Z2479 u44 44),Z3575⟩,⟨⟨(R u79 Z343 79),(R Z5991 u68 68),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1465,(R (R Z7539 u88 88) u104 104),Z1465,Z1465⟩,(R u38 Z2773 38),Z3793⟩,⟨⟨(R u108 Z604 108),Z6195,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u38 Z1925 38),Z3101,(R Z4791 u86 86)⟩,⟨⟨(R u15 Z763 15),Z6570,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 Z2217 108),(R u63 Z3268 63),Z5166⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5577 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R Z7021 u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2537 113),Z3633⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z6050,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z7741 u104 104),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,(R u120 (R (R (R Z2908 u88 88) u104 104) u116 116) 120),Z3866⟩,⟨⟨(R u79 Z657 79),Z6298,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u38 Z1942 38),(R u127 Z3152 127),(R (R Z4824 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6622,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2319,Z3320,(R (R (R Z5338 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5746,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),Z7133,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2574 113),Z3684⟩,⟨⟨Z472,Z6098,Z472,Z472⟩,(R Z1657 u88 88),(R u113 Z2958 113),(R (R Z3993 u26 26) u90 90)⟩,⟨⟨(R u94 Z709 94),(R Z6387 u88 88),(R u94 Z709 94),(R u94 Z709 94)⟩,Z2039,(R u94 Z3212 94),(R (R (R Z4938 u26 26) u86 86) u90 90)⟩,⟨⟨Z934,(R Z6691 u116 116),Z934,Z934⟩,(R u38 Z2356 38),Z3433,(R (R Z5418 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5504,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R Z6894 u104 104),Z1064,Z1064⟩,(R u63 (R u15 Z2411 15) 63),Z3505⟩,⟨⟨Z300,Z5859,Z300,Z300⟩,⟨Z1404,(R Z7472 u104 104),Z1404,Z1404⟩,(R u49 Z2706 49),Z3758⟩,⟨⟨(R u79 Z550 79),Z6162,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1808,(R u127 Z3049 127),(R Z4658 u106 106)⟩,⟨⟨(R u79 Z745 79),Z6539,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2144,(R u127 Z3251 127),Z5010⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5541 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1097 u30 30),Z6981,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u49 Z2511 49),Z3591⟩,⟨⟨Z353,(R (R Z6002 u68 68) u104 104),Z353,Z353⟩,⟨(R u94 Z1478 94),(R (R Z7550 u88 88) u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2806,Z3820⟩,⟨⟨Z618,(R Z6206 u104 104),Z618,Z618⟩,(R u38 Z1929 38),(R u108 Z3113 108),(R Z4798 u86 86)⟩,⟨⟨(R u15 Z767 15),Z6579,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 (R u100 Z2273 100) 108),(R u127 Z3291 127),(R (R Z5320 u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5583 u26 26) u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1196,(R Z7039 u88 88),Z1196,Z1196⟩,(R u49 Z2542 49),Z3642⟩,⟨⟨(R u1 Z414 1),Z6066,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7799 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2912,Z3875⟩,⟨⟨Z689,(R Z6323 u104 104),Z689,Z689⟩,(R u38 Z1950 38),(R u127 Z3163 127),Z4854⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6631 u104 104),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2330,Z3351,(R (R Z5356 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5819 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,Z7162,Z1343,Z1343⟩,Z2594,Z3694⟩,⟨⟨(R Z484 u26 26),(R Z6114 u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,(R u49 (R u1 Z1679 1) 49),Z2977,(R (R (R Z4258 u26 26) u86 86) u90 90)⟩,⟨⟨(R u94 Z713 94),(R Z6398 u88 88),(R u94 Z713 94),(R u94 Z713 94)⟩,Z2084,Z3220,(R Z4950 u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z6702 u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2361,Z3452,(R (R (R Z5424 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),Z6915,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u127 (R u79 Z2437 79) 127),Z3536⟩,⟨⟨(R u15 Z318 15),(R Z5954 u68 68),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u84 Z1428 84),(R Z7508 u88 88),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u113 Z2731 113),Z3762⟩,⟨⟨Z567,Z6167,Z567,Z567⟩,Z1871,(R u127 Z3061 127),Z4736⟩,⟨⟨(R u79 Z751 79),Z6554,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2154,(R u127 Z3256 127),(R Z5038 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5565 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z7000,Z1148,Z1148⟩,(R u113 Z2526 113),Z3614⟩,⟨⟨Z366,(R Z6022 u68 68),Z366,Z366⟩,⟨(R u94 Z1529 94),(R Z7563 u88 88),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u127 (R u120 Z2837 120) 127),Z3847⟩,⟨⟨(R u15 Z622 15),Z6218,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1934 38),(R u63 Z3125 63),Z4811⟩,⟨⟨(R u79 Z787 79),Z6595,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u108 (R u100 Z2285 100) 108),(R u127 (R u120 Z3295 120) 127),(R Z5326 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5634 u106 106),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1248,(R Z7068 u88 88),Z1248,Z1248⟩,(R u49 Z2546 49),Z3649⟩,⟨⟨(R u65 Z437 65),(R Z6075 u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7831 u104 104) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2940 113),Z3880⟩,⟨⟨(R Z695 u30 30),Z6346,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2015,Z3177,Z4881⟩,⟨⟨Z864,(R Z6647 u104 104),Z864,Z864⟩,Z2345,Z3392,(R Z5393 u86 86)⟩⟩,⟨⟨⟨Z261,Z5827,Z261,Z261⟩,⟨Z1369,Z7200,Z1369,Z1369⟩,(R u49 Z2607 49),Z3701⟩,⟨⟨(R Z507 u106 106),Z6131,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2990 u26 26),(R Z4310 u86 86)⟩,⟨⟨(R u94 Z717 94),Z6418,(R u94 Z717 94),(R u94 Z717 94)⟩,Z2108,Z3224,Z4958⟩,⟨⟨(R u84 Z951 84),Z6710,(R u84 Z951 84),(R u84 Z951 84)⟩,(R u38 Z2365 38),Z3460,(R (R Z5430 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R Z6802 u68 68) u88 88),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,Z2378,Z3489⟩,⟨⟨Z284,(R Z5839 u106 106),Z284,Z284⟩,⟨Z1382,Z7253,Z1382,Z1382⟩,(R u113 Z2635 113),Z3710⟩,⟨⟨Z512,(R Z6143 u104 104),Z512,Z512⟩,Z1784,(R (R Z3015 u90 90) u106 106),Z4354⟩,⟨⟨(R u15 Z732 15),Z6442,(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z2130 u106 106),(R u63 Z3238 63),(R (R Z4968 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5528 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z6952 u88 88) u104 104),Z1082,Z1082⟩,(R Z2476 u44 44),Z3553⟩,⟨⟨(R u79 Z335 79),(R Z5970 u68 68),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1443 u90 90),(R Z7530 u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u113 Z2743 113),Z3771⟩,⟨⟨(R Z590 u44 44),Z6182,(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1919 u102 102),(R Z3094 u44 44),Z4757⟩,⟨⟨(R u15 Z759 15),Z6563,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2189,(R u127 Z3263 127),(R (R Z5088 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5572 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R Z7018 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2531 113),Z3619⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z6034,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z7660 u104 104),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,(R u127 Z2852 127),Z3861⟩,⟨⟨(R u79 Z647 79),Z6230,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u38 Z1939 38),(R u63 Z3139 63),(R (R (R Z4819 u26 26) u90 90) u106 106)⟩,⟨⟨(R u79 Z793 79),Z6615,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2300,(R u127 Z3300 127),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5731,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1277,(R Z7091 u88 88),Z1277,Z1277⟩,(R u49 Z2551 49),Z3672⟩,⟨⟨(R u65 Z452 65),(R Z6091 u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1629 u30 30),(R u113 Z2953 113),Z3886⟩,⟨⟨Z704,(R (R Z6375 u88 88) u104 104),Z704,Z704⟩,(R Z2028 u104 104),(R Z3200 u30 30),Z4899⟩,⟨⟨(R Z889 u26 26),Z6670,(R Z889 u26 26),(R Z889 u26 26)⟩,Z2351,Z3418,(R Z5411 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5487,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,(R Z6880 u68 68),Z1037,Z1037⟩,(R (R Z2399 u102 102) u106 106),Z3496⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5855,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1394,(R (R Z7313 u88 88) u104 104),Z1394,Z1394⟩,(R (R Z2671 u20 20) u36 36),Z3735⟩,⟨⟨(R u79 Z539 79),Z6155,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1789 u36 36),(R u63 Z3025 63),Z4498⟩,⟨⟨(R u79 Z742 79),Z6478,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2141,(R u127 Z3248 127),(R (R Z4977 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5536 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1089,Z6974,Z1089,Z1089⟩,(R u108 Z2492 108),Z3578⟩,⟨⟨(R u79 Z344 79),(R Z5994 u68 68),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1468 u30 30),(R (R Z7546 u88 88) u104 104),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u120 Z2781 120),Z3794⟩,⟨⟨(R u108 Z607 108),Z6199,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u38 Z1926 38),(R u108 Z3107 108),(R (R Z4792 u86 86) u106 106)⟩,⟨⟨(R u15 Z764 15),Z6571,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u108 Z2223 108),(R u63 Z3270 63),Z5168⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5579 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,Z7026,Z1184,Z1184⟩,(R u113 Z2538 113),Z3637⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z6054,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z7744,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,(R u120 (R (R Z2909 u88 88) u104 104) 120),Z3868⟩,⟨⟨(R u79 Z659 79),Z6310,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z1943 38),(R u127 Z3153 127),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6623,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2326,Z3324,(R (R (R Z5339 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5749,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),Z7136,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2575 113),Z3689⟩,⟨⟨(R Z480 u26 26),Z6099,(R Z480 u26 26),(R Z480 u26 26)⟩,(R u49 (R u1 Z1669 1) 49),Z2961,(R (R Z3995 u26 26) u90 90)⟩,⟨⟨Z710,(R (R Z6391 u88 88) u116 116),Z710,Z710⟩,(R u38 Z2045 38),Z3214,(R Z4941 u86 86)⟩,⟨⟨Z935,Z6695,Z935,Z935⟩,Z2358,Z3434,(R (R Z5419 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),(R Z6898 u116 116),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u63 (R u15 Z2417 15) 63),Z3506⟩,⟨⟨(R u15 Z308 15),Z5879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,(R (R Z7494 u88 88) u104 104),Z1413,Z1413⟩,(R u49 Z2707 49),Z3759⟩,⟨⟨(R u79 Z555 79),Z6163,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1817,(R u127 Z3051 127),(R Z4660 u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z6543 u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2145,(R u127 Z3252 127),Z5011⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),Z6993,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u49 Z2515 49),Z3593⟩,⟨⟨Z356,(R (R Z6003 u68 68) u104 104),Z356,Z356⟩,⟨(R u94 Z1481 94),(R (R Z7551 u88 88) u104 104),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u63 Z2826 63),Z3823⟩,⟨⟨(R u15 Z619 15),(R Z6207 u104 104),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u38 Z1930 38),(R u108 Z3116 108),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u15 Z768 15),Z6587,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u108 Z2274 108),(R u127 (R u120 Z3292 120) 127),(R Z5322 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5586 u26 26) u90 90),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1208 u20 20) u56 56),Z7043,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,(R u49 Z2543 49),Z3644⟩,⟨⟨(R u1 Z415 1),Z6067,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7802 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2920 49),Z3876⟩,⟨⟨(R Z692 u30 30),Z6334,(R Z692 u30 30),(R Z692 u30 30)⟩,Z1977,(R u127 Z3164 127),Z4855⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6639 u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2339,Z3352,(R (R Z5366 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5823,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,Z7169,Z1356,Z1356⟩,(R u49 Z2595 49),Z3696⟩,⟨⟨Z486,Z6118,Z486,Z486⟩,(R u113 (R u65 Z1695 65) 113),Z2979,(R (R (R Z4260 u26 26) u86 86) u90 90)⟩,⟨⟨(R u94 Z714 94),Z6410,(R u94 Z714 94),(R u94 Z714 94)⟩,Z2104,(R u94 Z3221 94),(R Z4951 u86 86)⟩,⟨⟨(R u84 Z948 84),(R Z6703 u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u38 Z2362 38),Z3454,(R (R Z5426 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5517 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z6932 u88 88),Z1075,Z1075⟩,(R u127 (R u79 Z2443 79) 127),Z3538⟩,⟨⟨(R u15 Z320 15),(R Z5955 u68 68),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u84 Z1429 84),(R Z7511 u88 88),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u113 Z2732 113),Z3763⟩,⟨⟨Z579,Z6170,Z579,Z579⟩,(R u38 Z1873 38),(R u127 Z3062 127),(R (R Z4737 u26 26) u90 90)⟩,⟨⟨(R u79 Z752 79),Z6555,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2155,(R u127 Z3257 127),Z5042⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,Z7008,Z1154,Z1154⟩,(R u113 Z2527 113),Z3615⟩,⟨⟨Z369,(R Z6023 u68 68),Z369,Z369⟩,⟨(R u94 Z1530 94),(R Z7617 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u127 (R u120 Z2840 120) 127),Z3848⟩,⟨⟨(R u15 Z633 15),Z6219,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u38 Z1935 38),(R u63 Z3126 63),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u79 Z788 79),Z6598,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 (R u100 Z2286 100) 108),(R u127 Z3296 127),(R (R (R Z5327 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨Z194,Z5638,Z194,Z194⟩,⟨(R Z1259 u26 26),Z7081,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2547 49),Z3651⟩,⟨⟨(R u65 Z440 65),Z6079,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7832 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2943 113),Z3881⟩,⟨⟨(R Z696 u30 30),(R Z6350 u88 88),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2016,Z3182,(R Z4884 u106 106)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z6651 u104 104),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z2347,Z3395,(R Z5396 u86 86)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z5828,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1370,(R (R Z7208 u88 88) u104 104),Z1370,Z1370⟩,(R u49 Z2610 49),Z3703⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z6135,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,Z1712,Z2992,(R Z4312 u86 86)⟩,⟨⟨Z719,(R Z6423 u104 104),Z719,Z719⟩,Z2109,(R u63 Z3232 63),Z4962⟩,⟨⟨Z969,Z6711,Z969,Z969⟩,(R u38 Z2366 38),Z3463,Z5431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R Z6828 u68 68),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116)⟩,Z2384,Z3491⟩,⟨⟨(R Z294 u86 86),(R Z5843 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1390,(R Z7276 u104 104),Z1390,Z1390⟩,(R u113 Z2636 113),Z3716⟩,⟨⟨(R u15 Z518 15),Z6146,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1786 u36 36),(R (R Z3016 u90 90) u106 106),(R (R Z4413 u26 26) u90 90)⟩,⟨⟨(R u15 Z734 15),Z6446,(R u15 Z734 15),(R u15 Z734 15)⟩,(R Z2131 u106 106),(R u63 Z3239 63),(R (R Z4971 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5530 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1083,(R Z6955 u88 88),Z1083,Z1083⟩,(R Z2477 u44 44),Z3555⟩,⟨⟨(R u79 Z340 79),(R (R Z5975 u68 68) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R (R Z7532 u88 88) u104 104),Z1447,Z1447⟩,(R u113 Z2745 113),Z3773⟩,⟨⟨(R u108 Z595 108),Z6186,(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z1920 u102 102),(R Z3096 u44 44),(R (R (R Z4785 u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z760 15),Z6566,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2212 u44 44),(R u63 Z3265 63),(R (R Z5104 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5573 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R (R Z7019 u104 104) u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2532 113),Z3620⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z6035,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z7665,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,(R u120 (R (R Z2906 u104 104) u116 116) 120),Z3863⟩,⟨⟨(R u79 Z648 79),Z6231,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1940 38),(R u63 Z3140 63),(R (R Z4821 u26 26) u90 90)⟩,⟨⟨(R u79 Z794 79),(R Z6618 u116 116),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2302,Z3317,(R (R (R Z5335 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5737 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),(R Z7094 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2572 113),Z3680⟩,⟨⟨Z455,Z6094,Z455,Z455⟩,(R Z1630 u30 30),(R u113 Z2955 113),Z3959⟩,⟨⟨(R u94 Z705 94),(R Z6379 u88 88),(R u94 Z705 94),(R u94 Z705 94)⟩,(R u38 Z2032 38),(R Z3201 u30 30),Z4910⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6671,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u38 Z2353 38),Z3420,(R Z5414 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5489 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R Z6887 u88 88),Z1038,Z1038⟩,(R (R Z2400 u102 102) u106 106),Z3498⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5856,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1400,(R (R Z7404 u88 88) u104 104),Z1400,Z1400⟩,Z2700,Z3737⟩,⟨⟨(R u79 Z543 79),(R Z6158 u116 116),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1791,(R u63 Z3037 63),Z4634⟩,⟨⟨(R u79 Z743 79),Z6535,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2142,(R u127 Z3249 127),Z5004⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5538 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1092,(R Z6975 u104 104),Z1092,Z1092⟩,(R Z2504 u104 104),Z3579⟩,⟨⟨(R u79 Z346 79),(R Z5995 u68 68),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1470 u30 30),(R (R Z7548 u88 88) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u120 Z2790 120),Z3799⟩,⟨⟨(R u108 Z610 108),Z6202,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u38 Z1927 38),(R u108 Z3109 108),(R Z4795 u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z6574 u104 104),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 Z2224 108),(R u63 Z3271 63),Z5179⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5580 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1185,Z7033,Z1185,Z1185⟩,(R u113 Z2540 113),Z3639⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z6062,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1553,(R Z7750 u104 104),Z1553,Z1553⟩,(R u120 (R (R (R Z2910 u88 88) u104 104) u116 116) 120),Z3873⟩,⟨⟨(R u79 Z660 79),Z6311,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1944 38),(R u127 Z3154 127),Z4838⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6626,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2328,Z3325,(R (R Z5345 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5752,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,Z7151,Z1287,Z1287⟩,(R u113 Z2576 113),Z3690⟩,⟨⟨Z481,Z6102,Z481,Z481⟩,(R u49 (R u1 Z1675 1) 49),Z2965,Z4008⟩,⟨⟨(R u94 Z711 94),(R Z6394 u88 88),(R u94 Z711 94),(R u94 Z711 94)⟩,(R (R Z2055 u36 36) u56 56),Z3215,(R Z4944 u86 86)⟩,⟨⟨(R Z939 u20 20),Z6698,(R Z939 u20 20),(R Z939 u20 20)⟩,(R u38 Z2359 38),Z3437,(R (R Z5420 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5509 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u86 86),Z6902,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u63 (R u15 Z2420 15) 63),Z3517⟩,⟨⟨(R u15 Z309 15),Z5915,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1425 84),(R Z7502 u88 88),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u49 Z2719 49),Z3760⟩,⟨⟨(R u79 Z557 79),Z6165,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u108 (R u100 Z1846 100) 108),(R u127 Z3056 127),Z4714⟩,⟨⟨(R u79 Z748 79),Z6546,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2146,(R u127 Z3253 127),Z5030⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5562 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z6994 u104 104),Z1129,Z1129⟩,(R u49 Z2524 49),Z3595⟩,⟨⟨Z359,(R (R Z6018 u68 68) u116 116),Z359,Z359⟩,⟨(R u94 Z1482 94),(R Z7556 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R Z2829 u56 56),Z3830⟩,⟨⟨(R u15 Z620 15),Z6210,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u38 Z1931 38),(R Z3119 u116 116),Z4805⟩,⟨⟨(R u79 Z785 79),(R Z6591 u116 116),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 (R u100 Z2276 100) 108),(R u127 Z3293 127),(R Z5323 u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5591 u106 106),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1235,Z7047,Z1235,Z1235⟩,(R u49 Z2544 49),Z3645⟩,⟨⟨(R u1 Z426 1),Z6070,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7822 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2921 49),Z3878⟩,⟨⟨Z693,Z6335,Z693,Z693⟩,Z2001,(R u127 Z3165 127),Z4857⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6642 u104 104) u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2342,Z3357,(R Z5369 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5824,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,(R Z7188 u88 88),Z1364,Z1364⟩,(R u49 Z2597 49),Z3697⟩,⟨⟨Z496,Z6122,Z496,Z496⟩,(R u113 (R u65 Z1701 65) 113),Z2986,(R Z4262 u86 86)⟩,⟨⟨Z715,Z6411,Z715,Z715⟩,Z2105,(R u94 Z3222 94),(R (R Z4952 u26 26) u90 90)⟩,⟨⟨(R u84 Z949 84),(R Z6706 u116 116),(R u84 Z949 84),(R u84 Z949 84)⟩,(R u38 Z2363 38),Z3456,(R (R Z5427 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5519 u26 26) u90 90),Z35,Z35⟩,⟨Z1077,Z6944,Z1077,Z1077⟩,(R u127 (R u79 Z2446 79) 127),Z3542⟩,⟨⟨(R u79 Z328 79),(R Z5959 u68 68),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u84 Z1437 84),(R (R Z7524 u88 88) u104 104),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u113 Z2733 113),Z3764⟩,⟨⟨Z586,Z6174,Z586,Z586⟩,Z1897,(R u127 Z3063 127),Z4740⟩,⟨⟨(R u79 Z754 79),(R Z6558 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2156,(R u127 Z3260 127),(R (R (R Z5074 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R Z7009 u104 104),Z1155,Z1155⟩,(R u113 Z2528 113),Z3616⟩,⟨⟨Z372,(R Z6026 u68 68),Z372,Z372⟩,⟨(R u94 Z1536 94),Z7644,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u127 (R u120 Z2841 120) 127),Z3854⟩,⟨⟨(R u15 Z634 15),(R Z6223 u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1936 38),(R u63 Z3127 63),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u79 Z789 79),Z6599,(R u79 Z789 79),(R u79 Z789 79)⟩,(R u108 (R u100 Z2288 100) 108),(R u127 Z3297 127),(R (R (R Z5328 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5688 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),(R Z7085 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2548 49),Z3661⟩,⟨⟨(R u65 Z441 65),Z6086,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u127 (R u79 Z1599 79) 127),(R u113 Z2946 113),Z3882⟩,⟨⟨(R Z697 u30 30),(R Z6362 u88 88),(R Z697 u30 30),(R Z697 u30 30)⟩,(R Z2024 u104 104),Z3188,(R Z4888 u106 106)⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z6659,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,Z2348,Z3397,(R (R Z5398 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u38 Z263 38),Z5833,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1375,(R Z7211 u88 88),Z1375,Z1375⟩,(R u113 Z2632 113),Z3704⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z6138,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R Z1736 u36 36),(R Z3012 u106 106),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u15 Z726 15),Z6426,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2121,(R u63 Z3233 63),Z4964⟩,⟨⟨(R u84 Z998 84),(R (R Z6728 u68 68) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2367,Z3465,(R Z5436 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16074 ok16074)
