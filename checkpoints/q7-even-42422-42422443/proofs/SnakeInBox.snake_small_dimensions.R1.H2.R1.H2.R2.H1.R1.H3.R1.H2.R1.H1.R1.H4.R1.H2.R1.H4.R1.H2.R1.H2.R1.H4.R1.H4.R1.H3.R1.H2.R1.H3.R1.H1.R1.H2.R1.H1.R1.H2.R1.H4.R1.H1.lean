import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37749 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 990900776048754758) (lf 90117)) (node (lf 90068884478223274941366282) (lf 878304194132918326) (lf 1044943972181000228) (lf 90068884478223274941366282)) (node (lf 7047012361) (lf 98959536521256) (lf 7047012361) (lf 7047012361)) (node (lf 7852564517) (lf 9298167925027583557696) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758603403) (lf 3227973) (lf 891787497707962376) (lf 13758603403)) (node (lf 64325524332597) (lf 1008923977362178134) (lf 9002857878166480322602) (lf 64325524332597)) (node (lf 925775) (lf 981902372551442472) (lf 925775) (lf 925775)) (node (lf 16175194319) (lf 1135043453861691476) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416458901) (lf 3473785) (lf 8117513223126915891208) (lf 12416458901)) (node (lf 12953526453) (lf 963869282075574288) (lf 7305793462074738245692) (lf 12953526453)) (node (lf 135804116164807) (lf 1117015860944044076) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 1004403881905946644) (lf 16712130803) (lf 16712130803))) (node (node (lf 1564833) (lf 113262784528424) (lf 8117513229723985657876) (lf 1564833)) (node (lf 1135012671898730652) (lf 810733698323677212) (lf 9002984000946279481426) (lf 1135012671898730652)) (node (lf 68725718491165) (lf 9298140896832749518900) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419772) (lf 990885382885965866) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597575) (lf 3375389) (lf 122609103372362) (lf 1597575)) (node (lf 11142328850567594819598) (lf 1008913531397734458) (lf 7231889380094826070054) (lf 11142328850567594819598)) (node (lf 99739700883462732043010058) (lf 864790088797028392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 8855401037858544992332) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837190347636870) (lf 3391829) (lf 9002758780282980319240) (lf 927837190347636870)) (node (lf 103916265447573) (lf 1135030264486920288) (lf 8117414167024857743410) (lf 103916265447573)) (node (lf 1728595) (lf 819754091852234796) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 9298240000213807661152) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3959660571) (lf 107212852920336) (lf 945837291111481364) (lf 3959660571)) (node (lf 138001394393267) (lf 1135009369000722448) (lf 8560262131081817030716) (lf 138001394393267)) (node (lf 66526963769429) (lf 981880382318870574) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943320) (lf 81371108990996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6510092321) (lf 107215269134380) (lf 828753594659684388) (lf 6510092321)) (node (lf 11806492703664705601568) (lf 8264952078723155656732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135028616763637916) (lf 7896134305132256542774) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1153060609204125884) (lf 97863783407666) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13221568645) (lf 3408169) (lf 118754504335448) (lf 13221568645)) (node (lf 16107700398) (lf 112161125466188) (lf 8560136018197622521894) (lf 16107700398)) (node (lf 6241755211) (lf 1116992771199516712) (lf 6241755211) (lf 6241755211)) (node (lf 1117024664621465828) (lf 1080977167783460942) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3318163) (lf 7305739390291907379208) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 98959536488464) (lf 846777892263657528) (lf 93696104730989123407757334)) (node (lf 51133264076883) (lf 1008908577555300396) (lf 51133264076883) (lf 51133264076883)) (node (lf 9224480056519836713138) (lf 12818677855) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280084) (lf 123156241842192) (lf 7305712375291212873748) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 1008919572671741968) (lf 8117477227315245695044) (lf 35738222026781)) (node (lf 121510733439131) (lf 9150422829054728552500) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 118753631862820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528357437477) (lf 819750800632234030) (lf 1098971775351734308) (lf 55528357437477)) (node (lf 1728707) (lf 7896071240443822080028) (lf 1728707) (lf 1728707)) (node (lf 141302345474209) (lf 8265069188806141919290) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056439) (lf 1004411581171810364) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 6124985639985762959368) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1080977171206242382) (lf 6936777505910978658346) (lf 8929043885775664726162)) (node (lf 7449731147) (lf 981896874993221672) (lf 7449731147) (lf 7449731147)) (node (lf 68727060930605) (lf 9298239990318203011150) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237139) (lf 3342701) (lf 9002857859474782650376) (lf 1237139)) (node (lf 35737953558581) (lf 113254932512784) (lf 8117477220718175928376) (lf 35737953558581)) (node (lf 64327672045637) (lf 1080977167783411756) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576181) (lf 945830694914506760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121508719730837) (lf 963877533110681628) (lf 7231970434992514236436) (lf 121508719730837)) (node (lf 68723570810909) (lf 1117012562409111568) (lf 1098986069003436100) (lf 68723570810909)) (node (lf 53332555816989) (lf 8043708256622689763380) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 909832139229970470) (lf 16980599027) (lf 16980599027))) (node (node (lf 8486322024707295297670) (lf 1135014320159031342) (lf 101162317971492) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 963856087936303132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 8265069192104676802624) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1004418178778546244) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 108858899685446) (lf 155655)) (node (lf 837765199679471754) (lf 107214598209590) (lf 1098993765584617508) (lf 837765199679471754)) (node (lf 7047159877) (lf 112155286667304) (lf 7047159877) (lf 7047159877)) (node (lf 16443547845) (lf 8265069198701746569292) (lf 16443547845) (lf 16443547845))) (node (node (lf 13691338884) (lf 3293511) (lf 1044909887320260616) (lf 13691338884)) (node (lf 33538661720085) (lf 1008926174237950042) (lf 8560181056392919564330) (lf 33538661720085)) (node (lf 7583948817) (lf 1135024762163740712) (lf 7583948817) (lf 7583948817)) (node (lf 16040911055) (lf 9298140915524447191126) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139157) (lf 3375485) (lf 9002983960264349253640) (lf 14564139157)) (node (lf 1116998273120780468) (lf 1116991671687872528) (lf 882808888305942588) (lf 1116998273120780468)) (node (lf 8191327264458147414166) (lf 1135043453861691436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1004410478975811604) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564827) (lf 123158389325864) (lf 8117540251321749930004) (lf 1564827)) (node (lf 532543) (lf 85767544471580) (lf 9003056058540317540434) (lf 532543)) (node (lf 139103322218715) (lf 9150666023434607001652) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 1099000916034355242) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335443) (lf 3522845) (lf 990907373118521426) (lf 1335443)) (node (lf 11745419407) (lf 918839888039215168) (lf 6936777503711955402790) (lf 11745419407)) (node (lf 129206509478091) (lf 963869282075574312) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908841) (lf 8855419052257054507084) (lf 1908841) (lf 1908841))) (node (node (lf 5570207763) (lf 3408215) (lf 7305676339897124077576) (lf 5570207763)) (node (lf 846777897163571348) (lf 85764591550480) (lf 9002893911361545863218) (lf 846777897163571348)) (node (lf 102157552558725185994768402) (lf 981883680853491756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 105013293342740) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537361555) (lf 107214061027344) (lf 81371108507668) (lf 10537361555)) (node (lf 102816351084699) (lf 1008911876090232848) (lf 990895279363031100) (lf 102816351084699)) (node (lf 15101272279) (lf 1135002771931168814) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445145505848) (lf 105014500835364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1581217) (lf 13086916652) (lf 972868784883023908) (lf 1581217)) (node (lf 17248559293) (lf 7527091322972686172188) (lf 17248559293) (lf 17248559293)) (node (lf 778331) (lf 1116992771199762486) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 882806688410271800) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1044956066809110620) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 981896882039767116) (lf 7969876236634862157862) (lf 92487031301390908245950482)) (node (lf 59929625469003) (lf 102260219002920) (lf 59929625469003) (lf 59929625469003)) (node (lf 136355549880548) (lf 8265105228598277226574) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10182981059645553156114) (lf 3490145) (lf 8117396129536604045320) (lf 10182981059645553156114)) (node (lf 101717107859607) (lf 112155286634512) (lf 7748515317645549535288) (lf 101717107859607)) (node (lf 51132995625029) (lf 1008911876090232876) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 122604673597448) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361557) (lf 138551552344080) (lf 8560090972305744085012) (lf 10537361557)) (node (lf 68723570860085) (lf 117653516222480) (lf 8117513256112264724548) (lf 68723570860085)) (node (lf 138003407855819) (lf 864790090139303988) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956054201) (lf 127558314950692) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88255274414894044026257412) (lf 918841538044854318) (lf 891810587452260388) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 7600977378459460927516) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564941984) (lf 8043744288718243676218) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 972880879981101116) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9195012228) (lf 3473723) (lf 7231790284410349322248) (lf 9195012228)) (node (lf 33538930286643) (lf 1135020368882270286) (lf 6936804527508742930474) (lf 33538930286643)) (node (lf 131405532717199) (lf 1135019264605519912) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 1080981565829988436) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12282159251) (lf 3457393) (lf 7969876220142187741192) (lf 12282159251)) (node (lf 66524816023607) (lf 131948911886352) (lf 8560235107285029503032) (lf 66524816023607)) (node (lf 102762974726248130400632900) (lf 123151745450028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 990866691188293640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 270359) (lf 1116999920441557020) (lf 9002857866071852417044) (lf 270359)) (node (lf 106115557187741) (lf 1135030259721961488) (lf 9002956972751445442630) (lf 106115557187741)) (node (lf 68725718605901) (lf 963869282075836468) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315739) (lf 990883183862710310) (lf 16846315739) (lf 16846315739))) (node (node (lf 31338833174537) (lf 878304193998700596) (lf 990895278289027108) (lf 31338833174537)) (node (lf 963883583311200390) (lf 1116978477548601372) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925315) (lf 1008911876090396736) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 1004423676336767044) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 945866978798223434) (lf 1106053)) (node (lf 8633913991695749628042) (lf 1080971125167358006) (lf 1044956066809085988) (lf 8633913991695749628042)) (node (lf 729097) (lf 123151745122344) (lf 729097) (lf 729097)) (node (lf 7047274535) (lf 963882476215369804) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3293515) (lf 6789149491433807593480) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1080983770423492698) (lf 1044928579286925354) (lf 93091568025198314593337380)) (node (lf 7584096333) (lf 1080987063388209192) (lf 7584096333) (lf 7584096333)) (node (lf 1974385) (lf 9150666042126304673878) (lf 1974385) (lf 1974385))) (node (node (lf 14564139145) (lf 3506557) (lf 1044909887589253128) (lf 14564139145)) (node (lf 67624059232299) (lf 927841584031383568) (lf 8560181066288524214332) (lf 67624059232299)) (node (lf 1777753) (lf 9150395804158429397038) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 945837291984273428) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826967) (lf 95668450738220) (lf 8560280123490093989908) (lf 1826967)) (node (lf 1581247) (lf 1080949679992438812) (lf 1098997064119713880) (lf 1581247)) (node (lf 139103053766813) (lf 7527136373262611120182) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 882803389875388466) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 115455969452114) (lf 1409359877)) (node (lf 131403384971407) (lf 963875884313002048) (lf 7305739406784581795878) (lf 131403384971407)) (node (lf 120410416439435) (lf 1135006070465789992) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121098345) (lf 9150593979034708475980) (lf 8121098345) (lf 8121098345))) (node (node (lf 12013707411) (lf 3391835) (lf 6789203534629336137736) (lf 12013707411)) (node (lf 1098981675319574676) (lf 864776894657298448) (lf 9003001997752602951730) (lf 1098981675319574676)) (node (lf 133605361377491) (lf 1135006070465789996) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 105015709261880) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627475) (lf 112161125400592) (lf 7748380189865518874644) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 112155823800336) (lf 1098981670956924988) (lf 7010609527555859234970)) (node (lf 1794139) (lf 6863008549512073887796) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 122608163455012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 303139) (lf 123158389325868) (lf 1098969576328445988) (lf 303139)) (node (lf 1597507) (lf 8264961085922410414108) (lf 1597507) (lf 1597507)) (node (lf 1827035) (lf 8855401025763917086774) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 972878680957845560) (lf 974943) (lf 974943)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 1099000919389798492) (lf 9597689991)) (node (lf 133602945179827) (lf 1080976073842098252) (lf 9002956955159259398182) (lf 133602945179827)) (node (lf 59929625468997) (lf 918839882200645672) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 8265123242996786741326) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312403) (lf 3260771) (lf 7231970428395444469768) (lf 10537312403)) (node (lf 135801968418967) (lf 123151745089552) (lf 882806689282687032) (lf 135801968418967)) (node (lf 46734814781461) (lf 112155823800364) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 1004403881100640264) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121508719730843) (lf 783715955829489692) (lf 7231952420594004721684) (lf 121508719730843)) (node (lf 35738221977645) (lf 136347495596048) (lf 8560262135479863541828) (lf 35738221977645)) (node (lf 8191345281055680184474) (lf 918833285667848244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812229816) (lf 860280998456541222) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88859811084653856798556166) (lf 963877534318641198) (lf 97863783039012) (lf 88859811084653856798556166)) (node (lf 112163408068740) (lf 8265060165114212745244) (lf 112163408068740) (lf 112163408068740)) (node (lf 942187) (lf 9150593969139103825978) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1044938474623066172) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1269899) (lf 3350935) (lf 8559955857719852957704) (lf 1269899)) (node (lf 33538661834789) (lf 123156241842260) (lf 8117396148228301717546) (lf 33538661834789)) (node (lf 1071978770998050958) (lf 1008919572671741992) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 110016824881924623227781164) (lf 1080983764853276756) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14429905047) (lf 3277173) (lf 9002893888271801679880) (lf 14429905047)) (node (lf 66524279119913) (lf 819750793317302288) (lf 972878681830260792) (lf 66524279119913)) (node (lf 48934106587207) (lf 981902372551442476) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004498612) (lf 74774039224328) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 778267) (lf 95668450738216) (lf 7969876226739257507860) (lf 778267)) (node (lf 139100906021021) (lf 837755296490520604) (lf 9003002008747719229510) (lf 139100906021021)) (node (lf 68725987057749) (lf 1116991671688134708) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 1044957720237375526) (lf 16846119099) (lf 16846119099))) (node (node (lf 57728185999397) (lf 107214463991860) (lf 891820483057057828) (lf 57728185999397)) (node (lf 581701) (lf 8855401011470265925660) (lf 581701) (lf 581701)) (node (lf 1876069) (lf 8043744292016778559552) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 122608700719172) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1004423676739420234) (lf 1597573)) (node (lf 59927477723173) (lf 918841538850160698) (lf 1099005860212703268) (lf 59927477723173)) (node (lf 50033081294923) (lf 810743593928343592) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 1117004865827668044) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706443) (lf 3227987) (lf 7969741112153366380552) (lf 13892706443)) (node (lf 134702591025331) (lf 1080987068958376032) (lf 828760195219259442) (lf 134702591025331)) (node (lf 794641) (lf 1135039055815114792) (lf 794641) (lf 794641)) (node (lf 8657969261) (lf 9298167939321234718810) (lf 8657969261) (lf 8657969261))) (node (node (lf 972878684649324680) (lf 3408255) (lf 828743699055018004) (lf 972878684649324680)) (node (lf 94905178124558541550665754) (lf 1116992771199516688) (lf 7969939299124273365052) (lf 94905178124558541550665754)) (node (lf 6510288983) (lf 864786791604420654) (lf 6510288983) (lf 6510288983)) (node (lf 66528306077785) (lf 990873288258060308) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 4362346525) (lf 107214597963820) (lf 9003056024455457079316) (lf 4362346525)) (node (lf 1581121) (lf 783712102706954268) (lf 1581121) (lf 1581121)) (node (lf 139103053652125) (lf 9298023804341949300790) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975676) (lf 1004418177570586674) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 990910671653404760) (lf 4630683653)) (node (lf 1573038) (lf 1080971125838446656) (lf 828753598149492774) (lf 1573038)) (node (lf 8634058123378647646346) (lf 100061195714600) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108807751488355205487820840) (lf 9298276018015710412876) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013756563) (lf 3539291) (lf 8560090965708674318344) (lf 12013756563)) (node (lf 31339772796951) (lf 1008892084880637968) (lf 7453331383668640809016) (lf 31339772796951)) (node (lf 981902380672499858) (lf 1080963973643681836) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 115461539487826) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698373275) (lf 10939432976) (lf 7231889370199221420052) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 1080976068271767568) (lf 8560181070686570725444) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 7896026217641687826484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 122608834625572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368227) (lf 138549404860460) (lf 945849385739436068) (lf 1368227)) (node (lf 680003) (lf 8264979100320919928860) (lf 680003) (lf 680003)) (node (lf 6510321753) (lf 8265006138411358617658) (lf 6510321753) (lf 6510321753)) (node (lf 2105591) (lf 1044957721445335096) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 1099005867393450088) (lf 11208351879)) (node (lf 133603213631667) (lf 963883583041880142) (lf 9003001991155533185062) (lf 133603213631667)) (node (lf 14832738501) (lf 1080969471201902632) (lf 14832738501) (lf 14832738501)) (node (lf 16846250155) (lf 8855446074954330406990) (lf 16846250155) (lf 16846250155))) (node (node (lf 12147925125) (lf 3178861) (lf 7969840191345168711688) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 98959536521232) (lf 8560181064089500958776) (lf 9076653869361651925142)) (node (lf 51133264076821) (lf 1117004865827602476) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676543674628493180980) (lf 1004410478170505224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14832378013) (lf 878304192388087836) (lf 8117396136133673811988) (lf 14832378013)) (node (lf 68723839311917) (lf 1117010363385823248) (lf 990899677409542212) (lf 68723839311917)) (node (lf 1810525) (lf 9150503893848021368884) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 882810541465698342) (lf 2056315) (lf 2056315))) (node (node (lf 819750800901554310) (lf 1080971124630487086) (lf 891813885987192868) (lf 819750800901554310)) (node (lf 1630279) (lf 927827290783072284) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8265060184905422045248) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 1004411581708681284) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13624270987) (lf 3506497) (lf 801715503818375176) (lf 13624270987)) (node (lf 64324987412517) (lf 136352529055828) (lf 7231970447087142141994) (lf 64324987412517)) (node (lf 6510207053) (lf 123151745450024) (lf 6510207053) (lf 6510207053)) (node (lf 7449927727) (lf 1117015860944044116) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416376969) (lf 3375481) (lf 8560181037701221892104) (lf 12416376969)) (node (lf 136901614297269) (lf 864790088797028368) (lf 9003002001051137835064) (lf 136901614297269)) (node (lf 135804250415315) (lf 1008926169741606956) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147495) (lf 122605478903828) (lf 8121147495) (lf 8121147495))) (node (node (lf 86441664369572614215221262) (lf 107214597963816) (lf 9002893894868871446548) (lf 86441664369572614215221262)) (node (lf 139100905971869) (lf 1008892084880736284) (lf 9002956974950468698186) (lf 139100905971869)) (node (lf 68725987057693) (lf 9150548929844295155764) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 882798991828877354) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10920940896786378424328) (lf 1080971125033140276) (lf 1044942872669356068) (lf 10920940896786378424328)) (node (lf 729159) (lf 8855446047466539712540) (lf 729159) (lf 729159)) (node (lf 7852630117) (lf 9298122889031309770816) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 945864779774967878) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1004423676470984774) (lf 155653)) (node (lf 90068884532266470469812234) (lf 878307492667850806) (lf 1098987168514752548) (lf 90068884532266470469812234)) (node (lf 729157) (lf 100059182366760) (lf 729157) (lf 729157)) (node (lf 6778560549) (lf 9298276011418640646208) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758603397) (lf 3260741) (lf 909801896485879816) (lf 13758603397)) (node (lf 31339638464533) (lf 1080981571400237142) (lf 7305793452179133595690) (lf 31339638464533)) (node (lf 647185) (lf 1008923970718318632) (lf 647185) (lf 647185)) (node (lf 16175194287) (lf 8265123247394833252438) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563942549) (lf 3506553) (lf 9002956938666584981512) (lf 14563942549)) (node (lf 136902151184565) (lf 981883680853491728) (lf 7969876248729490063420) (lf 136902151184565)) (node (lf 118211661586583) (lf 1135030259721961516) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 846758100181942292) (lf 16712130791) (lf 16712130791))) (node (node (lf 1826977) (lf 13086916648) (lf 8560235087493820203028) (lf 1826977)) (node (lf 1135011022429913244) (lf 864776894657429532) (lf 8560280157574954451026) (lf 1135011022429913244)) (node (lf 105181121531399715726983244) (lf 8855446060660679245876) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658288700) (lf 1004423674591936554) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1204363) (lf 3391773) (lf 1099000918181838922) (lf 1204363)) (node (lf 11745452199) (lf 1080971125435793466) (lf 8560054953404329705510) (lf 11745452199)) (node (lf 99740291179273090748661770) (lf 918833285130780712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 9150548943038434689100) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224996691971784712) (lf 3424597) (lf 6789167505832317108232) (lf 1224996691971784712)) (node (lf 134702859493557) (lf 1117024662070427760) (lf 8560136024794692288562) (lf 134702859493557)) (node (lf 50033618231379) (lf 837768490630152236) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 9298276029010826690656) (lf 1990771) (lf 1990771))) (node (node (lf 6107144219) (lf 10939072528) (lf 972858889278357524) (lf 6107144219)) (node (lf 103916399583387) (lf 918839882200645648) (lf 972880880853516348) (lf 103916399583387)) (node (lf 8120901717) (lf 1008901980485746734) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 122605479493652) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319069) (lf 112161125400620) (lf 846767993437601828) (lf 1319069)) (node (lf 11806492703664705568800) (lf 8855247889082935050268) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135030266232406172) (lf 8265069186607118663734) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1056887) (lf 1098983324385181746) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1220741) (lf 3457321) (lf 122610042896472) (lf 1220741)) (node (lf 1966272) (lf 112163272949836) (lf 846767996659007526) (lf 1966272)) (node (lf 7315497035) (lf 1135007169977434152) (lf 7315497035) (lf 7315497035)) (node (lf 131957033582820) (lf 1117005965339295822) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46732801187861) (lf 3375457) (lf 7453313342881852227592) (lf 46732801187861)) (node (lf 101717107957927) (lf 100059182333968) (lf 9002857885863061717048) (lf 101717107957927)) (node (lf 48933972369477) (lf 1080966172666970156) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 666607518017028104) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958042) (lf 123158389325840) (lf 7748434233061047418900) (lf 10478164998020239958042)) (node (lf 68723839311931) (lf 1080977167783411728) (lf 8560199085085080240196) (lf 68723839311931)) (node (lf 138003542139083) (lf 9297996781644673400884) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641107641) (lf 122610042732580) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88255274414894044227608610) (lf 878301994572759086) (lf 828760191729549348) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 8265006121918684200988) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 981886979388637242) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056431) (lf 1004413780195098684) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 6567707497755597504520) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 1080977173353726030) (lf 7231925411090868355114) (lf 8929061900174174208146)) (node (lf 61028197556295) (lf 1008918473160097832) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 9298276019115222040654) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237127) (lf 3285391) (lf 7305793433487435923464) (lf 1237127)) (node (lf 31339772813353) (lf 5637505040) (lf 909828287046959160) (lf 31339772813353)) (node (lf 51132995510293) (lf 1135020364117164076) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 1004418174752014344) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832607389) (lf 981891931620196380) (lf 7305757411287486660628) (lf 14832607389)) (node (lf 68723570745373) (lf 1135026961187029008) (lf 7748542346939895201862) (lf 68723570745373)) (node (lf 51133398294605) (lf 8265069185507607035956) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599019) (lf 945860936248999974) (lf 16980599019) (lf 16980599019))) (node (node (lf 31338833174565) (lf 819754099167117364) (lf 1098979471933243428) (lf 31338833174565)) (node (lf 127008023109831) (lf 981870486714220572) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 9150512907644345892928) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 972885278027612228) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 122608834936902) (lf 155659)) (node (lf 1053944579064422562) (lf 963877534855512118) (lf 1044953867785797668) (lf 1053944579064422562)) (node (lf 5973254153) (lf 113254932512808) (lf 5973254153) (lf 5973254153)) (node (lf 134155989721284) (lf 8855365009061525962828) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 13691486346) (lf 3162443) (lf 74774038741000) (lf 13691486346)) (node (lf 64325524299813) (lf 1008926176385433690) (lf 972870985248866346) (lf 64325524299813)) (node (lf 794701) (lf 1008926169741606952) (lf 794701) (lf 794701)) (node (lf 16040911023) (lf 8855446079352376918102) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458889) (lf 3391869) (lf 8560280116893024223240) (lf 12416458889)) (node (lf 1531963) (lf 1135006070465789968) (lf 9002893916859104002108) (lf 1531963)) (node (lf 9076798002144061571222) (lf 6715425586424339398702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 891794096455729172) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826971) (lf 131954482479144) (lf 8560262109091584475156) (lf 1826971)) (node (lf 516155) (lf 963856087935975452) (lf 9003002018643323879512) (lf 516155)) (node (lf 123709890977949) (lf 9298239976024551850036) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245757) (lf 1004403883919212594) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1597587) (lf 3359007) (lf 1004423677276291154) (lf 1597587)) (node (lf 16040452263) (lf 918841539252813888) (lf 9002812839971183280166) (lf 16040452263)) (node (lf 113813212455051) (lf 1008905279020367912) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121032807) (lf 9150566957436944203852) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570453523) (lf 3424599) (lf 8117333079141820743688) (lf 5570453523)) (node (lf 1098981675520925874) (lf 85764859985936) (lf 9002902918560800620594) (lf 1098981675520925874)) (node (lf 102158438002440724053245970) (lf 1008905279020367916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 105014501302310) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361547) (lf 107214597963792) (lf 1098959680723779604) (lf 10537361547)) (node (lf 138001260109995) (lf 1116998268757737488) (lf 9003002003250161090620) (lf 138001260109995)) (node (lf 16711885015) (lf 8265105211006091182126) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955257345633878072) (lf 122606686879780) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1843361) (lf 117660831105068) (lf 990883183660941348) (lf 1843361)) (node (lf 12953526433) (lf 7600878299267658596380) (lf 12953526433) (lf 12953526433)) (node (lf 778327) (lf 1135007169977679926) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1004410481391730744) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 1044957723861254236) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 1008918477656555596) (lf 8560172046994641551398) (lf 92487031319405306755432466)) (node (lf 6241755205) (lf 1008908577555300392) (lf 6241755205) (lf 6241755205)) (node (lf 1925227) (lf 8855401038958056620110) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645083369476) (lf 3514795) (lf 8560117987306438590472) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 113254932480016) (lf 7969876246530466807864) (lf 135802102669479)) (node (lf 64327672045651) (lf 1080969471201902636) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867061) (lf 860278797419986952) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386186389) (lf 89620666974236) (lf 801722104780570644) (lf 103914386186389)) (node (lf 33539064438813) (lf 119852807913488) (lf 8560235113882099269700) (lf 33539064438813)) (node (lf 138003407855771) (lf 8265006135112823734324) (lf 138003407855771) (lf 138003407855771)) (node (lf 136904835801273) (lf 7248535588) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368103) (lf 927848737299611694) (lf 972875381952888868) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 918820091528314908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564909216) (lf 8265105217603160948794) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023647) (lf 1004421476776607804) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1138699) (lf 3506491) (lf 7305577260705321746440) (lf 1138699)) (node (lf 31339638579237) (lf 117660831105108) (lf 7231952432688632627242) (lf 31339638579237)) (node (lf 131405532684431) (lf 113255335444520) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016382146554406048989228) (lf 1117010363385823316) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14429642899) (lf 3482023) (lf 8117450172732132589576) (lf 14429642899)) (node (lf 66524279136297) (lf 136347495268368) (lf 9002956965054864048184) (lf 66524279136297)) (node (lf 102762974726248130400632852) (lf 131948912214060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863588) (lf 1004423672310235144) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 778273) (lf 1135014318951071772) (lf 7305793440084505690132) (lf 778273)) (node (lf 139101174472891) (lf 1117024657037197328) (lf 8560262136579375169606) (lf 139101174472891)) (node (lf 51133398229021) (lf 981883680853753908) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315707) (lf 1004423674323501094) (lf 16846315707) (lf 16846315707))) (node (node (lf 57728185999399) (lf 878307492533633076) (lf 1044938474622779428) (lf 57728185999399)) (node (lf 1035941177349128326) (lf 1134992876326518812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990851) (lf 1080969471202066496) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 1044942872669577284) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1004418179181199434) (lf 1138821)) (node (lf 33538124898341) (lf 1116999922186387510) (lf 120953527566372) (lf 33538124898341)) (node (lf 860169) (lf 131948911886376) (lf 860169) (lf 860169)) (node (lf 6912794663) (lf 981896874993287244) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3342667) (lf 6936723444023752441864) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 1117012567442522202) (lf 6936804531906789441586) (lf 93091568025198314593337364)) (node (lf 6510190609) (lf 1117015860944044072) (lf 6510190609) (lf 6510190609)) (node (lf 62129856946281) (lf 9298239994716249522262) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828750302433935496) (lf 3539325) (lf 9003056017858387312648) (lf 828750302433935496)) (node (lf 32439015923739) (lf 100061195714576) (lf 891816087560699964) (lf 32439015923739)) (node (lf 53332287348821) (lf 9297969756748374245422) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 1004418175557320724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564815) (lf 98966985670700) (lf 990873289130475540) (lf 1564815)) (node (lf 1564859) (lf 1116978477548273692) (lf 1098999263142969436) (lf 1564859)) (node (lf 139103322218701) (lf 864791189650931766) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224522429) (lf 1004410480989077554) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 122609640243282) (lf 2483101701)) (node (lf 131403384938639) (lf 963877535526600768) (lf 7969822193439333613606) (lf 131403384938639)) (node (lf 8634058124478226456770) (lf 864791188308672552) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642281) (lf 9298167931624653324364) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 3440987) (lf 6936777487219280986120) (lf 14161191059)) (node (lf 1098981675520925844) (lf 918820090991050768) (lf 9003056040948131495986) (lf 1098981675520925844)) (node (lf 120410953375891) (lf 864791188308672556) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 105015977697340) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698111123) (lf 112163272884240) (lf 7969741118750436147220) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 963882476215304208) (lf 7748524331441874059332) (lf 9224227824150620029098)) (node (lf 51133398278219) (lf 7084369478396991160372) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 107758515421220) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 319523) (lf 131954482479148) (lf 828755793682972708) (lf 319523)) (node (lf 565315) (lf 7084387479601361141788) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 9298122883533751631926) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 1004421476508172344) (lf 909407) (lf 909407)))) (node (node (node (lf 10134560903) (lf 3326259) (lf 127550597431391) (lf 10134560903)) (node (lf 102816485367955) (lf 1117004870861127756) (lf 8560262118987189125158) (lf 102816485367955)) (node (lf 121509793849541) (lf 927847081589604392) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943819) (lf 8855419053356566134862) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147925139) (lf 3309923) (lf 7305757404690416893960) (lf 12147925139)) (node (lf 135801968320663) (lf 131948911853584) (lf 9002893914660080746552) (lf 135801968320663)) (node (lf 64327135158293) (lf 981896874993221676) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389300) (lf 846751500964691976) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10805813397) (lf 878297595318222876) (lf 7305739396888977145876) (lf 10805813397)) (node (lf 35738221977629) (lf 138546787287056) (lf 972885278900027460) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 8043699249423435006004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9187586568371679461560) (lf 860285396503117862) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811120682653817520134) (lf 981891932828155950) (lf 1098976173398310948) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 8855355975473992138780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106994141370981130044981282) (lf 9298167921729048674362) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1827007) (lf 103361341546556) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1400971) (lf 3375425) (lf 9002677715489687502856) (lf 1400971)) (node (lf 33538661834773) (lf 123158389325908) (lf 8560118005998136262698) (lf 33538661834773)) (node (lf 1071978770998018190) (lf 1080977167783411752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 1117012562409111636) (lf 1957999) (lf 1957999))) (node (node (lf 10134659209) (lf 3309941) (lf 7748524298456525225992) (lf 10134659209)) (node (lf 66524816023593) (lf 864786790262095888) (lf 9002983986652628320312) (lf 66524816023593)) (node (lf 103367511432038939215151126) (lf 1008923970718318636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 1098953083654496264) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 188431) (lf 98966985670696) (lf 8117450179329202356244) (lf 188431)) (node (lf 106115557138589) (lf 864776894657396764) (lf 1044943972449714246) (lf 106115557138589)) (node (lf 53332555767837) (lf 1135006070466052148) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298289549712696230074) (lf 105014501408806) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 57727112224777) (lf 963877534721294388) (lf 945863679390810148) (lf 57727112224777)) (node (lf 5973270597) (lf 9298122869240100470812) (lf 5973270597) (lf 5973270597)) (node (lf 7315726437) (lf 8265105220901695832128) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 1098986069003329604) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1044946171204460618) (lf 1138823)) (node (lf 1433647) (lf 927848738104918074) (lf 134148204101668) (lf 1433647)) (node (lf 58829979639883) (lf 95663149137960) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 1135019264605585484) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 3277139) (lf 8117315064743311228936) (lf 11745222791)) (node (lf 103915996995733) (lf 1117015863829921888) (lf 9002839868166017318962) (lf 103915996995733)) (node (lf 925713) (lf 1135043453861691432) (lf 925713) (lf 925713)) (node (lf 13577380161132323242088) (lf 9150666044325327929434) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 972878685320429704) (lf 3441023) (lf 846758097832935444) (lf 972878685320429704)) (node (lf 94905178124558541550600218) (lf 864793387331960848) (lf 8117513251714218213436) (lf 94905178124558541550600218)) (node (lf 66526963769431) (lf 918829987132964910) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 1004423673115541524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6509830173) (lf 102265520603180) (lf 1098959680724369428) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 6715425576528734748700) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135030266232520908) (lf 7896125297933001785398) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445872513900345000124) (lf 1004421476105519154) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 1004423677678944344) (lf 4630814725)) (node (lf 16107700398) (lf 1116999922857476160) (lf 9002839861568947552294) (lf 16107700398)) (node (lf 8634058124478159274122) (lf 963870381587218472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 963883575726997582) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3244381) (lf 9002812823478508863496) (lf 14161240211)) (node (lf 65424767508531) (lf 1134992876326060048) (lf 7969840217733447778360) (lf 65424767508531)) (node (lf 1089988771729391762) (lf 1116992771199516716) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 118760074371160) (lf 16846315731) (lf 16846315731))) (node (node (lf 8043618171440365453450) (lf 13086916624) (lf 6789203541226405904404) (lf 8043618171440365453450)) (node (lf 1548349) (lf 113255335444496) (lf 891820485607211076) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 8264961099116549947444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283609) (lf 122609103093796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1400995) (lf 138551552344108) (lf 972870983906312228) (lf 1400995)) (node (lf 1614019) (lf 9297996768450533867548) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095537184) (lf 9298023806540972556346) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 1099000916973879352) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 134148204101727) (lf 13355835527)) (node (lf 133602945163411) (lf 981897981551394894) (lf 1044926380263669798) (lf 133602945163411)) (node (lf 120960038027460) (lf 1116998268757737512) (lf 120960038027460) (lf 120960038027460)) (node (lf 15772246187) (lf 9150593980134220103758) (lf 15772246187) (lf 15772246187))) (node (node (lf 810733704834072708) (lf 3195245) (lf 8117414143935113560072) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 100059182366736) (lf 891813888537444408) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 113255335444524) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187076642734132) (lf 891787499385962504) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121508719763613) (lf 878307490923020316) (lf 8560117993903508357140) (lf 121508719763613)) (node (lf 68723839311901) (lf 1135024762163740688) (lf 9003002007648207601732) (lf 68723839311901)) (node (lf 53332555817045) (lf 9298077846437966217268) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 882796792805621798) (lf 8389615707) (lf 8389615707))) (node (node (lf 1035927981531652258) (lf 1116988376039227438) (lf 972878680487821348) (lf 1035927981531652258)) (node (lf 5839118407) (lf 7896134290838605381660) (lf 5839118407) (lf 5839118407)) (node (lf 1876163) (lf 9150503900445091135552) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 909834883244310596) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11476885643) (lf 3522881) (lf 828737101985251336) (lf 11476885643)) (node (lf 64324987412501) (lf 138551552344148) (lf 7969840210036866383914) (lf 64324987412501)) (node (lf 7583948877) (lf 131948912214056) (lf 7583948877) (lf 7583948877)) (node (lf 7449731119) (lf 1135030259721961556) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563860617) (lf 3408249) (lf 891787500258377736) (lf 14563860617)) (node (lf 12953526455) (lf 918833285130780688) (lf 1044936275868319800) (lf 12953526455)) (node (lf 119311441748119) (lf 1080983764853276716) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 860278798225293332) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319067) (lf 102265520603176) (lf 7748524305053594992660) (lf 1319067)) (node (lf 864795044787683484) (lf 1080949679992406044) (lf 9003002010946742485066) (lf 864795044787683484)) (node (lf 68725718556749) (lf 8265123228703135580212) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329235005) (lf 1004411579963850794) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1400875) (lf 1135006073083625524) (lf 107759387836452) (lf 1400875)) (node (lf 860231) (lf 9150593952646429409308) (lf 860231) (lf 860231)) (node (lf 7315693637) (lf 8265123235300205346880) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 1004418178912763974) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 1044943972181205062) (lf 286725)) (node (lf 129205167055019) (lf 918841538581725238) (lf 1044946171204288548) (lf 129205167055019)) (node (lf 860229) (lf 102258474057768) (lf 860229) (lf 860229)) (node (lf 16443580645) (lf 927853679062138956) (lf 16443580645) (lf 16443580645))) (node (node (lf 10470113412) (lf 3293509) (lf 972852292208590856) (lf 10470113412)) (node (lf 64325255864357) (lf 1117010368419266646) (lf 8560172049193664806954) (lf 64325255864357)) (node (lf 7584096335) (lf 1080981565829988392) (lf 7584096335) (lf 7584096335)) (node (lf 16040943823) (lf 8855419057754612645974) (lf 16040943823) (lf 16040943823))) (node (node (lf 12416360585) (lf 3539321) (lf 8560262102494514708488) (lf 12416360585)) (node (lf 16711622837) (lf 1008905279020367888) (lf 8117450201319434911804) (lf 16711622837)) (node (lf 135804116066455) (lf 1117024657037197356) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1004406080929234964) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269911) (lf 117660831105064) (lf 945837292856688660) (lf 1269911)) (node (lf 1135012671898681500) (lf 918820090991181852) (lf 9003002015344788996178) (lf 1135012671898681500)) (node (lf 105181121531399715324264476) (lf 9150593965840568942644) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 114852675792889672121417788) (lf 1044928579018416170) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335435) (lf 3473693) (lf 972892974609006674) (lf 1335435)) (node (lf 11745452175) (lf 1135009371618508858) (lf 765703203366191142) (lf 11745452175)) (node (lf 99740291233316286277107722) (lf 927840484519739432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503777959) (lf 9298122895628379537484) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3490133) (lf 6936741458422261956616) (lf 1204243)) (node (lf 134702591025301) (lf 1135039060579942512) (lf 9002857882564526833714) (lf 134702591025301)) (node (lf 63228026216531) (lf 864790088797028396) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986913395) (lf 9298276037806919712880) (lf 7986913395) (lf 7986913395))) (node (node (lf 3959644179) (lf 13086556176) (lf 990873288056274964) (lf 3959644179)) (node (lf 138001394393259) (lf 927847081589604368) (lf 9002983988851651575868) (lf 138001394393259)) (node (lf 8120967257) (lf 1080959575597416494) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950812216) (lf 1098959680724262932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12953329821) (lf 112163272884268) (lf 882796790993436708) (lf 12953329821)) (node (lf 12953559225) (lf 9150395794262824747036) (lf 12953559225) (lf 12953559225)) (node (lf 1826911) (lf 981884780365381686) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1099000916571226162) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1613957) (lf 3522857) (lf 1098997064119607384) (lf 1613957)) (node (lf 1466419) (lf 963882481382768716) (lf 9002857875967457067046) (lf 1466419)) (node (lf 51132458688581) (lf 864793387331960872) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355080093924) (lf 1135020364117213262) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10182836931262867980292) (lf 3408225) (lf 7748461248061741924360) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 102258474024976) (lf 7305793459875714990136) (lf 101717107957911)) (node (lf 64327403610195) (lf 1135009369000722476) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306159669) (lf 1004384089891045384) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10478164998020038606868) (lf 131954482479120) (lf 7969795161945964691476) (lf 10478164998020038606868)) (node (lf 33539064504365) (lf 1117005965339246608) (lf 9002920942854914785348) (lf 33539064504365)) (node (lf 121510733373595) (lf 7527136372163099492404) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185305) (lf 122610311200804) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88255274378863047984037892) (lf 837765199141748782) (lf 846774590507466788) (lf 88255274378863047984037892)) (node (lf 5704884293) (lf 9150449837458353291292) (lf 5704884293) (lf 5704884293)) (node (lf 1013431976714764448) (lf 1008908577555513402) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056415) (lf 945859282216828988) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122313) (lf 3391803) (lf 6789068426640514777096) (lf 1122313)) (node (lf 8929061901273685835922) (lf 1117005968225271886) (lf 7748434245155675324458) (lf 8929061901273685835922)) (node (lf 131405532717255) (lf 1080976068271767592) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 981902372551442516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1499287) (lf 3408241) (lf 7453367386077380771848) (lf 1499287)) (node (lf 66524279136309) (lf 117653515894800) (lf 7969939296925250109496) (lf 66524279136309)) (node (lf 64327672045589) (lf 117653516222508) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028021) (lf 972852292678778888) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117414157133615939732) (lf 1008913529384468508) (lf 7969840197942238478356) (lf 8117414157133615939732)) (node (lf 95509714830349899516968988) (lf 1080987063388209168) (lf 9002920943954426413126) (lf 95509714830349899516968988)) (node (lf 68725718605909) (lf 8855364995867386429492) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 972882534013272102) (lf 16980599003) (lf 16980599003))) (node (node (lf 22542605918217) (lf 878301994975412276) (lf 882808885621522468) (lf 22542605918217)) (node (lf 118211393151111) (lf 1008892084881096732) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 9298086860234290741312) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 1004421477313478724) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 286739) (lf 3375377) (lf 1098987168514957382) (lf 286739)) (node (lf 1053937981793255562) (lf 981891933365026870) (lf 118754504278052) (lf 1053937981793255562)) (node (lf 7046995977) (lf 5637505064) (lf 7046995977) (lf 7046995977)) (node (lf 1892455) (lf 9150512914241415659596) (lf 1892455) (lf 1892455))) (node (node (lf 112160656146564) (lf 3244363) (lf 1098953083654012936) (lf 112160656146564)) (node (lf 64325524299797) (lf 1080983764853276707) (lf 990885383758381098) (lf 64325524299797)) (node (lf 925773) (lf 1080983764853276712) (lf 925773) (lf 925773)) (node (lf 16040714415) (lf 9150593984532266614870) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942537) (lf 3416479) (lf 990866692060708872) (lf 14563942537)) (node (lf 33539064487979) (lf 837769590141796368) (lf 7453376421863937851452) (lf 33539064487979)) (node (lf 9076798002144061472918) (lf 810743596075876398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1004411578487455764) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237135) (lf 136350381572136) (lf 972858890620960788) (lf 1237135)) (node (lf 516151) (lf 981870486713892892) (lf 1044953868054364248) (lf 516151)) (node (lf 139103053766861) (lf 9298276004821570879540) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067049149) (lf 846774592856358962) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 1044950569250971730) (lf 7158066364012550996100)) (node (lf 16040452239) (lf 927848738507571264) (lf 6936804525309719674918) (lf 16040452239)) (node (lf 129207314784459) (lf 1080962874132037672) (lf 129207314784459) (lf 129207314784459)) (node (lf 7047274537) (lf 9298140910026889052236) (lf 7047274537) (lf 7047274537))) (node (node (lf 10134659219) (lf 3490135) (lf 8560054936911655288840) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 810733698323546128) (lf 9002920932959310135346) (lf 9002857885867424759956)) (node (lf 102158438020455122562727954) (lf 1080962874132037676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 105014769737770) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550643867) (lf 107214866432016) (lf 6936723450620822208532) (lf 12550643867)) (node (lf 138001260109979) (lf 1135012667535654928) (lf 1044938474891575356) (lf 138001260109979)) (node (lf 16711950553) (lf 8265123225404600696878) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554793) (lf 122607492284452) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15101075617) (lf 119859854393388) (lf 1044926379994693668) (lf 15101075617)) (node (lf 17248559289) (lf 819740899725983772) (lf 17248559289) (lf 17248559289)) (node (lf 778319) (lf 8043744286519220420662) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 1004411580903374904) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 120953527591004) (lf 4764803079)) (node (lf 102816619602099) (lf 1008918479804039244) (lf 9002893904764476096550) (lf 102816619602099)) (node (lf 7315497029) (lf 1080966172666970152) (lf 7315497029) (lf 7315497029)) (node (lf 7315742795) (lf 9150548944137946316878) (lf 7315742795) (lf 7315742795))) (node (node (lf 83418980840616371454885892) (lf 3539297) (lf 828737105475076104) (lf 83418980840616371454885892)) (node (lf 100617327796375) (lf 5637472272) (lf 8117450199120411656248) (lf 100617327796375)) (node (lf 51132995624981) (lf 1116998268757737516) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 1004393985495842824) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12684861595) (lf 107212853018652) (lf 9002812830075578630164) (lf 12684861595)) (node (lf 68723570860077) (lf 123151745450000) (lf 9002956971651933814852) (lf 68723570860077)) (node (lf 138003407790235) (lf 9150449850652492824628) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360920) (lf 14966161444) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30239724216359) (lf 95668451049518) (lf 990889780730806308) (lf 30239724216359)) (node (lf 125907840311429) (lf 7896125283639350624284) (lf 125907840311429) (lf 125907840311429)) (node (lf 876645) (lf 9298122885732774887482) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 990895278490615868) (lf 2023615) (lf 2023615)))) (node (node (node (lf 5033517067) (lf 3522875) (lf 7748299118475156291592) (lf 5033517067)) (node (lf 31339638579221) (lf 119857706909780) (lf 7305739408983605051434) (lf 31339638579221)) (node (lf 1071978770998051014) (lf 963883575726948392) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 110016824881924623630434348) (lf 1135024762163740756) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12282159239) (lf 3539313) (lf 8560172030501967134728) (lf 12282159239)) (node (lf 35737953542185) (lf 138546786959376) (lf 8117540271112959230008) (lf 35737953542185)) (node (lf 102762974726248130400518164) (lf 136347495596076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618513076) (lf 1044909887320743944) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 221207) (lf 10939105320) (lf 7453367392674450538516) (lf 221207)) (node (lf 103916399665309) (lf 1135039055815114768) (lf 9002983994349209714758) (lf 103916399665309)) (node (lf 68725718605853) (lf 1008905279020630068) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1044940128051331110) (lf 16846250203) (lf 16846250203))) (node (node (lf 57727112241161) (lf 918841538447507508) (lf 103361341259812) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 8043744272225569259548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 1116998268757901376) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 1044957722250641476) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 972888576562495562) (lf 1204357)) (node (lf 59926403964965) (lf 1135014320695902262) (lf 1098999263142838308) (lf 59926403964965)) (node (lf 7047159817) (lf 136347495268392) (lf 7047159817) (lf 7047159817)) (node (lf 16040927463) (lf 1008918473160163404) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3293521) (lf 7231871349203642138632) (lf 5301985295)) (node (lf 103916265447603) (lf 1135026965952036954) (lf 7231952437086679138354) (lf 103916265447603)) (node (lf 7583932433) (lf 1135030259721961512) (lf 7583932433) (lf 7583932433)) (node (lf 7584211053) (lf 8855446081551400173658) (lf 7584211053) (lf 7584211053))) (node (node (lf 972865490509791368) (lf 3359103) (lf 747678904554389524) (lf 972865490509791368)) (node (lf 67623924949035) (lf 963870381587218448) (lf 8560199080687033729084) (lf 67623924949035)) (node (lf 5973401685) (lf 8264961095818015064110) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 972858889748545556) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627507527822) (lf 107214463729708) (lf 9003001981259928535060) (lf 8191210140627507527822)) (node (lf 1564855) (lf 1134992876326191132) (lf 1564855) (lf 1564855)) (node (lf 123709890863261) (lf 8265006136212335362102) (lf 123709890863261) (lf 123709890863261)) (node (lf 139104664395965) (lf 1004411580500721714) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 1098993765584724050) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 981891934036115520) (lf 8117396146029278461990) (lf 8781505959233624260750)) (node (lf 8043708269824413548682) (lf 918834384642424872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584161833) (lf 9150666036628746534988) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013723795) (lf 3473755) (lf 7231925392399170682888) (lf 12013723795)) (node (lf 1499191) (lf 85767544340496) (lf 1098976173398786098) (lf 1499191)) (node (lf 133605092909203) (lf 100061195714604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 107764958093380) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 113260637044752) (lf 8560036929110215540756) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 981896874993221648) (lf 7969885260326791331908) (lf 9224227824150620029082)) (node (lf 67626206978123) (lf 7527091336166825705524) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 122608700391460) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 352291) (lf 136350381572140) (lf 846770192460890148) (lf 352291)) (node (lf 581699) (lf 7527109337371195686940) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 8265123229802647207990) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 990893079467360312) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 127558314983528) (lf 11208302727)) (node (lf 133603213615283) (lf 1135019269370642508) (lf 9002983976757023670310) (lf 133603213615283)) (node (lf 13758980293) (lf 105558753935400) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 9150566958536455831630) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312389) (lf 3342691) (lf 7453331357280361742344) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 136347495235600) (lf 7748524324844804292664) (lf 7010591510958326464662)) (node (lf 51133264076869) (lf 1008918473160097836) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187077582258228) (lf 1004406080123928584) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121506840682645) (lf 878300893853155356) (lf 7748461254658811691028) (lf 121506840682645)) (node (lf 68723839311925) (lf 981902372551442448) (lf 9002983993249698086980) (lf 68723839311925)) (node (lf 9224371956933029609626) (lf 8265060178308352278580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302006923448) (lf 860288695038050342) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100617059360903) (lf 1008913530592428078) (lf 846777889042399268) (lf 100617059360903)) (node (lf 125357547602052) (lf 9150503880653881835548) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 918839882737614912) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1099000917242314812) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1663115) (lf 3408193) (lf 747672307484622856) (lf 1663115)) (node (lf 64325524299827) (lf 131948912214051) (lf 828755797172748330) (lf 64325524299827)) (node (lf 8781650092016033906830) (lf 1135020364117164072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1135026961187029076) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416376981) (lf 3342709) (lf 7969885227341442498568) (lf 12416376981)) (node (lf 106115288719541) (lf 95663149137936) (lf 8560280143281303289912) (lf 106115288719541)) (node (lf 103367511432038939215052822) (lf 1080981565829988396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982748852) (lf 1099000913752653832) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 778263) (lf 107214463729704) (lf 8560172037099036901396) (lf 778263)) (node (lf 139101174472885) (lf 918820090991149084) (lf 9003056051943247773766) (lf 139101174472885)) (node (lf 68725987057741) (lf 8265105214304626065460) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 1098983323579875366) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999369) (lf 981891933230809140) (lf 972885277557686308) (lf 57728185999369)) (node (lf 7047012421) (lf 8265123215508996046876) (lf 7047012421) (lf 7047012421)) (node (lf 7852597349) (lf 8855401031261475225664) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 1099000917779185732) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 1044957722653294666) (lf 1204359)) (node (lf 11142112669538808283150) (lf 107214866645050) (lf 6789167522324991524902) (lf 11142112669538808283150)) (node (lf 50033081278475) (lf 1135002771930857512) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 8043744298613848326220) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706439) (lf 3293523) (lf 8560036922513145774088) (lf 13892706439)) (node (lf 134702859460787) (lf 1117015865977405536) (lf 7231970451485188653106) (lf 134702859460787)) (node (lf 7584096273) (lf 864786790262095916) (lf 7584096273) (lf 7584096273)) (node (lf 16175194345) (lf 9298239996915272777818) (lf 16175194345) (lf 16175194345))) (node (node (lf 972878685320413320) (lf 3506559) (lf 882786895388770324) (lf 972878685320413320)) (node (lf 103916399648939) (lf 102260219002896) (lf 9002956967253887303740) (lf 103916399648939)) (node (lf 8120901719) (lf 927837186387722286) (lf 8120901719) (lf 8120901719)) (node (lf 66528305946681) (lf 1044916484390510612) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4362346513) (lf 107214866432044) (lf 765703198936973348) (lf 4362346513)) (node (lf 11806492703664705601592) (lf 7084360458003596869660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1008927827197264028) (lf 8265060179407863906358) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1153060609606779068) (lf 1004423675128807474) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1122437) (lf 3162407) (lf 1044953867785855064) (lf 1122437)) (node (lf 1966254) (lf 1135014321366990912) (lf 7969840207837843128358) (lf 1966254)) (node (lf 1679437) (lf 1008906378532012072) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 981897974504915022) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161436819) (lf 3277149) (lf 6936804508817045258248) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 2953117712) (lf 8117414170323392626744) (lf 93696104730989123407855654)) (node (lf 1089990970752647314) (lf 864793387331960876) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 120959097626716) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286173) (lf 117660831105040) (lf 6936777493816350752788) (lf 1286173)) (node (lf 35738222026805) (lf 963883575726948368) (lf 9002902928456405270596) (lf 35738222026805)) (node (lf 121510733439179) (lf 9297978767246163886132) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 115455096930340) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1466531) (lf 810743601377476654) (lf 990885382684229668) (lf 1466531)) (node (lf 1630403) (lf 7527136358968959959068) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 8265060181606887161914) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105567) (lf 882808887433527356) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 134155384815724) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 1008919577168183374) (lf 9003056034351061729318) (lf 6863008549520194945170)) (node (lf 1695823) (lf 1135012667535654952) (lf 1695823) (lf 1695823)) (node (lf 1126030764498567338) (lf 9298167932724164952142) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1237015) (lf 3244397) (lf 8560136001704948105224) (lf 1237015)) (node (lf 9076653868811560468630) (lf 102258474057744) (lf 9002902921859335503928) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 981897974504865836) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028083) (lf 1004411577682149384) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12684861589) (lf 927848736091652124) (lf 828743702544842772) (lf 12684861589)) (node (lf 33538661785629) (lf 1008926169741606928) (lf 1044942872938086468) (lf 33538661785629)) (node (lf 53332555817037) (lf 927840484922605620) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615675) (lf 891817740720455718) (lf 8389615675) (lf 8389615675))) (node (node (lf 1035923583015338118) (lf 1116999921649516590) (lf 990893079265738788) (lf 1035923583015338118)) (node (lf 6912860231) (lf 8265069172313467502620) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 927847081992372288) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 1004413780731969604) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13624369291) (lf 3547567) (lf 846751500763168776) (lf 13624369291)) (node (lf 33538930286629) (lf 981902379597906006) (lf 8117414162626811232298) (lf 33538930286629)) (node (lf 5302231057) (lf 136347495596072) (lf 5302231057) (lf 5302231057)) (node (lf 16175194347) (lf 1117024657037197396) (lf 16175194347) (lf 16175194347))) (node (node (lf 14564139159) (lf 3424633) (lf 9002902895471056437256) (lf 14564139159)) (node (lf 136902151184567) (lf 927840484519739408) (lf 9003056044246666379320) (lf 136902151184567)) (node (lf 135804250415303) (lf 1135026961187029036) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 1004396185324437524) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 107215269134376) (lf 9002902902068126203924) (lf 1319063)) (node (lf 1135012671898730676) (lf 1116978477548240924) (lf 1098989367538319434) (lf 1135012671898730676)) (node (lf 51132995575837) (lf 8855419039062914973748) (lf 51132995575837) (lf 51132995575837)) (node (lf 68726792364093) (lf 1004413778987139114) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 32438747504683) (lf 1135014320561684532) (lf 1098986069003108388) (lf 32438747504683)) (node (lf 581641) (lf 9298167905236374257692) (lf 581641) (lf 581641)) (node (lf 7315693605) (lf 8855446067257749012544) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 972886377539240006) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 1044957722384859206) (lf 548869)) (node (lf 129204361715851) (lf 927848737836482614) (lf 990907372917112868) (lf 129204361715851)) (node (lf 565257) (lf 105557411594280) (lf 565257) (lf 565257)) (node (lf 15638241477) (lf 7896134317226884448332) (lf 15638241477) (lf 15638241477))) (node (node (lf 112160656146564) (lf 3342661) (lf 990866690986508296) (lf 112160656146564)) (node (lf 64325255864341) (lf 1135024766928781398) (lf 882798992701292586) (lf 64325255864341)) (node (lf 6510206993) (lf 1117010363385823272) (lf 6510206993) (lf 6510206993)) (node (lf 16040943791) (lf 9150566962934502342742) (lf 16040943791) (lf 16040943791))) (node (node (lf 14563844233) (lf 3187075) (lf 972852293551194120) (lf 14563844233)) (node (lf 16711688377) (lf 1080962874132037648) (lf 8560172059089269456956) (lf 16711688377)) (node (lf 9076798002144061571270) (lf 1135039055815114796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 882786897200971796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269903) (lf 123156241842216) (lf 9002956945263654748180) (lf 1269903)) (node (lf 1564735) (lf 927827290380140572) (lf 1044950569519480914) (lf 1564735)) (node (lf 123709890977997) (lf 9298167918430513791028) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852675792886373586534460) (lf 1044957720505810986) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1597579) (lf 3490077) (lf 1004421478253002834) (lf 1597579)) (node (lf 16040452267) (lf 1135014320964337722) (lf 6789203551122010554406) (lf 16040452267)) (node (lf 120410416455883) (lf 98961684070440) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 8265123241897275113548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3539285) (lf 7231889363602151653384) (lf 3422724115)) (node (lf 134702859460757) (lf 1135043458626453624) (lf 8560172053591711318066) (lf 134702859460757)) (node (lf 102158438020456222141603906) (lf 98961684070444) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255348851) (lf 105012488036360) (lf 8255348851) (lf 8255348851))) (node (node (lf 6107389979) (lf 10939105296) (lf 1044916484390027284) (lf 6107389979)) (node (lf 138001394393243) (lf 105558753935376) (lf 8560280145480326545468) (lf 138001394393243)) (node (lf 136904298930391) (lf 1116988373153251374) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 1099000914557960212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813469) (lf 113262784528428) (lf 909818389160312868) (lf 15100813469)) (node (lf 12953559201) (lf 9297969746852769595420) (lf 12953559201) (lf 12953559201)) (node (lf 794719) (lf 1008906378532257846) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1004406083345154104) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 1099000919121363032) (lf 13221666949)) (node (lf 32439284441139) (lf 963882483530252364) (lf 7748515307749944885286) (lf 32439284441139)) (node (lf 59928551710789) (lf 918836583665713192) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355549880550) (lf 8043744299713359953998) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10182981046450943836164) (lf 3440993) (lf 7969822176946659196936) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 105557411561488) (lf 7453367412465659838520) (lf 135802102669491)) (node (lf 48933972369429) (lf 105558753935404) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329415221) (lf 74773166325768) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478164998020239958036) (lf 136352529055760) (lf 8117369114535909539860) (lf 10478164998020239958036)) (node (lf 33539064504349) (lf 1135020364117164048) (lf 7969939303522319876164) (lf 33539064504349)) (node (lf 138003542139035) (lf 7600923348458071916596) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956185273) (lf 127550328922148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88255274414891845003001860) (lf 878307492130979886) (lf 882803388063301668) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 9298023790048298139676) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191840) (lf 1135009369000935482) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056383) (lf 1004418178241675324) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2751602697) (lf 3440955) (lf 6936642379230459625480) (lf 2751602697)) (node (lf 1482805) (lf 1117005970372755534) (lf 9002812842170206535722) (lf 1482805)) (node (lf 113813078204559) (lf 1117004865827602472) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630988) (lf 1008923970718318676) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1761431) (lf 3441009) (lf 7748515291257270468616) (lf 1761431)) (node (lf 35737953558569) (lf 123151745122320) (lf 8117513249515194957880) (lf 35737953558569)) (node (lf 64327135043605) (lf 119852807913516) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 1004421473286946824) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 270363) (lf 1080971123422527516) (lf 8560136008302017871892) (lf 270363)) (node (lf 106115557187765) (lf 1117015860944044048) (lf 7969939304621831503942) (lf 106115557187765)) (node (lf 51133398294557) (lf 9150512901047276126260) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 990896932522786854) (lf 16980598971) (lf 16980598971))) (node (node (lf 57727112241189) (lf 837768497676632116) (lf 972880879511109668) (lf 57727112241189)) (node (lf 1035945575865442498) (lf 1080949679992766492) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990891) (lf 981890277923520576) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 990899676537126980) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 1099000917913403462) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 1008913531129298998) (lf 1098997064119549988) (lf 1053944578863022218)) (node (lf 860249) (lf 119852807585832) (lf 860249) (lf 860249)) (node (lf 7047274567) (lf 9298086866831360507980) (lf 7047274567) (lf 7047274567))) (node (node (lf 13691486340) (lf 3260747) (lf 6272640657369000624136) (lf 13691486340)) (node (lf 64324987297813) (lf 1080983764853276739) (lf 9003001993354556440618) (lf 64324987297813)) (node (lf 630801) (lf 1117012562409111592) (lf 630801) (lf 630801)) (node (lf 8855513644349823500462) (lf 9298167937122211463254) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14564139169) (lf 3441021) (lf 9003001974662858768392) (lf 14564139169)) (node (lf 67624059232307) (lf 864791188308672528) (lf 7969885255928744820796) (lf 67624059232307)) (node (lf 9076798001593970114710) (lf 8264952088618760306734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1004413777510744084) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564823) (lf 138551552344104) (lf 9002983966861419020308) (lf 1564823)) (node (lf 516143) (lf 1008892084880769052) (lf 9003056061838852423768) (lf 516143)) (node (lf 121510733389981) (lf 8264979114614571089974) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224719069) (lf 1004406082942500914) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1044957723190165586) (lf 1089541)) (node (lf 96218744414351) (lf 107215269298240) (lf 7231952430489609371686) (lf 96218744414351)) (node (lf 129207314800843) (lf 1116991671687872552) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032805) (lf 8855446073854818779212) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403094675) (lf 3359067) (lf 765686710691774472) (lf 10403094675)) (node (lf 1098979476296319124) (lf 837755296490422288) (lf 9002983983354093436978) (lf 1098979476296319124)) (node (lf 102158438020456222074355730) (lf 1116991671687872556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 105015306608690) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698127515) (lf 107215269134352) (lf 7231871355800711905300) (lf 14698127515)) (node (lf 138001260044443) (lf 927853678659469328) (lf 9003056046445689634876) (lf 138001260044443)) (node (lf 136354476007638) (lf 9150593962542034059310) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554777) (lf 122607894986788) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1335331) (lf 123156241842220) (lf 91266713174052) (lf 1335331)) (node (lf 9445602264933595545760) (lf 7896026204447548293148) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843423) (lf 8265105215404137693238) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 972882535221231672) (lf 974959) (lf 974959)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 122610311331932) (lf 4765048839)) (node (lf 100617462112403) (lf 1080976071694614604) (lf 8560181054193896308774) (lf 100617462112403)) (node (lf 7315628109) (lf 1135009369000722472) (lf 7315628109) (lf 7315628109)) (node (lf 7315742763) (lf 9298122896727891165262) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981059645553156100) (lf 3162467) (lf 9002839845076273135624) (lf 10182981059645553156100)) (node (lf 135801968418983) (lf 119852807553040) (lf 8560172056890246201400) (lf 135801968418983)) (node (lf 64327135158341) (lf 1135012667535654956) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 1004400582565707784) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832345243) (lf 107212853051420) (lf 6936804515414115024916) (lf 14832345243)) (node (lf 68723570860061) (lf 131948912214032) (lf 8117540277710028996676) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 9298023803242437673012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 134155384815652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 56628540153895) (lf 107214061338670) (lf 1044932977064558628) (lf 56628540153895)) (node (lf 125358017388738) (lf 8043699236229295472668) (lf 125358017388738) (lf 125358017388738)) (node (lf 942181) (lf 8265123232001670463546) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1004423675799896124) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1171595) (lf 3277117) (lf 7969660047360073564168) (lf 1171595)) (node (lf 64325255864371) (lf 119859854393428) (lf 7969822195638356869162) (lf 64325255864371)) (node (lf 999912930287337614) (lf 981897974504865832) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 110016824868412175078228012) (lf 1008926169741606996) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429642887) (lf 3178869) (lf 882780301003620360) (lf 14429642887)) (node (lf 66524816023605) (lf 810743593928343568) (lf 8560262128882793775160) (lf 66524816023605)) (node (lf 1761367) (lf 138546787287084) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 1044957718224109576) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 221199) (lf 13086588968) (lf 7748515297854340235284) (lf 221199)) (node (lf 139100906021045) (lf 810733698323644444) (lf 8560280150977884684358) (lf 139100906021045)) (node (lf 53332555767885) (lf 1080962874132299828) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846250171) (lf 1044926379995160614) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338833158153) (lf 927848737702264884) (lf 1098981670956531748) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 8265105201110486532124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 1135012667535818816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 107759388057668) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 990902975072010314) (lf 1335429)) (node (lf 59927477723179) (lf 878307492936286266) (lf 127550597431332) (lf 59927477723179)) (node (lf 1663051) (lf 138546786959400) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1080976068271833164) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3162451) (lf 7453232278088559411208) (lf 11745222795)) (node (lf 101716973740181) (lf 1080987066810892384) (lf 7969822200036403380274) (lf 101716973740181)) (node (lf 925793) (lf 1117024657037197352) (lf 925793) (lf 925793)) (node (lf 7584194665) (lf 9150593986731289870426) (lf 7584194665) (lf 7584194665))) (node (node (lf 972878685320429716) (lf 3383707) (lf 801722100888141844) (lf 972878685320429716)) (node (lf 94905178124558541550665770) (lf 1008906378532012048) (lf 9002920938456868274236) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 837765193840148526) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926621122617) (lf 1004421474092253204) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 2214830097) (lf 100066497314860) (lf 1044916484659019796) (lf 2214830097)) (node (lf 1564847) (lf 7527055294175667142684) (lf 1564847) (lf 1564847)) (node (lf 139103322218653) (lf 9150449851752004452406) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 1004413779524010034) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 1099000918718709842) (lf 2483200005)) (node (lf 16174817455) (lf 1008913531800387648) (lf 8560118003799113007142) (lf 16174817455)) (node (lf 8634004080183119200394) (lf 927841584031383592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121032745) (lf 9298239989218691383372) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161207443) (lf 3490139) (lf 8117369107938839773192) (lf 14161207443)) (node (lf 31339772796967) (lf 981870486713761808) (lf 7231970454783723536440) (lf 31339772796967)) (node (lf 1089990970954113218) (lf 1008906378532012076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 111063492976714) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698111115) (lf 113262784528400) (lf 9002758786880050085908) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 1008918473160097808) (lf 8117459212916736180292) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 819754093865517108) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 108858027065380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 417827) (lf 136352529055788) (lf 882798990016725028) (lf 417827)) (node (lf 614467) (lf 7896044218846057807900) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 9150593966940080570422) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 1044936275599810616) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 1099005860212703327) (lf 13355786375)) (node (lf 102816619585683) (lf 113262784577614) (lf 8560280133385698639910) (lf 102816619585683)) (node (lf 14832738507) (lf 1008911876090232872) (lf 14832738507) (lf 14832738507)) (node (lf 16846250187) (lf 9298140911126400680014) (lf 16846250187) (lf 16846250187))) (node (node (lf 12147990677) (lf 3211625) (lf 7748479262460251439112) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 138546786926608) (lf 7969885253729721565240) (lf 9076653869361651925158)) (node (lf 64327672078421) (lf 1080976068271767596) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434528969722038816768052) (lf 882780300131205128) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12684894365) (lf 878301993364799516) (lf 7969822183543728963604) (lf 12684894365)) (node (lf 35738221912093) (lf 1008923970718318608) (lf 8560280149878373056580) (lf 35738221912093)) (node (lf 9224371956382669815962) (lf 8855355988668131672116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854496202495295672) (lf 860290894061338662) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127005875364007) (lf 1080959579020197934) (lf 882806686598234148) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 9298077833243826683932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 7896125303430559924288) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 891820484734795844) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11476787339) (lf 3440961) (lf 765686706262540296) (lf 11476787339)) (node (lf 29140480991253) (lf 131954482479188) (lf 9002839863767970807850) (lf 29140480991253)) (node (lf 647245) (lf 119852807913512) (lf 647245) (lf 647245)) (node (lf 7584210991) (lf 1080987063388209236) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563860629) (lf 3252619) (lf 8117459179931387346952) (lf 14563860629)) (node (lf 12416639157) (lf 819754091852234768) (lf 990893080339775544) (lf 12416639157)) (node (lf 119311441748167) (lf 1117010363385823276) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 81370236092436) (lf 2023543) (lf 2023543))) (node (node (lf 778255) (lf 100066497314856) (lf 882786898073387028) (lf 778255)) (node (lf 139101174472861) (lf 85767544438812) (lf 8117513259410799607882) (lf 139101174472861)) (node (lf 53332555702301) (lf 8855401024664405458996) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329366109) (lf 1099000915765919782) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10920940896786378440712) (lf 1008913530995081268) (lf 990899676335603748) (lf 10920940896786378440712)) (node (lf 4765294601) (lf 9298140883638609985564) (lf 4765294601) (lf 4765294601)) (node (lf 7047258149) (lf 9150548936441364922432) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 909835982755938374) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 111057922941002) (lf 1335431)) (node (lf 11142328850567594852366) (lf 981891933633462330) (lf 6936741474914936373286) (lf 11142328850567594852366)) (node (lf 99740291233317385855918146) (lf 819754091852234792) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911015) (lf 8265105227498765598796) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892968591) (lf 3342675) (lf 747672312182259720) (lf 13892968591)) (node (lf 134702322573461) (lf 1135030262339436640) (lf 7969840214434912895026) (lf 134702322573461)) (node (lf 12396716473472877428752) (lf 95663149137964) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 17248952553) (lf 9150666047623862812768) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269787) (lf 3539327) (lf 891794094777729044) (lf 1269787)) (node (lf 103916399648923) (lf 1008908577555300368) (lf 8117540273311982485564) (lf 103916399648923)) (node (lf 6510288981) (lf 963865983540953134) (lf 6510288981) (lf 6510288981)) (node (lf 66527500640313) (lf 1044957719029415956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830161) (lf 105557613084716) (lf 801731996492808228) (lf 6509830161)) (node (lf 96718788228421268288241696) (lf 7527082315773431414812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520860) (lf 9150503894947532996662) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1139548161054572732) (lf 1044932977064927282) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 1044957723592818776) (lf 10000343173)) (node (lf 16107700398) (lf 927853686511222860) (lf 8117414160427787976742) (lf 16107700398)) (node (lf 5167996997) (lf 1080963973643681832) (lf 5167996997) (lf 5167996997)) (node (lf 1117024664621465828) (lf 1008919572671791182) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7748434236364146507923) (lf 3293533) (lf 7231952413996934955016) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 95660598951952) (lf 8560136028093227171896) (lf 93696104730989123407855638)) (node (lf 8929206034056095482002) (lf 102260219002924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 127556167467103) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569877) (lf 119859854393360) (lf 7231925398996240449556) (lf 51131384569877)) (node (lf 35738222026797) (lf 981897974504865808) (lf 7748542345840383574084) (lf 35738222026797)) (node (lf 138003542139091) (lf 7084387492795500675124) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238745) (lf 122609640030244) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 29140078370853) (lf 878300895061114926) (lf 1044928579017981988) (lf 29140078370853)) (node (lf 1663171) (lf 864776895999770652) (lf 1663171) (lf 1663171)) (node (lf 123709890961569) (lf 927843783457488954) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105535) (lf 1004410481660166204) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 666607514057605128) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 1008919579315667022) (lf 6789203553321033809962) (lf 8929061901273753084066)) (node (lf 5302214727) (lf 112155823800360) (lf 5302214727) (lf 5302214727)) (node (lf 68727060930637) (lf 9150666037728258162766) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5838921751) (lf 3260781) (lf 846751503984590856) (lf 5838921751)) (node (lf 1515577) (lf 105557411594256) (lf 7969903268128231079992) (lf 1515577)) (node (lf 64327403610133) (lf 1008919572671741996) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320629) (lf 909801897895477256) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14832345237) (lf 107212853379100) (lf 9002839851673342902292) (lf 14832345237)) (node (lf 68723570810925) (lf 1080983764853276688) (lf 9003056050843736145988) (lf 68723570810925)) (node (lf 68725987057755) (lf 7896134304032744914996) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1004411579695415334) (lf 8255135803) (lf 8255135803))) (node (node (lf 1035927981061849222) (lf 1135002774548742190) (lf 1044936275599491108) (lf 1035927981061849222)) (node (lf 56630687948871) (lf 9150512887853136592924) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 7896134310629814681664) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 945863680263340100) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13624500363) (lf 3178821) (lf 882780298319003656) (lf 13624500363)) (node (lf 33538930286613) (lf 1008923975214694486) (lf 8560136020396645777450) (lf 33538930286613)) (node (lf 794703) (lf 138546787287080) (lf 794703) (lf 794703)) (node (lf 16175194343) (lf 1135039055815114836) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805747849) (lf 3449251) (lf 909801898767892488) (lf 10805747849)) (node (lf 16711622839) (lf 98961684070416) (lf 1098979471933669432) (lf 16711622839)) (node (lf 119311441649815) (lf 1080987063388209196) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1004400583371014164) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319055) (lf 112161125400616) (lf 7969939277134040809492) (lf 1319055)) (node (lf 9298023808194401697948) (lf 1134992876326158364) (lf 8117540285406610391122) (lf 9298023808194401697948)) (node (lf 68725718556701) (lf 9150566944242804670516) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 1004418177033715754) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 90068884532267570048622626) (lf 837769597188259894) (lf 972886377069330468) (lf 90068884532267570048622626)) (node (lf 7047159879) (lf 9298275991627431346204) (lf 7047159879) (lf 7047159879)) (node (lf 7852564549) (lf 9150593972437638709312) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 1004421477447696454) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p37749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bcc2f8940522ae0a6c021815d2862036aa0fc1c525de18148ed92f304ce0a3c145827922ae4aec94b80b12833010c0ae80daa82b071497786072596476c01d81b10c0a4bcc97885f10bba175c9d181c7042a5034a0a53e18bba175c10a940d27c249ba3abc7670fa91d4e3ab87b90ea5505e3f68796838b071420990c6a8231734a07d4251069502e3b2879687a3139c27084cf22ae4bb497280b307a10f760f993a2838b071497843d18bb617642679410838b0714a0b86290c160f741e8489b8ba6211e46c8907119d0f76326844328150f461ee81c5a82e4bcc2f885dd0bb6175ca0f91db036250d420292cb00824bc4016941922ae00dca1c83d1246618440e28831106e200440388cf11e250ac976889b076e19342e943d1a82e4bcca0f85dd0bb6476ca1a84052596010401694392832455c01b92f1036217c42eb85d507a2503c0ee926f0436193c10a81c9106220dc4008807108e23c4100942b00da4bb444dd2df08a6226aa1cc6a90d564b9405e929687a3476ca0c9157006e505c979941f286a06c42f881c7106e201c478840525964bc41e8942b08b24bb2a15c77709ca1b621e8c5db080a4b2c02083d09137226c21c5419a83e17742ed941725e6476ca1a84052596010401680a525e206c42f885d701624a5c3559419285620c4400884f04960c2ca1d926f042250e41119232a873505c979941f23b650d42ee85db080a4b2c020802d01624a5c05281b10d5617c49789419285620c440080b325ca50e426592ed119e0ee430885d30c9a4b7c22983d0a877476c0d8941725e6507c2ee85db286a10149658041005a02c494b86ab014a17c49789419285620c4400884f04920ad405992e5119e0ee42ea864f0ba618440ef9232a85b17742eb8215285950ae0d881c3043250ac95d5419a3b6507c2ee85d51f5e3ecc0f3923303ba08a4a0c5439877220c441b8801100e225c47884ad0db2507429887750eee4aec976816108b21682a1bc64d0cd550d62ee85db051e09e48ab9297007e02c40165433807a0222a18c3b3280a0f2c8ab84cf01664b92a17c1a3022d50b6107926ea85705740425429810a05240a98194a84f2204a12c8f711b9508e348823ca843055c04241c58366505c97985f10bba175c8ed92f103ce07140e38215282b086413c941524dd507e02b83fb25ad5076145941b8ef21b62a0cc5dd0bb600fc01680ff0159505e30484052595505610792bb063a4a5aa07c5dd0baa079ca0753f9888e0f7244dc89b09ca134c976853d25c9226e44d88f127f21b643bb92eca827201c47886d88d8f1c4407882d882ab05541eec07525bd0556a0983b30be2175403580270036055443f8881110a2004402880b1116233c46e8839080a4bbc30291db25e24bcc0d8940d0c9a19bc0e484230d8e11742e983eb07ba4b5aa09c03b23b505561d985f10baa01ac013801b02aa4bcc30292f125de476c32683f5281a4b5c1f5845d0846222c400883111b24e8c31a866a82ab0ecc2f883cb280a1384267915725da4b940aa842187e24b5a0aac0270bb2008c25e81370a6212ec1d985f10baa01ac00d80131f5e3ecc1f5850308ba02640ca842102aa222c06d880104ce20c48ed92f1036250340e45411a5ca14f425e540fa466088c0ee540ba5e2476ca06860725de17c42ea806b076e1a5ca05866b278e108aa06c21500e649baa05c0270036117422f83eb25ad502600d801300d1501e07f80f3032950162ff803909ce0f2a1ebc45907ad500e35e877104c5500626980a901994ffe300828f03914ff638880f10a154fee0cd81790b7620ac48b88c2a7f314c429e92e507721aa405484aca7ef03349fac8371037238c40d53f38e5a1ce43ea53f18e52216448b88f8a7df1d942a953ed80e602129f5c1bb20ed4fa62d785caa7cf1ccc9eec7450fa919c61df93dc8cdb186c164805d03bd173633885cd0cd94f9632684490cdd4f7632d807f086d0016002800327b94f8e03993e184460832056c0af015a0652238c68d08e14f7e2da868d08e946f610b91bc8f430eec1e8479f8f3e1edc3d053b1837a0a7c9d853dd8d5609229edc0e505ee044a9ecc5b508e14f5e9dc81949113230444453d5844608f29e9c6910c854f46483888aa79f0eec1eb53c387764f0a9e6c907108d4f2e073819491af201c44d48039006235a9e4c3bb07a94f1e445890711b14f16302860723f94f0e30483d6a78302c406d48919016224241ec90710794efe05980da902723ac40953bd81d603bc01653bb81da03a401653b981c6038401653b78eca04bc2a953b580c2077a6cbc5b1084e11c2620c863122e24221d0c38907411bd614b80b104c11bbe37a85d90ddd30ce61982ef05c20bb46204c339866365c1718c5a98670b941788c32a76706e41178208a76302c435a8260a75f068c072811aa75b04ac0978438a7531ef43dd83bd077e11d29d2c12d02564e929d1c1b103894e869d193a1275247bc13592a4a7474e8c140826904fa474a9d5c7bf0f6e04b419a53a984de0a148e253a787820efc1dd930b262e4c7499584450a6629229d0d3a327414e96058802d0bd6098a9d1d3a304ea0a2c8e153a3a3c609c494d53a1a3aa4a4c13c92c2a73f125c2408e08a73b122c247847716814e6e02c805d03294e5e0229396a733010c06d539788aa0f5a9cac1a1073d) (ReplayFast.packedGroup 6 0xefc9cb454f8b62153a1e7c3bb079d10ee1df843a886b0efc21a4433877e10ca37ac1bd0de911be2da846e88db16d423644738b6a11ca16bc39505ad0b6e1ca82da85bb0e5416e44b7878212da19cc39306710cce1c9833286630e4c19841df8372077a0edc1b903b507860dc81e0841f06ec10753b380ee4eca12ec1bd04b909860de826089730f0425c41d9837207621f6c3bd07d9143e2d9850e8a1b16cc286450b8b66142a16ac39505a90b661ca82d884cb06f4132425f837a097a131c1bd04c508460dd821087df0ef41f743eb877a0faa1f3c3bd07cd0fa61de83e8886f0efc21b4439877e10e225ec3c10979141e2d985068a1316cc28443af87220eba2e3c5af0b8d53963408d968aaf16c42ab45538b62154a2a8c5b10aa115562d88554a75b0efc9d645c58b5e17122e1c5af0b8517262d785c8a99f0ef4a6754c785fe531aa46c3c1291951c60dd9470a7fb16cc9fe480b837a202a363c3950d8d19b60dc866ca787011c9e154e380b24f5aa70d1d709ce478a0eec62503b920b64168178a9bf44cc89b925509ba493240ec8c1103a032aa6ec5e10dd9217e42f88ad919622b242ec8ff10b9536e3b88d7ea9b31b5c44288f2a4a344c492854d7844a01dc10654d5a8be23caa69c05929964f5aa68c6230c361d3a119c7d504660652a67c0610c4a0fbaa66c1bd0ece1d8413254cb8136025c01654c98bc600849eb54c7872a1c1c07282d8a987169c3f485baa48f491c26284df09b645ba9a3c3412985491e92384d3099e45c2923d17f09ce4d1a3cdc7650b221e6a25dc3c1097544ce923924909ce44ca923c4df09b644ba898d4c72262139c92354c789a6133c89754c586ae530e2b994a0a98304840a054bf89a64d22a5ec4e709a64d2aa5dc7e10b5652e425188af1162245c48688c31152514c0b484f2905321f441454a183425282a5cc1270ebe128c29c52078ece0cca8fbd20723e6447426691f687ab01041ea54b78b6616bc29754b58c361912a59c67f0cfa17baa58c39501ca0b52a57c5a70fc2514c39094ad918e23f647f88fca95708ac34e823aa95345e49aa84c72699529e8ca935b09a24e12a52c7b90f821e5a25dc6bf0975494689b925109a24932a51d169263a134498544bb817a12eaa50c5a70fd216ec96f83a0a93f0efc32d85eea93b010c9f643d7808a0f5a19ac3930669526e0bd8185022552660c181910225525ea449495834606140b25493816612f2a48c7bb0f39523e02a81dea91b16c42d984b6a917188c30f87d4849306dc12454898346044aa43c3c1016612eaa42c7670669481e903912109924492903c4e309a2481a445c7ed1115520e3f883aea9030f0425d547f81ca0b6aa3ec3bd0c320faaa3dd33d08be4d12a3cc1b90c36076aa3bc39103520dd41d754758126088219bc393066d51ce1c98767066d51c632d807f041d51be3eb86cb0f051a1e34586870bdd172e3fc85caa8db1f043db8754a8d71f643c1546981ce142aa33c17b030a0452101c1b500da080aa32c5fb079522164608884a8c705ec0c2811aa8c302a401b828f09a64ffc9fad3f50195517e460881ca8bb1a7c34e87d4a8b71e54377481f90e2207aa2cc5df0bc21dcaa2bc5d70bb21dca979c62525e551560618140a8a714842dd545187221ff40d683aea89f1ff42e4544d8fe21e72a25c7dd073d20062fc8033100151262fc87790cdd511e4278818a88b4f843f587d4a8870ef42da85b307dd50d63fe9434a8831cd43a387d4a87f137c065543d846a01e404f8436a87701b4100484f920e213aa1cd4390cc2198c719543999aa197c68154358b5e06b42e55431a86207bc0f491a4a86348bc0f291d6823b047430085fd26c104768fd85f923f9046608c817d023912fe05e84be857f0e3415f529787124a5a0eec1b900c208ac0ee542d85864bcaa0fc075086950764398849922e2122a0ac8c510472434411540d83524fe6073811aa4df1bf493753e18ec61d842f7408f8ca61a3a045c08b0026023a9ebc1b903b94ed603a8436a5e706e49da52f18eca16443ce52ed824614ea238c5b5013e11c2972c07508714b7e43c88c99196232294bc1a1074549be1c681cd0cee08840b982c0a2af010c056802c9f6703940d482fb02353ebe3af8127063123761c9876f111719f43ea48478b620e4c3b887d487a7011c1e9480b8d7e02f413048078d5e17bc38186f0900b174c423866e838b17dc0e341558be20714977860723b64b2c0d8803b02aa2014a0f81c8900b17c40e292ef23b64bc430292f30c0e4b2c01d815510024aeca0a85dd0bb6175c7d78fb3042a50349f0942d24de48cc106832303ca0894863803d28424f5a400c1b107a30a2c10c81c882ab0714977860725964bc422681c525de181497988391016221440292bb22ae4a5c355941f10622004445884f0c0e4b2c97883b323b600ec0d885f10bba176c2ec85d7079650c40aa84cf07a24b9496f84bd0c9a14c4212800b00da092c937830b041d201641c880b110a20dc40388f1106a201446e81c525de181c96583b323b600ec30292f325e217c43bc821925da0f2c33783d10c9a4b7a976c1c525de1814979860725964bc48ed85f10bb6175c21e844727f2114496f92ed07a210e4a0e853d0d524b928abc1c525de181c96592f1089a07149778607259618141d991db0076)) (q (ReplayFast.packedGroup 6 0x54825d2c11f161253e42c99530823f36340458b09195e12646c2811f1b12232e3fc951c823f32bc5d28c2f1a9a06646ac8879104e21c42448d6729e20d6c0cc88cb028655ac091811f29b63502657c4991b0a2e946178d4d0332356443a88f110f2209c43887dd06b635c4a7c4c2f83522e9458495011b1a126c6c487fb032e08dc657808b1a2230bc1b180931af236142e4858700ce15646bf89190246534aa80c4991b0a06b424d8d890ff61264a808d84ab27039408b55918bae179c378558f83460592ac6c7ed0f39562e3ce879f0f861d8435095898c0a1bc2ac3d47108b556162ac87ef2a39560e2c985c8ab0322c4462557f834e1654ab2557d85f65142abdc3a10286209c43c45978fde165aabcc0e70a1d55660909558aacf04a4095802caab30d3cab3411f823e048caac55778d66521aabac195059a08d2a39c12d28e555ce3dc87c10f3955c635c87d4aadf19ec10f556d912220aaab5c1210682050a6acc35b1ab150561a79414aad30484ab3c75d063555963fc85c8aac718249e453cb8b664f2aab0c7dd2abf0e843c2955d91e221d2a9cc0d52a71556e0fe831aaab315546bf55578a524fe2aaac12f2a41554e02287a0aaa320ec443554f831a044a20cc75f083214eaaa6d3bb05b5552e3b88556aa931bfc06f84f4a82b04842bc819b2829551e4118142aa8b039416c55438086021aaa0c8af104154fe3c2953d9052244aa9dc1270a7554e6068802c9197105c21388cb1afd54de0bf818d022954d630d953380aa4f5a40bcb09102e54c624c8d84aa5f109c2a8552d8d061a82a95c61b27ad547ea7f83a09ab31f741d04817aa2e1fe440b951f2a56356240bd5170ff2205a6b8c5590b0e35fc6b881230eb614e40a084d30f0552eea5d80a2aa57123c5845529825e1552a93c62507d95496091856d2a471d6c29d5521884e1552a8fc5932a3b06ac2e4550b884e542aa8dc42708e154660d385950b91545e6c4849b16115456213951382721dc42aa55118fce0e82a87c58b0b9154360fe821ea9ff205443c45978b2e53faa85c47104795056a0a8142aa130464a83c0e5061154163028644aa0701d40465501961217242c994f891db21ec47654ff834e172240bc8170346058c2e454fd81ee0652a7dc05300d153e62478d58902f36345d294f1102e0e12a7bc1230eb653d62518538902f205ca79cd851af312645844817835230bc6c68b0900ce4fa42948d791ae22e9458485c90936123c6c48d59046e161c6888d7f0126048c3ad84a30a72246440b88b8a9e315fc6b854ef8cf60882a76c61b291d53ae30394e98c321912a69c1432977204c41254b991ae220aa57c75b0a7152a646388ab09e551fe0c6811aa8eb23c4462546583564fa2a30c1a727d1014e02880530329003e007882a82f305e446a54538d0211caa27c8e30ba5512e34086a091971d6c465543f8fb615e42dd543d817a1afc131543b8022007406d4233872e08caa14c04328514fee2d393faa8571beca5d54218a4252ba9ffc39528fd4f8e1df943ca4df0bac93753a58372534a9cad24729514bb6018943e923f1f84a29491d8bf250aa48dc1bd274924660cb80a2922f16a4a5c488b8ec6222a486c38f28e9242e2d7944e920f0e24a2548ff8362518247bc3b328c923ae328943a919716a497648c1806e4ffa0e2c1b1038922de01e9420874706ec9f1438d87120e8a10fc38f043d07fe0da81fe840306d410042c1871a0b020e9c1b303a507460d981d084430e3c110421d871e0872211c3b708450af61c682bc862f0e2c18b41c78362071a0e1c1b1038507260d881c8849706dc125487d87124e521cfc389073d0e761c4839c87370e241cd43cb87660f2a255c3b909550f861da83e0894f0ee425344af877212ba254c3b9095114ee2d4853a90f721f443d486d90fa21b2430c87d10c1213643e884c908b21f4422481790fa205a0bcc8cb02f1229646588a4904f232c4134871919622da40ac8cb102920ee438883a90a721c4429400f9182003a45fc8c1117d22564608894913b230444e48e991d623a2425c8eb1095210e4758842914723fc451485791fe215a455c8ff115523c6486890a9163243445848a1921a2282432c90d10c9234648b88d09013245c40448af922e22ba431c91710c5216648b885891c7238c47848bd91c622f2437c8e310dd22ee47b88ba911b23dc44648cf920e233a3ffc9070ffd225e48388968f6b247c3da491592321ed246ac91d0f69234e48d87b491a324543da45d391a2174a467c8cf0ba520be46a85d29057234c2e94179905e05e2404c82b02f1003e404800e8fff1ffc00743d1836217e41e8431987160c6218dc38b063514e62d4853889e716ac27944f58b5613d29cfc48d273d10961db8424883f0edc20f44ad877212b22ddc5a70b75535e0dd94d6a9870684a6152078726481a1eac3bb07a94fbe2d893ee8b9716bc2e554838722520aa48c7c32921523e0dc948e87af0eec1eb54698b6651a2a4fc1bb293d52161c99484a9270f04a495477860251daa16c62528594a5e3f4929684071944101541f877e507a25fc6bf097d4b961df92e4a80b0ecca025403837a500a7d7c38b1f5d4ed61df93b487a70eec1e954e78c0e4f229dbc591276d08d61cb823488eb16d423a420983760822106c1bb0419082e0dd820aa72f) (q (ReplayFast.packedGroup 6 0x99c1c881c9107220dc43786691eea181433c88ff1b3257041b28f5706f22e0aae0cf290572099c01b81c9106a5094ae08f57027e3d9c1eb8f731eb257bc226866eab831e547b98f672bde15f433748ffa8be23fa33cc7751b3219e2755c3d71ecd366615d86691eea32747ac8605196701149e44c9d8c0a13742688f651ec61cfc625c6b30dd519e61c88cc68cd33ca415c8267057600dc0e4883928be1c5c3348f6709ca19e2334cf290572099c15d8037039220e44428669280a3d644cfc60707ad23fe33c87178152029c7b183871ea51b4e01b80ca8cd33ca415c8267057600dc0e4883928be10f43348f53014e19e427383131eb119e679480370572099c06546699e520aec1c388ff1ec50e1e1c98395062b02f435f82648627181c1e742bb9df6010c77d8f732bde0ae4334829b1ea60a9c7ba86ab1e5218041508f550676099c75587c707261efc1c38395072e0e440ae95f507023d443ba8797042a156464e899f197a32cc5c1831506260aec0a288210cf21b4c47a883b29ce072401d8f588cf318040d8871705d623440e186792b8119a66258f5307260e5405882650bb21a8c2f08f2905720a7c7ba8601052e3d5cafb82671ee657bc3bc8d99106e20d447194250da619a438a86910c8136667b98f291eea18047ab95f70572099c40081c31b323b2aaf7c64f2bde3d42625cf57189657de79482191ee5213642687b498970e4c1c88cbd189657d61c983972b8936667ab8f551eea1f1c3df83950f9a0e447b987990ef236641758e03020e1d42af9c6b504bd57be1c983970c961934108807f1ec157a60af9398a90f13dca4355e589ee578630c83ec9a171ab405584aa8573342c7a995e1057134c60e486d711c620da685cf2907260e4415c827704e23bec7ab815d06f50ae61ca83970572342c1c98d31194207f47a895c580e60822625c30d1ea1217e28881148573571479482b910be3d94af481051df657bc62585f70c025792af7c4dd09be3d647ba95ed8c120f52625c2b92bd2041477d95ed1e5200dcae287151896032ca2f88f32bde3d4caf98f750d561b5aaf9c2b92b8a1f443df839707221d04af8c6a1047557be1c9839504be1a8c35a86d71ee957b61c98395014a029c12e8f52abd3217c7b284111d95578e30394a9808e4f2242fc2b905be3ca4ae28c4b0a221d2c088852b1eda3b2c0f9840118521bfc06f95c310be13d215cd5c5031e1efc0c087cd2bc61d3c15c8f590c0e4f24af3804702250ae61c88c4b1eaa57143df87cd2bc61d44af4852d0a5614447ba8f2907260e5427384cf09c23beca9081071ea63b2c15c82bb03de308461494a9185557a661382e71a91579e30383d4abc73d5479495c518961efc0c083912bc60b9c0f88f6d0e7e3d949f48d4b0a3e3522af1d5e318961efc0c095e72bd24fa461555eb8d66524aaf4cf651896147c61355e7ab8a1cfc0838f6d08263b2aaf1cc4b07223d5479495c5031e060477d8113022e144439f852b0a5a3db40f88c211852309c61586ff01be578caf395631eb1579e27184d1295352a4a6155e3808210147ac55c598960e541c8811f06123d5417482eb1841312eaf195e11ea60e4c1ca83911e5209ac13b827904e23d5477d8f751eae0c243a181051d96579c6248f6507261efc0c095c50f2a171c7b385b9189557161c987bf0722313c1bf81612b8a3d9c2b88c4aabc30e4c1ca95e0abcf07cc13c95e59eda1d047ba55e387260e541238f532bc3097ca9086b51df63dd41478f28abbf01540ec55dd86aa241aaedc38b0eba2342aecd551274555c635e95708f0b1d743c255d7832e050aaeac609079d574e37d851d0e4157460c28556ab9f039c08a55cd82721dc42a954f98fb653e2ae5c7f50ea157260d595838fde560aa7fd4ff0719571e090875d0631242e0d6890aab8b069c2e355c38dfe037c160556986c607f4ab455c1907620baadfc6c3056156f62bc8c7e9af30d3c6bc55bbab6200b2adbd3bb005a093c16c515780e606ec8ab5439ab6e50e467f55b98ada159c73d55b7a8723a843328e2eab6b03c428755b38df61c92ad8c0bb016e0652ad7c6630cbe3422ad6c3010225557e3ee875b0ad2557aad5c393025a0652ad4c12d066d2d165a284830936397a5a2cb6b09022d12ad3c12f085a15525d2c20d0d0a2e92ad2d5a51d3e2dac2438e5eab4b569424e84891cb556965b384851689568e346809f08e550764328874843f507410f547386e251caad0d59f16ce120c72d559f893211fc5a2559d825a521258cc2e11631566e35a86f08c93048c2b394548c8f191c2ea8648ab3300f4042556baad604cc12e556b901655ac12f55978cb2083aacac75b0f09562e4358140a807098ca0186bf0aa555ae35e8552aa7f1f04a0182d8aa630b543858262aa4302c412e551781e21432a80c0e70a1953e62dd94750f0553ce1e083bf0aa153c60968164a9b7109c6c654d3826606526c6c7b70f7636262aa8d85830e4f626bfd53d028521ae413886a9af304843ae953f028535c602180848a770c6c29d887110d535060c38554961318149e4411f9612545c08f8d412a62359e0d395649a832c246a094f89a9b00fc029802c9a83047c2ca94f29a234c948b284e7260532be02087a0974b196c9ec48178c420fb208fc11f174a2c2440b849b1b121fb4ac54c2f8eca) (ReplayFast.packedGroup 6 0x19341db85b30b6a4f44211845f200e533c02b8f71288606cc30688ceaccb412c2038fec883b598c440901d0b5e16d420e96671c7d598e8258fed2cca3c7cb2f902f098659fc81f504bacc6412cb44c7c50f7a16bc2d884590b361674b41c1630f31599e24b8e40a0b316d42d88e3d0b5e39bc3e787bd0d42599a825d683205e598c82c9055110240743e287bd0b62412c3cb84cb0a661ddc73a5683acbe3c7c440901d0b6616c425c948d003a17842ec9443200e117cb31905920aa1f143de85b507ae412c3cb84e50eee3912b31d6630c125a0c81f83d52d0a5264b43c743296d5a1630494a8ad07182472581910306144427890072d0252a408a56818b6616d4b2b5413a826220ab38d67107e6401ab33c4851ce13ee6054828701953e1e2f082609e930f2caa89620910316cc2d88881205e16d47a4843b004612e27a4c881205e179ca464881acf63e1c72585b10b6a507c03a9055087a115c22a843b0c9e412c7f685df0bae179c2fd84c92cce5a0478f80a900720f2c4438881103e509406582671e920a0c10a828f1f7219bc82c87430eea1bb2b40ce4b0b6a16c4a0f845500ea10ec2ef96671fda59fe08384071ddd599e2d985b5207e0f9cb33567d8b5e16c45f58e750ac239eab3dc5b10b6a59e603f865b087559de35a8262aceb1e542cf567380360212b38c5b30b6a102c1f480571ddd59be2d885b5086a10cc00985d7279d59b62d985b1097d59ae18e837aabb300ecaec83caa9ab535436c56698d6a1bcab33c4f1200d55be04a956e9c97392c3e787bd0d41599627384d120b2598eb2e902e9c9716bc2d985b51c9639242408e8a9c97125c2d985b508fe392ab30d55d0f05597e2d985b12cb55976359948cacb702cc25c44bf878212fab2cc28f038d595e02b83e8acab2fac5f1c55f17c5594e3b88139066d3dd62fd8f74aa4f0184a9356518b4e15c4364891f295a1c92b27c36f290959363f987548eaf1fb43ab5447814e1aac13d80cb288e092ab25c30b041d592630d962aac8f219418c5079a0f209e413d905ea0f3418c1479078ac8b179c10740c7a8be031a44ec89d10a1590e3f9874d2c831f24350563f863a083ab1ec5331c2558ee2ef93d6ac73196c21c563784464f5ab1ac7f30fa958ce08780fd032958c62cd812f0b4558be09785569c6f193434b8e36ac5b071431b86d6ac570b0c0ef56298ece1e62affd5ff113d589e0738508ac4b1f043dc96238dd21e62adac7112b69588601d81c8ab370a7cacd53f580864fd406d561f8a7a524ab0ec7e32c370e7cb088724ac330a8c3a1945aaaf70664abd56178c221a5c31c561586863292b09c7430ddd584643d8904870f115c1c3482f8496214c417560f8fc61c94b06c90510f60e32b05c7e3071958261ad8cc4ac0f221c40f80c6ac0b175c2f386eaac0713dc1f65601910e57fe40f80caabfb1b5ca6a80ccabf700540118088abe3193c33555ef80360222ae0c5e10bb21912a0dc01527eb008c0434f758796509c3354f7389a61aa4a0d4f6d838621bea07866a827f1f443df813f10dd3d9e00893c89ecb1acca404f638152032a7b0c77d1ea93d760ae808c9eb31cfc31f4f5787260e541cb82b984160ae41044f51816209926d4c2e71b513ca629e84b69df71c6c08f4ecb8bce1bb2755c393072e196c03f82109c6f110c33542bb8c9e233a09fc2bb027d0d96312806103c10aee1ca839728f10ae62ef801b03c104fe15d8f67027e113c7b9413f827e3bec1b28f590572011c9e7813f1df60d947ac82b927860aec3e387d10f7e181c7b686a11ee61e5c34b8eab1c6d0ae6794843d1ee617f4af78eab05724f4446c8f510cdd0ae61b28f591e520ae47b995ef03120aec3e384550aaa3d840198ecb000210f47b3813f1df610942998f63292617641ea42b99ee60d947ac82bb1ece3ca415c826708aa3d847558f551ea357d410a8f509eab17f40e4940f27c93aae15d8f67027e3bec15c87770efa3aaa7a9c01b010d19a61cb839104710aee09f8efb0cd20aec7ac4eab9eae0a9c7ba46698cd204fc77d8717808e1e82334c36508b23d621b2c13f1df60aee20184071eca041c765413fa7ea04fc7ba84e71eb20aec7b995ef0bae13947b3866906ca267c7b68835284a134c7b18f290c021a5c335843d08863d841c3c53d25c90aee9fa813f1eea139c7ac84e51d5504fe9fa87171e5200dc06082b904ce063c0c082bb1ece138c7ac860907aa3d5441c945f018a04fc7ab82a302250aee9fa87171e5200dc15d82b904ce19a41b288311072213ca2f80c52be23d741c382a305321d0c7ab8f5306820d6c12585cf0d4657043754f5dabe24fd42ea86050c123db47ac84d11ec6103476583f51eba57e627b8c9d80ae0fb21c3d5f106ca20c49e893f501820ae41c983971b323d642688f630d660e1c1548795193a3db41fa8f5d09ee12dca4085310a7a008c00e8f6107da177c1088f51078a57de0368651084957c69fa8f6509ba36647ac53f58e2e3ca401b82b904ce4fd41b2c6691e5200dc15c826706ca0722334c6691e513d567658f29006e0d9479482b904ce07240e395f703de3d5c1518f549b3318241eb48ff869e32f215dc2bb0fa21efc437c397072257c233cc18f0302044a15dcf29057619a6afa8f51042a3dca15dcf2905760d962fe8f7285773ca415d80370572)))) (q (q (ReplayFast.packedGroup 6 0x48c6bf9594af3b1d2c3235079a0f241cc13b90ba828f0c741574145828a059c0a3579b806e4e8ab11c7c30f76588abccc28f09ce3d22bcbcd65160e121c6c15795961e0b9457c579398b20ba461f579195a62b2cbc7c48515a15e3602e81deaf17475c203907aaf130c1c323578788b21e828e4d203223e09ec8e4576180e25d82bc2c16308b55e0eb73836927d95e0670b86611c355dfe2c68796aefb5df4208840320fd5df6842840723e95dee71a851b1c415de609c8338aeef01849eb575d80ba5d72bbad07921195dce1cf9771ac221ca2bb7c1630109594637e9650aedb04e40978382aed7017c27f83ecaed30c7c13157678fae1b2c3925673802259cabb2c31d2dcd5d8e377860aaec30534042575fa84e23dabaec2c903bd5d6e14e82d8aeb314a4a805757a11a0fdc9015755806241faba9c0b104c15d469e688c0ae9f058c045533b8802103499d52dfa9864b7c3f4574d994e33bc3658cecae97008c04257498dfa1ca23ffc0a90ffd5d1e02b947cae8b04b419a4eef88ae4ed2662ceef0e5132f665e8355067a331265eccbd0692333aba1c07301114fd60af93f4ae831b3c3668d08ae7f015c1f5573d8d56029c125573b814e5b6ab9cc01b04195cde03d820cad7f04a405f4f6d8bfa3db2368c5f90da13dce1468f72aca31f5cb28542b8a3650aa9f1c39727c53d263018f48ab8f00dcb5f475787261d5a71bc5f31c6d56e62b095b8ab5b06a4ad64419824e1062a7bc56729ed247e2d3891e87bb00cc1ee501d8afa4072ad3c34f2b8d543e0d3950eaaaf163cad34d5983323562617c58d185d55560d5955691d7163caaa48c1836a23aa43ec1b111811fa63f4887ca8ef1fc4a3b53b78b624eda7b8c4231ee15cd61fd840523e15cce0de81bb2e630df41c2812d06715cbe8d8911509ce4692b96c04508aa540a440c4d311015cae29e8438ae5302b406d55178e22545ab93c6050e7e52d2b92c6150c2e1f52b91c6b505321bc2b1bc61b2c6d59462909650ae431bf415f571f8b16359ab8ec12f0aa55c6e0d385c4967f2cfc24c84831ca12cfe5ae847f167d5c66141828721195c5e3e487c30d8252cab8ac5e30bb618fa5b2c76916c95c4e02f83e8ae1f5c3c20383fd26695c3e87a83f121d12d9609784b10b1e154a5a0d70f1682120c24d8e5896835c3c5a0848116c95c46329843aae1f126424b847f16855c3630e83eaae17016c0ca4b37a73a5c2c59b84831c115c2e24c847f165d5c26b848499092e122c59c5709ae122d942468b36ae13126c2478e2eae0f120c6f057058906368ab80d701228a09c48915701851209cc8e550f9ae025c1487c83fb21d95c16b829701880e5c02b82d0f921c54dd61f8840526e95c0eb81827904ee45f2b81d141051e4aaab80c41307fa4ce287cc40507e243e2b7fd48b2736077ab7ed57104c522ee45d8898adf7169c2d58e8cadf334bc0498b66adef091c14956f58d0a17bab79c587084e536cb78c5c902f605fc2aa96ef8f864f62b76c1ad0ffa171ab75c6b50dd55ba603e854508713d2601d8f48adcf01cc10756e58fd61d32a69c5b129a55b8e0d283aeadc34ee408956c9898e137c26e96c91fe95b7e0cd8140910300dc1478880adbb408cb3d8f88adb71aac12456d9851e09ec79656d789e2342ab6ac7c503160cd4b618338ada70a6413056d184ee3d0ab67c0a9014e3e62b66c56116955b2e17d8116ad9359747f056c78d6a1bb29fbc03727ee071ab62c28318015b0e0ae949cad835a1481f5655acaa2f92b5fc283038d5af6b5e8f2d05123e3ab5ec27704e63cc2b5dc3a51ebd5ae67208e77090e2d3ab5bc0732d6b088c10456b3863a0e0ab58c5b30b62523425c85d9002a4f22b44cd992d11108e1fd8422ad5b597479f4f2b89ca13648234ecd8b6616d4795442388463b327bdcf6707d13d7e161830890bf060c0c8885e88475a047af84230bbe0e8c7bd8f392d5a1f3c3de862920161a8410a85af0b6a5abe67f847f19c15ab6b4086972015031641c945f01895aae0ae8d70ad53134c36b564b909e06dc467824b0c96592a211c4231ebe5a9e02a96a5807a01a2b51c2c304c20074b1556a1820a40fab4fd4250ccd3b362098eccad3b16cc2da83e69d9b16cc2da8edd299e3b32b4dc1e703e63b32b4cc07304195a5e0828ec8ad2b5a54135827d1f1d5a567d382711f155a4e71e85711cad58f626484452c795a46161825ead1f16c42da807508755a362d885b508aa507ab45c3ff07ea3f9215dc1b50be60aeab3fd0210a6640cab3ac56d2ce315e473746d18eee1b42b33c4a31c7d5996055824a83a35a0479c404b8c22012c0f681d087bb17dc1ee56638bee4e8ab10c0d70b3d53560b085af0b6259d2a21c1091e5d3cae79594cf1e7141660d087e9071a4b7ca615055874a090a825c3fb083940fe20e83fb1e1a5a042098ec49eef16cc2da8f77299e403a817c0b104c540762d785b10ace15cc71350078d6a02c414f82629fdb180cb104f1f8e423bbe47e88d29c97115ca0f48818d525354a0044a58b6616c425c948d003a1784a21442380ae510a20ed04b1fda1f3c3de85b30b621a84b319059083a108c81784b9291a00742f0944307e2401a211d05520963fb4440901d088e392c25296651dde108c43f88f7007259c478f8107207d108e82a904b1fda17ec440901d088e) (q (ReplayFast.packedGroup 6 0x62ce0f781e9235d61de882909903ce421292dd87724b6485c0f29110b0ef61dc84581e7213d61de0f998b291db23b4c3b4cc198ae30f41748c9297bb33045ee58bb89c20f2ac5cc4c709b24e128c0c4df09ae13148c051c189be41a28dcd1c1236e133c8dc509ba136421c0f3910ab16f07bc0f2923ab16b07a48d858a9a42207b48d55205a4a20794c5451a7a40a07b48d358b3a35e07b490b5155a2a2457c2679154a43b0acc16182b0a35b1e646cc879ca0eb46b484e908920ea07ac83d509da43a07c40f1909ca43b487486551adb16607d40f481ef235962ce91b91a103da477a91bc1f303ca48da87fc43f089a43fa975c61f27ad48760f39090a207440c27384d125d5440e96984d32591003e02781b300da003a873d239042a4872836d0e720d241b42679072a1cf439c27384d12205439e87884d321cd482626892088db31aac36c58b1a3f246940f6907eb15f42b40f3908eb15b1aa436c58abb156437483e81e7212562aec5591eb03da468ac55c1e503e64902c54d25103da4864a5e9126a3e747cc88e84d323f9629e3728644b14b0bccbb95233a18e476c0f29232b14755e429756238f861eec3cc96230dc252cac50d55321f1627e1a09884af275e4c64b589db13a122c24b8a4eb13b292c2468a96b05360a4c4dc51d0a4a320ac4cc34130b1625e8ba840720e1488e91181ed03e64672911d1bf03ca488ac3cd879214e10148565879882661e2943d28721ba101486852878826101c98351fba3f64a1c1099308b0c34ee408d532384264c8a35fc6bf30c1625601b9068b12717f40e358918bf60472c47d0a3042a41eac46d26b042a475ac45c341144162263e187bb0f32588c37096f4b10f15847095885824255eac41c52f28c56206089811901ce14ba434c40507f64b12425c869109655bab23c7e32c8e0e32c3fd5b1097161f68c084cf22e51f9e3f3838cb0f738bc1e28e76b0f3101c94258778fce1a6aa88c7e70d3623b4a884cc186ae0d046604dd38c621a6a5dccdd306860d6c5dc4dd39ba60d045fe58758eb6048c2b68538b0e714a49f44b2d955e2cb2436c01d0275216e42d972090c30e2c37e82e5048e1ed4430886d30e35c84c37c16d063161b636485210ae253e2c35c47f15f9591eb08872696372cb41b08af8955f2abc558834f1635216eb23885ab0d3091c6e55867807a021a557c34306b62abac32c529022d5f86bf09766a527453c949827723a9618e478877eb0c302f425e5795a19e0fdc9694b1996325e545954b1996320bbc1748af696332c6408f585fb05e143ac2ec0d72911616e06b82b2b0430934c108334b0b31bf41749772b0af1b2c3668b52b0ab61541aa835b1559615655d83531615614e0bd85c8962b1bec58a585188fe2d1ab83d7071651613e84283fd23fd613600b8025010d59963559664b07760ec23f848b147d5f763e187c92fb9612e0cc9772a5af4b5c97783f5259561263f1839e9b732f0c6dc834f1c01611e30e83eeb08b1ad413057738fc65dca87ad84508260fec87a5845a20a0ff49b558438c0a6002c20c61d07cd60fe533847714a560f65168477145560ee526847714bd60e63298436a6df4dbc1fb9356b06f01c40378194b06b011404258338022004c050583195a211fc565582f80b60faac16c655041960ae2bb8c5eb053324c28c8c86b04f01ec0ca58258ae64b7ac11c24d2c9e60860c282d89ea700447a9581f8782573454a5651833e5942c0ec65504155d163e187bb0f3109561b682552e89606e30a8642b03312645705817803e0faac0ad07907fa4722c09c0b12bd15fc617b97f0af630bbcbd8581183320d6c48396112ff91a3e2f085e70d1d10662d684190ebe600ac07c17d0a1503b616c82d701da4f5ab9bc3332e6e0cd2a9ec57f2a795156090834728a96036096836d049a0cd2c05c1b9037a0b5ac04c6552d31601e4848782b00b16aca7b875b300722c448a558b8afe569c1a781212b15600630a863eadeb1a24b7a57ff97220d6c68357fd8fae1b2439257fb8032009c04657f98dba1e5a5c1c36117055fde285850701de0faabfac3c1077a141a4d8c9af136217babf9c2e92e915fc61289544afdf0a349074cf784f6472a3d1c7a31a02146467b47a38a4a1474679472ba4020fdc8fc47278e561e8c39357ed86861d74bf5c6c90f055fa60508194afcf066c55857e58d9e030c27557e38d9a1b2c63f4ae188fe2b82bf0c7a928dd5ef628697bd0a0d5f7e03b820c9ab738e43668d5aafbb155c0c2850eaa7b1e0ca9e8140afb71b3c08f57d99aa211dc6ae57d78d961b2461357d586b62e3a9bad37526be0fec99e57d38b2254a23c3c35d0fae1b2c3328581028a54f43c357d18046007405057cf849a1b1abe6c0f105b95f2e0d69582af93037c27957c785fa1d3abbac7e1192d41e683c9774af8b015c23757c387e247e2be0c36b06ea098abdfc57906b64b7abdec0eb09795eee1229720af7315542a7813329015c0ea499468a3935c0c8e4544fa89e1b62bdbc5890aa95ed6206840123e15ece01d83ca8fff1ffc41857b186a64b7ab70c5dd0bb65b82bd7c139026212f2bd6c0f105b55eae24b8ae6af5300ec0e34d65960e120c6b25373a2224d741fb9372af4f0dc43ce53f1a7e2570abd2c49b09022b82bb4c0b92ed15e8e0cc835b120d5e864588874af3f) (ReplayFast.packedGroup 6 0x3f247f78ff31fc6137c2d485a71072416c45f993d1fcd52e62ee85db10fa085401e8f7900e600b282dcfc91fde175c41893d1206a0e1c7ed4ff38bb21754c9f4fc98bba176c2ec85f10b4a101c20183f11fe652e4a698ee51ffa3aec7a0974700ae00ec82d90251f920f2ca0284e11e2a524c81c803f016615040168099280d3f2602b887f110e4f4441d903507a240547e484671d7617742ed85a5007a01d445b95baa9a717642ea94d31d8e3b6c01d905b1dc264fe27b83ed2b8f0074a40505b8b5216ac82d54d38b5216aca698f370076571c7fc905b899e1aa482d88f6ab8f00ec2eb85a90b4e571c47b887f11064f4445e90351fee0e1c800993d8eee160aae3c4e7020e3c2aa69c5d52e8e327427b95c71e7a534c273993ca9a700ec2ea8c9d09ee015cbb588f710fe4f4481a901108ce534ac9ec1071e21534e75c85dd0bb616a42d3803d00ea00b4294810d29a639baae3c5f10b5216ac26786a9094e235c44183cb280a00ec0838ef6a97317c42ea85a90b5640247a58ef12082327401d84f72062133c35483cb20b752e42534ff38bba176c2eb85d5087a112c226843f209a3b048048ef12082407c7778467007a015cbb592e500ea00b408694d29de73bccc9f905b1fe5415e21e9552a08b01bc03a93d8a06b16b42d4864d083d403602080689e4b07c4ae34ef3b27a3c94c9f8ff30072101c202840307e23bcc82b9045201a186464e84f7206a134425488d711060f2c2f8852b0c8964fec9f8ef30826641482b593f80824f24303905707f6636c80644a98b5216ac05484a8b27b64fc7f98047327a41149e48607081e415ac9ec107327965162948e46b2871fe42e159418ff2512ac9fd93f327b64f4779505b889a416ac9fc403020e4112c61c15f318564f6209840720ae578c7f9593b8a8212f425c87092a0110963268424b27314acc855937893a12246b159358dba1b8cb7a5933872a1c1c3ea563980fe58e2c96c061325964c60d585c4b25f18f431d85eeb2571c143a759278ff21a042e4817f08e55ed600b802501114e6e9cd81e0a50b649c1478279227d4a0e94192850802429a395d92b2f6a1caac96c62507d564ae844907f07ea4202c94c70d0a19565e1929596b24f447413d91c6abaf177c2eb8644aab355c412f4539894214e2435c1212ab221acaeb4d318c0234c2c92d92514f62a9c36689fcb24b5f6c53c86cb13e15f6e36497da8d6f1aec35b87d49c33386c6a886cb1c31310630d81de8637310418d59238fae1d74aac8c410f05648635886af0fa9516e151874128b5647e0cb83630285647644e84aab2371d9c19c5919a5ca1dbc32d8336b22f3a3c1a18dcaa9df0254a7759158b6616c42da8d5f1ac2128c6ae59138e061c042f7479b8fd61b943cd43038fee0c0c47255cb81ca06ac38394c705fe045c80395cab2230bfc9ff5863831a11ca473c23f013e1a34c7b847091cb0dccb7147ab8fd61e5a34dc7df0ffa239434d87af0f561c842e488fb0ab2618a472c8e711ca23f447887270e420b7c3d4945106761e02b72c6dd2dc9643e281990d80be0fb2c85c7050a1964261ad957ab20f0db4ad45905808a539ac81c3e73082640631087d4b1fb5c9431f57e3afc663f2bcad79525b9171e3fa852d0b8d63fe06a80d1072e532c0ca812b2a7163f608f8c7d0d9e326ac7dc1b9046963e600b801f00d135966b2849b09022bf2c7bd471046963d62ca971ab1e717549e458f180b60fa2c77c19d074163b62b284a3270921362d6838f0cf62134110535781ca044a062c037018a071a9a5d357099a4d2aa8fc19d2a3e028ac75c3bf0776116ac74d61508d9639e35984b6a41348249af58178bca605ac72c06900a2015c23958e3837e18cc17891df242e46fc1d298e1842e47aac6fd57f0b2a242c12158dd87ce58561f6805b27b1328e65196151961636e02b8068aee35dc41c6579f832e0d8cbcf586f86e60c04b71485b82d2059c42d42bf90ee21cc42e886330de0afac6cc7c30f6e1a82c6bc6290d41635631e863b27c1108e211841cb1a706ac29680cf8fea4fa2064c0cf00060322c67c30706021bc2bf8c6151eb12dc61a18b709b730ef4c674c4596e631741a78c4497732ee46dc486990d24b3c1f892d8910318044404f738bf23dcaa15c55b28555ede3b297b6afa71c2cbf842558ed60952bd6c7652fa55dde38897acab3b1894bbb55578eda555aabac3712b3920be0db882e903b02a440e4d9f872e55d26c8c7c30f761854c538798986b30d46cf8d911bb5367e17382f31b3d36461758d90b14f1ba4c5358d190d2100c96758cf8c3a17bac66c7e10b75632e22192c6a35707ac0f891aab19348ec0f391e2a46b48d497a81e723b9631e01e98c2b18b32d40e68c9eb187115ca814a8395062a442518a76b183490c8f681e726595c3602b970cb17f4e5492384dd0986461a91ed321247a079c8f3539f87e210149884e59a73e122c23b8e58a7131874232973e8aef0154975456b8ad615dc7375209a71213448cc5121a24248248955121899e139c89058bda65e49140f391ee98730ba461c58a985ce0bcc6db509ba13662a40f981e524ad23b630f81da8fcf23b43f358b394460d044b35255a3be08549395239a266495261acc6718a20ba461a509fa13e4784c59908aa13f48e4c5981e3213d48e686681e52471))) (q (ReplayFast.packedGroup 6 0x414c1e78fef1de618b42d485a71cde1674273815f1e4117d677988930ca6195c2ef800d0bea0f3c41548938b5a16a42d384291ca2149c2c98e3d10fb39543648e5690571a442c1800d1de616a42d2882b0b7a149c31f8ebf1fd61f5422684f91c26133c816482b8b52169c713866319f117d632b85ad0b52169c2fa8e951ca210a42cd859d0fda5a0a2fac5f50c5b149caeb45f58ca6195c2c1800d1de616b42d485a51d7e17d42de86a10faa39c472984f9085240b41e784cf1fd517d632985ad0b52169c74a8e510d421fb4214859a8b073bcc2d485a50b4e18a43168697080a21f4449858310563ad42fa843d08863f6c45f84fd1dde195c32987d50b7a4e742178f37891e2d72777c4ff1d6a169477792e508ce15140ca8159015e3ade2098ed6917f3f6c03a88bf1fbe3cdc77792e508ca16ac2d38eb71cce3a2cc6186a10d921fb47474eb78b5616fc2de858b1d6e1a8478384d31cd13cde2d685ab0b4e177c3298ee9085e0fbc724858b1ea53ba62d485ab0b4e3a0c7e48e84917f13dc29e972b0bce12da2fac82b0b06224c43e8ef30c5a10142fa8fdb00ea115c75a85ad0b4a104c76b803d010e043407d88bf02c6053c0ca8fbd08ce1de470745f5880a3ad434b85f50b4a3fe420987791dae3ef401e8163010a043407d98369d8f088cace482b8b0600341eb4583801a160c7638583105600341ea84131dd120ae2098ef30bea18b434b87771ff200341ea93971dbd160e449887d1de618b420286970bea18a42d585a71fce113c2c187771fbe3fe427b8fdb08263b5cafc93890bc23ea44158e251c3e38843f786a09d8f10f41e74893880a00341fd84131fae22461ea8eda911f114c1e7487d881e10147f1800d08260f54772462d8c5a10147f7482b8b5216ac27b9657084e3992316c00d07aa104c77844a7adea11b42398075013a00b224fc7f50b850f3678c84df207100be26b84e51e29003677985d5005e181c006905307f6104c20790091de24104afc9031195e3d2c30390530be20f3422c904c879b1aa42658387113e225c41d88ef093e540a006d5530c0e00347a385d90bae17c41e68455087a406c3269035111e4f4446b88bd11b2416c7e8862d205a11648248777094e4f9427282151e3a3e14a4995132dcd18b62d485ab0d52631c1c384af2092134c05280ab1e3a3e7c0b0829b01b500362f883fb0826103c34b993d1e6e0114c6387a1087a003422c9016801b1aa41dc85a90b56193481a8ff91126223c448883b11ae0e1c25784d30d9e0034001882b0c5a624c43e8ec69e6f1a5c2eb85f10baa3cdc79e843d1e823fdc7fc877708b23e027fbcedf202a57e47fb4ff98c9a40d49e386669f033ba4800993f19393d0621e869720223fe43269035328e4f4423888d91c6e199c10a877708b25a647c04f3d8baa1e8465780111db63b94b018ee09e6f3b1c79b8f412bf23cf2ca3c3e72e7e3b9427b8ee0b27f40a427b9038b27b1154aa9449f806e127ac63c44f0b05630e2d685ab0b4e3924b7d97878d0258b63f986a0abff01d4a1955bb8d026392a81c1071e4153f60229786a9a71fe435054b98082636aa24c467305d00be0178ef2a0b70864a244fc98b7a1a827dcc44f1fdd3ea626584e51fbe521c7834f73827a0322400c8011dad3bde2d58e109d6f010c2d2808700ea01bc0388eb729f922fe2d485a70b22165c71348bba06a414a44ac1071e3921f677b81071e8112a610d823c894f16a42d3993c870f16a42d586a9094d00be2ea802f070e101c202840307e23bb481e9005193a13dc81685ab0d5216a426784a7113e207c08381111e3a3edc01c8fb8870f00bc2ea8feb07f6104c2078fd71dae0e1c7f1449f851e58b21c3cc9d09ee3f7c2d38107022214ac2948f071f52134c38d8e78815f00f4a81402f8bae3f247f780af087a113c2218fe71fb601d41c38fdf093e225c477802f02be058c7838f731f7900be03a85d7070e3f7c24f889f103e3ccc043802f00863c1c269828f1ec5127e35485a90b5612bc0548f070086057c04340af9f923fbc79985d7015e3f5c1fc83fd1fc63b5c43e8831107220d49e88895284a40d47ed84a9093e126c2e687790eee3ef47f38163318d127e2d685ab0b4e127c348864731a614ac5ab487d9fde3ccc2eb84a910fa20060838f068b0716a42d586a90996160c45d84a68b0716a42d387770996160a254c03d1d6a169410a82191ef23ef403996e7116e566409694fa815f3f2479988bf1fbe02bc78384d3051e02a425480372bfd02be7e488bf1fbe3fbc79985d70be217540578ed7082200cc7f1976b20b601847ad81e5297220c440093a3038e3ef410a82791ef25d947c854b980861aa42d485ab27a2225c81a84a71fb6132cc618fe6a0b700cc3548eb50bba176c2f885a5008652e4418905b005a040cc1b505b8d5216a42d580a5016212bc7c8889f113209e4429888d0392092c81a821506163f6ca388f78815f1aa47f78eb50bba176c2d485a50b565d1c02b803f20b600b405280af095e226444690351fb6119ca03505bae8e3ad42d2905aa97317742ed85a90b564f4444b9035095e3f6c0528ff380ea00b245fcfc91d6a17742ed85a51fe63f8c2088ed72e8e015c45f8f07007e02cc016905b813201c4a0348bf9f923ccc7f78ff31fc6104476b8057117e52e400a98da917f) (q (ReplayFast.packedGroup 6 0x169c71f800d015e0e1c7e285a7200211b41de8a711f01400634083870b4e3fe673b8ff789362d327e8c4b12de93f161c38fb98b56169c7334387b1a60e1a753c5ad0b563a9a7d4c7ef1f513bbe80d843f1fd539565a484951cd10e1e2948ef30b560e1c72a85870b123d1c7708ef30b563bba7a3ce231c4a1b247084e558b5216ac7438e551c3a164c73286c91d1139562d585a91ca90e1e2948387015e3d1c6c696f09e8f14a477985ad0b5638ec2d685ab1c9a1b247a38e4e90fb16b42d4887c9f531624c2997b69f0311b49ec84f707c6061c25385569def13f43ea4a45afba11b23b4cb4b093639c2259cb310936385a253c7690eda17ba225c68127b102be5228529015d10b632f904c815f10b405785831de6169c253904909663fac22584e11c2912ce0069396894f10b400683cf001a0efc522842d1dee02bc7798fa90b5a169c70485a91c4e292c7dc84f7096612c470a84a71f0213840218f189f73169c70a84cf09c240a27d4cef3015e10b477b85a70b52389c7f38fef0eee38cc3b287971f0b1fb4b844ef7885a3bdc225844f06263fba7a5c60109961dec14598ac9def10b400683cf015e2cf2761cb33167b3f9c226904c9667112c7dc4a45948a10b44004a45885a291477b85ab1dc1291659e842d015e0efc2c1800d1de616a42d285ab1e7a3b0c7a58a451c3a388c21787f50e6617240c08b3309363884340992f0ed21f527a5c5ab1e1706acc6985c90ff212347484ec38d9206ac2e487f90fde383e712848d1d252cf621685ad0b56381c2d585ad14cb123c59e442d8b5a16ac2168f0b084e02bc5328e4d0b4e39247798f471c9e1b2471d4a658b56169c2d698d31c9110b67858427015e003477985ad1e963e147d485271e8e390c731842d09c2132c27287771d863fba216cf4b0b5a3c2c2138fa90a4e29947218f85085a02bc0068ef30b4a3af47e290291c1e1fe43234fa99f0a3d2c7858427085a02bc0068ef30b5a16942d38a5d1cb61d1471f8fa91d7a383c7e4d0291f8b133c2698fe72bc63c62707c3bf1c1d3ea62d685a71e16109c7a58e5b1c7e3e143a28a5d085a0efc0068ef30b4a138426584e51d863ad47ef8e0f8a9212c47074f859e963c2c21380af0b0600347798f850b5a149c79e8e429e973c2c21380af0b0600347798f4b0a523e162d685a71e7a38fa7c0c4e709ca3f9a7a5cf0b0b4e16b421385290e2a02bc7798f4b1cba1d94a0b86469ea71fb43ea4f4b8b4e109c2d686c91c7d3d1e3f7940a9e1702bc1c385290b52169c73785a70b523bcc7858e970d9a35ec3648e99015e14442c194771bf6169c2d487b102d61e7c19d98a519153c2e057852b070d3b0e1ea95e31d863c441fe84f71e153cf682484e109ca2d567f594a91e390e1e2d485ab0b4e3a0c1c388cb1d090e1e2d485ab09362d52057cef30b5216ac2d380af070e3cf474185931cca3a243648f41b1a63a1a79ec5ad0b56169c2c384271c913a9e71d8e4d0d92393a1c3c0af0b5216ac40083871c3a39562478b54900316ac2d38e1f091e2d5a1c3c53d070e02bc0068ef30b5a16ac2c483cf1caa3a9c71d83c51fae3f7c1fe84d310013a9e0578387001a0f3c7538ef30a8616f42c48e551e7a1a04c6998009e7b16942d5847303261f543998ee11ddf123c5adcb5b0d922d62770c48f16913a9e2c18e57a00a0fc47f54e558b56384471286c931a6388a1c3c0af0b5216ac2d383871c3e3a9c70e4387815e0efc2d685ab0b4e39542a18e571d4e392423283871dc23ba62468e8a9dc316ac2d38a7f001a169429799132c690e1e2c1800d0f7e3b841e78c9d070d3a9e2a28543015e160c00685a50b7e16f41e78ea708ce1194770976b193a06541c3c3871d693b862d286190c423afc3ea4ea78b4a0f9cc8186191d7d395e2ef842f07cd395605785ad0b5216942d585a71c8e3a0c23285bd091a4b9432b8ee92bae1ccc729c6690fa922fe3e484650a1d17d627f8467032902be05785f50d83115c97240af8a5202ba316c4071dd90e1e2038ea6815f394c2188ef3001a160c2fa862d0d82150c29e80af09ce133c788902d20620efc2d3844d1496383475c85a528ba169c5258eb90b4a22fc01f84071dc102be00685f50b4e18b477985830d823854226853d206200342fa85a70c5a3bcc2c186c11c2a11341c3889f103e02bc2d1813d02c6057c7e98f2100720a34a0040af8b4e3854226853d276e101c0578ef09ca73bcc00685830bea18b49da86c18a8614f41df85ad0b4a169c2c3858d084e297471f8e5d09ce133c36486cf205a40c475c8f111cb6358c70687790e8a3f14b92829b0d8217ba316c5430a7a17d41df8583001a3bcc2d685a50b4e18b422985870b1a109c7f58eb51fbe3fbc52e8e3f1cba134c3bc8e0d0d921b3c7838fbd1cb6358c14d87450d82383eb9285ee917f0efc70693bd0a1e186423293dd0c7d18b631685450a7a17d40068ef3079e3f7c2698f07276a3ad4081810727963b5c23383fd1fad18b631688be9c1b185c38485ee917f169c70a8893891e2d32316c5430b0600342d285bd0a4e0f3c7f58eb52e4a19122fac5f5085a10bc3168ef3112611342c1800d273a149c1e795d71fd5224e2d685a71c1216242938e051057383c3648e0c8c5b160c0069053079e3fbc1f8840720125d1c77845f59de6224c2fa800d0b06) (ReplayFast.packedGroup 6 0x3b5c7f184071dc93b5e20884031dad2d562d585a714da12d42c1800d1de63f142ab818727b21a04733981b16a93f1625a85ab0b4e29b453f8a810b06003477987c3094e11b430c8b551ccd3d4e0c2818d2dde155a536c4b5015e2d7c53687c91d3b1f0c2328e0daba2142a536c0e7015e2d7c1f183bd096a003428587c10e1221f49ec842f084e17bc00b93cf152e02bc5af83e3001a142c382864490fb061c2338556896b02bc00685ad0b5216ac2d384b510fa3a0c7288b5f07c629b4706850b0f721c145ae849b1d3929b643e80af096a29b274ece951cb319143504e0d8b52169c2d580e71d052d7e2848507031a1f242394a6d8b52169c2d58e830f9251a243ec5a90b5621f47a085ab0b523a7443e8e891cb23bca43ece9d096a02bc2c1800d1de629b45af8e0d10fa0f8c5aa863f1e7b06ac2e54e0d819e1c14c074a6d815e12d4536850b02fa4fa43fc8e0d0b5239c42468e129c1b02bc25a850b02fa4fa43fc87bb019e17140c685071d3a00347798e0d07c64f6431f8453152d29b605785ad0b521ee43e493e902fe29b49ec8e3c94db02bc25a87b927d205f428483bd0b86518438687050e123a740068a6d1de538ae715848f16c129b62d48e0d0b4229b41c34e9d815e38a272cc6c91cc938a63f7946496bf06ac06793e90f721eec3f7850d30c6383254bc0af0b06396225ac5a91de602bc25a8a9728c92cd67148b5f091a2cd2714c48f093638a272cd03d08063faa54bc7f50ff21fbc54b849b1ce23a6c3648e9c9c1b16b42d4887d1c792a5e5a58b610d922d8a25ac0af001a3bcc2d685a90b56169c7418e51152e0f941f185011c1a39640c9809916ba126c74a84b5002a12f42d485a50b4e3cf435b87f31d2d12d62d385a9151216ac74183c10b4a00b425a80bd016617bc737802f11160f3474c859f02c61b3c1588d7a9cb338342d485a70b563a0c54b8501015e00347798e591c4e123474a8f531cde0f14a4983cf1fc6137c7834f538b52169c71385a50d763cf473783cf1d2e0f143f990089cb316b42d485a71ca238349ec85ab1d062a5c28083e315120f040578583001a3bcc2d284290bde1aec7378e590c863cf474b87f30faa64cc6458397027e36d40e68d2c9e7b16a42d38e6f0b4a1b242918e991d761fb435b4e599e7a40f422984db1fd538362d485a70b563a0c54b85010b5a39440578583001a1eec3408e6f303616a42d3874d207a148c74b4a978b4e16a42d68e510b563a0c1e080af152e11cc3e49500952f169c2d48a890b5a39442d58e83015e00340c699290a1a2d743e48709091e11b42f784291c4d0e1e21485ee815f16b42d485ab0b4e02bc1c38a971d0639442388e0d09ee11b4340823c9c1b02bc1c385ad0b52169c54b8e51151216ac7418a8b1f8a160c0068ef30b4a2f7427e83e507c63f249ec819301322d7424d8e951cb238349f08f529cb33f446598e591fbe139c7884e59899e39627e8c5a90b4e2a24545953896ab40b426784d316a93f262d38a97070e16a42d68e510d023da674a849b16b938362d485a717ea3a642cf857f1f923cf25eec46d08de1f2454fc18d0a1d2a6e0c38556952f2f741c380af001a16ac2d38a9b152e0f047068f691d1e2a7c7e84f6997ba02bc1c38a9b152e383434083c1001a3da46a0858d100262747e84f69815e2f741c38a9b152e38343408689001a16ac2d384f707da3a2c008848d2792387c2c6845a9c1b16ac2d393d908da061c27b8b571d1e123c6178e1e952f2a6c5ee8387015e00342d38e0d148a0ef454b93d91f02061c54f87650aad2a5e0578bdd070e2a6c6c285a7152e126c7b4858d16d13da634083872e112a5e05787c30aae04cc09b8bdd0d020e1c54d8e0d148a0f941de8d851f8a003477985a7152e3a84016858d079e61ec0218fdf1cb3134c7834e0d9b0a16ac2d38e8f0eca16342ab8e1f030e12349ec86811d152a6e5ee8fc5070e02bc77985ab0b4e1b3c7068a9b0a5e35d41828e5927b211b40c3809d0aae0fb43e087b70c321d3a54dc0af1c1a3bcc00683871f8a2f7436485a7148a0ef47b48a9b1f013da61c38fc517ba3bcc364901509363da254dc52b1535405634085a70a563a7a7b4c5a70a562d9a706cef3001a160c05783871f8a2f7470686cf0eea169c1e08f6909ee12c423686812dea3ed64a0849b152d3da62d585a71aea3da47b7c46d1cb31a0472c4f698b4e16ac29784bb298e36bc18295271ed218647cf8fb7056e3dba7b4c52f060a16ac2d395f9321e0fb4c2e805b0b46539472cce8b09362d5a706c6cf02d616ac2d395131e7a36141e08d4109ee549c30c8a7f0a5e35d46e595f9321e129c3998305322261742aa949b1b5e2fbc060857f2b163ed415b8f689a8311b423787c31a8136162a785510f8636125eec5ad0b4e0e1c2d58e491de63f145ee8e5d0d9214ac72d4e098272552a5eec5ad0b4e0e1c52f8a5d0b5639247e280af0b06003477985a50eca2f742c68e09202a155c1e781891dde14ac72c945d2bae383280ac5ad0b4e0e1c779800d0b0602bc7e28bdd0b1a1d942d58e4909f212c4808c5ad0b4e382452f8a5d0b4a0f3c72c83c50fda52cc804ceb50fa92f762d385ad2f5a16ac72485110f6205aca89852b1cb61b346b194771bc22f74bb9900585e631c2800c5a90b4e39ba7e2c3870b52169c73783870b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x575407387e708de11cc45f853d1d851f9e5ef800d087a57541c387e70eca06bc1de84f709fa0f9463a846516b6155c09b813311ae00b263acb3327b12f7e006843d2baa0e1c3f38765166a06bc2d2989d0d020f142398eb51ded2d7e3048ec2967b17742f686ea951b2b4424a8c908fcf10f41c381af001a57543f38a8d0e5e1cfc5af8b338b4a2ccc54487d50a862cf25afc00d087a5754232862e951b10f400695d50fce22341c387e7035e11cc27e8a8c966b14a40d74a8f9d72134475a4a8d966612d4544ceb5089a3b0246bd0311fde13440218f20896b00342d299210dd61f543028543209210147f34387835e0e1c9ec8529096918ae30493c9002e17ba25ac6810b52169c7b44387877e12d444781af001a0e1c31584bd09ee00a423996f511771814317462b835e14a431548998c0a1baa447c68907c611ca446c00d0d021194c21862f9cae10141fd8fd68c5706bc25a852b0a22003436185a902d6169c74b80e7117e11cc1f183870c560e441ca8eb51bf636d420282e92c8d18ae00684b50b4e16a454480e7117e11cc1f181af09fa0efc2d287d50cae17bc30286a11ed112d60d784b5001a18ac35986b50b5216942d3852901ce22fcc908395027e3abc7548db5056e0424758462b801a1acc2ec85a501ce22fcc908eb909a2133475a888f1d7912d60d793d90d0200342ec97f108521a8c2d485a70ba63a545468a8f0a4e3a6c20284130c5e18ac25a88991fb62d6c44648998bb21a8caf683cf1dbe10f4446c64d2ada40d225ac00d0bb25fc425a8429801a1acc35a85d90d4610a421e83cf1ddd174e00686b30d6a1a8c24684290d2e12d620284131fde57b477844298b5216ac80d8f9f205a02ac2578899111a22ea0d7c00d035e10a43e484b50b071acca3444b58f925fd4342800d2f7a12d430493c9002e36e225ac00d096a24e4b7a4429835e00342d293d908e612c41f18387096a24e400683bf0b5216942f786570852160c9f48b3503021a849f986448b0716a42d38f371c4d12d62d485a728ca2a221c3c3bf0c124f241e78017070d06be25a93d9084e2a5c1e781af098512c6c9086b30ba506be25a8a970962003422681ae896311cc1f193d9085e109c1df800d0b4a169c2c184b10bde00bc2e9c6af031e142a258c5a709623cf45254583877e1acc29e85ef0b86292a0d7d3d9084e11cc1e783e3077e169475a8fe3324200bca4f81b9035e06f47bc8f5b1e663e4432785fd0b063f7c28085490fa9160e2d28eb5324216a42d583b909821ab40558fe7095e150c46b87d50ba61c1430886f10dd6629c7f544c39fde410426184d5206214f482644b5952e00342c186b30f925fd43428689096a17ba54bc00d149f182449cc605126324c47f1840f1fd524c62028403207920ae7f7840520a5200600686090fcf2d6c80f843f1fdd160e3e48e9d16bd12d625a843d0b065184c264583887a1a04c4e44b58d02169c25896f31f6912c6527849b126102be49d893916b200bc3e496f50962142a017c4a70faa4f64384842f0bdd003640080af28ca20040579931015e12d4400800d0fde1fe4a1a85830f6616b40b585870b161f9c6ee8e451c822f64702865f005d1f9e25a88010b0e00343f787f90fea3bcc2d6882b17be1f9c32f866319c51f9e2d68ef310021fd43f7800d0ff22f7c05794350b062a5c6f28e6318ea1ecc0b582f30fcd2a5e2d68ef310021fd43f7800d096a161c41587f917be162c05794350b062a5a5efce610d92397a5adc443089a3f6a54bc7b30b5a05ac364865f1bc62f7c017c35b2a21003640084b5001a5bcc1e7800d015e12d401787b92fea2d6440087f90fea18fc54b4b598bc217941f18a6c805f200425a85ad0b5600bc5ad87f50ff2393474896f31c4612545ac4b5b815e5194400402f900212d4057800d1de616b42d58e931caa1b245ad85c327d216240bf8e4f005e4f625adcef31caa1b2440084b50b5a16ac3fc87ef1c9e5bcc5ad8e24805f00bc75d4e558b5a16ac71d84b510025bcc05785ab1c2251943fc8e549d271c5440084b5015e3bcc2d587bb0b86161c2c48f471d4e1a0472a8b5b8e2a1b245ad84951d250f361838240805f109c9e78047005e0f3429e8edb09be134c8124edb9e2a13147884ed7826600b275dcebb09b6135c2628fe70a7a3f7a75dcfe3099e1384812853d20712006057800d10022d567b383d516aa0fe42088eda96ab3ff41fe8ee4900320040578583001a186481e8a9708222d52400c5a70b5a20042d58e49015e003477983eb00223aecbfb87051cb6169c2d68e3f2792148c81284cf1fc53aee1f580112e7e02bc00684a127923b5cca384071fc529b6b7a846d08e610bc0c699290bdd200653684b5100212c41e080af001a3aec7b383cf2792109c00b96f508d93d9e7b38fe307e23ff27b3c3f908063f5a75dc00d196620041f18a6d0a0212d41e0800d152e3aec2018ed71122190c75a85a51ecd3aee54b880107c629b428084b5078202bc00685a51d763f8c2038ee51122190c7b3c6450fe61f54c7c84a691231a04c0d4801896a02bc40084271ede224454b8619193a3f12448c4b51002109c7b780af0b060034448903d0c323d9a7b7c5ab0b4e3dba448c00d07f210444488583001a3f247b3cf6707d93f2630c8b5587aa3bb2536c4b514da2d5421388009f8b) (q (ReplayFast.packedGroup 6 0x61c6e594e5069e3a2ca35890f12125f4c42e88491b5e49bc64141af801a04cc05b87150dd6156421e85a3079e16a42d385ab02ee3a0c00686b30d6258bc3578133016e1c5454484b50d023ba2099c5a90b4e16ac0bb8e83001a16943b281af17be16442c68de302664f64236819310fa6484a0d9480826716ac2d385a91d06163470f88010b222fbc00681af0eca29fc54096f531121acc6ba8557018604ccaf48d9c9bc716ac2d381770b523a0c00681af17be163470f8de30c0a512c7744de38b52169c2d581771d06003405b8715035e2f7c2a2858d1c3e16445f787651bca36749e1959b066a372c6f18d75068e3ef42268fd29bc716a42d385ab1d0610bc3b28a7f1502003437098891bc617ba6f2c5a90b4e16ac0bb8e83085e00340d78bdf0b1a387c2c88bef0eca29fc54080c31aea1b84c4485ef2baa378e2d385ab0b4a2a24b9286a11dd12d5e24a8b569b3b0034790844d1b323c1a5efc5a90b4e16ac74187650f3906be2d485a70b563a0c3b2800d0f2a06bc2138e1f1d862a3e3049396835f5ee43598d84816f05dc00686c30f5a16a42d2817102d61e9c2d585a7035e3a0c5408a7f2df602dc5f78a8f1aea030c5ef833b2a7a3a3c3b299350dba1b8c3ca8de32f7255dc2178ea91b39378e3b299350dba1b8c3ca93ef2f7206242178d9d900e1f525efc1af0b5605dc2d380b717de2a3c6ba80c32df600345ef8f031b3a531c05893989b3b16a42d385ab1d0636bc9d88f8d048e372c696c13919c71dc419a4c2f860e30ba5efc36106a63a3c6f986dd0dc6633c6174a8f835e16ac0bb85a7016e2fbcb7d800d0dca0c14747857f151e2f7c1ad8df3185f06a41d74bdf82ee06bcb7d85a70b5602dc5f7800d0dca3a3c2bf8a8f15021b7c53f86e72dea0c142d48e830d861eb43d387831f9a244c2d1887b084e4f640bf83af16ae63bc6f94a8f8b56169c00686e51d1e1b0c3d681710f4e0cec3c18911104e33ccc8f8b56816f06bc2d381770b565bec53f8a810b523a0c00686c30f5a16940b587a719c63a3c05b86e7060637cc5478b5f96be2d86489887b074102de0d781770b56169c2d2800d0b523a0c5408a7f2df6338c747812f1aea02dc5ef8c2f0de62d841aa8df3060e5b8a617c5ab0b4e1ad435894c7066a36bc6e58349048e3e325efc177035e169c2d585a5001a16a47418a8114fe5bec67180b71d1e0cec5b086f30d62169c2d581af02ee5bec00685a50b523a0c5408a7f19c63a3c05b833b16c21bcc35a94c71b5e35d4475962f1c3e10bc403848d1d161a04c90884730d23aba5b0c00d0b56169c3048605185e630c7458bdf206213447f740b7834616a42d385ab1d0604bcb7d800d0b4a1acc25d94810de6531c05b85d70c0a630c7458b610ee20ce4ad5809f2fbd338e3b299350dc61b94bd6842f100e394a617c00d0b56169c304860531863a2c5ef8fef1e423f4cabb8161206213248264bdf8b4e16ac3308cf296c316ac2d38dcb1aea36bc12f82471f3e1a5c7d04b5f8f0615642bd8e1f084e2d6e659845a951f16ac2d38e8f06b233ca0d7c177001a16942d581af2de65754c698e231e160f142468eb51d221a04a2599210c0a162437545278eca16243ea81810b910e1e30c8c9c835f05dc2d485ab1e8105de00685a90b4a06bc0bf818d03260e1c0bb8a8f27d2149c2e48b611c56126c2c98e9b166b1a04c9082210dd52a3e00685a90b4a169c5ae8e9709363a54340992111761cfc35048bb8e0a003428584bd002a558c34098e51f8905de2d485a7070e06bc45d8b5d001a148c24d8e950d0205dc110c6050d4105de0c985a5001a16a42d38b5d09363a543409921013e34b438a86c30f661ec40b581770f4e1bac37886a10c521c8447c8905109221eca3b82211bf6072c1c682df05d25ddc6da48bb835e05fcc39462d96b618b47f54387835e05fcc39838690570e34b08872288d70efc0068b5f14d90e1e1c381af08d6225446b846d085e0efc38681930b4a0034c90800d0b4e575441588bb0bdd235e3e0850110f922560c9818d0b4a1f5444a83bd07c600342d3882b094e18143509708912b143c2a4846c9057292c247894088d706bc0c985a5001a0e1cc90809f013206340c3843d084e30bc23683bd07c611ac29587050faa142c3b6853f0fcf18ac22d446b801a1bac2f885d70c12181454b84f71c120844415846b1fb63fac7998f79206a1a5c10a93d111b257c2235c405080e40b477684d111290e1e0d7818d0f9211ac286852b0f9206bc0c6846b0a1e00343598187070e30bc37584658c1222ea1c3c7c9035e0634235850d0a521a04b8441af8fce2cd41c381af001a169c46b83bd09ee13f41f2846527b2109c21895d5151e1cfc5ef8feb0d423fbc34b8e2e97bf1694202902d1d7e13243ea854320912a3e2d388471b7a0034aea8a4b0a2238c45ef86ef18ea04bc0d1953927962a3c7544c758b4e38cc5e885a30afe0d3c8148fe71f9a13441538f1897bf169c4238dbd0b4a05ac3b293b70faa2f441c883951d6a37646ce8405313111960d78387166a235c1f284ff09ee00343408bdf2e121a04c2187c308ca155c099813702f638246c2962f077a169c2c686ef167a00b406c8d99007a044cad6961917724a1a5efc52b035d2d6e2028eb691af00342378473084e5754446873f0c5d1f9e21e8387001a) (ReplayFast.packedGroup 6 0x18b47f5902d020e39bc2688f1c84933a6474b85111cde1bbcbe98db5166a0ba45fa97fd04aa24146e7887b06866122110c249005e1edc3dd800d0d6610a421382212baa3b0a124c249005e1edc3dd800d0d6610a421382212b9a5c742a981850f7216ac2d38e1f1c2a36f4285873b2baa5c243f6842d98ea1bba124c02f0f6e1eec00686b30852109c110971d0aa605ec3fa87ef0ffa171437785112baa3b0c29487b10b5638447128e23179a375c59a97d31b350886017800d0f1e1edc3dd86b30852109c3d6816b0f4e16ac2d382210492387c2d18ee91d1e399c2ec86c30859092601785bd049110b63f987fb0dde37cc12a991716bd10a6236887d27b10926110802f001a1e3c2ac86b30f7605c43d385ab0ff21ff4b79858b085211b470782491bea64245f84249801a1b0c3d6816b0f4e16ac1248bcd1bae0d6c1d0955d28d5092600685ab092a197c1248b48885300bc00685c104421acc2f087bf0f761edc2d2887d27b21514c8681948493130c82090312786131c7904221805e003435987bb0f6e1ee42d2817710fa4f642a2842728d202de3c787bf0b7a02dc2d14177953e11ca05bc1a30be900be00685a7016e00bc0bb82490bb21ac435986af04422f748008f5310fa142c9ec86811cee5fc4214863518f1088601780b70b52169c737800d04921acc1108177005e02dc21680e7117d10b635786b50b4a169cc9084b1108e0e5409f8eab1d5a3abc6e28da7061a0adc75996191d6109260bb802f016e169c124846b085a29c425a96f51f0210bc21385ef0e1a225444744b58b4e00bc05b800d04420924302944b1cee12d4213848d1c2912d600685590d861eb40b8816b0b4e200470a858f0b1a2f9473d84b506c633a2216ca9702ee0924235802f016e16942d38a71085911ae1e083bf077a2912216d6f516b229b425385ef085e4f640c988d70fa9092601780b72001088601780b70b52169c7378177005e02dc00685a7044236146a083c10d6614041f184f714e209246c493d90eda1f9c44a4249801a1a146dc862b127108860bb802f016e00342d285a7084e08840c3819308d2119cc9088950f82154c27c8a7108d63852110c427085e05dc01780b7001a169c44782210f821f0c3588249002e177452593cf166509261df800d0b4e17bc3048b331c2908862d2800d02ee08844478427085e0efc01780b70b4e09242f786091d863852124c02f016e169c53842218d66154c0c28189117e64820bbc02f016e3ee2057c73f29d100be2d580b7005e16a473296f31dc23842017c52927d205fc4478181015e02dc00685a5091e126c0bb96f32baa290c5208e1712621a04302802e82ef547405793e9091e05f405b800d0b5216943b48e130d02164c258822111761baa057c0b7001a16a42d2852927d205f40bf81811696293c05741338b12547205bc1332a3a02dc3408133049205dc2d485ab0b12164c742848d1c3902de1248133016e05dc00685a90b56149c16f842d0b121e54a2885d39be20bcc640452796ae092405b8715001a16942938391324251dc3784527849204cc0bb800d0b5216942d585d31be228cc51885891f52149c21785c90d5e17bc0bf862108e5174e3d880b70f4e003436181330ba61c94482887b02d60e322e9c51128c9092609980b70e2a05dc00685a90b4a16ac3778b570dd61ac435782491d12543c5f985d30faa211c1c883951b9a37e46d9834105d222322e9c5ab049205dc09985a91d125bcc3408e0e8493003405b871516ae1bac35786b1026605dc2d5869b2a1e09240d7857b0ba61a042468bf08ba7543c3d885a50f4e16ac3ea884707220e540c08bb717822ebc9f497ed05d2144448784af91fa5ff2124c00d016e1c545ab86eb0d5e1acc35886a32dd61bbc13385a90b4a16ac2e987d5027e3ae475780ab095e227c429824904960adc1a7888d9d620a8c75945d382665194099868116ae15fc00680b70e2a1bac37781770d861ec43d6817102d61e9c2d585110ba65f4c5448b35111a0c04a28833b19c735fc3c14b3585d26042544c48d1b6122362468df48ba704cc34d96f30d0205dc2d58e210fa2003405b871516ae1bac35885a531fa575444685d28d37003405b871516ae1bacb75813302ee1b0c3d887ad0b5216943d385ab151210f4a8c81af0afe06ac9f4851119c664843408e85166a37c46408cf10c66198434d4ce38f6216a42d58391072a04fc7578df11b5a0adcc084a89801a57542d481770b56387400680b70e2a2d5c37586af0d62179c2d28ce30d022a243ea4ce38b5216ac70e8e850cbe3fbc21f92e5203d2d5e0bb800d0c0a18242ea862d193a18ba59ac35b28d6243c47e86310e4110b6a8e8132835f16a42d58bed2de62f32099c0b70e2a05dc00685a90b56169c7418133035e10b45f78b350dd618247618e1f084e116a59ac6b10d665c72216c5ab0b4e3a3c2d2857f1d7a2cd42d585a71d1e16a474187ad02e205ac7458b57085a387a5abce8f0d8654546e5834f096906be0bb85ab0b4e04cc74785a91d06003436187ad02e205ac0d7860528963a2c5ef8b571c3d2f7e2ac84270b1e2fbc25a833b069e372c53fc1391c1212ec67144b59afe51aa0d7c559016e1c5400681330dde05dc2d585a71d1e16a474186c30f5a1bac35886b3035e387c213951b0b1e155c7048d2b17de))) (q (ReplayFast.packedGroup 6 0x5bdcbb385110522030415f83e3120e099c15a871510ba0af4b9081e701ba05d443086730d26149421696ed061206ac08b442d9922315c214c7fb0d410f8e172824710b5095642c886330e10926ace809f325908862b28916835f159c3249541122d05ae1b59484819f22c445440af872e1a2c3ea402f854e0a8c08b400d8b5a003401785a9019e02bc2d59944801b02bc0678529015e05ac2c380cf005e0034c69890b0b5616b46ef8e3b0a221ec472681ab2b92637c2e486ef1c9e2f6c3dc835b30222cd42bf82df1b423f34072975a82ef18641f3416b815e033c29485ab0b5a00bc5328e06819f02bc00681af019e05dc2c3816a82ef095430485c50b8605ec3fa8c4b049105ae05780cf085a095400681af0c1250d401787ad0b5a05ac3d385ab02ee377c5ed842907c505de00681af0c1202bc06793cf002600bc23293e904421ee43db85e70d6610dc70640cf815e38a40d7800d0c1212c42d485ad005e02bc2d58e47019e4f3c02093c302ee1682067c59303564fa406787b90b061baa258d931015d11960d580ae885b162cb8d44299c9e38ec361857f06b6634c3778e4d2fa611ac1748da087c706ac11042558fde16242e142498aa61edc2e14221a7d21714067878f0dd504de09b8ed6816f00f47f940af844209540d780b7001a02bc017822104aa02dc006862d2e7e17841f1824916810f8e017822104aa169c2d6862d2e7e1784b868e3f0b5639240d784fd09ee02dc2d48e51001a16941f186eb0eca40442c687d503124fba1f1c02f04aa169c2d681af0b5614ac7244255816e32ca110c0b716aa169c01785ad016e16ac724800d044214ac72d86eb0de251dc6f0900502d61e9cb06869a8443169c2d685ab1c921acc3579578835f00bc7e289312e8e3d9a0bbc0e702e3068c08a40b7801a181430485d5005e18bcb9f862c805f02dc54b81af02e25c240178221049200320b8c02f02ee06bc12a82210f761edc00685a729b6109c475878f08da4f6421486eb0de60924281818702fe1fdc39e8ff902e23a8424d8b6882e3169c0d7802f07c61edc00686c30f5a05c40b587a7085a030414f82a72a7a0cd45dc442d816e045a1f1cbf909362ae20bbc0b704aa088401787bb0f6e00340bb83e329b6109c3c793d908521bac0bf818d2aee1cf408b43e382ee16ac0d785a7044200bc0068e1f1dd209263f987ed0dd505de0d785ab0b4e00bc00686090f4e05ac0b887ad04aa02dc0bb8e1f1d861e3c74788011cce092426141778f6e1b0ca6d88eb0ab21e3c5f78e8f17be3a2c3fd99091be502de0d78255044200bc3dd87b7001a1ec42d585a70a221cec05b94db084e23ac3c786ef08da4f6421486eb02fe063404c84f7290e17547338bef1d1a3a3ca4095f9002a5b84ad682df302237ca05bc00d005e1cec0d78221016e3e1437540b78b56169c0d780b71c3e05dc27b8465001905de2d381af016e003401787b90f6e1eec11082550e7616ac70f8e15149629343df842902ee10bc23395d507c617bc302862d021a4f2cb84812f02721fb42168dbc8493199467940b7801a00bc39d81af04aa08842d282490f1e58c437588010a7a14bc3dd87b9016e05da124cec3005e09546c68a8f001906be110802f001a1fd43f782490b7a06bc76186090dd506be12a802f049216f46c684310fde1fe43fa82210f6e003429486eb0c0a5bcc2d58e231c42384425881af2e3a520400a8088896316ac712857f0c624122124c02f0fde1fd41244255805e149c3fe84b104aa08842d485ab0ba60b7c25a45278b4e16a412a84b10a4e37ec1798c8a8a4f169c2d4802f04aa1c54110800d0fe21fec74c86eb1d2a1ac4302863120a512c62588255005e16a42d385f50a4e3a643f887ed1bf6170474a45278bea095434d890510f623e442c84b1005e1edc2d4816b02ea169c3588dfb0a4e6122358c02f0b52169c3fd8e950cc233e22fac2550d36240447484b1005e003436187b30f5a16a40b581750f4e169c2fa8dd31d2917d63f687fb1d3217d46fd469b801a1b0c3d887a70e4a103c39145f58f6e23e447d890510b223c443d87810a4f577419d835b068635ec5fa8dcf2756603412297211b6912c612a85ab005e1fe42d484b11d0a1ff46f885c1001a149c30290530c663202258c5290961170600686c30f6205ac3d386971055149e01787ef04aa1c5411086eb001912c601787ef04aa1c54124c2210492003212ac221005e149c25882548a4f00bc2d485a71d2e1fcc7b444b185be12c425ac7b90a52039c0d59703022d095601784b10442003412a852931a61fbc12444b18b5216ac2d38e830fea3a1a12ac02f0f7e1eec3db800d0b5216942d38e970e764fcc39e8fb7081e3ec2124ca970dd50886017800d0d861ad411082490fea1fbc3fe82550a2214a43dc87b10b5205ac3d385ab1d1237c474384b12c3616ac2d484b51be1095601782490ffa1fbc3fa8221001a1ad43dc86c30f5a16a40b587a70b5609547448df11d0e64c42ac84b108d612d616f82e92a8a36b2258c5a90b560cec1ad834317da4eac6e4446b8f065574c244255805e003435987b928d10926110800d0d6600bc3dc85a90b56169c74194690b4e08842d4802f001a17643d8816b0e760924659825484931cec3f687fb049237ea12ac5a90b4e3a5c00686b30bb2178474a863f0c62) (q (ReplayFast.packedGroup 6 0x383e53184871531251650795b5150124ceada8a0488f736e40138019126e383c4a18237128a02142ca847b1265387637287989c330dac4294e1182f60eba707cdb9126e08dc24289449c1b15cc2ad8921924236b449f4df99bf2372a703c1a506ee520a6fcc2371b72242c5a04df592ae56d44b04df19be215fc2bc8a729be3257c2b889649b9736e4516892f1b9637c26f9c027003202226f8c47d145537961e088e89bc70ef41e086fd0df6280cada8a329b9736e4516892f1b96375c2438a369bc3147c5174ddfaafe02126ebd57f1ba7009c00c80849b9f030c367953c9b9b162c6d645c78356171a6e5c92f147236e42448a2c9b93163c6d64db98d1a36e26deca170eb6382451a4db9877a0efc04f84749b6b4e0c26891909b670f0428f85230a2a2a744748a809b6336c4994927d042a47a26d8cdb1237a484a6d8c21304324a324bec97d12dd36b609794f29b4315ec2b18a949b3b100499b42bf857e257a6cdc34d13513636340846c857f0afc0c38d8d14e60eec1de83bf08de295c23c845b1485363615f818712760ef41df8d6708de29dc2448a56857f0afc50e89f09b13027c9ef4a1d8346035c0b24465849a11924c1ca092b6a29aa15fc2bf14f6260c1af89a8930717ac13385db057e1bcca79898314e6069cc6f85c7324a4e9a4c1c2bf14f653cc537855f135247a40df8982857f099c2f585db057e1bc43cf46ff8516472a15fc26729e629bc2f5802b1b1228241309575143a1d7c15f433da83a3eba15fc2470782214c0d188e9145e171c53582e1067a29cc37f82bf0fd1362613385eb00560084a6382630ece56a43b4885a92fb25d41a8897c9b0b59dca1e80b927dd35fe3ad94f70fae1b2445798069ab71aec25b4d4385fe564a0a3c147056534ce0d195aa9a570d0cc364d11a3fa4b4c141917899e30054009815102753206474943d298d31d6617828b10cd30be617912b04ea445a617c273051a474a2a4c7d50a92223a5fcc6e70ea52fce2928d6c97e35db4193945897df18843888c9c97db0beca584bdf85f65dda5edc52928691e161a18784978315d42b78c7e8b4b4a142d24bb7af7e2aa25d7d8372fd12d7e8c7912304f245125accc2b0a42309a5abc7eb0ea92d561c082b2966b175c7654b3398e6121c64840bd817a4ff254fc7eb0de52a5e35984bc951f1f243dd875495131b7437185ee8cc71fdc3314a719a2229c48b084db22d129c626e84df261529b62908513190d2996075850a949f1fc4b144a4ba2f2135c8b94a45948a463426d919a948b13742739390948308341048659066928c62268443268528a68ba84df26bd24e68938273239d24c6b7582a88b871fbc2c985c2920f2b1c1748ac2903b131c40e48eb8d02611a474c0e70e0a14ac28548d78c3622fa467c2eb1a6522fe072978c91771c44be645a58b4a47f2458c1a926ad22a63b783389143195c2a18438913f18f4c89489580fe196c106488f8d6e12f231fc5e10bb218fa446c27905160a3c89e486790ce09dc14492a490cf45a4138914c90c3099cbf1485b8e0e644242ad5cb049a531a1f2c68107ca11ca429c7f7185d20ae2eb85e70de520066cc81648feb350c6a7833f19611f9e10c8cb087a711641e947b3807258023d8d57104c91eb69d0811e8f4f08a49eb4781863e09923b4c2232c760e8a386c8a111891ac63ee81230ada55ea357c55912151a6e77c96d91e9d1a4e2ea85e10de51a2e0ed81d90bbe5ce2063c349018d19be1048077304d198e17e87070ea9192629f84b68c5f440c8aa462dafae30c2306ce192fb6356a2faca2b145200b22e9c7c90aee0b6a2e2cb3d0555170635f95eb0555169694292a904ee45e22c1c6630cca39fa293d5af1a0a19947524125824a4cd2281c5e50bba1902261c5df0bae18fa25ac1bb31f512c6a8b959d2eed119638382d8885b093c16a43e387260e5414b825c87bb1cfca8242918c9e19ba046c08d1e89092e39f852e811b0a4420e808d04963fa41f190032d023bac1ee8835284a5a3480c8e37209d0f8e148904a862f16cc2da8176857b186c3214291849664147f44255893a31c2046c08d1fd2092e2da840507e2101c20e90032e8e3baa046c08d038f0114ab1408d811a0af47c1408da0a202341478255062e59ec80c83b705221804039842d07c63e740e3884f2c96092c306846506165ad47b541c7851e00dc3008831038e12d425883a31ed512d6300828f006e20c40e3881907c609540c887cb0bbe175c2588f6b044654cc0ed8eeb05b24bb40f9903b083a1d2ca5a44b183ce079420e95e71dd50f8e039828f006e59ec80c83b7052218040d8966d063a40ac10782090c96177c1118f6b08ca233c40c88312802071c09e81e507c511962d985b50c260f9c801442da0a20234147803704aa59ec80c8fe909ce413c22388f7110e207c369408d862e10b420e8f1b2cf601cc021815d011a578c22d442d9e3601cc0ae959908263baa1f1d5991dd50c5e7e78219209d0af610a904e84ab02a4053825485231aac35482559f3a59b48154125a6da133c9b340dd874a4712063c2e5048e1bf43ae87d70d96095442a88f912125bdc14897670e461e0c3c084d90be6037443395a706320c5c09282150c6e00dc9d180c710710376365875d0fae091c172825512121e043c185590dfa23e4391862910aa) (ReplayFast.packedGroup 6 0x52c49288975056e0bc44bc498587320e5c6d989a107760f0416f81110e4a1c9cad9906d29921bf431492051309299e3eb834f0eba1b243c1891310f6299c16f83012f4617d2533c34f0d921f5c3ae87831212218cad38245055d27263ae84950fae0d3c36487831222209c0608144937f2f7453449a593de26943ae89bf14a926964f789c91349294e23d847714d127264e485810afa29ea4e4ca550afe290a4d2c9ef092a26fc52a8a430fae0d3c36487831212244c431887b1ab20e5c4e49569134926fe09e8e2492eb26fc4f281cd12e927e6c018916930712541de83c1130524ce3ef83bd078227e446a86fb0dfa24cc52344198cea10624f7cdf3077e0eec22d85991ba5277625197c893071bec37e898293b319d433d89d892d30ef41e086fb0dfa37824a3c3bf0782155cb18854e892b125454e8969154612744a349b788be26da4b4c495153a11ec5338487128d125624a89691bae294a4dbc3bb077a45f4267916a92d3125421e847b307d125624a8e97087a164c4b48aa7136e0d8c74d839713ba0e3c74b8593154e161c549875b0b52398c21e89690ab22a8c4f78a79077a26dc33095951222242443888d129ee1bdcbac8a849d373a5c2c98aa70b0e2a4c3ad843d12d21564551835b033226dc33095609d2f63ac24a4e93804e00642cb8084892b2a8c5298495128d3a4687590f707ea442a531c47f092e298a490c3bd07821bec4904e8b86d230ba742ce851d13125c5524e878bb6178c3224e8588fe11ec53449d5928a27546d98e230c623c7a741c5f50ff623924a2c3bd07821bec37e89449cc71f643eb8aa29cbf0db4a784e578b5616a453e4e25887a5fea503c34f298127461de83c1140e56d452c49218dfa24824e1c3bd0782270cada89d0930b0ef41e089852b6a25e26fac3bd07821bec37e8df49c3f1edc1d74de194fa56d45064db39c3e389428c8de11b651ac61ad86b09ca7622c4b24e4f830a045a723c67308d938de207933893ab0e241c7839713a936ce6d98a729c4719d433b8a5f1b7227526f0cde10a2a14747114de18a223784712ce25150229ac29198d31509389628f8a6a92d325a42ca8a529c47634c53c4e1f8a2237826fcc67714c537963ee839c9bc71d6c3ee87829bc30ef41e096269b97062c3ea4dbd8c065ea2617c12d066128f698783f5264128ee1f8840526d528e60348a2a946f180caec4a3587e247fa519c28b0512463a517ce090b4128b601985fd10de4e8a515c3bb077a5c3a50bd25303ca482a509c1f303da46a2508d24903ca47d24fcc6770cea27246dc8a3e93df19dc33a8a671b7227724f5c7c10f6e1d424e3c399048526861dd83c1248e4d544add18f09a24e02497c7c10f31248650a95b5150d1f6e2ac85790abe24822fac397048224bc3ed8a3d004200640158027134217d44e3859312b628da4e3c021003200ac01389a131d617d24d9c511317d268621e89a092b712742438a3908f628b23edc95b14721f6c51b847b145a121c497495b8fb628dc24e892e92af1654c7547db8fb6256cc6f8957134311ecc1e49578fb6256cc6f8a2b1472125449747db93de0e5c4e3838f12ae1f6c51d8de30fae26cc4f58a3713f2284448a88652ad22682508c5a90b5a28d4b798a2c93f327ac51b89f91466280e0738e2493f31f6c51d87d713660e5c4e3838f1bc60f041df8a171c1228d4c028a2e93df0efc1e0875d1b7927ae4d987db14761f5c6f18397138e0e3c1df83c10b4e066c2bc8de10b76230c46488d52bb636f24d9c397138e0ef41df86730cf611b451647dbb1a628dc2bc819b0fb60e5c01083bb0bc60efc1e08a2f1366382450b8121069e1d746e789eb1bca28cc28985bb29f2230c46288631046569cb6f82450182134c27394c7060a4b240f08a03056e44c24d9ca2f31a628dc1e08a35134e23a451949a78af2066c3ed851329ee56042dd4957827a5fea23dc3bd077e36321cbcdb91b9637e423d8e23072e255c11b8a11134e27bc24489f8934f269c4d9847b131612744c449b3804e00642ca8088934f11ec6dc8a13037e269a446c88d10cd269e4d989a694270ad42ed85eb005609840af81631be616643798c2f27420c1cc9291ee942308dc23d849b12cd255e11b947708f6255c1b983030602284a4abcdb91c8e25721cbcdcb1bf2388c1cb847b1c6e387c4ab8373060208dca288a11093a283a71bd477072d387e6e58e231bf211ec6dc8e4f1b960bd418183730bd6176c375985a942717ac2ed815f0dd60aca1cbc47b1c6e394c1cb83a51425383e16581de9427383c17d85eb0bb628544f2835f10a61bb450989790d9606fc8f74e0f85f626621cbc47b1b7217ac2ed85e90bc608dc1cb96e328a21fdc7078e1f0bd6176c3768e5f1cae0d7cc9b4e5f893a2a8272bc661093a47b499892c1050a27da1cbc1a5046e11ec6dc85eb005605441b48263072e281c2448a10872f0e5c072954529621f2c72ac2290329394e6dc8e4f92ba08dc723c48912cd38de01385e91c6e391c727895712aa06a417d8237290625344b3971506d6083cc71894e9c9f009c00c85990111391e71b8a1312d20bec7034e378bd600ac717895710a65f04a634e2f86ee214a715c3bd0782169c2d585ad14be296429496269c4b0ef41e085290a1126ce24489b29c4704f46e94e218602514270fc49d1361)))) (q (q (ReplayFast.packedGroup 6 0x88636487d70eba36cc47c89092b665fb43c182df0bea0ceca2841678af61d741dd83bf0782128c110934d26f222bc22389090efd033e24a81750fae1d742f585db13de1bac1c58db3077a0f040b3830d1b9a0c3c5218a490d9216a406795b5148e1becc7684a304424e0445988710b7a23f449988d50e42294433998d6819f0c3c521817502ce0c3424a8db31b9a292450286fd019e280c523430f82ce255c186c175092a05044af86c90bd6176c4f781798dd60eec1de8e8726e9059e0bc8141092a05d44b2895f0d9237c43eb875d061a253c1a6986d0f06059c18d430d828212540ba896512be11e41cb895303fa253a0bcc17502f236b41868a7315161594187430d82f236b40ba8141092a36cc18682bf14de157c1888a09018e10644f883730be90c366d6849502ea17ac2ed89ef0dd60c2c01580270bd20eec1e086c90ae211e4a538311072e099410892b1251e0c340ae932a82f30efc1e089ef02f2166cb1787b7092a05d45218a4d08f217d401583a10aaf0394c3782fb2a7d0e861df83c113de05e42cd962f0f6e12540ba8a43149a11e42fa8a05018e61bc4f6417982f229cc1d0846388fe295a0bcc5590b1e05e424a8175077a0f0418784630dee55e2231c479072e163c2ac855708c6274c33d867714b611ec548455788f217d42d386c90fae1d741c58db3077a0efc1e088d311a23c7c47e89092ffa1e0c3bf82df06760d3434b8bdd2dc61fecb57446388f20e5c1de83bf0782118c5ee89d91bf2272a231c12708f215643ae847b08c6155c1a4834d1329155e36487d730da1e0c0cf891110e2548c230893688f31d740d08d2a88c717d43fd986e88330d0c17492de861f05d424a83110eba25145458a0f0b52049c06389f7061e548c20c8a9908f6297c23087d70eba0e2c6d988d311a223f448497fd2fda0b7c74144198d921f5c4ea430f8d921f5c3ae85eb0bb617a42f188af12121e0c1a689b082f30c440ba84951b6605e41878a81128a2a2c50780cf93ba033c110430f82ea125418881790d921d742f585db13de1bac1dd83c1061e26ac505834d018e61b44f981a101ae17d41b994a282f3395c24a81750fae1d741c58db3130629cc5378a6b14120e840938a57083221e446a867b139e0e5c1a18178862312540ba87d70eba0e2c6d983bd078256d472b8311130629cc5378a6b024e0e8452b841911aa19ec4e783970686528220cc8c9115a21c42dd952302d2117c27a43a188f624ec24e8a7686230ef41e095b51cae12540ba87d70eba17ac2ed89ef0dd60e2c1df86c906222a044a28a8b0442128c438937926d223542318e2314be11ec54c431182ea125436483bd078256d415a87d70eba0c3c53e812713560d34c368783034224241cb88632ab6270a187c175092a50ac187834d13590c3ea15875d30da067c49f4175828227bc24a83bd078229ec4b5830f2b6a2a1c0ba8a5512ae2a84a158dc9152905d64f783bd07820c3cada8a870b5605044b58175092a248453d838b077e11e41888a95122e21c45298aa50fbe106446a8e4714d10c464f7814112d6373418883a1154111e62ac8dad1b410c3e4f7814112d60c3c5508dcd152a12541c58a7b02ea285423c8a690aae11dc52a441987161f7c20c455793de05044b5830f31be2a8223cc5a9124236cc1de83bf078236e423d89e1154a19d43ef88d5115a27745ee8a86874311e4534431193de05044b583bf078258bc3e183bd08d90c3e4f78e8482f30ba43f44175877e0f043ac875f2c5e2a520a0c5eb0bb627bc375830b092a36cc0158021004e17a41dd85e3078204840ba8a7b02f216b455087e1033616ec46188c5119a208c43d83a112f20e5c10889e10aae099450a81e1061e05040609251039a263a187c3bb07820c44187926324ce133c932455782ea27bc4bc839713c217d424a85ad1542066c6d987e114f605e42dd88c3119a21ec1d08759077e0f043af8a950aae061c0bd88c5104651544fe884905ea261419d8311075e4ea4ab78a68930b05d44f7849514f605e42d68aa1033636cc3f085bb118a208c1de83c12b6a04842f585db0dd60504060852f134125e624a89ef02ea16b4550819b1b661f8453d81790b76233443d83410fd20bcc4c743a183361f842d389210716234433a89e1072e0d041d046758cf619dc534847b154916b624a89ef134a05d44bc85ad0fbe19d24bcc3bf07821d643af8a950f6b161c2a745ad892a0e2c4f789a502ea29ec0bc8921077a0efc1e085ad14d236e423d96f313c22a945ee8e57152a19dc4fc8a868b5b27bc4d281750b5a19d66eb8aa48b5b16b424a838b13de26940ba8a7b02f2248433a88d510e263ac2c38a95122e0dfe5018a8682f30efc1e085590ace15cc54a8179154105d609e83bf078205d42ac8df10ada15fc5378179a9e6153c0bd87b70b9105d61bf8175032e24ea0bac1751c560dfc52b8983092a1f5c0bc89cf072e0d3c24a87d7310905e61a7875d02420e2c33d87b482eb0dfc4c1834f092a1f5c3ae89a502420e2c6dc847b139e24ec53b8197012619dc0bc81750f6b1ed4414814282f336cc1de83bf07824fec53996f317ba11b472b867302f10dfe2f585db13de1bac3ae84950fae0d3c36487831212218cad3890f11fa04f418583bb07822724a518a6706fe0e641cb898507760f0431782452992) (q (ReplayFast.packedGroup 6 0x9c1dd83bd07824b5496483f721890b9e072800f05fe1194c2e98b282eb55b420f402782ea009c007830f13120b9c507885b299236e452f848312850c3e0078db300420064187417586fe009c16f800f1b660e2c1d0833b02ea25bc4d482ed05ce26544cc86e50e0e0accc1180d7133a4d1c4a743a1804e36cc1dd83bf294211fc245855908f6116c51f41758716009c1cc82df001e0cec1ab8351067e05d4173897d129a1b94c2d417587160e841c5876706fe003c1d889e512aa216c0ba947287631fcc70e43a1801e27a450089590dca216c06b921c87170e2c74280271b660d64a5084990fb50e2e01382df001e36cc4b789a913760bb41738571132a2664a5080e508ca0d0c4ce437f938e009a18dc57328a9009e010801900d2176c01385e30c860eec1de90f8804f36cc00c800f0bea00840348a2b0a5a009c4294311890611ec4c0402788f6009cc1d430f80d214b45154027804e0eec00c83bf2ede116a186c40d25110afe3fb87f3047d088635484cf1a6108461ad94a082f30da4b714175844653220b3c1a905f61fc41b583ae801f003c6d980210032059c2978a3882cf059cb8a8021077600641de806921f1059e1de83c101ce143c3e487b90bb6178c72c400f9d26003a092c4a3015713cc0b694ae801f003c0558a5708f629dc24d893a8157120c49d400f8bd6176c375800f02ea02ac1f884d11b660eec1de83c102ce0492055c00f077a05d42f585db0dd602aa0bac00f0bd6176c3758db307760ef41e084cf09ce0fc4203812522f6041c8794167880e45f408390fc81570f041f89368801f02ac00783bf078205d41108211044205d40b385eb0bb61bac055849507760ef41e081790d92649452a8a950b2a2a8415f933308be29a423d8e88857f1b241de83bf0782134c2518a8717ba035c4db8a6882f317ac2ed8178844305d40b385eb0bb61bac05583bb078236b415f822126b64d3429998eb14910886096992506da28720bac1670bd6176c375849507760ef41df83c102ea088415f830d0d9225acc0f856726924cdc251845f137e2a1a186c3bb07824d6c9a6853312c615fcc0f42bf8bd6176c375800f092a0eec5138a1f0d9215949ad42218bd6176c375800f092a0eec1de83bf078238246a08a2714361b24a3d41758156003c1df83c102ea28bc50c417582ce17ac2ed86eb092a0eec1de83c102ea4d3499986c908be29a423d894909362a920bac5eb0bb61bac00783bb077a0efc1e0817528f608842cf8e091436288423d892d093a288a110c3bb0bd6176c3758175077e0ef4a3d858714060afc2518a5b08f6088449f42bf87760efc1de947b14b211ec49e822189362a0a0bac00f092a0efc1e086c9144e382454a859f09460dfa0b3c5eb0bb61bac007849507760efc1e08175267e4d1436484cb324a134c513816722da382454a84a3150e035c501859e8423163c7048a1882eb0ef41df83c102ea133c1f8936282eb17ac2ed86eb077a0efc1f8936482cf0eec1df83c126824ddc267937a82831bf41748724819f0d5cabd40ab887a37ca007c175019e003c0b380cf02ea003c0a080ab092a1f5c4af8dcd14de15a4108822102c60eec4d4834d261108861dd93588423257c6e68a6f0ad21d7421f953b115e24246cd95948157003c0a0895f019e10f424a81750fae17ac2ed89ef0dd636cc5398575015664940b382110bea0dcc15f859b128e1edcc3742118f0a51d4a6140ab877602ac0b39360815710fc05581678cca26a2055c3bf26f9003e06781750bd6176c4f786eb061612540158021004e17a41d883bb0bc60ef41df83c10d9215ec110826501560c341cb821103c2003c24a8175019e15ec11080ab061a17d41cb830b005617ac132843d0bb627bc37585a3061e059a186c479128a0c32187c37302be0ac2186c7d71b6611e4bf68a0f121e0ba425741678156033c21e89ef0b4608840ba84950d9217ac2ed86eb062102ae24a89ef02ea033c1108e251b9a0c2c01585eb04ca15ec36485db0dd6008401385e907620eec2f183bd077e0f041878167061a0e5c10881e10622003e9bd938526b64dc4958928f24b21ab405583c70792184c328800e862300842f181e100560eec1e081632bd2528c928834912e90c3e2bd86c90fae1d741dd83bd077e0f0437d86fd12d2282c093830f28f62f744e8430d9b9a0c2c01585eb04ca15ec36487d70eba36cc1df81670bea1ff4472837305be5ff448188fb114a23c43bf82b10182057c276844726f5059e2bd86c90fae36ccbf6890f11fa5ff41748a0d1406059c5054221819e05d42bd84950d9217ac2ed89ef0dd60eec11083c526b5088618d830d077a0f04ada80cf02ea15ec24a86c90fae1d740a085eb0bb627bc375838b062237344b085ab0442234433983bb077a0efc236895d078a51ea188c30d077a0f04ada80cf02ea15ec24a86c9087a1f5c4f78db30056168c4a383110bea11e4bf68a81121e23f4ad982f313110c6e18683c102ea12540a0802b077e37d46e6962f128a11e42fa83118f6e155a187c43f2a4622bc484844d0efd0c3606781750af6125436485eb0bb627bc37583bb077e0c349bd935b088e4e4a186c3bd078256d40ba84950d92033c21e87d70bd6176c4f786eb1b660eec2d0859b02c6057c4d094a30b7a0d0c1a485f52dc60bd44f9816713e9) (ReplayFast.packedGroup 6 0x1c9442a877f04761fb43b781fd243e46d447d81cd037e248411c48fb8e4a17142cb88c3930e229624c89228edf171439289270b2e26bc3b7849313451dbe11d89270932246a11dc23b0efe215439285c5005206f40dc81bb0fe222943b781fd243e49840e68247122d1dbe452877f10aa00a40de81b912da073491482470ede264a452c8a50efe215401485dd037217940dd899712ee07f490f88fb23691dfe25481bd037617149038725119a25ec3f6899b10aa61bc452877e90ab00a442a88c292371c94abf89ae90ab171439284a90fda246c42a896d068a245ec37897290ab1c942e284a90fda246c01481b90376214c48b81cd124a07f442a4925805207342f681bd0bba06e4c378993048e467c14586f12455245e48b8345124361bc45289e2923723342e284a90fda1c940de81bb240e00a40dc986f114a266c4bd89e713fe07340df919d042e46ba254c4a90051245e452899691f7079c93f88530c811716014821b0b8a08e2466c0291187086c11c486781ca0b7211dc029043608ea42ad225043246723acc17d075d189e0908dce8b8b00a410d823d0ff617143ac896c8b8b06f401281bb002e189c42a88530b8a2294433879b0efd22960de81b917d9219e01481b9037607f490f91b503c607340df88530b8a49a417d89e290ab06f40dc87db12f621545f6897690ab00a40de81bb03fa498412388530b8a25ca313c7db0ede189a3edc1bd004a06ec00b879b9d1602123c2c1fd12f51dfe01481b913ce27fc0df81cd23451dbe42985c48eb300a42f681bd0bba06e44dc81a910a617141d789b50dda264c17d86cb132e0734915924504e246c2392c017004a0212356c1e9235119d6a5889768b8b06f418094770b89189e313899313ce0d344fd46278c4e0d241af899a8c4f26e41a28a248b77039cc9c44b5a25209b48e84029805216ec25a8627128211fc49a465186f22872313c0290b7612d42fac499090629722f5d91b06f517a63f686a08b7700a42dd97b48bb750d412145bb8b7617742f286430bb5178e241849b14c1176e25a98170bba005c9e498f921f116ee01280171bbd140e23b848f12690d0e1a198ee896b027c34684b4805300a411c40dd8ada378a014c1bd037200a45f689c08053009400b80dd060e00a44de85ab010900a606e8307005216ec4e240dd8352037428189708b5706f406b83730551140e4ed81bb05d616ac4eb85030c66477c93992fb042a26422d5c029138a009400b87fb075e26442d589bd06e602122d5c2470b5503762ed8029138a06f418089bd12e2091c4c881bf01b9176e01489c50bc6176c4de45e386020cec01489c5037a178c4de82ab28ee277c1a7895106062cf22f1c029138a0d1c1a489511c0e277a2edc345132116ee123899112e216ae0de82e3037e470a014c1bd037600a41b3833102f60ccc3db8301075d00a60de81bb1d1625442f685dd137a00a490383310666277c0bd87b706c20ebc2d585bb0de606f443391ee8b77277c2d58951137a0d842f685dd0372041442986ed12e216b692291ef03ca43822d5c9bd0d960c1c4ed402986d6277c4de81bd03763a2c4a885ed0052177400b89cd0de6036c06186cf074a06f48a681b9226e52c44e082b722bd16a600798d528b9169e3e087b906ce384419a425784ae0ce22bac7e12e9115a634698388aaf0ddca2644f389ee549a257c3350662125632c969888f71cbc39d87d488f3057c03a954288cb549c5f793fe88c7138c26892e6883f1c0c313441989322bfa1e4d247272a26cc4ad43c782fe061c1be816487831f74b30839c877f5c3c1ddc40307750ef6007876b0ede64ba1ddc41107f2438a1d8c5670afe15cc74c43a18a3248f21cbc19b0332065c594402b813e08e2013c09f060e08e200cc01921a21004983401987ee0fd486e400f801e634c00c84970936250a010c4012589006601580210032009a188c3070485009e0348db31456009c00783bb077a43e43a583a0805700ac4c58311124900ae010802b0bc6077c1df83b1072e36cc0328a2b001e0eec1e087430e96042490243b180ce24ea1cbc00f1b660194515852d004e36cc03383b1128624ec0e68929072e41642ac8e0c877f019c49543b1804e0eec1de923107ee48ba1d0d0bf07170fc4860437fa1820fd4865430f87ee103496c42e7b11e4332015c00f1b66008400c885b06fe0b9c51c802b001e216ca64852d05fe36e4007802707760ef41e083a10c5e1cfc434402b801e216ca648db90a5a0bfca6380e506fe0ef4013802b07760064083838b01b6119414d829f2f2a0e8418780271b660eec26784cb256e4164729438b801e0bfc083830f0206216ca6486831b7214b438394c701ca072c1de8395004e17ac015802107760064c2e891b04c60e2cbca83a1099e3eac72a43a188c629ca1c5c00f0bd6176c39f84230eae1bca1bfc39729910b9e173800f05fe0ef41e095b5004e36cc2ed83bb0bc60dfc1c5864325ad0e2e013800f07760ef41e0810714ee2a0c31792d525921cfc1fa92e886ff003ca6385eb00560efc1e08e091446098c1bf8a9907160cec1a18341154a1e6c4b3438b804e36cc1de83bf25be298c2ac8d4086ff14b442a42e781ca003ca6382ff077a0f04ada80271b6617ac01583bf145614b454c8a77061e2a0c704826330ba0b9cc128966861f))) (q (ReplayFast.packedGroup 6 0x5b3a4cac6a30d521aaca468f989327411c7a18f9b09ca180401b80a70d5657f24c8c183131e064408b498d9cf239cc2af8e809317121c5a54989837e31e22b5c98f131226342b2898b088215643e787c50f7a16bc2da808315ce337c681856b091233fc3cb965d1e26138c7f08b090bd1263e0ae82a4931b262c2d785b119f1262e4c4855b0b6216d423f8cdc931316bc67485b519b6121c571492399de157c673477b8ae2156c67e456b8b5e16cc2d88cf319f2128c67442a58ad615640c1818b02ca597c3de85af0eb2248c7e3898b131233a473d835f06b21dec6b682a51bd1262e3de85af0b6233e474c835f06b21dec6bd8dfb054b40dc15288e4931316bc2da85651cba340c5b484891d422624809845f1ff61f3c3de83170d412626b3d8f7f042e40ca491c56b0eb216bc2d985b10b6a248c72896671c91248e2b587590b5e248c2418b4c92471d6449185af0b6216d42b28b3e924716bc2d985b11d1e3a642518e7a8eb316d43ac855b0abe2336722848716a51d662d885b50ca2121cb494651969615c45b1456b8ab21f143de879c88831d642d78441119a35542ac818b124619442b548cd8b6216cc4c484bf0b5e11043ac8e2719aa16d4a0f88cc931315643e287bd13121e5c49149898b6216ccc73856b0b5e16c422087591c4e33542da941f2cfe25b410c897f0a663f1c7cc815d04ee3c4a4bfcfc31f2e057413b8f0e919b23344b6cf3b0a663cfa4a5cf4328863be2461cf01207e1d2c78b4759888215640c585b10ad6230c32885b1088225fc46185b512961d6434d941f12d91a6e2d985b12cbe59b4c73869a8eb311042ac87c50f7a16c4b378f3b0f2e59749e18f3f0eb23be24a5c94b0ab6334c0df8c609297252c6684987807a57bc034497f9aa6156c6a8497384f23cba491c4410b5e16c446189231c4d25b62d88f3f1e6a58f479d494b837e317a491ce330aca3852461c8c30ae2156c71648cd837e318a461ce1b0abe384a452d6d11f351e1681b828f1e7d1d6629984cd1c251c963848f271df209e477f4709adb23e9413b8f4e8ad711042d8856b0e1215ccc434709979e156c5e5444f802257ba220c709089e110481047098b6216d4a0f456b8b5e16c42b58be517a2158c5fa456b8b5e16c480e856b1c291b7e17f870710b61d5430d953327ae04649d7943a8ceb0b6c16e82f704c517d6367857f0f0517762d58750824b2444438890f115604922d3c2f50b4e608416c87b70eb1170e24384891ced16ae37386df0b89140e0ab93ec895702a426884aa895317fc27084510eee504c47b40eb8e1203ac284433588ae5d3a012c1390ee2594c19a88951016382200bc247095225cc014821b0476140c0128017027a0212281c94b06e608e2254c4a9048e0b7c2ee82e5131a634c46144a98e4a091c254850304ce08ec01485c30ff616aa2e1c8cd074a05e44b687850b8516ae3db87ed0b5517b6147913a8bc71d94bbf45dd837a06e433a45c3837a06ec92f91b304f249da281c4a90bc6091c13385030fe6512c2f685dd0e7e248c452848f130e25fc2e186f28bc7099c2f685dd0de1140e4c485e30e4a26242fa82470a0625fa2fad57f0be9212e0fe884b2ad126261238922930b1ff4a8c49838bde04524c0c6050de525f602f970a92f715b4bcf497982721dc4ae684bb066925de2da85af18da11fc64149758f6e1f0c1de86a092e3072ca45861b084525be8f7827b238925ae04e802c845f0ce40ca822f29c5189e3ae862692d35674238992c92cf1224bc747098a0e545c384826092cb441c203935292c718f41de84a7027525863e487bb0e9d187630e9900801f003c544489f801e227a315c00f0c5502de00780b6894f003c2534137801e04da4afc00f2acd257600798d492b7003cc894959801e63fa4abc00f2a992556007993492a7003cc304951801e588a4a7c00f2de9253600797169293003cadb4947801e54e24a2c00f22ad1a1e00786869287003c6a64941801e4e9249ec00f296524ee0079444900f003c40347db801e4f823cdc00f277517be00793b8805b003c01645c5801e17ba12bc6312ba5091e12b8029043608e43cd85c513260b8c3ed823b0bda06f42ee81b9074a250c913824704f2266c91d836b0de51f6e01481cd0f3717140de81b9132e2504a5845c58b8a095e014821b004a005c11c825701091716014821b037a00940dc81bb002e2504a5882390fb624ec3cd89e7037e171249dc01f002e0c2c2e2806912751f6e014801f002e278c0df87db13fe07f4034893c928700a40dc81cd05c646824a0c029043608ec49fc3a50471171601481cd037206ec8d0919d05c6171249ec1b9037624f48ce482f814e1aac417493d837646cc0f493ea927706e40dd909f042a24ec0f281ef21cd24ee0dc81bb2146078c8474937a44662bc83b49358312372a499c5dd0bca19121a1c7dd068503761ad80dc8637066c18d492d86b23792495c33b18e9245e48b909c8b575ccc11d4257860216aa098c13104ad192635d864887cb02741f2478181721e02458c2fb116124a62fb8f24885b03a421649278e025b92492c0732b2d0f8e05883e29243003c10d80292995246e3ee97ec922f07bc91b456b8afa15aa47dc4df317121563f197f28eff058c6b3476f8bf6199a2e2c02913ce07f44c9423b8052086c0dc81bb0b8a) (q (ReplayFast.packedGroup 6 0x14d629a8ca88a6f0fc41fe8ed88a6b32ac2af8cb0883716c42d98725097e1e1478942a58c0209e436c424b95762adc2af8ab8836f1ecca02402f883606dc088802f054906de0178423083a092c0db8fab005e107429a840d1da114d6017841d036e3eacb4084c187ea3eb2125c1eb04951106b408ffe8837092c0178423083a06dc0f38f43067b102479a42a58846107420d824a819b36f430195512f6503261798da8805f00bc06680c90ab21f143de879d054a0cf41539498867b1f1406487bd0ab21e74152802f036e06440c1833d02350a9606686050e820a9415186f0805f156422081b7005e116c03a95988633070408b42a5836e11042ac83188497092c01785af0b620a92254c5c31c7d12962d785b3313631f220dc1cb2d3607b476442a596ee31e42b08c76849703342d785b3054a1334260841b094a092caf18f16894b033420d82a5099a5b0220dc2a50992130426687c501921ef42ac879d019a06443e58f091fca0a9c0848fab020e3b6419e841d084607b40e58f3505b64ec47c982b704d6307a19ec0cd08821564302873f0de20c662f3968f08b50a96066965d036e3f8427184d51e26409c0838ee30382103420e41b7838e033606485590f8a1ef43cb40c9805e0334064967c819b16bc2d883b1019a156c2b28bfc819b16c42d783b117ee15c45fa40c9805e16bc2d880c917c62f92064c5af0b6259d2017c5af0b6a00bc0db86d701921b446b640c9867a06dc066902301920a3c79d40cd836e1b5c19e80c9088215ac09e843d2cf65a3cb4685e7291a0a9418c80cd01523dfc10a9032863315640db87bd0f8a1e5c36b8f4d1e9e1ddc3ac8318819b00e430197b3110e207c066828f2dba085482e42a59fea3f847f88f350eee22020dbc33d019259740db84cd09c6404cb468fe0836f0a94b2e833d019200bc22080830ad616d40db83190836129425485372cfe5a3c29a882a8a6f16d410a8535105637bcb4797831ef914d61bb8b27090e3772252c1b706320cf40178f3b2d1e5a342eb85e71e6a1bc42dc8f430e7e0f7e202841c86330cf4064802f08820a9409e843d0b5e16c42da8b4d1c7e39bc73d858506e222f46e288df0ebe049c24483191e763d34b47968d0c961dbc79a41b7854a0cf4017856b067616bc3ba882b2d1e3cec81081b7042a35b47be976512fd0cf6252833d0a6a00bc2da83df0d361b421efc4a5067a14d420b85b10b6a25b41ef44a5867a14d420b802f0ab21f143de85af0b6235b47378533094a1a6c81b967f0f2e1ddc73d453581921334b5686d6894b0cf420b965d12d90cf6017856b0b5e16c4252833d0ae215946bd81bf19150cf6064802f0ad60a942d78535067a14dc6c381bf192914de2d783771a9606fc62b433d867616bc2d885b50a6e06742418e511cba358c1b8828304ee370419e839a8a6f16bc58281bf15a114d6252802f0ad616c42ad8535160606fc56745358ab600bc2b585b10b6a121c6b081bf18dd12962d785b1094a106c73744a5894a0324017856b054a16bc2da85350a6e0c6425487e906ee23323f4cd49037e3152254c4a90da335742438afe89530cec14182770fd221cc4318faf0952121c5a98371163912a672283711b7d0c6619d8b4d1ada39ec141827706e20ddc6e28de906320674a0e839a894b00bc2b585af036e26246b641b7805e15ac2d8855f09510326017898f0ad616c406481b71e263be42528f0f0a6612a66b581bf18ed1296b3d8efd042a3c8a20dc5b10b6a0f7e4c58e3c836f0324017898f0b5e16cc2d885b52cda639c25b84a51dfe3c9c35185e71e1a06dcb4783b51e1e1c9477c8d691ada35ac6ae86010abe0f7c20d944e819311044c780830b6616c40648f1331ce12a2064d03f099613247938b091e1100be06482a50322060c017898f054a032414e965d05460de4133813d0382107481f8423132e1b442fb81e701891b460c887cb05b216bc2d88f2d1e7e3cbc26682b71b5636942af8da683831cfca5b40c984ce263c220843d032216bc2d981830b62070436b80c9207e3c9c2978715060a044c77c82af097e3c4c35486d12bce3c22368c5ff29b25eca064c8c303821b5c1338183131e04f4220843d03221ef42d785b30f9616c42978715060a0324089874f1036579c44182af0da2501425f86a91fc1230e0e086d7131e110421e81910f7a16bc2d981830f96230c40d888311e614bc18281130e9e579c4ce8f4e91e700dc7a748c38dae099c7b946d7931e12a427284cd09c640dcb588ff489533c9c26584e11e265ac478441c1931e07047958f2709ae3c5a0e0c4410306263c00b80830102099c4c882df054a0a5436b898306e60de42b5813d0b5e16c425480c91036220c46190471e9e26342d985af087a1f3c3de989b03825ecc1218ff52bce1a82461c13d04ce0324a2f88f3132a1b4448e90430b5e16cc29288858a3a399a254c98f1df240fc79395e7132a3c2401d84a91e451b5e220898f010610f43de87cb0e2a1d344c98ef911863c9c30084d7132a1b5c47988852f66539c78449938f7a1f2c3a68715027a110421e899309b2265c4cc8f4f006e033440d8883133626767fa86030795266e3de87cb0e9a110404194e69333265c26c813d132a1b4406692ed007200dc76495e71e691b46a2f88f30dae1b443008f4c932f16cc2d880a50972) (ReplayFast.packedGroup 6 0x1aa415d433d8bc21bc20e8c18b0b5e16cc2da8d6307b635d20c5c18b03a204240e8818b067a106c3a5904a88370cf41ec81d10b3a16bc3e598a2867b131422083172d02107420d84a5081a0cf2252c5b30b6a1292262c5b30b6a3ce418b9681083a3b242068f35094b5a742ea8f7a88831104786828f201d106e2208ef5051e3b1219ec4411fea0a3c78441d1805e02340c8818303a2045413386d730260cf40e884410ad63cb434d840b1f250cf62b58267005e02347cd833d30263c5a0e8c18b03a2106c0828f16883716140e884410b72106c79384c5094916e6082818a8b0b062c08281d11e2e11042da841b207e13c4ba38f0c83a3167422085b50f0a0cf40e897470b0a13c4807828f1e711616220859d0f0a131c252c5b30b5e399c2da847f1c75074619e84410f7a1f2c3a681d109490cf62209047051e3d0a0e8c7bd08821f2c3a68709067a062c13381d12d763dc20e8c41d03ce3d0c1ff81d0898310242c24441867a062c017808d2c3216e420e844109821614204840d1dcd1306220833d005e02343ca94d5031658642b582670c121bcc35a885f1f3511062dc841d067a062c017808d2c321104af68584888316e420e833d031600bc046961907865a2c2048440867b062c36f86a3067a130414496a089831a8c20e86df2d020fec7e0433d8316130436f81111e861a8c20e833d0e4b00bc6cc808c8dbf15ac133802f011a1b7c76a8ec91d9e0a24c098ec48dbf1a8c36f818b0ad6099c017808d0e4a1d5481f810930263e6a3aac4c103160a24b438fca8e4b13040c596871e851b7e351841508391a8e26085b98b72062a260c6a31e9e3f54144856b1f4a130479346d980aa5922351c6a30ad63e3c798828f1e0a130605884c08d470a2c36b8f35051a3be4351818b08165a5a36bc02f2d1202322cec4a12cba597c20d44c184ce00bcaf4808c831716740c58fbb0ad63e2c133802f011a3cbc14798131e010c66011820e831716742b58f8b04ce00bc04681910b661f2c2da86b50316107421181cb05b64ec4130801d0f661e54b3485d50c120fbc2608faa8317062c0c881830631062e302859d0ad63e2c35a81bd04ce00bc04687d30f8a06443de818b0f9653549d890070db20b6a2b5c59d0ad609d413982711e9e3cbc36b81091df11b5e36b8ef90dbe3d0a36bc02f011a107481f81091e86366419e456b848a15acb5e856b04ee1674797856b04ee0304122802f011a1b5c20e87252c3222941ff81d1082a3b2236bc0c1048a00bc3aa808c8ad709142ce802f011a15ac36b8f01207e1d56a2d87248dbf00bc04681050dbe3cd430383d28dbf102c76446d7805e0234a6a859d0dae25cc7dd46d7848a00bc046816104ce0e94b6a837a8d4716744a5456b8d4615ac79846a38b3a3e9c3518f0502123f2c017808d083a36642048fbe8d4716747d385b984ce1d04ae09588894b16bc2d984a5313629b4649459d8b3a16e420e81eb084516e62dc86df03821a8c36b46df8b72181416f8267005e02343e987c503221ef40c587cb11025354c0582d905b61ad480386d9ab3625c42e283370e7e081436f46a38a2216e416f819103061f2c35181cb05b62012351c5b905be06440c184230c0a045c2dc82df04ce00bc04687d30f8a06443de818b0f962204a6a980b05b20b6c35a959b200e25c42e286df040a0cda2dcc59d05e20bb416f82670f7a1f2c35186d9016216e401f81070fd21d44017808d0f7a16bc2d9818301b605841d78ded1bee144c6ff45b98d461b64058859d04ce00bc04687551e9e3b2414081e91e6205842dc4755850a07bc77a459d84ce00bc046859d0eaa1a8c36c80b10eb23d3c1408f3102c222f408385b981b6011c2dc48bd8eaa1a8c017808d0eb23d3c1408f3102c21b6405882df04ce22f23acc7550d461b64058802f011a167416f8267050a09f47bb8fd502c21d6445ec191030622f23acc02f011a058408380db1dea011c1fb8ff48db31b643ac8fa48eab167421181c1005e023416f826703221f2c46182d90d6a233406087b30f2a1d52466c2df0f96064446182d9005e023413388cd30263be2466c5b30b6a0b7c3e5819111860b6ca6782d90d6a099c13e8755005e0234b2e85b30f2a3f2c7e08fc709e225da461c2df0322060c402c881022d16762ce88048eab1ef43e586ef13021d52402c2df0f6600bc04686a30f2a16bc2d881630b3d1a8e3518f4f050e3be2351c283050a3c9a2cec2df0f9606440e582db0366099c017808d0f7a16bc2d8965f11021b64461874f062e578c466828504fa40dc7d2900f1fea3f541dc80b12a42184c301816104c20c742cf859d20ba1a8c7c48775087a193c10a8804919b220436c802f011a099cc098f2c918752dc16f87cb0322072c16d88810db200bc0468267030623347a78f2d050202c44618f30919b0b7c133802f011a06440c1828504fa3e947ea80b11187058445ec0db007e046a440c2df005e02349d894d52d2a3cb41348f308fd3411c1428f42836f029c0db4291842a0a423d9c7b30fd23c0413e8f048fd30a0c1448fa68f673cbc77c827f1e611d661428f2c8db309bc1358f4e8daf3d0c1418f168ad715ac7ea82711f491b461bb82428d373bd413c8ece8b87177ca9945b99d9a3b241fb8f348b0b5a2c2d985b51fca3f6420a96571db115ae13c828b1f1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x288e165819481d7202c0754a2189c61f2a50fc7cb09ce529a4c9c76b0b8924ee4c98dfe87ff2d7c49d8cf7241d0fce1f991f107fe47e21f9c40907e6480250dcab5164e2d34bdf8b5294332d4c57f8b511626031c58e46518ca2156c2af8b52942b003c4b04a0f835216ba506c6611615282e59d84851699282625294808f271e4c0ca4a05864605341c04a039406138c27292d294074b3427392f8940313848ac49ff9cf23a042bc8be893fb2ffc2b88bfa93f7139c272934e93f3137426f84d926b527de30e83ea93eb1c3c38585c48aab04dc2aa49f3841e179c13249f18cae06524f7c277253127b6522935293d31cc439e819493cf2274b3249e5a41647d41fa91fe93c74214905840d23e92786c2b8afe93bf13c437a49dd8646064239bc7370e9206524edc9db21a60fc486849db87fa101c98049d9880e4b424ebc17f031a22940894505a17a101c95b405f80be141238ed0a3080e49aa38cc71913ae4cbc38e932093af1c6c38f932493ab4e7c98383ff2601274e9b9933b21de0fd487d430da506274c18690a893a70fd41fb90ac939f274c4e790dc93a7273c4e8c3fd2621273e1fd841321a527364ad874e936f03dc0818190803300644db93008e334b0c95f87192575272e0398a40939301c404243b7876a0edc98649c78c46383a4e2d08b0826485a4e1d70708fe2c924e0c18702fe05924dfc7c10f6e1d3a4dec9bd20fe104c8fc49bd880a101c84449bb82b2053c0c849b993720d641ab8bea937337bc1b18bbe898301cc6b8807307be054c02e84c0936f4c4420690d2936b068c9e549b3a5860a3c8a749b18bde1d524d7c4ff07d126b68f5840d20f926ae08580f90d6d26a608580f90321269624c8d4a934703ec086819093430a1c8f7499d8d6e02224cdc1230eb6338a4ccc0512f89265e3ed879684a70e4c12986b7005926562f7942e93270b946ca4991932260642418cde93232b84573498f8c0200dcb2c498d982211fc605494b9296047a46ec6fd11b9262ec358b0493130a3c992498389e209824b1d3ff10b6185c322401f803a007c00d863b12c525fe34e981a92fb195c21d454b8a9624d246fc8df15b125de197820e92e725cc72e848316d125ce24c985092df30942418ac08bf319341db85f90d52226ca1b496d8eca04ea4acc393077a06524a5c5250a3a35d24a2c3070fee1d4209ac1350059250e1c887fb0ad524ee5af828f04ee4aba445c21523b1205ec188483093231c2282c505102d021e02180f301fe1adc44580870292014a290c7152fb614842b8938a91e730ac6139651183d237e24c8caa91bb073417593f0919b05fcaa748c3872a03940c848bdaca61afa452c0d301b22482446c88d12de446a23ac407286110be217876d153611d2447c2f730b9169e12683670b4d222e00b86b70086251c043418b8afe062a440c1ab01ce619242fc3671c41206e30197b29033248411a4805844622523f4c05d00b20642255c6a909551f56a58977709751f4e13d973a8f9f16bc0a481908f971f2c3e7918709c245ba3e7c4c9099645e23e5d87d23291f1634093d908e25f7a3dec07b03211ece38397c6838717f40e1422f9866307c08f82e9184100be017822e8f6300bc4be461d805e18722d4c02f0b5111ee017847a8f0b00bcaac4759805e2eba2a4c02f0a911d5e017888e8eab00bc699474d805e4f9a392c02f2c6519be017866e8e1300bc3d840af805e02ba36fc02f30fd1b5e01796fc8da700bc4ac46b7805e60da351c02f0d6d1a6e01799208b7300bcc8145b5805e4e6a2d9c02f29f516c601799328b5f00bcb94459d805e501a2c2c02f2dfd15ae01797248a6f00bca2e4519805e1d5a278c02f2ae1131601795aa898300bc4a244a5805e56c2220c02f128510760178d9e80a700bc0294233805e08ca1efc02f28510f6e017888a862f00bca2041d1805e24ea0e0c02f27e506de01788dc815b00bc0564195805e1f520c8c02f0329062e3eb97ea830704843ae8ce2811b11c45d2402f805e0f7c046802f062e16d4ba383f10806041c7ff408d805e023418b85b5207e5d1c1f88f0c811b00bc01c8317031616cc2d885b507e21014201808d2cae3ffc20e81c1201e139ca0281b7110e3e5440f84bf1ec63fea046c5b50b660c5cb2b802f07e21134805402f830600bc0468459030632bc18b4183862e06447f281d1030600bc0468111007a01a400d81070566058cacc41d1862e5a047ec844107b607440c585b509322bf2220c3172d023f640e8818b0b6616d423f8d5e884717842ec8642832314440c884c10839106e28c8e6a832316d418b974707f23f620c1c317031606442d785b3030616d4b2e87251fc2106c7ee84a508465d1c7ec84c50a2213c408b845f322a38ec72484410a423932262c4230e4a07047f244238e4a0c5c2528fab083a108c0f596811fb23fc420d8fdd0f9e1ef42da86a108be1a5c63944a5acba1c947f08317031604440828f351fca3c2405496c9006e1b4c40d8837094a1c9418b81111fca041478496c91e6a062cb2e8fe101521b4c40c88970b6a5d1c30287411fb25b5cb918f92894b107421181e703891106017808d0b5e16c43729620883700bc04685b10b6a392a18bc02f011a5a2418b841d080a104c76c4317862e106c29b8fd888370c5c017808d2d12101c29b8edc8577) (ReplayFast.packedGroup 6 0x4c7a5c1cb83051209c48a44b83a54609dc8b34a83aa6a2a0a260cf57098125663f989588ceb15fcbf2462781ca19d21a4c3490c4d17d61b085f4824b159409246d383461b4a54cca99170527ee26f89fa94b7063c52d42918bfa0a420a0c7e30281095e3ef825690d716044354df78d7a37da0cdc19b287d10be342842e9aff1ad4b69488f81ca223a23cc45708f125c60e58970868f159c6bf41af868e06ba6f6c0bb3275376e1a7992290d70d3c4354949b01625224a8c23b12a13336144828b22bd29be6848ccc887f113421f92e29497135453749f99bb627e45254ddba69e4d5427291709b2744cc9264a81802e2a02064c0c91b260bac6f64c5585ee4ffa537c4db14dd106620c8d6c9743315470e835506b62e82545ca8b03720b52628ce2518a20bbc1768c6698a331441788dda9c4b308c1768d4494431334510934c9c47177c00d93d69c3b352c1b08bc298ab2ff470083531b0d11ae3eb846a92af602c4ab4c3998fa30e462a4c45888e4b82442c0b90321177631d87f3113e17721cfc8851cf1087e10f839e96e71fcc3a74b7196e231141ad8341189d2dc65bf8b7116e5384eb80916523ce09dc94f4c57992a2de41ad8c56953719a454d4e118bce19645518194950324f45404e0f92ba2a7250fd4a7143e52fc3e5441b8a3e149420d4e0d894a1d5a6fdc355182d372649e8194994b257418b4b8199622e046524ca3997a328a5c1cdc91706333a50bca17199137e60218f5c9bef0c8412f4df5932609926f9c7e927ad37c622190e49bcb0c8414a86d69bc314fc2cd4ddf8d365622176c2ed05e6047a684cb9306b634226ebc3412c112e061ad8b809ba71d9c54e4dcf8dba1b8c6e6c93d0d41372e3f698d90f39285ebea8d02942761dc5098a169b930d541a98b949b83436420993209b7f36fc0f781e9234536fe83e81e3212536f66de8dbf23d607bc86e4dbf83e207d483e4dbda57e47540f990bc99fb33f48ea91a303d647aa67eccfd03e2078c9204d619ac2148c28f8d00978f2f1c20883fd261d36e663093fe9b67230cbb494b08bd717ac1c24dada5d61a826d4c3fd23e1369e84a81e320fd3696179984a9b4350c485f4d9fa3b64bbc0f990c69b3707bc0f190989b331fcc350867d0cfe16ac4b04d958e2214ba6bac1cb03b625c609f89709ac333b42928ce89abf177c2f38713036d3536aeb86a09a831b2c3ad83c09a6718745244d2b8fe61a7439a89589a17150c2cd4cf98aca33e267ed22d03ce4afa5d3d5bd16ed2e7654c8b9d06b22e9a67bc337069533ce1268330909b411453c4095812a2132678d0c925ea07cc8ee4ce3870a0e04515c24d1455337e2b9857116fd337666e8b750ade2dda66ec573305533563f1989e947714449fc982887f30fe451d933507f64d421fcc40307f238da669d22f23ae079c9674ca983d607c48d24c8b83c64972641c6830aed31d64ad895898670e4c0c8422f986608ba638c23b001e1e625f7cbef04322fbc10a927e979f1fb435087c32359271663889c4949b2f3c84547d182ba29341c247bf8f7e1f443504c71937a0854c3c4bf78ab62fda5afcb5f235d2ece5d982150432487a637cc250826101c96749c5938a2f3c209929104264cb25e7cbcf215d31b693491d5042a4b02630c7b92c81309685f8bfb880a432a5f9cbf320ee085c83e4bf3842a08648524befb1c246fa5f6d1a72105293614d8a4c8dd717542f086ea97c7175c1ea4bdd80f6268a53cca7912a52f3e10990de978f434c1fc90d8977f4c8c9454bbb870a0e0414a8a589767467410b91a2975f1e2c1c04ba5a4ea084c9604b5fa44a084c9214b3da10208548544b258bde00b405681169543613c20883f9210128d651a83f9080647c21a5c34b15422ecc1a68bc695c319640ca4acfa52e58442ba4ab78e661fcc0dd95f512b21d3432c96e694bb0e4c1948a5c954f30ac23f8c24935f1ec44d78190919f482c0fa9084845f08bc08f82f3119d2a9607387129547185c3894aa1867e0d645dd434b86ae0d8c1a58dba953b1fb43cc4a9b8d3613c41584a9986a20d741af8bc6952b1af41554a9397e6047a548c6b72d552a2e4fa82d8951341b4203906d07fa4cf48b584d326652a1e0bf818d0136046c08b803f00d12a1612f85e72dcd29a6a4d935714d12a0e0d483911f66518c5344a818cba171253ec07b041d29ee3c9813094f3010c08c4a778fbe1ca2539c5ff0c06624490d46ed8c0a1a6c3764a6f93f24652536c6c9288d29ae8e485a507ee41e2534c61b0b69299e126838094c701d432e4a5f8f921eec3a849d993b2433205ec0bd0d8d264e1c98195036e264a4b2c9650822100c877489dacca227468549e78f82297a255c4ab080e4a548a892c925a6029c355991d2cc912ae85f90652162431486789e7095528d651a91f493bb27743374547864e151c6784a61a9a21d3c38381e094a719645294a5f8cba27d252ec19114b702d44c14a598ee25de252bd7352f86480252aca3f0b61294e192820a94a31a8ca4047c5912a1f12526c339070110ae21593d888cf017c23381908f671fdc3d94a498f620fb2523c0230141290e3f481d88f271f0419082dc8f1b1e343c94a3f8f820c8416c402f849a00ba51cd1e3238609ec88c49efa3c227bc8ae4a2f8fd616c2515c2f72a89289e4b881de944b06544b889f503bd)) (q (ReplayFast.packedGroup 6 0xeba0b0c9d30432006208dc681208a35c2057c1190aa2227c057818f02361d4c547946d02c205742c28e8b1d9d0586b2687030fe651b454780432ce635c47228075046a2a0c11c8bf9141d046e08c8551113e005c0c7820728c6046c0d189b502ba29e4c148081177e302460884931579046e08c8d7100ea59cc2a8889f015e081ca3198d9023608e449586830fda08d43e8833716e225a44e7411b835250343fd88eb147643d205ec8cf08e502be05781d5017a1544121823d03523ecc08d80e318820fcc11a40af877a075405e8119031e518c121823d0352233c0578607077d02be2118e330fee214c0dd864312b602bc4a283250f1655dc153947102c10ef60ea940d0485063e0c0818f0235075600b80bd023219a434e890710b63ecc1de81d50471241e08c82070aa202f444f869d28c6241c54f893325e62a1a65dc48318152a7e34e86690352233c543c473102d2a0e3e087011501241e31d940d1d4224ca44fc1bb008601ccafa85ef07bd02f605e86468d5b305460182e5180117761d48a53032902f62a8869d0776177411c8235296a181c35680bd2a4e0efa05ec69d0d3e19a405e871127fa545c2a489688d5b52d430392f3077d1776a318669281a06a446781190086539c1df455182fe51fa1ddc01702321ab42a84247998212644838ad4840f0eec33482070ea651b483a82470b0b0464a3193af0346035c08d8585153e5e32123c5dd0486081c1dd907528da2a3c33487f32ce63912103c1190bba091c1dd8669040e52ac121863d077a004403093c9077d0ef63f98c411c8a531c4f583bd200d081e08c85dd0472091c1dd8669126608941138a830346035406b811b0bde081c12187f30c7a18ec44f8e9b0ea124ce11c8243150e24ca541c1190bba010c11c8243150e4fb4499c69d046917761dd866928c606a47d987f70bba51b42c290748bbb0eec429811902ba1772467c6191491197623989908bbb06a408d80e31f66310408c80e1031a0eec42982470aa235c403a9399054e27ac52f865d046a177411e4551a93a046228fd5a316810fce52f860530350eee1dd88cf126608e42a8822b0446518c6b083f304864ebc63098d90bd2338c67b8dbc87e704641f980470aa2091c28f81a312a6020438b451f808e59ccc7981de87e70eec4678d611266147c07282390aa20eec11182290cd204641ef807512d20fcc186821513a5147e499855107764bcc4678e550192147c29198a91bfd24ce1dd81a91f66046c2a892f32f1a175465983f88aa341d41ddc5510c3622fca5a86070cd2046432383bb04722a1c1ef807512d20efa2a8c64702321a7449983bb04722a1c11a85510d5b068c06a807312a5154632381190d3a0eec11c8a87293a08d21ddc69d023206a4a06823715061ab476c804329ce05dc1dd4207840e08d2171c2f105c632ea0b0c773070605842a84edb8cc239ea76cc247109936263468d89013e63da76bd41503353b56239809d2a553afe75f915109be4b4a75bc56b0b891ab635692329b3f1a347684d9b9b36441420290e89b37104c2039350919f367c46781f11d6d2efe6cd8bbf0432085493d4d9b9b364832768c09f046921ae0fe886a9c47088c34582390b4e082c71182089d9f08d411c4ecd88b63b2e03a897c9d93167c22d808a8d17088c3454ec5832a18743894ec3803604ec3f44ec1842e08648d94ebf89b613748af4ebd8c0a19025d2c6550cb20702169cba523c10ae61d483a714a60ae4c0e93b3032a0b4c4ee4ebb816a099236dc13b0f611b56bc6850c8b9f1b6c2e786d492f719843ec897a9d7308dcace4eb783de441275ace0704853ace12286c69d63081411c4eaf80e63ab6113982c9b3746ec10b91e68d5b366c3564eaba19e3aa6c5b91e29d4f078c8304ea58fd254aa750d2f32f1a642a74dc7390e5a3a6a74ec56d16b9141ea9393fd25e6141c28486232f193a6e0e8869b13013a3e3fb8e8e9d3343243bb90cc8d5b1ab48424e97a0f642f410c90cc9d2702e419b4e8f8fe6090a4d9c9b323a93a2e3fd96e29d1302d41314e8781163a163fb96e29d07253c2364bf7876215c45fb441f8e0e107a525ca4b13f139aea388470883f1a1c20f4e619cc20fb272ec905108a07e25a3c6a1289660e2442d12123e51216442848516d2122472e4485890a12745a34e6783ce4c9a20fc41f03a1386e6ea8e1b06aa3542475c8eb0d4124ae11c952d04852236495888c9cc72e0c8f54e61a8b2187272cc68d308d395eb1c847096db647caa0952282b7056c0a8819094431e2c2b54a1f82ae05340c849e78f92279a4f2c5d529b922165b68ea1090e398205ac0b511091f2e50f87cb09ca28821f9c3f313c92a7e2ea85e1153d3956c6892d6883f075c20f454b8a963832729d8450d6a30ce05c80b51866097a726c9f10871195e3298657062e130a725c7eb0e9d27c632989f09c931d9c3794d499ada41646a44a8d8ca6195c39b4491951a124c2488ad29c8f5e5cc9b8afd090a2c12722c5b1144d353e1b183571a9d38fe32c865513d119c633888949c7b22840ca4e378a8212f2719c5df0bae190a338d5a30ce1299e1598a67055d2cce9a8918b09ce4e3a4b3cb2720b22d3212ad79116665e444b382549c5b253c2394e2b98ca2b2424e8c629c4f161c2de8e25a8b225c24fac9f512ad3876992916509ca) (q (ReplayFast.packedGroup 6 0x25c0a387f3015e14ac3df44a786ce214a195c07b12ed0c6632c832b06321c2205ec64d10dd025e0a380bd015e005c33482390f7a05fc0c688cd012e026c4a38e1a817b051c057873f0e6614b4295863d0c76216c00b83910352214c29b85a90d3a129c6ad884d06e6058c0ae814d1bee1f2c05e9489119e3b0453597d8909b1a740d48391109a3b2405e8eca8f7b1a7411c8ab7046918b634e8958887f2184316811e848f248411c41478f7a2a04123814701aa034406b81a3015e08bc07b9777087e2882540c247028e05740c74147848e19e40d1948901c6051cc4087f9153d2886a0c899d1d160e541174a178ff608e2064c0c91871064e0c381931a6527663f6952c93af15fc5bc49b995922cf424c8c62927724ec50b46db9cc2006c00e86da927724ec7008363178524ee1ac835717f9091e1238895808635c44e4806f015e20d633489b6848f20d40a38c6112564ffc3fc9075048e31ba426c043139235c4057806f136d20d60a386792ce61fec54f47bd828e31ba38ed55716ca1712170c2e1023e352c1748d3a8c1b28841ee45cd83564d5a282c7db0f310b8649d82e105de36da21fd57f0a5d018e2f7806285c718641ee414785c61a7c0a3951d0a0a4fd417181470e3a051c0d593570d3e1a74282811314b6038433c8ddf05c6547404581632a1e51449d085cd087e123c58c45cd823e1734306471d8b2e022a2e6cd4505d234d2282c69d028e1a7c171951d0116058c2cb80d71536226415940bda936233405e42e3828e55fc34f946503561c740a395550d3e54742c3957f064a12e4b3995e10a0a57240d5869d0cf24d5c089884d0b9a296c3de883505c660545408a89184d20d60398e1104191ef611b822e8a0b051cabf869f28ca06ac38e93570a091c7607b865d8cd2386a282c1472aaa1a7ca8e85872afe0c9425c96732bc2572434e8679109a18bc2e689830a0a0e141c182371abe5a64bc589d90e3a605410a8ca68a0b51449d08ca7137214122e6c69f0d3a0acc15784f11b9e0992255d75f0b990f9603b87bc828f0f94045869d028e03540449045166d051e0a3988087cb051c41a84ab002e62040408a79128e14bc1f28990895720d44eb81470d3a12ac089949b119a19e407388cf0cb920d641a8147002e62045518ea102ba02040af8a7908b614bcbbb8895045e0b4a44ac89f044a225241acaa30d3a3a8441a84ab119a3b3a41ac14710692a8e0a389d701ae62024ebc1471d421a7441a82391327275c11a4835a93a6202356c48b091e2b9a255c3252731070e2e6940f038511d6b4f8834864b0054ba54181830236a483f418187e2101c8404147834606040bf8ea10d3e1a7405782392b8214440818235028e11d41bd83852cd62ebc1928519282e52c45518559045e13f427c862f302a352223ac1470d3a05fc7508239046a575c05781a3030259ccb7386ad08ea08bca5889632eee0cac2ea8a9d07da2a544ed4475830202bc0a395d70d3a05fc7508239046a5b9c35681a327da0054b3995c10d3e12ac130832b2eee15ac54e899307da11cc4c884751d2d12ae1858103034606040bd93a11a5a5214297859f0eae13bc3e584aa8d5b1a7c34e83dd0dda185c28c41478d3a05fc7508239046a02bc08195d703021a7c0a386ac975f0f742b58325175d051eb7389251b4e051a356c17f047208d408195d703025b9c15982a90656369a171c6ad05c6047c1758ca09d83020c04085ee9d4302bc0d4818f072214bcc4080e71521395607b8e1b8d6e35c26e3c0b10dad241e52c88951c111efec6c944b0f7e16e487c437f9a5207f46e3430f956a2d2c2b68b5280430084187837e8edf13843bb876e887f10f43fc808b2a1e10fc48396390d023b4411c460d909a1d5c159862f0c1a386c9614dfb89f215226f9c3f120d5264e4c985049b9f2a8c19085369b4f15ac1ee49a5934a2be24e9c41701224f62186c9d3061a08543954d998fe624aa222d2e50889285650a8518980f1e2c23d4a15802e19f433f8a149327264c6008dfb180d33de3f980171b9d330639780ae89270cac2494c6d9a5a166a62ec0171b3129365f98a4c988b1fcc00b89590dad2e8639f80ae952b2ac424c8ba0950f0fc487e4a81a13e2a042038a868fa32a543e84c318c9e21ba5dbd06f09ce44223b7c76f11ed2c6e5638ad1176e2b5a558d85516362ac2501cac715520d6c56b4a0194064544500915e95c357d457096e6984309744a64021a59e008485f4c098c9e3dd25b8c07908712cf6247848b15a12a7ec6c90f9289627da543c3f116792a0e92a92fa93272a0c62e835118611116222899308a23112222d2d125ee11149714a8386be0d64610476fa84e1dba540d4311b4d299601a803b20f528eec4692d085a70b4c7608c6c941f099418a8a6493274b3422492c690df17f443781c89267433c1479064920f507c21f48f38d4612da426c69b11311f461558f5105651c0e03089568dab545c36a4585ac2a05da21fc43f31964b42199c0170726264c3e08a8109e20cca2a8c01d1d85124e32c8772877725c46f940af892602bca1a946302320eeca3287b70fde1f42249c0af28a23cf412143f3816a09821dec239054f1fe4a964207986223cc56041d5808e16ba057c1d5015e090a0eac0af047a005c0d481d50d1a21320eac207015e09520c7c1a90ff6) (ReplayFast.packedGroup 6 0x2e3c7688b910356172c2948b8b0df61fe4a8e85590a463b64b799583171a2e5425187d70d921a8431480ab8e42240c456887101552e4ec698b92868721ec1a14ed99d962e1c3408b911da3126c5554ecb89062aaa764c00f0f553b0e24c8aaa8fcb3b0c3f297749d8732443ef8c929b6719bc1978db30caa5cda750ce03032936eeacb8dba953f08e449f8e0693af275c54f4c3398561264560451589c61144066441b832a0b1c3c2439f873e106c28a4365837617bc1b240ad81ee035406881a303760d9400d80770da602b21b2c20f041a24843aa427b84f65cf20f0c3651866078274bc015003a01a2749c05101413a3616581da88174d749c6840b222139ae2cc879e9c73282c5204e038cb208323b5ca3312ee04b43b58ddb066d272e4e5812d2b892ffe22c879e978b2ffc70183631789160e2c197809c6b0b145c08190999f149c71c86611c692826bff8cca89f713ec504449389e2124c0ca48ff91fe333a0e9c61103a5399e11c82fb03b5398e291811e98db55d46364e6194fa08d272bc75316ae1bca30ec61d07d9102620584092111249e4938a20926b18fcac4433d80fa0cf449a4e3d89760aba52bc62f24a2078c442486990d2078c52b4e2d9cd625b2715d7db2e8232c26edd6991396179c4bb4db3892a24d2539d1ef26620854940411d94e60472678d27123ba085497b49f383fa376a09ad2cd08c64562056c0f7037602b44db81350cdd16d60e5813f26ae526c2da454d8e7e191a0fac1f519e10cf62a684388653175419e407b80f602d419489f2944708ac5114b8180f60ca4b228e888d730beca5893ff0f721ae46d983ae95332a645c04c039806300251bc451146d2e765ce90b9080a42d25cec413080e4a9a5c0cb9d1701389653383849c230a1c77d4b8383c6492a49ccb831272398a700d07f082a47e2545d527046a367cc2045c3a962170c5454d099c0248d25ffcd0906b20d5c5ff4dc18eaa37040b2818902523a2417b82649b830a540a688c304bd337e66f8a2087e70fccbef8dc09c0348440f19256962b1bf458a4345868a0d7c6274df1908e0b1c6964de5a6164a7413d91609b9f1a7c4f84d53842a49e249bd25b126e085cc554d4f9be243ba5f6c44717d903aea8b80ea973b353c5ce40bf802e00b405f80849307354c4c1484d8116010c4264cbf8602090a063ccb519da33bc65380c7197d361e03780a09807301460b8c03018e30525accb59023d2d7626692c893af2d744eb8c949af70674a7f80a2997b48fc73391e889a74c9498c84d322c924c649882b283eb07d488581f1210d31d603c8e2c98e302a426693f68abf390c5a884891cf9156e2af855b1b0e15946bd40bf92be02fa534c63d14d119e6a9a8678949714445254bf78f6e2fda1a8c3511979293e1b58a4e84631954118402f872a00ba534c7f318e919e633c8a68933715b44cd4253837a094a3e7c0430f9d20be13d882e97ef1f0c6f24bdd8fd631c23e6c07717b9119e3e68466950359545fb8a808abf157c6b64a0b9d5a0c62254d6b9141612742544dbb9d5a06521a8c351068a0d7c6dd4dc184c23a4c12f4da981625d4c5b2825c9a6b51dc1214ccdabf6022ca39826486330c640ca4b2d9cae367a590c09f047d2aee0a3888503e641b24d9c68d013e34d2118c2312fbd158e116823e8abb158c2ae8d6c8e1740bcba980e50ea903b62f0870b01d926864d9828195760a044d0911a85030a0413f912a936726cc66691e3051a44620cfc19f2fcd2aee141827d050a45a2557d0cf217e133c8624a33816a09724c4c98914665fbc8914341965a2abc59083411575369e6d38dc0832705fc0c94da7881e104486e4989a2ca26248f34d9ba7b211bc34483ec9b070154806409d88e2567404e4a3d969e120459d44c7898e137c98e49ffa3124e2c269937e8ca319444ff49d593aa28f49814d8184c222325a1c48d08ee123c5a140bb817600b26adc09908e52c165828b070932360a582c49b092e2c126a9c39304b910ae01680990855318e6318405080e444a66fc25d0d7a0cda031c06300592d7666f8a9e93ff2d345b4856516b927f64ff89fd0ae615fc7514a47896e0f222d7d43b0b5e291c06d4d518b7a38f201ac0350072417a04ec46f08da02749754d4b97ce366a6a4c2c5058e34d619689350321328688981e524b9318e878841326bd30e624c849715a525ae24286cb2b4912462488e2a813302644b54c3380b211ca5fec0b50e11219e43383088a2b148c28a8e8c97eb4bcc84d4be78822100c20790ec975f2c9c5a9835b15692e9e0f290a696ff0ac445e83c896cb1af4ad4432d83220cb47444ac997ce126c55a4ab79c4a4f5a551caa30afe15f46344aa396fe15ec5ba455f9ae6157c6b5455d9ad615746a8455b8ab615c46c045638ac6354c2ad8d54953f2e9c63c4a8197fa15945fa4a6ba3fa43c40f2924c94232844874456fab3a076c52188ed0c4606140c3854b0a1d158e2b785631af5288637a826101c2045237fd08d243207b48d8427184e209d437f4271a55e09c49074977986609824b6d5a325e6367a1cfc41b073d22f645e8314928f072c09f8159029e1fa43df484d82a626723dfc159029e1d623dec1db12e21d9c0e5813f03b607645218971003600744b641f583de07d4908414b8296526a0a3d209297a460c2679174812f)))) (q (q (ReplayFast.packedGroup 6 0x174e08c80170b3b00f47609742815b04b4c8380ac8b37089449f43318662068c09683930b2300f42d94569844a08e2218c5992bf50cc6182809b0346091c6a18331124e55d2198c09b048e05c407080e32a6e0c1c18281a31a8604b41988d7f08620ce43e1869303be3b3a218c31106621cf41838239044e1a82198c3070486026cb21424781a20354198830701ea091c3aa442f80ee08c4701831686630e4c09683310b3a068c04d80d101aa01bc11f4331813602ba11fc0170882254a05bc12d1b520cc204dc09b0a5a005c05b80d1025a0e4c4db80d501322cda05bc09b0a5614b40968393034608fc3168a59016e10bcaba8c6d0b360da43b88e09120e10c42b495a308f61cdc233846996e6090a217c62d10fa568c15f809b0a5a02dc0d1862d10fa16442cd87710a562964704842f2b4608fc096839308d222a417f80e526ae174c2d84469802e176435a84f1139a11a439248a98726026c29680b7034618b443e85910b361dc42958a591c1219c4c83842f047e005c4bb826108d2005423d87370f42182c4e64591825a0dc42c894733232366243ec0b7013614ac296812d0726068c43e859b0fd61d9c699487d8c5a14ac09681a30726292434485e12a4e216c296809b14b21dc443e847b0e6e25dc1b682b2816f068c296852b013618b452c812d0726397c0b295532bf657341b48371115202dca938a4910b63e1a05bc44f034657ec29580172b4625d497280b70bbe2a34329935703c23b424bac44f1b3611b46c68562915357344ba88a92c723662454d73111521f0c972846c92eb57341c980172a4e292459685df2d325cc44ba823c94b304b41c984bb2aea3784afd84b929021dc452c95290bc229243384de189760e4c6f0859b0a7a0ce42388d9914921ec42ef97df1b353666236823108dd18b604d852d166d08fe3a28ee3047d026e0d1801701363b04262423f802e18b412140ad9ca60ce204dc09b013e0afc056809b013e08fa50ec12d06da115c50e423f9dc608fa056c09b0fe63b8c015409b815a04b41c981a3013605941b48ee51b321d2c45b88cc9dcb068c056812d013605941b482428c5b1ccc316409b9dd614ac04d83e929fa3ba40d180ad025a020c1c98ee49dd304447744eeb815a0204a7e818d07261efc749805b119a3ba63a590f8815b03540968393136e034449080170132057406b80f703461d64257805910b636a4ba985e701593b9ea048e92995332a46694ee58b662332530c30710b6531c45880550cf2298435a8e9704c53b8e183817893bb06140c489dc9d4b0e940574ba7974e488269bcd0d039a34da5c5c4f1171504de09b84bc9137193c44d95f084a3099cb5989a081db09440764c239846123c5604e8d8a46309a72ac7c10f7225c47464e458f720b1c4c14df9831e08f2653cca70d9232c2600c6a92d51251e3f182f32ee1230611d86e51c1d1c7ea368a8f1c89170e0af81028a6b088c1d18e230d161254c04882b145e5642207c7f32a5910060c6884d133a00f4a9b4213889e1efc04541e1aa4e568c0f040c59e7a0e7a05fc647296a025a05dc2f7291d017605d92b3017e005c8e9805d245602ec95981e70bee3e8c202840f07f64aa495792ab0082015c083810d022203ec8a6929b05061adc01680a5018a04f4acc40bb817642ec2039905255102ee05d8201807a636a05dd2ab07e24aa495595e707fa42ea035d4c70c8d0176035805d2176015480681112552100c957405d80ba02ec959861b080e4aa4303864480bb0174111926723a64ad410a94c731a625b44c8406b80ba088c933821b2d4e42ec95a91d3253607bc10980330bfa085432793a310624f344608201255a01ac2008df9229a0abcb62440188aa101c954410382063952109d1d3254a0aac9d08213180102ee05d80bf882642ea05dc05d04523e8c2008055037200f408280f9021626ac05f80bb0321100602e82291f4600f42e18401055614d415745c3a536017411491d31f464e84141914d0a6b5d842ce440180ba088c93391d3253607c401e862904523e8c6008213254a5d844d192af0ea610021efc7071c9501761ef805d2566104c85d95df047208f417d818e88031c7c08f43df80ba4acc1ef90bb2b3a100495543dfaa66577c49f85d501ca170a02ecfa30c36076ca95801b00ba016429a823905ea0f7c1574535847a4ad4a95805900ba007400d80112b3a06e48e98fa31dc208e4b3983df034a251c50f8d67111a3a94958879f254a04bc10c85349dc31a746ad48b7807a5d84a0488b70b65386e0ae810101ea386a45dc3092b6a50f445d4edf8f721fec4334edd8fd2310276cc6050e7e291c44c4807832a11ecac888069da3025c1204eb781a25afa497c7b9125d291e3c787890d363ada1f0c19d0145013ebde8a46809b0f84026804f21293b2e836888503ca494270acb3109323852445d26d11164b6a761d5fb04c539863b397a69c1b13f46994d498bbe175cac889969a13206411e4b9589f606423b0d5eb29261d843cb4b93937e1e5a5c8c7432e452b6656c806718012e3e91a91ab1a112e360c3812d1cc11b4e07986d2971735244bb4b898bb21754b514b8790165734ab543b9802e1cd4652895906f90aee1dc82ba970b048ca7a4aab8a7e38322e5cec3171e2e4c2e58ecb170d172e55585cb091e2e122e5cb891d86) (q (ReplayFast.packedGroup 6 0x55942c38f3d0a5214443fc98d32b92637c11b812717d22ad45cc8beb17c22ddc3eb84830c6e2f6446e8bad01ca55f422b8192824f037411b81ab2aca161c2ac8f3d0a5214443fc98d32b92637c0a18b5116a62bd45a48b4b159a2b8c3eb86fb0c6e0d8c46e8b1301ca55f418788f90e42278442f8b1d109607f459d8127082e064a187cb5316961d6c1c7800d115e2344a92867b082e064c59d414381ba06acab285870ab23cf429495c931be00340cb8483104a0e3c049830f1cda39d463f812300ce2464406880f1012208c06f81431b560cecabe430f81263cf4294851131a60c3c7328e7318ee339c37d87d700ce18dc48c8811101a23f443187212ad21b2c6e1885f1ad50c3e0498483032e06acab2855902460c3c66d8c6b323e019ca5d430f8126065c11b81ab2aca156479e85290a221fe4c69825719ca33b460687d700ce18dc46e8cb501ca55f40c984172a4a22d440980a2832719a42258d8d013a064c3c986da84af1a04091991f104222bca9184170896363402d858511d50376ae498df04ae0c3c06e890b0ab2161c564849b090639fc7388e41024611c420b8b6d19d50376c6f8ac9061e572406e849b1cfd0e2609180cf19dd037606e83891ab237aa1c4c30f01ba35641c4897b198d0e261c4830e81bb0c3c12b843d01ba0e2624d830f1ce25bcc2418e4081bb21d4478887910e2209c43998d3001a048c3ad856d2a4661d4c8f841708e2157c3eb849b14ea37ac720838906b60374230959511a21be42fc430f8cd20c3c5a595c916a6634c5a887d7169e637c55a8257035628f431895a308e2105ca9288b3117223f443d85390ffa2f6c36d8b4910be2784ae9453996a6340c55a430fade628f212bc30f169e120412b430fab92637c24d8483159234947208e7f071e5bcc73881230ada0c3c33988b9105214e2339c66931a639f45ed8e690df61ff473f8e710ada1d6c09187d703560034a9184170cee244446a867308da1b6c42f8d6f06c251ba33bce7f1ce215b409188270a73647c675430f8d6225d212bd5c931be2ad459d8b532de60c3c5a581230eb6095c5a4852917b6039ca3289d30f7221e428588710a71095e5a78af50cee0e3cae48b5331a62d443eb98df156a003437d88d3122a234447e886510e6095a681cd59164d095e57a8b4f16a6634c5a8825713c2274c42f8b1d2ad22b8a4e9cd5912e92096453882515e9229e11b8f3d0a521444c6998df114e2f6471d8c6b1c86377459d81970df6251e31b8946914f06acab2845708e120960d595650b0e1564ae498df173234a468e8d211836048c3408067193e647c4108825115e204ca9189d3123120de41488a6846319a41188ea08e3724a441b88e305061c6c27287770b9d300641b88e3180133e627b852e842f085c8fd4ca3a23a44bc08881e520d131d604c846e8873179c21c4c6d8a3663325fbd7450bd12ee69798239069a25b4c174b859c5a08e25c1d0d922121de488348fb833a1bf44a346498c920f223fad3530ef24d52266c7f511f613942669380956f636c6f685b293f727e44fd8a4b09c64e2a26cce1d09be13649954a91935650ca4ead8db13a925dec4b841312ed2a362038df2946358e4696947093bf08648934217842e08646a94217a36e085c8f24391b03a0e423edc3d50baa57e23cec7db0f39000e00181c88f9f0a74b3b454b887a554c51841898312152a3afc6690f9d0f8e1f189de824f1d7c09349dd830e2772081c66902052a2e3348e1a8b8719a42e1484d8ace2e1235cc1a90d711f1e334884c8e17035c385432d8f8e0cb2043c669010d29a63e48e4494bf038475b47a780b21e9a52dc7c717ed04fe00b81cb027e1fb46e4419f8342067a20fc6051d350e561ca841e8c1b37ec52845dd8f2218321c8c3910bb9152e0bd854a865b1af41964a598cd22a423b7c4510edd161630c85848a0b08ec2824a178b26389a4f5d44b0d02377a106c3e50419273602393be936f10e463a84329317262c96c83fd2195262e1fd8413218125de838840520d125d66f5849b164d249e5c191f886830d0424c8bb8920f085493b48eb942e23aa2b8c3210565121625484850ae215943288e5109123a523fac8fb13fd1dee3bd9905120e1fd48394907882646623bdc77b22f122a630394b48caf373c32b477b880e1014839877b233121f63a68317015d1fd63bd919929720fec8be477b8402579c8bc83f122f91cf60c393ad1b351cde4c584830932358a359c73f0dd918b635984fa8ba7549c6cf98f1151516763fd8237156d15e62bc8e9c85af533c16b459182be1e7a29dc7f30ea10746ab9949103a10e4e05995e886a30d34b718e8b0f7634221a6c24304721a0c11a4127824e14ea198c77b19f2340a15fc5310d7d045e0d185d3022d091e1a887f50eea328c1a683591a7d02b642982428137068c1c9812d0136091c05682bf022a1d5408b8053060e1cd4121801712b21a04341940901410afe056809b048e005c15f81191a56091c04d82bf0622046215fc09b0b2202b4123818d0662068c6a1812d01f253b44f58a5f0b3a0ce411a82bf14b5167604d833101f227ac2ce836914be02b400b82431d6229a22cec0170b3a56a22c8c331048e0db418282b2866302b4123809b025a0e4c0d187410b220462056c1a30136091c6a183310ea651b408b818d015a) (ReplayFast.packedGroup 6 0x19a42a8474d8cd22e923a3c6691c9902d633480b482b719a40ad473b8cd238fa39cc669143d1c9633489f08e4319a465247098cd21f32383c6691a651bd633489ae8de719a459246ed8cd21e3236fc66914911b5e33486ec8d6f19a44d146a38cd227da34dc669144d1a3e33489e88d0b19a452146798cd226d2339c6690fd119be33487b088f719a423d46638cd21e122a4c6690a9118ae33487568c3f19a43a645b98cd21c922d9c6690cdd16a633487088aef19a436f456b8cd21b5a29dc6690d6d14e633486a28a6f19a434d44f18cd216e2252c6690b65124e33493ca88d319a42b544418cd214da1fac66909e10f8e33484a480a719a402943178cd20c5a0e0c669038106563348194832319a40c843df845615da1edc7f90b0e54721d8c66914490e563348b94871319a43f687650ad50d2e563848318a50cb64e184992e0d0c7eae0889886330a7c9e042fd950256e41d896711ce90b16271838884b35204334868f0d4508ce1358283229244fc1fa9140836f0a143bd413f8cd204fc287819110da0faa09fc18d30bd023e04783111c9502e661c8ad109363242047c3110cd22d5c04780170dc61b74343823c811f301c056401980320bfc38380b91c961b8ca6386b5002e216c5ab852b2a4e0e540478853047102e633480170032023c42d87070c3608cc4ae83db17b9006616294c7036e1ad44c08669036e531c09f82c52cee02e435a808f10a6091c640885b05fe1c1c119964d2a4e1a4c415862b0f4e268c00c4233811e02b20dbc08f10a60bfc3838469058a023c429813f048e320442d94c70e0e06dc3a295270466090c17e863d002a4f244ed42338cd23a5c13186d71906108a0dbc08f10a60bfc383853b048504fe0db808f10a60bfc383846910b6023c4298707002e52ac09f41b7a98e096416286f30baa18140db8233011e214c16280e510b6531c17f8707048654cc3f9964d045216c4086832c8467181430482c5011e214c04d8a9910b60bfc38382432c9a14aca938018836f023c429885b029708ac11c413f92b2090a047c2c510b6023c3fb813f036e16c44b8814b045654cc458943b25d506de0d487f701ca216ca6386bd065a08a4220414b8cd206a43fb885b05fe16c44b8822b2a66052c1dd413f8cd2023c0d487f701ca216ca6382ff063e28fc0c889710f4d023e0db80e510b6531c17f87070466026c12c8a3f19c628bc04794ab07bd023e30f80170f2a1b8c4aa813f0d0e023c5ad42338cd20b14072885b298e0bfc1be837b0fd616640d18319030e016411987c307c61b5c74b9356846719a43f58707002e16c44b882331d921a143ac43198cd21fac744832d2ff106de33482c501ca216ca6382ff06961ad4bb481b70e760c640d488c30452110451f83ba888306a4a63902f14c10c66a6386b5058a3b0c39f82ff0e0e026c6718a15048506de16282ff0e0e06dc5ab8663092506de33482c5298e0d2c35a9769002e1ce40db81a906323ecc0589409088106dea63834b0d6a0b14761870706961ce442d861b298e1ad400b86050b8a06dc121434b858a0bfc38383df069625143a887eb09250f7e16282ff0e0e0f7c3d9849399c610be04d837c8697216c16280e5298e0bfc3838745069602c41f182fd045608f21f1c66914aa371a1a5c745058a216c18c94ab0cd20b14a6385b1064257ec36b431990b6186c07294c705fe06a433c87a704560cb42d842c58cd20394a6382c510a60a6c45b95ac858b0c6417f885b058a5a9c08c41d783ae08e2162c2c50486216c18c921d0e7e1fcc00b97d30dce373218cc70705fe090c3f994c71456401c06b81030ea10a5e1a58296858b19a4a63829d0e0e28ac17f801704862dcc2d483810ce6223a14bc5cb1bae23fa13ac27304ea1dea118c66910f906ee33480b1052e29a41188747037614e418c83171b8e0f8c1628792837708c411381ba87c719a43a38297062e371c3b38669052e02c453483e31b8e37c42494231852e02c4534810104620a5c37a83ad061108c633482c51c6a0f94a6b822504621a7c26142fd8cd21a7462241bb8cd20a5c0dd8239085e0bf41d58a331a5608f237ac6f507c61a7431f46f9848a56fa36dccaf2ec51ac624d8481165d19ee2288f488cef19a445b44dd89b613743bd46738c7a5a9c4b145f98d02568c76a456d870e45842b6990522cd161603096368adb15b420990668adb0e1c8b094b907f6458a1c3c40720ce5a9c88d912d080e419c202916707e2458c1c3861908064594088852907ba453c4d082b303c630ca2afc065015d14e633496370446006c72a8ea089eb19a46ef44618a322b821c4c4e10ef50c3ebd58ae884d319a45484257845654aa106c6690446294c11c83a7075227741dd416d8cd208320a1c27d04d209fc88b4127ab9206acc6980dd2aca15642c38127028605b46f78e811cea1f8c1c4416d8286049c06e8f3d0a521444c6995c931be05b44538483061d05b60a1812703560374ab285870ab23cf4294851131a6095c5a58d211cca379c73980930df61f746ac887710f222ac40a8ce7019e24640b683fd09e9095e0a1812703560374ab285591e7a14a429c86b108c2095c66345398d622c9a230c4831bb90c3e5a88b49159a2c9c5d786fb0c6e36920c9c6810b0a36320a1c12701ba637c55a8483114e08e2093c1ab01ba))) (q (ReplayFast.packedGroup 6 0x75c16d402d8d6a06f40e8893d0fda014c3c4815907ae5c8c37881950da60b4412782cf0f6214ec04b8051007a00b2369c159029e16643f68945012e00f4ba18ccc86a3014c0d287f12e460eba0e8c0532e463ad2029c6dd0dc6014c0e883508bbf005c49e435180a60ddc3c5899d0fd61b944ba8c610485074654f8029843600a43434153844e6072029c09b135208ec0e8815f2ae6054c0a48e0706a2014c369823886a302bc39f89a283a30744b5389a91c0e0d420e8c9a91c0e07441a8cba119ee090a0e8c1d11352381c1a8859913820d321a8c03d286657ec037835083a326a411d86dd0dc61b943f595c52dce01cc34385df0ec6201c0e880af13571664a1949a98e621d044d1ccf7011d03de07a80f301ee02ba4a4c0d703460de4ab994951382397ca4b853b11a600f44a4805505b500360068cc4905b0034416499d8f221e2c0ca498d83460f941b24975838213d2187c30f0932126c67f459182ba16424a1d2f70d2e4bd2162ca4b13f227ec162918891273854245889291331edc3f697309083284c5df898c8ebf03d4080875e8e7b0d6419646df8e720e0236dc3a510a51ae6432888c8d13181429b85c48c4f23fc04445bd8352573a24fc529093d16d623486448b171dd437744fb82ba040a1cac541072913c6aeb95c10476226430295891b2222d21c8c4991991082e10583910b66177c2f380e5154913663028f58862f3d7c115831689a75d5c8fe44c7924e1bba259c56d098e134a23ec4d90ad911dec6c941687db04b41b48164848313248c240fb8bb60904c6f80fb034612ca120c2410bb614b432398df07da6282120c4f1077a359c27881a3048223942ed852d2bae637c1898477069a025c07e85b90eaa29f223bc61b117e1ec2120d71f31be176c29683ed1ace1fe427d85290d3a1f342cb831f062609042c58229044a11f44c38ecb08ee019c4ba8163149911de59d8477166111f6296831f08fa261c544458b847213c63fc971f07da176c29698df09e213ee3408d8d289611ccaeb8b7089e3176c2cb852d0ff261bc37782372e3e359c120852931be068c00b858b0b7a1a742da84f109f63a5c36d84b9184113ee2ed8241046e1fe4c3781a30b2e14b4294971f1ace162c2de85b531be13ec2e4d553012d16d633f8c831cce16d22dec2370d42575cae08773032a250c38988b12a6613c22c5c5db31be05e427dc0fd042513c64588ee70d7111f66358c5f08fa2b321f6c5db0a52165c0d183ed0b1616f427884fb0ea21b7c34494d30bb6637c0d1852907da16f42cb858b2a4e13c42bbcb2d047913ee0a783ec89e321041f384f1025a51621f6d8df09f6554c1f644fb8bb6637c0d184fb01f612ce01e878c87db176c07e81a30b921eec3dc8d670a52549c120852d0b2e637c1f6801d0cde016c096812f029a15dc39e93d9275a179cb028dc10c4e1f2c1588a19091e12ca39ec5db07da016c29481a30cde053407e85c90f72242ca9382410a5a165c1f385e10dd63704158886687db176c29498df07d20fb42ef873d0bb614a41f480fd0346359c4858b21032113ee0d185c90f6e09042ed852931be044c466949b01c65dacb8985df0bc2366c27d855325c909060a4815f0bb6034406a88351242242c6b38240930354240b8497599a2123c5714947862e575a472c03d029e12922edcf3d0bb5210633783e886c7065c4cd435786ae2bd424d8d251e7a0d8a1abc35715ea14b41b14825807a29e21abcaf506ae120c68e47c5833a251a394c66f28f90d5e69383570a2214946918f3d0482349c1ab85110a4a50d4691435795ea0d5c1b1c4991a450d5ea118d250e520d8c68c8357193d0d8e57a8c9f091e346cabf97cb17320d8c6944729904a508c69287291a3250d40888d27183618dc57a8067074a437464f95d70f8a2932394c82505be508c6928d2715ea06743f1984910ee23f416f8f3d0a52347c37d88410e510d5e1ac835711c92096693845d28463494412823891cb34a42cb8b98908318dc60d482595ea242ca288c1b0ab20cec64f80670c6e209468682f1037e07e4420884311e22404bf08d292f96123c68d4825993e242c2ac94510ff22bd4472837506ce2e646948d17032e1f5c6bc8665104a346a4aac65908f52516339869a926b1b2c97e4927926a24563f684f4899b245426691810ef517b651c85ed0ef609dc02e45ed84f217b248ac4cd13fe1dec265917e9223334c654892691ff01bc03886b691e75c4411a46698cd227aa475c669156d235633489a891a719a475d462d8cd218b2359c6690d6508fe334823e8caf19a432b41d18cd20742468c6691355084e3348212919f19a46d943e58cd20f92200c6690801201e3348806916f19a455548b58cd2291a457c6691c19229e3348ed88e3f19a438f42b98cd20ae21dcc669077121f63348edc90e319a46dd486d8cd238e220dc66908351876334861c90cb19a45c5476b8cd21daa03dc66900f5212e3348b8083ab19a40ea44fb8cd213ea410c6691445204e3348a3287e719a41f948118cd226ca407c669141515be334856e901b19a46a845af8cd216ba404c66917f91836334860c8fd319a46e347cd8cd223ca2eec6690bb91efe33487be8f6319a44dd478d8cd226721ddc66907751e163348ec4883f19a420f47598cd229423abc6691d111d4633488ce8aa3) (q (ReplayFast.packedGroup 6 0x437c6df82df1b7a6414348806d21c20a1414f8a4d044658dc11c8e8b2ce501b616f8dbd0d3a1a7c0f790df009210f46df990521a200ec30d823b0c0a1a2432581b100da14d452641b184ce06e2024cdbf03de0b7c6de99050362088413580492165088686f8221149a113cb1b422184421a4414f4221a1a2186c26c840321b106c60f78dbf05be36f4c8290e1050a06c430d87a721be0884348829f0982293214fd0d1089a00ec61889db0b0a4292110c1b121a238cc211864704420e8c52642218e2a437c870829f055602c411090d70726436c270867a844300ec11043939fda20c49e8961f097a435429884472bee0e8c852429f8e2a437c870839309c2133c14f4393807634c433d86a9053f436c1c990d683634384868856d09ce437c868844d1e9229342c289da80db4f4c43740498c36181411d86b50b8a01240dc867d30350126024829f0ada00dc133861b0c0a08ec35a85c50c96437c0368691036221bc7118a4c836310f422683cf21a101b62fe80370c0a08ec35a85c51d7a13643a681c121b22fcc3b681c90d7e20e440e90d680930a7c2b6803704ce186c302823b0d6a17140d887c90cfa077432a82570ca6437c26c86d5214a2fcc02483b721aa17f425d806d03921ffc86b49158cf6138426a90e107ba4362343c3ad0485148608f8cb10a4232aa2afcd9f305d131e0cf839717851086596822312d90b1e00b8687058d05560aa8421259505560aa855f07aa431a210c55f218e00f4c6d842088c7634c5a04135826a118c5ae41b98c3606e420f84c6806b00ec01a48f5807200dcbaa46438c862376a2c8468912f187c2da480f87ca203a2b5c25d16ca0982190c195064215aa35cc2670d7226822bdcbc1192a15ec63c482d806e08641448f60900f085461847d5978a29ba198c331124633a23e8c64d08e91f36bd2848319c11e7619293ed10311d5e29594808c431d5c8a899050eae18848a847578eae00f4c6d83f122a51d5e20390648c43456c20983fb20ca52e48a945a1815e181439f80be87db06941f64503863a5b9c03985e703ae098c3ab80150a0510b63e582d70589106e0ed868517e235d21f7c3ef036e24ca1f7d07b2e32417a1ddc41b080e2a1a16bd5e509ee00743ac87450a5d0a7636383ef0c420b5a105c0171c1d07e6aa3882c812b2acc4038ab3012a120c5e4409591ea082c5ba87d1179a1bec55987c5177a172c0338637012a2f2c0fc9477173e1b340df8e5d0e4d07e63ce8f3d179623d41058b750fa22f3437d8ab30f8a2ef448585cb046e2e5c033863703561fe404a8bd70b421f5cbfe83bb11ba24145d488452afa0bec3ea81f9122a52c40df8caf020e2e7c14e862e84171f445e688f50a2e2f2a04ac20b175202543ce420b91ea0bac5ba40958f9a2ef43fd82df0fa223d438a809501ca06a40c793ff29622dd411b85cb0f920bc45cb8b9f0b4e10b414d829d176a082cad681fd195e2f2c3ac925103c646e204ac7d12a4e072c3e68bbd0ff623d45e686fb0352225c5ba823717a20bc45cb8b9f28ee169c5eb8bb50fae1d7404a8bc9324e0eec2d047cd8f9a23d248ac5cd0e2e025a47acab309322f54c698bd091df549c2fc48e792ba187a460c2451a59225e24c8ab28fa32acc3e8880789322f423e8c5291e7a1e723e6c2f316e91e765e9849b156515160bd8e4e8a87632497e44bf89765ddc40542dd83d646c2074c4b9097e1f3400e80e925d60b721ddc09d0a8615141dd460188e2174c03f887128e20c8c233453383520394b6544ad92e25d72001c28b0c021aa47a5853311de23d444b883b000612b23c8c1b7224a0a1c90a470380361c0a3c2c677031d1bc617e81f48da72fb4c58462780de1d7a2ffc5a90561177600b893d1be910262048e008af3448c273920e88eb17f44c7877708e9158e00b842a8ac3398c549443b8066625220dd33d07fa43c2125c41b049510c6a8e852e883715e45b1856116d10b8658c849905c106de14181b687af00f43134265ae4e044439f8605020e0f74ae08e97063e19fc30b832912c6177428c826505510de648a86ee86ef17fcc5d435182a615ac01181d701690ab60399598847f362411e40d381a6046411f82ad2ae6230427842d19dc225f2156c0d3023231544a887ed032a3a5ca6682a8847f3a5c15640d381a624bc54e8dd318aa1f42069c0d301b2035c46089510c0a08fc2789572847f1fb428c81950eca4f2404b80ff281204ec11f42ad855a24bc54e8c5529990b1e4a78e928533509c148424f97662d7a104c4fd0f0906f635a829d0de1052e4b893d6805b1ad40de8053005a0ddc3c583790f221e541b88d8504c6097c011801d01d2052cafd873908aa08244ce841b059e0a64473824e853319dc04b424f9a9210ea0a5c02d0d6a0de41b8826304be007401187910f160ddc0a59691058e106c438834d041308b4127856282971ad4016837906e2097c13180e906ee08244ce814b05b5082601683710d6a0de4131802304be03a439c81d72bf61e540de89e70c12116a0ebc225041100b635a802d0dd2075c1318129200e068c2188164849f1a0405041d7825a51cc01686e90bae068ca6b88c31ca50746167862303be056600e85a8805b1ad40e887ed005a39840ac95f3053225220acc02d03a21fb47309007292a1ad40de95730f3a0d4402986f10532) (ReplayFast.packedGroup 6 0x1bbc05e81e5154109c637781c51806031c2d685211ac209c232bc0d101aa08e4490865381ae1d7a2b1cdf9047111a6341881888c326acacc43338fda1182102c1d701161464b1287672b1a2a743f6801708ae17a423485410472081419945438d02158a0e8c7b903a114d63db854288131f0420442b984460ae219ec725067906260c381888a03004c28041d786e214d203bc07703ad192e0088702887700ec21d407b830e01ea126c187049906d60da889a8c5b2974404440182fe10022a1c7c3116d031628880c48a83181445a44098f7222ba190c7eb17250b7620489e285ab0634316407b82f601ea126c17b109507c612682d483d707c40f584e712210b3e4c182cf064109be1378287222d0276213809c83e3150c2a081f105b907ae310864b03e207ac88a464ba24e078c89a45c58ef6017413685ec8b5f12e431745858b0a46448ba84c9230516169a584e31b69153659e89b88a93234c158441b8f7a106a2a0cc8b24310d666678cd8824715342a08c9306b21ff4091951916f9048e2a08c93027a15240918c968a93150464983592f96326c60a890b0b0e323c4bd8ad486b3090c2a08c930a922df42cb8c9b2afe319c62d8ad5033a305433283592abe5c7c6474549827a15242a6cc67091e2b522a4c5410246324a2a0c49915a9048e5be8c7d15aa15041ed95c91e7a323c64d85290246321ca7b88b91052647c60a45418ae6159c64983db191d14d6aba802d1ba51496438886c8a3f06a4c40450b8232579c3a94509aa6e0d32283c07330691406011807310311366c828096898318245c843878b2e0e7a13ec28304fa0e1a25fc287050a44a216cc199033a2ab214dc7c1147e0b6414d87e882d7293c9d8816a896760cc2d744959d7e055223ec9ed148a45dc26f9360886f1a7434443fb80520f32164c6090d6a177a02fc67700be0b2475280af054624ac3f687f30ddd0b26a828741015d017ec9e805f0d3e352a02fd93d1a960cd4c9e83fb32861a7405783a5077e0b24a52805e8593512449f83a500ea21c411a85d317720b242858739064a152202fc0af327a01d4b558335058a512402f87390dbe59cc1c2830b28fa57841338295084e13bc28082fd086e1044203934e886f4404887889d216d0fee03a95fb0116113c5a3814d02ae1a74057893f07f61f044e3894727c610dc233867087f724fc32b88710a9210dc6cf85072b450f9685f844d219906c686690bf012e0f94851844d0d3a1a44192907b05ce00ec618826703624e641f743e59d8e0e2a1e7c4592ce6025c1dbd52b1b590e863588e0b09062ce21a2c6830d025f4215bc7e30fbe332a132c7dd16c2378a11dc1a70b2a05920e2ce2b2e9903ae2b5888c81bb56744768472817b0d144308a7280d31a2c111823900d236f416482cb05860eb41d583e5119e2902034c239020a37e2004c0bd00120adc02093c90bb21e84af680f902160444a5c8069094a014406e82b105ee234cbd7850908b204e4096879f32620e7c17e931e81bb360ca5c8009022202f415b80410f4257b4af381c508fa08ec44680eb01b908ee3cf8c271ae662f465e877731810716020806929720024088810b01f202f415b87a12bda114c47589990a1212cc06e8aff0906357206ec989018a03741cf40bda9720adcaf68009060a0bfc02093c90bb23a5c130888d0f4208ec05e845318ea634c39b40bd801201049e485d505fe523c15b95ed060a176474b8261111a579c18281110b76171c23e8c271ad20e846b6400980824f242ea95ed2bce02f43a981c500124c4c1fd932c801353f400441c58fb623a464e4009856e15b4af689a10566579c05e89bf00824f242eb85d517ba17c438a83b7038a4c9c95e800923d107163bb84e51ae5002615b856d006e579caf68041279217c405e8715076e0acc4d081f1038a1c6c13288312636360c91f84bf00124a821dbd33125864cbc8f7892903e220cc4018d832c2e491205ec2b72bda0acc4d0856d00821e8421e93c90bae579c08f871908aa116447f9599138252541db933123de02f410a92812dce023426281a70e6d0edeaf395ed00821e8415b856d13420acc22a845917fe047c21e8ca7076e0f3c24d8a0c879f0f3c708863723aa4ae43e892bc879f47ac98a93271b06193467e8474817b4cc499791ef262e1a5c01b80bc876f4cb470892c0856f0adc02087a12bda579c22a845917fe08ec082810701fe03cc1db87190ea664c429d818713fa1bcc99392bd23d226640f88816876f03fc25242b7abda01049e485d92bce01a40288105020e035c38587190ea61eb2132cc01131d074e132854c8013213c41e82b703d65b6c00481d287271f54292893a862715b4949828304da471215ec56d13be465a00dc1a9075e1eec0c7945104760af400d96a503520ebc11d82bd0f76063ca288953208a2d0215ec0131049006e00d895331ca2d02155c119047600f44ca41db83b608dc184429f89ee596c2a095e500b620d2110c73f07ba0c7c54b83890c8d06e630c84f72bca0f9c00e94810bb21aecae088910c3d02ce39f831307ba186430b86eb2b92628a036c51f04790126024843d1b7e07bc16f8dbd21be01b40dc80b30c0a0af2059d90521a2186c87082852f323d2448a856d099e436c719842321ae02cc1c941b9949a088c24a9809074608c4261406d83de))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5cb5388e5094a116c096812f28e208f4490823f11e50d261fc90f911fe00f404283d72afe106c1a481112d4e244220dc3f921f210141f8841b022221a4b53924e88370fe487c88ff007a02141eb957f069107fe9e681fe87cf09741a2881287c356742fc43cf9aaa126457d439d91a256620b8c07702e10e4603b8d7086571964195438f9eca38f21bac7f7325504de0c883e3026d0d2605c95bb102d00fe03b80ff01e600fc29d808485d3417c273908c852f0a5c6798a98856f0f9c1f485e12b8d0a4e5a696cd15690666058807701b504960cc8cf515d233ac1ba8cff01f6634c2e58d050df6145c1748d070fae0adc3e696f319f61d6c1a381250bea0cec1498a08856f0adc57442e986ea33fc57495c9056f123c66b42939c4232b20cccceb06ea33fc5ed819931a634120cccccb15d203ec2e58197070e341c504857f1ab21b2443b887910e621d41328857104e218c4788cfb03320adc656838501860bbc4608292856f332c1c380fb0b96341c6ac8879104e21cc431887511e2066415b82df05d20d2215bcccb056e0e1c07d85cb1a0e356443a88f115d2065c2bf8a090d921e0c3d485232c1d0e1e2948e2886eb16dc1874349af9e32e20ccc5cb1a0e15fc66587dd1412066466183810eba281c1a495a70f06030437c8cac86b35d3c446431784560c5c10685eb06f6090c193869f077220841844317858637dc18b947884df17b42e2828504dd0a6e65086fe83ab160c0ea41f98a4e0d620eacceb0b0633bc32f8cd081bf51440d687fd0c02568a04ad4510cee03ec04a808b2f960f6c1c39451035a0a6c1b385510b390256a288ea5012a040c4584095846e5144752852d03aa0d9c1ba81230a520cec1c883cf01be02542478aa881bf037c566835718fe31244358c5e81bf2a8c1ce86c915ae30746218c89189e065c1c7809301be04840fc43cf846e1ff41e7890a873b2a8c1ce8abf15ae27cc562439d873a123c634439d832e1f5c0c1848f188d0e462e58abd181a305c60281970afe1f5c364818283ab0a6c04b9905035a08dca288ea50536025c0ea88b1119a526c296812332821bd44b783911586120c61b439185ca262a0eac1d52bc66504259429ba8a206b411b87fd083622c4072943b25d60a6c0a54387812e0cfec82907484e301dcac7424f849e09c42cb8b3c84e309c4127857b0ab2359c12142718d5e15ea129c1a5025e01dc0b2424f887a093c5518b770b0231fa127c24f0afa123c566424f849e56145bc424f887a3372122cd592f42549210fc4711815081e091843f040e1dec9958289242907f6022850713920ce20d0c07310e105be0bd81850cba526a010c02104661caa0b5c10101eb03d432e416984ee42ca0a4c1d30cee0aca0a0c50502c6265a05ec4490849028e28d95b3295a31b202dc2f7060a0c0416f80fb017a016c06b8149014605045738aeb159e2b6a0a0c4991a0223ec65b40a387222b7a02dc0bd05ee0c1418082df00ee03ec0d1816b1cbe1564051805b158e2ca45878b2b0c6e1bf42ba890311f2232442c98cd02d20cb424582c11646093c50e847080b7028c0d1816b06da04b418080fb002e1264196848f093637646fe8a1d1d82020c6c684710896016c12984ae814701dc0d1816b1cbe156409680bd05ee0c1418082df01f641640b780a30246019c0a080911af61f74751856928e5050607d82df060a0bdc05e816b025a01dc0d18e5f0ab241640b780a3002e1314760848f1c61028e0ce80770346397c2ac905906da04b407d960b10f220540a08c3d00ce1f1405186fb0122124c6d74141833a582c43c881510ee23f442e814110aa1b0c15882452e4205cc20983e082df2d9c5688b170fc618dc42a88f9120a216443d892d071a2da40b497bb2c9d05ae05e82f706020b7c07d816b04e211a43f181a110ee23f40b788550c6e0e1a0d0d297073a0cfc58f416f8fc62c5c5868ac3252e068423f833f0c6e21cc588977310c638b43d487af15e2556c0fe816f043d11a6138816b017a0bdc18082df01f612640ce960b10e621242348d8f187a5c143e28e2d0f5e3454049950c88d31bf43e28387970a205a138c2f7060203ec5c2832c849f2b1c0e68af282d70bdc182830101f605ac6ff8499165505ae16f816b170a567a0b5c12316ce36dc6e88483033a0cfc72d839b1c5a21cc69796f9109207340fe821c817b1444182807701f6068c05e95cf073d02f62018301060a0bdc0b58077034603e405e9409049e0e1c1388238870f579caeb820f0cee085a138c0fb16823a5c2888271070e01042348be313190e1e10083f884e3360c97983f8849f0bdc1808b8482d703ec6b0414981ae18dc680849915d5035e608849915790356262881281a31ad446940bd91ca397a03bc15d00ed02dea9893fe80ef03dc0d180d101aa05240c889210ac6195c17d80b700ee04b40b5407781ae1d7c32b82fb01ae0e941d681a3016e4bc41838105021203dc06880d501f6005c0c38921013201dc342815f0b22361ca4887612ae619bc493850f070e210205bc657075a0bec18383a5020a042407b80d701a2035407d81a30ca657a449081870d0a005c04c86271b0e19bc05e80b7095e29a429240bd8f8e005cae2952104e236c45df824f149a02f42ad8b59129624dc0f28d3732521c7426b84d5278902f6ae28a4d049e) (q (ReplayFast.packedGroup 6 0x2a84af38a3481c335fc7298e972a6d018e00b95d728f21a7436b95050a82186429d80630109024e0708025026e024c288813e81c30c1c03280250602004411b83a505f606a4073813f1afe57cc35a80e11d2e0454b0995910ece0fca09fc06501ba00940088237074a0c1c0d489391c26074caeb8b0901fa05b40cd40e78a2260a407395cf1d2e636c6bf99292a0a24e2049c7fb28c9019601286c3046e0c0417d830705be047c0328ac1183e30640498499185604fc4818e8d0e4d04fe56080fb16de22b440a891908220ff45ed9549185101961838301023e00943618011046e0bec16f813f00ca1c9c2918afe80cb0bec1808af7046e2bbc0e68307023e1bf406e8025074a1fec0d482df11f224144248859108a53bcae182c103ee2bf4580817300ca1a0410e837903f615bc49b413f823e1b0c033813f02ce07dc42189010e461bf40a24167827e047c36181710932162c0b3417180ce024c0e681451206205448c8b9b01f6126469d4145aba61c8c3938d390dee14442de98db2a0104fe08f86c30fae1f8409f8167039a34f40a28d3a82cf344c6878145af9603ec045413f8f4a019c0fb883f10862124480890d0e4e148c1ab40dd81ba1feca32802501ba0c0400881a901fa584cbe5878c826f08dc18082fb060e06a46bf8e53068a5f441bc994081bb0c1c180802501ba1a044c840dd86525414214405983b2016406e4025826e0c040088237074a0bec18381a9004a04fc4c3808b08025d0cae7876b111a237c4a58bbe827f009409b8301002208dc1d282fb060e06a409f839d064a59cc4e493ed0a86337c0c1413f802e3b040b884a5030e04b43b585b3111a237c2b08bbe804b04dc1808011046e0e943fd82fb060e06a408880fd0a761e34042813f030e270434284590b3200940cd81c511be223440580d70ef616b47658289318a46c209fc53b010a1e3400b89b103221ec43b585b3025e223446f8e6b0ab636c209bc01101f602144e4806f0b7250d2008c03d0021004e75686a0802304dc02185bd0a52011400a8011046e0e943fd830105f60c1c16f8025002604fc045845b02ce570434e81452b1218343e5841882cf08dc0ec87fb31b21a84a2681670dde275c1034145ab8256246c0413f802a1fec041856b04a604fc4468669166d04fe2ae83cf1b621ab2009c3070ff608dc0128137008616f429480e7008a0bec00881d9002a0e9418081a90026020c3df856b0d0219a4a2583591846106476595e50c1a11b2009c7fb046e009402280430116115c0094025ad3260246a64013846e00440ec80150ff6005c0098c3302ce260c35095d72b82229c09f81971b1a0b5c012413f8b1a18ac012cecb0831004e00a80130ff600942c6814509e20ca46bf8669152e3184903813e828b1fec4468a4f019d0096377859f111a00940674137808a08dc17d8011074a1fec18083070352051407d808b2f9650d407e8431026e115c0c983e90dde066c0e283ba8337085c2038a4c8327064cca04145808608dc17d8015074a0c0418381a90a5e0e7ca3395371bb6337c5df8144832f1a843598183911a1cda0b3c69d0d0224dc4c841458f46384c46f41378b66357c0b6406380ee005c13889c10252018a099c53f0881048648392fe81ef5c24c69864681b301dc1f640cf87ce198a051c077293900be0178b7b01f602e2017cc7b15a6065c06c8c85028a048c28b802f189a028c6488573123e2314411831b1dae04dc61640a3805e31340908145024631ec07b8c590fc6028c6468567019e304a051c14501ee048c62c802f189a2b4c63d80a3193215fc48d83431225028e3f78132805f0364642814502461bec63d851715a6065c0178c2d0d9a028c07b8c5906a60bbcb0e40a3828a048c63d802f185a1b3406180d9190a145c5698197027a32443f28573123e5ec405188c718b20b944518c3f09d6059c25084a3035e3232017c0d9190a051409186fb18f6145c5698197027a34d464c857f0d9200bc648891f134e50844638c8d0c5222ac0c185a706ce30fc4bc8a7f2a92168c22983d9021900be69a8c9901b232140a281230df631ec28b81ab01ee3164c08835b05be5e4c1a380e5145607c464687c10c4604e4017414581b2321463d98d31922144c0d68145185a129c20d8c58828b06b463d80d9190a634c6488513027a2b4c0cd8c99134e051464684a1035f04e43b885531c12168c213848718e5066e0d68c7b01b23214c698c910a2615cc70c819a835b31ec06c8c8531a62b4c0cb8c4d035a30b40d78c8d0922542c12a41ad989a31ec06c8c8531a632442898ed7026f3264a3b934718b1036605c98d3017203dc62c85290356039c00b8123035a0b7c1779793110230b41eb97d30e2212c49fe864b01b2229409b41ad95a6065c05c80f718b206b464c8c7b0afe1b241ad846b0f52148cb0e41ad870e02e20cdcc5906a652820c1cc7b0ae6084462c414583361c3433a40f7824a03dc19d835d1c4230b207bcc7b31a6048c5698125035a065c0a28c990fae15fc364899b03063234626885f185a1bbc061877b0f0e31942c380f714b24caa0a2cc7b31a6048cbe58c65286a144412783c528ee30b436680c3028a20dc276441ba98a304a1fccb51164e0bcc56643d78a52545a1a4d7a5024902b633b80ac821b0d2487c83f907ae23fc01e8085021a) (ReplayFast.packedGroup 6 0x79c0f281cb0222328c76590ed14d61d2c27290eb2f3a07940f390ed0372438c30983b521de06cc34e869f0a72013425d84b71e5242d429890e5039a1aac326845f02e901360f281e721da1a7c0dc90e30c26072c27784f9088214fc35f90b5009a0c2c007945711ba1912026c3b5105e09ec327864d10a22e9c87288892cf21174026413382ce072c3178495140207ac0e98da10d3a1a7c74b813282cf06040f281cb07e2059c310862f092a07ac27381b925b9059e0b382c50792075c085c10b007a23aa0b3c1111d96078c0dc81670775078e63184e712ed075e26e8bb68303075c0b58111041607b444281e3030247e20f1c16b0222082c0f688850396078c14d81b909a5078e0b58111041607b444284e7224e06060dc818083af538431041338eb218ac27c813282d705ac2bc91f483a707ac52b81d703a6081c0f882050416078c84a84e720c1082e174907e83e3108c74b81f129021c141009500840b081c1028a6a840f07bc0f4972e840b0ba40fdc1e32141074e0f58a5703ae108c310849503a607c674b875683af191c0f541d39b42139c75541c9953204b412341c18c0e191c3a2864283630e5425e41af8c6218d40914199808e06620d6c0252f11060e0398182833717f40e4415985860564b1541839d5e08e470183ad0329004e3fd801282e71964b02873b08f602ba0b6c8ff2b3105ae26e911d09be47f20a2c4b523c103fe141826b229503ce15982af06ce0c52069c22f0612125205fc5a509ba0ffa02ecde504ea0172056c3c9027d017602e828d227d021ec5a8ea8803f039c00a8605003e04642a2803d2d4e3a5c252897f12c619dc0d482430d3e021c18f80d309e9021e34f8537002e039c302872d0c761774154841e803f007c04380ad0125021e323801f80865a1400b80e70c0a1a7c34e801f2bae191405f831f0b6a18640438e97281215041c482d108b5007e03b81c101265a9407980ff00a2007c0c840938126039e3a080e70c7e32fcac440e7801e005c3a086050dd658140738640826b04d4310411b962212646d140dd91ea447200ac01501ba1cfc18f814508b601d40e980dd0e7e1814323897f017e00940fd823881bb0f7439f86eb0e7e037432383dd0e7e18542f295d70bc2229c34f818281bb0f742f285e10e7e575c17186050c8e3a0c1c489b68167242c3ca9450812702bc2d08015aac602cc00a8220801f05cc30d8093002e003ca82867d032d024e0b9861b03361e9c06e81730fda5704a5a86072d4e0c9404585e3012624bc3cf859308ae12f44b498a3077d024e0b980dd2ce654ac11b87ed0116178c30d81df064a52d4303869d2bae0e8cb53816d208a17e4238811b02d6115c02f85190126144409d842d0b7206b41fc8204835b12646f48c791cf20bcc03381b082db178cc9683bf02da3b343cb416d8b2605b20b5c3e10bf205ac4b640dd82e6186c06e95050f4e235c39c87b10f3d05ce0d6802502e606b4088869d002e239c28887ed047214041c881f703ae0c94045983503f6178c315852f03e2628c0d78559294907c627e8333038906be16f95b5061207c454481ae83af05cc34e801711ce575c0d681f703ae016cb7381c5117614ba102c29312cd07ee00b88e72bae1fb430280e70a820b8c2da838908b6568c4be41f78b2e572404541f186de08120e6d0ff1a9d06fe2ff8308835f259c24c8dc51cf237a466a8be4835b05cc26c940903a606b20b9c69d035e13643f681f1032a06fc0d7802502e61e7c4928a8b0a1105ce01287ed03e206543b28519037e06bc0cd95c12bae267c37683bf0c3205cc36098dc82e751a40b9949318aa07320f8c1bf035e185ca52892f133e058c02f8097077e24fcb39847128f9076617a8548839b283c15841c58c3208e42af834c837f06bc0cd95d7002e039c30c9905077d06be3f6819b2bae005ca0495e7007a63940d7860501ce15042da838912fa116ca1941afa81206b633b84610f3d066e0d68197033619dc10541ad8c7a25fa0cdc01712ba08c20cbc01712ba07020c1d51d166d05cea1e886682e3503c0e4400f801e54120b6cd950dd905ae388952682cf139c54641458f2a13c20a0c2451cf504fec6981391fee125c09ccb4f02722d3c093848f018904e624c8e76826f01dca44411585fe25b41e640f980ee273207ac4f7056d03c603b816a80af015c30e40ed802208e2073c69f086d038606e8e2f0485037600b80dd00a61fac31d863d02810376029962d0d062a7c5fb40c5966203146ea88930936385c0128094818b0e6411c8b310906381423895a3013e090c44987f90d060314979952701e21c4419e81ab032103161cc82391662120c70284712b46027c12188930ff21a0c1a68b2d28e204e442381ab08cd024ead19527093e232c3234065835614a4ae74063a96a51e43f980ed0bbe16c2012c01100ee06a407a4011846e0e943fd830105f606a401280630c52019407080110d42636433e973730390046032806301ba0e940d48011022a024c5df401180ca018c31480dd00220e9418380f931b6039c0628bbe81cf3184286409381f21054526406580c603740128011046e0e943fd81a9022203f4ab186290d4219f40b689c480c703740128301002208dc1d287fb05f60c1c0d48065012606fc073811101fa558c03189bc81cf038449c95050c32))) (q (ReplayFast.packedGroup 6 0x3942cc814304d2042a0a1c143004a050c3f680e502c64bc42cb8599002e08e4341952d0e422cdcaeb92e508e1050e07285991c0e08e4aa98683012e08a43d888d70bd10396072800f08ed0396072816b021503960a1878b02d6059c07287ed038e025cb39814a82d7003c072893f1b95059e0728a9f0287007c6e540e5803e2762071c0e5021604da016d57506e200b43cf40699a1611ea023c047320a00ca023c009082641f2019c0330012038a019d32d008e62ac9438033008a01a45f7823d048664f4ba1850708e2261412a4069a50e64f402398ab006600bc55e8489043e08f2023c167250d00ce943932d006619340c04033a65a05ac02381750d2200cc0a18189327a11c41538816806747ac86e8033145a21bcc5580691271011e0ba932d0d2247ac86e803324fe2fbc3278807145a011c49c41899396141a0bad32d02ea050c5f78eaf00e664f435080130ff208e4238881682eb4cb40b58175030364f498a4175a3d64cb434890dd0c9a28b46de98ab285a27420b5d93d0a95059e00489cf2aa611544b4415b8b8615b20a4c6730ed1050e6de98ab265a2fbc099c2231caa060a08ac29911ed011e9438047022a558c9974115a1ba00ccc558dbd265a0454ace8ec7285a086c93f8bef254609e403b819b2e5a20c4ba89314822b00244e7410b823201440208990817b14c405e40d581c210ba064c31d06a10216107834c80a3021433b800900a2063c01e8041179e56ec03040bb976211fc5d54085ad4e01446dc8085016f5024acc40858cee068c3c28085007e01440858041016e02ec02682e12f0e1cda05dc56b016a0d14b1682e0816f042c3c2805118ba00fc1548085042e00fc06488bd080a0af45f784d1270d021601f803d2d4e0144085804127da01ccba1878501763abc2eb865b18c2116cb1685e927fe058c49882e080a33a5ca0495e70216005c01e803f2d4e19dc4c396a5040202142f7818f055601440d187550f62052400a86b7016e04bc11780d50fe616ec31e87330972116c4a682d10329042e01e8017281219dc4c396a50bde021416980510eaa1ec405d85d71966561c1694041b1a6050c02081150266570474b8f3d020e14a400a86212902042c88180c48287050ca04957f2b31050e08a8041012a634c07d8f3d18a230d4083852908ca043400f800f14cd010602093c90c0e04ce3fc80951255045608a8f3c82331a0401e98e4822b10f447f80fb30cd042e1ed8127110216ba07ec3ad06020bec4c140f7841a140c76f40e98cee02ba071c03d31b6043206dc0170aaa54a4b3940d380ee040a05fd62d037902ee74b836481631d740c540998bf2191a035ce9126de10346ce406180c225ca02bc19509fa015a030c73d1321013618981430c420a2413991c280470c4402294e70046531c02693c92ac617543a9852b12c253f42e3846303c22e3c05c404d804653f42e393c90f42558c2ea85d9064225843a9852b009a118cc748427096e297c17e404d8a564f242ea87a129fa171c2318017013210ac6ad8d9701c6327409b82fc804753f42e38023008e01dc058806127820c6438b94a92bc601342ec8bf9137e0c843ab82fd0a9e109c231404d804601dc02393c100c253f42e394a92bc62fe4083804c80c3008c0588077008e0c1406d4023a9fa171c01181c700c20c1418382ff0e9604443a480fd170e01ac05d82fd01360f1c06a40bb8f2e37dc3cf406ba9fa171c23180b921360f34111811480c3071c011852b00c201041ea85d5193a1294af38961030e11cc2314061802e044c0308ec12aa50186a7e80230a5612ec466949b26ae01ac05a81c70b8e02ec030804d0c0e1d140e0981b017e15c44c140bf8c0e1d14c0d889680c3233405a81c729fa018205dc0b5038e53f42e3806105f901ae2a995cd0d7a234a026c1f50171008e6a1806b0c121ad402683051afe394caf98a2100460b1c724868e809b0134035c50b1a8653f4182880b099a04fa030c79f0f56296c9ab94cc80b3568c02c404f834619e43a8404d8c120f5408c401d80d60134162816b29be02ec0f980f700c2186c46b87a7003a013ca3c8c4104462dfc0ad9672809f007416282cb2a2e0be432484410c8d007630d87a707920b1405f868701a60b2ca8b804f0456095c074801d0a7a11bc12c40d3817e1a1c1e49479188208ac00e804f0eb21cd42de80d2817f186c34f869d009e0b2c39a81da80c305ac05d81f301ee11f416286252b3a50b4979975d017e1e9c0308eb905ee042c538821915b1042e0ad831680c31a1c31287a703ba01844e383c9058a065429a83ab048502ee0eb90f120d2137c874406b809a04441e494df07be01544e3806b0c4a1e9c05d86870312235205dc6250f4e02eca168ec700aa271c1ef83c91d7223540c487ed11320724538406b809a0444035810c809f0f241628539032a14fc02740f796661374514406b858a01ac26e82012472186ca7695350db202ec09982ff017e01544e3810b01ed01ae1e482c51b2653b436c82ff017e01ac1248e972b8238dc46a406b9b2601ac099c2c500aa186c4e394ed2a6a1b54324869f104101ae16280f700d644cc02a861b138e53b4a9a80bb05fe042e31f95a3009e161c723406ba49a53b436c806a809b072c0c081e502ce04cc02681750792042c1624175a1d24704535404d823a) (q (ReplayFast.packedGroup 6 0x2252070c0a7078603b408b90c3088e057c070907b14ca433c40d887f110e4f3441d83d1000a5b0c85182e7022a080c7a487750616099c1c1411788f2029a076c3c3014e03b420286c309b6432c5578155053e0e2a053c3c320f6045c10c82e7000a083408b82e720f6086400289251d5e01cc05783e50c4242fc2fd83b3012e424461280930c3e433c1f78129280a033443f80a7098658fc85840e181c242fa07bc0f7025342fc86784e709c2136c31090c90b86055208bd07b184a024c86790bf0c421134bcc40f7812631ba076d0cf01c3024c5fd40d5aaca191a020c1110081032e121808f934a06ac57c808f1a8e3cf4ab28529091e064c22b8d44811f120c57c4053803e035406580d500a63304047405380a6005407685e901c103b637186dd0bbe038602980150e5e023a029c05301c2014c36e86e30bbe0fea029c00f003e014c065c731011d014e37286dd0dc6395ca3686e30196014c01e959927da298a070c01f151d035636e86e30bbe065c2f44047935a011a067d705162d02c61a780b0813701dc08b405d82ce20aa02dc7c903a1013e0be82d4804f0944137401784120652001c4cb0005004612180098012058c00481a311ca005c17f809b060a068c3f980cf001253f4070855900ee004416f80fb004e2cdc39b832d12e6163c1aa8b3f000a1d6c1e086c3080e0172013c7f300ee009c340944b08e61d2ca33804e802f016c004807700220b7c00b80d50b1e16642ac80fb08ae363403087372b420cb459f8d4112e5035600480170b3201dc00880fb0346115c04288e512d208e42b4809f038a0184c558816810b05143d8401780ee0044a8380fb166e002403b801100561ec2004c0770022005c07b8271001e002417f80d5025604bc00789c12bae57043b9844105960212004c07701ee2704138801701f6068c07687f3060a033c00480e70e962234a3387370402514a076c0ed00ee004407b82710252003c00b868301aa039c34f81be81db01dc076400980b6003c00440f780b6005c03b8011001e0df200bc0770022068c04d812d1cbe05940ab80810106051400b8309047215a41148a7b1241035602d800980ee0044004833b039209c2004c00902ae051439c808300ee00441be80d506126364495823901ee04c44904009833e044401e800913a9067e0198413000903fe4aa80fe82d30e5c0b4419d90a614ba0b4c19f02d2131a0cdc7b304850666a93976b09fa2044363418f875206220c5cb430741062611582ce830725b45a04059a5e601620c0c1b71a220a1c88e4047808e47920a0ca1b093239bc6f4814117c905d639c967282e71a448869087100e42aa0b8c54b019905ae0b5817123ba09fc8f4417185120a0c95e416ba2e6449413e862082d3067455c40dd90421a6a01ac03508760372014c0290469059e029959082af415449f8683074a055c20783050771055e0b3893f04d20e94045814d00ee055c0b4809f166d05a62dc88c313020db47168b3682cf41543bf808a82b7123c2468b06802f005c4d8414b802e0ec20a2c0171d81050e00b8e828267005c4fa4121802e34aa085c01712b103fe00b85aa81cb005c4af40cb802e256a054c0170f35028e10a81710521021e04381e903de4452043cea720bd0126b73865515c100ee09091e2805b475c14792d280271254500862f07c606c2006d075003e003486781fb21190036c5b8086801727bc07f8144800f1ce41bd87670709001683e8ed3000a18a400390d10076437c2268013217a039c870800b21b613841bb87771106045447190a5054a42cc0dd856d051e24742e785d10d4a1a9c3b786990d2a100c006400b800a001c86890df089a004c85e80e721c2180c01d83b30092115c86a80a317e601cc016813311ee424c43f888727a2207c41d80f10ada0a3c4c780a72166032c00580a9084a0afc86b40a7909e029c3e986ab039e592a051c44d2f3203c42b64049800a001c86890df089a004c85e80e721c20314016c4db09ce056c86c4013800a0394024800721a2001414280cd09b6138426784e713b6436486d90d7053e15b2003d905000b0014943801318c2001c01990df0d2e17dc02297431d5e141c007993d014610f422c962d027a43542b690db0c9a00b4c558223030500b623a90e10c12312c86b8c7104ce09dcb6390b28027001c0198005250e437c34b8125008a01ccba18eaf0a0e64f40518133087a116486a856d138262ac86d864d08ea023487080132dce2d04ae48172802704b4016951304761212003c03321be1a5c6de802f000a4a1c85e90df00e653f400990db0ad2227c0854005a50e437c0e38033214a193c34b8bf320ae438400281431ed9001601985f7214a2fcc34b9057000e193c33588d921c2059c30790d3109e36f4979942d056a42cc0a58005100d059e01982bb1b4e273c27990d6800f00cc2fb864f0cd6236c40188e1107662ac8498f6d2f36598c308856d000e06d431c86c52d0a43820a5d0e104ce052c13c828f216615b41618b8900ee54841e9965321b664c43cf82fc826704cc5f9414b8012050c8708109098205a42b6414384ce002414782790ada0664859410b806615b414180490e36145487081c721a1039600f90e0801f042c07287ed011659cc2c98459001e512ca9685e913223abcb528817076e24dc49f80968217) (ReplayFast.packedGroup 6 0x164c02985db0b7e1e24ac896e908662dc40c884ad0aed003e000823c801300041214007800202e2001c1b7097e486a000c0010006010479e40038002000c004839c8007001c0018000800f0464000400595360762000c007320a00040128031000200240008005021e0044015805f000a034c003869d0d3e000407386b90e9657042888629001e0c94b39947d00a2035409381b11511014616f873700c20bdc03140118056001c00080050e96570406980e7030e05fc394806701aa014400880650116161c09384b715110146037818d046e0284028821280cf001c015800500021d2c288800f12e656843eb862905be00940088169065a0e34b2388770d9623f439b885505ee033c23f811a805700ac0008005004a001c008806700621a74069851101ce0b7c007844b08e6365c20b8457085a0502015c001004a00aa033c031000e1a7c00280d32a3a019422b8192806300c4000406382d20cb44b995a130b2033cbdf80ba80bf00040048001074a023c14a893f000e1a7c34e8157067600143a580d30a22039c31482df001e0e04192805f0122061c0bf818d0b3608a404f872917760ce43e087930c56143c0358067065a018c1a5406780ce05a4544812680cf1f8c1cd887711fa5dcc42a86fb162a547c0338c3a80d7048cad080639d96049a02fc001000e1a7c34e8005001e16e4b3983a5070224fc502832700b3037411a400580d60efc002800700b2186c02f8968800b0164002959d00d60efa002c001000e016433680e7001e1a0c049809505622234c8280052efa259403187e6812b0004003861b0f4e1a7c336962b02b21d54b39409380ee040432e405980b20094000406bb20a001a02cc059000e01acc8283bf0c3205dca3e982f01de05d2047c001001e00241c2406b800e000449f95a308e2186402f40598002001c0078f3d002201641a099050009016600080071e7a00440078059152a04845e394eb00090166000800701ce641402c806392ca00143bc8063080e100c5c140638fea10448784059800e0004c82830504ce004479e977d12ca0164002c0050822101c9814059801e1a4410c805900c63fb4226941080c70e4c50840598d222cf40e140478da6152c0f981e7212e111c84a404582c21caa003c001000e00c6004808a800f000401283bd000e0004012800f001200c440b8681008a280c24c8c56808b205c8229835060a048c16f8d4b137a2f9c943810908762c6c14a82a3070225dc24c8b9d18c60c2c5368c948063003c0008025000e0c1400498d9008a00c414a82a105460e0418581fd006a352c0868977173a318ca238cf9157501160008009000e0bdc012800f00c224ec11c896d093211c4a8d85070496115c5fa806a8063011c00281f30065001e0008009000200940078a99001e00040128385033d000600087f331a6001c20786a1289619fc40b9075117e0edc09b9672800f0004c6980af0a561fcc31e863b01a600543999905119a025c47788bf022604dc0d480310d3a1cdc44b8007134100c631e80310f861a0c0314031801e042c5aa40018002038c0008031026e0514aa9809700b22cda018c031047200041538d67034e64140a7887d012d00c600082371d1605340514001812a08e404780012ce602bc081800f008a025c1118031054e007c6208e2514ce0b4c4d08ad88063025411c8045012e088c047800f0062035c40b82d312da568c1c283812f9e174a018c0950472011404b82230d0602bc081808f0002022c00780a708ae00c404c809d01250266033824a8063025c3108001006210f434892cd19e24bdc0fa92711322302400f842d0131029e23880939322101c51d4045812a08e434183252ce6022c0078045327a024c3ce854311520a9cc6c881701b61bc204ac08f01160c94b39800f0ff608dc04a83b7012e011428380930a8625cc40b8991001a427c3bb8cf0811f022c1929673011e1fec11b8095076e025c0228543067e205a047c2390d06022c21e9673015e040c00780bd012e00d41118229011e25b4ad193d92a36174c22b871102de173467182fd052e05ac0b984072609023e04b8239014e007c6208a671c4a1734140808f154d02f611c8683064a59cc04580450f3a150c45480a7854e56840538816811f0bb404740a785e60cb2051c0e3034604dc34281450b91024e22c808a80a355fcb394037853a4bca001c0511321000605390bf0002011401b400180025b0c00140378c42029c85f8115006e3a640514037814e42fc86680370c9a038201bc001000600dc83d80a7217e43348658697012617cc07b866711c220ec4c780a3aac6433a049c20d122d00de0539905217d000e000800301da1882001c0a7217e0b9c83d90cd2146193c00080f7006e000c049860921961a5c4378277024a42c416480be800741ec01b80c1219a17f4851811501ee433c1f78e990145000609490cf014e42fc86681172186193408a90c9000a1df407b907b105a0864145905b0c42000c7aa88d9218a00049e880f9017a1702094d0cd022e430c08a90c9000a04a4310882d20f504a60539685217d045e053993d217d045605394fd217d03de05390bf219a110c070d93d2185029e86680e12192114483d8a65014e001410c877d01ee28dc08a867b0956428c145869127aa003207bc3c301ed029e05380ed82ba)))) (q (q (ReplayFast.packedGroup 6 0x12407f80ec802b06a4006816d27b659cc0ef88cd001e005483a816f092600944c98d9f1cb20c3408940118006004470381a5001a000437780d50d2600540b18029004a0064a1e801d0042009c1359149227e103483195f90465009e0128021002a44742029126804309b414184e3238d007600e826d0506473200ed14704d6449200cc6ef0e5e1a4c0b18029004a47dc141826b0032451c3e795f3021e02d200cc02502c6007400a858500ba5b9c00c9139042a1a5c05e40198dde13248a180192be500768c9824122ed000e0088163029a381c0148025001a0004137943d0f960074010802b004e000a015d52f130a024a013c00d0052381c0088163004a0004137943d0f960074010879101ae381c4c286510662127476d40218182000a00ec0250022058c0068001005209bca1e87cb029a0074afd8ec3018a500c2f38444803b00440408083000206947038029001a09bc0b18025287a1f2c310801d01521ce40108229001d0086014800d04de00040d28e070022058c012943d0f96188400e8083010202a439c802104c6029421e802d0072035c06a814d027a255c3e08553004e17c4b0383ca804f020404189570e1e381c0078065013e26140518942804317842f385d904b62504099401d81ae0354014825f150a204c063803b07520a3c1fa91b323c208b4330837e8023381c0068e85013900360788077020600fc0574001803a034c007800d003a00040d2812d07da0044010868d013e568c23890450f62102440684ff0339008600083ed014e0046015845700810006013808b0002546c00e816d001a0084008847108ae242c17e80b9213602446d840278116000423884571216001a010c85300c50006077801d004259ccc96800d28fa05b483a83ab075a1a8c01389370001009e04b832f0de9008600e816d001a0094ad180010042023c022402180c20054086400d803a009419d836906d60d9c1929673005201e40b6800d0d8600540138035001e0ea4023804b061a0c74010404b87520e9c1b3836b0096367c34983ea80970c8c20481a0808f00bcb39808b0b962af460b87d906c6303c3b8810d2a361a8a01ac00f06ce00a40238021006a4bca023c367031d00d61b39527031e1b1a013c367003a0da40b6800d002a01e40148325004a41d400783a70752063c1158537004218949798199325900360128367005201e4007836906d6009c19283a904de06246cf821b011610f4b3983ef001a00d40238a3b00765014147887f234220f41fb804b111651f48ef4047836e0604143840d07ee4864a3e9202806b0fbc31081b7030210341fb810128fa447a006c3690b96009401a8367005201e4007836b004e0c941d4826f0312086c045843d001a18843bd8087182e1b3c606400d804a0c2c0618047001a3032023c11d050e0a3c01691e123660f2c32781ff10fd007600e812d02f6061432e80712b32519a00ec01d008e017c0bc87b701360cda02fc047003a02bc15681a91c3e0cda023c0e9003b00741ce8325060206a417d80f10052011c03c888d19be3abc07e4047860202ac02f401d815600440d2836901b201dc00e8301005203ec17d83ad02923abc04b86b90c5a021424988d501ce20047098a311272153492d806b017e011c319807c812f0894007401d86020da4ad487b7001e1f0c617807701b2069416f8865013e025c00f9435102e2cdc22c801d0125025e05583692b521edc0d287c3185e219400893e9001e027c11480290dde205c04b899112e60d7cc5e40ab860e1fdc0bc80b7015d0276377806193420acc014405f8dde00460fb836b0ece513400787f10f320044020c47100dd00ae096836900ee08ea014c121019602744858559286a144408a811f03ee036c02087d701ae5f6c071802b0b2a161c030802917b61d6c02f884d0156128c4598405022d04861cc800882371bf4175863314ed0466429800881b7036cc69811e81b71f7c24d809d03ee2c2c08c8b010236036c31896f316062bfc055c51d0df61c54bed8565094602aa08dc49b0235046624d81190237038c57d4119813a14a424d809d03ee2c2c38a8aff2fb663d4a1a8aad1562032c2bf82d93262161c1328b02822f228c27441158a5a50d2089ccbb1579043e0c687a705b5042e6cf800e813318dc04c4101a24e0a1c90c40f98c6624d207bc457121501fe03f887081df00bc24d848115950096004955308b2242c0378455004903b629b87128167126c24b8b66813306bc017402588e2003a008c4570132004405980088023039c2c985890f121e3c2ed85bf00221ba43708025086a24ac00782f508410006000834881c700040ad40e18002066a06ec0010305008e000802281b700046b240ad800202b206bc00102710356000813e805f000401740cf80021b42060c00103a902fe00081f8817b0004092406d800201b205dc001047d02e6000830e814f00040c540a380021212050c0010b0502760008b0481330004b844097800225aa04ac0010845024e00084a8812300049ea408f80025e7203ec0012ef501e6000905480df00045a0406b800250e2033c00116890196000864080c70004323406180022e8a02fc0011aed01460008b6a808300046c5403180023a7a015c0011aad00a60008d7c804b0004b1c807900fa0644256802904790046000878f0b12) (q (ReplayFast.packedGroup 5 0xc83a800680330044001885b002a0e9400e802b06ce00641d38035031a00c201ac011003200541d2802b01e602b4399801d074e1fdc08a880f01ba003a018c09511a500ae0088015074e1fdc1d2802904de03240018115021601ba00cc015074e0e9400887f7137e0dd43a787b30e0200743c087070219005608c8011801200ac00c839d003200ac1d280150006048c00898ab126e086428389bc805b097449c401981f60062015c01901f6006400780b7015e51443fe800300ce568c23880df1b3e13f403f4019816600c424c8050802b06b400440118006496c0d6909e8017000c004800f019e155c13894910ec62e32002c1f70a5a1bba001c005004a00ac01684fb001200041d282b9000657ec045974f0f9e381c1b980110052188451d8cf10016138c0604003800a00ac00483a9074a000401684fb004a000c22d97850f2a0c94b39816d07061f3c00a800f045611c429b803700321b9c28f4015805600240008025000a000cbc2845b0f2a0e0c01683a5142e0052016c02b2d4e01e4057402b80120004b5b80052d4e007c013c02513890086154804d005100160018009001e02440068001045608a4002807907520e9c00e805b032a02d42d482cd083a053429d8021011660d422d40218a8e5d8200ec2af04de00a2002c061075a0eac0024003800601d400e80552b3200f400781a3028a03941148190803b000c004800f08ae242c402800d11620372002c6b9000a00a2008c2df06e60042001c8050012003c1158229003a000c1d680750116113c4e3805900421d1a001c01d004e003c11480090006201416995ff011600340008011034a0aa444780d0803b007400782290012000c045873906e6033c4f288be804f002401383a52bfe02ba013c00f045208ac004880500ea57fc045844f001a02bc0d289c7075a016419e88a102c90076007822904560024001801f1d1e007401383a50d1e0eac39880f1067a01d4045819111425252013c0af00aa1c7a00ec009022a3a3c0018053001e08a411587430e5e01a419e8e87074e064402787431d0e014cafd808b327a003400087cf060600a4008800b026a0282001c0750116113cc9e801d00c6182c0018009074a0eb44e3800f0e4a1d1c115814b004322841294003801201d4044804300c2022c1b98002803b01d40448043089e022cafd802104ae002442986db0039008603a80890086022cafd880501c2009c01480eb00ea022402195fb066a055c010402781160c0c004402184ce09bc1308b87087100761d4837300520b3c1374019866a050c0374015801a06a4000816d119a4f6c06882a902de124c1d4801502a6) (ReplayFast.packedGroup 4 0x50d400d4001874a004438a806302220c040828e970a6600a4000802c8007003400381f700221c5400586ef000e005c008871500c6000c1b9867720ea022c07b847101dd002e00b8011002a1c54031800b003219dc0128012803306dc08040138006004438a806320ea02bc0038017002a00a41b9808b002603dc238810d01ea051a009c02f002a022c21e80130cc2485c066935c802707dc63f400b802e0e9c00880150e2a018c0018a8325f6477c31092fd0cee0004b738025044a51c448b828f0bce004c0b892ce800f000c00c801d00221c54031800b000d00760748017a8a2005c00dc0030033367c0374017800a006a00ac71501310016005822500221c5400180090352001417d8bdf118655f4c4140058012089c11280110e2a00542dc83ad06020424195824d0052223429b8005002e01b200ac009044a06a4069800100420344030400b844a041c35b818502f6002c0888003004201ec16d87b9075e0022005c709022208940088715002a0064107807703461adc0a8800b00120ea41b9802901922cd41374019802a0da400440158e12565c0888227044a000c0048e9707521adc0838057064604ec05d9471014e01bc0fb85290f6a0e3c1c140118012003400a83a70022008c00c86770029006600c801f002200541d28115000f))) (q (ReplayFast.packedGroup 2 0x242447e811b10c6574c56d95a71d662b92001c1f715da00a4178836100660e9400140078002126c55e4005800202e2001c6ef01f10006007800900221c54031801500060e940008007000a009a003c011002a000c000871500c60e9401980070816086416e4007800e64f4a1a801b00e602340374007812e) (q (ReplayFast.packedGroup 1 0x1424d8aea800b000405e4003800202f400280fb0002172c24d80070fbe002400a800503ee018c0008aed0006217c1808add15c6148c36480b1121e) (ReplayFast.packedGroup 0 0x400480b9286a000c38a852d002202e2001c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37749 : (runProg 6 (evenMask 217) (s37749,get4 s37749 0) p37749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h70 h72 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37749 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,Z6587,(R u1 Z4 1)⟩,⟨Z1046,Z4424,(R Z7262 u82 82),Z1046⟩,⟨(R u36 Z1828 36),(R (R Z5194 u84 84) u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2550 49),Z5749,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u70 Z282 70),Z3635,(R Z6755 u82 82),(R u70 Z282 70)⟩,⟨Z1301,Z4680,Z7443,Z1301⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5298 u84 84),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u127 Z2840 127),(R Z5852 u106 106),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z603 76),Z3862,Z6870,(R u76 Z603 76)⟩,⟨(R u76 Z1432 76),(R Z4820 u72 72),Z7688,(R u76 Z1432 76)⟩,⟨Z2229,(R Z5413 u86 86),Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z6124,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4224 u84 84),Z7159,(R u79 Z745 79)⟩,⟨(R Z1550 u86 86),(R Z5074 u86 86),Z7836,(R Z1550 u86 86)⟩,⟨Z2368,Z5580,Z2368,Z2368⟩,⟨Z3199,Z6335,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R Z6624 u118 118),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),Z4500,Z7297,(R Z1154 u24 24)⟩,⟨Z1893,(R Z5224 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2634 113),Z5804,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3708,Z6778,(R Z349 u72 72)⟩,⟨Z1326,Z4720,Z7584,Z1326⟩,⟨Z2083,(R Z5327 u86 86),Z2083,Z2083⟩,⟨(R (R Z2906 u104 104) u118 118),Z5870,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3980 u72 72),(R Z7047 u82 82),(R u15 Z621 15)⟩,⟨Z1480,(R Z4848 u72 72),Z7724,Z1480⟩,⟨Z2254,(R Z5489 u106 106),Z2254,Z2254⟩,⟨Z3092,(R Z6163 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z768 15),(R Z4272 u86 86),(R Z7176 u82 82),(R u15 Z768 15)⟩,⟨(R Z1630 u24 24),Z5111,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2399 u106 106),Z5626,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R Z3229 u118 118),(R Z6443 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3509,(R Z6683 u118 118),(R u65 Z65 65)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R Z4594 u106 106),Z7350,(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨(R u40 Z1926 40),(R Z5245 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2695 u84 84),(R Z5820 u106 106),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z459,Z3756,Z6820,Z459⟩,⟨Z1366,(R (R Z4770 u72 72) u84 84),(R Z7641 u118 118),Z1366⟩,⟨Z2137,(R Z5359 u86 86),Z2137,Z2137⟩,⟨Z2961,(R Z5947 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z694,(R Z4034 u72 72),Z7098,Z694⟩,⟨Z1503,(R Z4879 u72 72),Z7744,Z1503⟩,⟨Z2328,Z5530,Z2328,Z2328⟩,⟨Z3112,(R Z6215 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z877,Z4318,(R Z7201 u82 82),Z877⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5142,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2496,Z5683,Z2496,Z2496⟩,⟨(R u127 Z3253 127),Z6500,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,Z6732,(R u65 Z130 65)⟩,⟨Z1285,Z4638,Z7412,Z1285⟩,⟨(R u40 Z1980 40),(R Z5280 u84 84),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2768,Z5836,Z2768,Z2768⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3817,Z6838,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1395,(R (R Z4791 u72 72) u86 86),Z7663,Z1395⟩,⟨Z2153,(R Z5394 u86 86),Z2153,Z2153⟩,⟨Z2998,Z6007,Z2998,Z2998⟩⟩,⟨⟨Z716,Z4168,Z7118,Z716⟩,⟨Z1519,(R Z4896 u72 72),(R Z7768 u118 118),Z1519⟩,⟨Z2352,Z5561,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6262,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z969,Z4368,(R (R Z7236 u82 82) u118 118),Z969⟩,⟨Z1791,(R Z5172 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2531 113),Z5728,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z6548,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z6595 u118 118),(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),(R Z4444 u106 106),(R Z7282 u82 82),(R Z1070 u86 86)⟩,⟨(R u36 Z1832 36),(R (R Z5199 u84 84) u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2575 113),Z5792,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3649,(R Z6761 u82 82),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1305,Z4694,Z7458,Z1305⟩,⟨(R u40 Z2040 40),(R Z5302 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2849 127),Z5856,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z607 76),Z3873,Z6877,(R u76 Z607 76)⟩,⟨(R Z1442 u84 84),(R Z4824 u72 72),(R Z7695 u118 118),(R Z1442 u84 84)⟩,⟨Z2237,(R Z5417 u86 86),Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6132,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4240 u84 84),Z7163,(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5081 u86 86) u106 106),Z7841,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2377,Z5584,Z2377,Z2377⟩,⟨Z3209,Z6348,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z6659,(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),Z4518,Z7321,(R u88 Z1161 88)⟩,⟨Z1900,(R Z5229 u84 84),Z1900,Z1900⟩,⟨Z2647,Z5808,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z415 1),Z3718,Z6784,(R u1 Z415 1)⟩,⟨(R Z1335 u82 82),(R (R Z4751 u72 72) u84 84),Z7596,(R Z1335 u82 82)⟩,⟨Z2105,(R Z5335 u86 86),Z2105,Z2105⟩,⟨(R u49 Z2920 49),Z5883,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z3992 u72 72),(R (R Z7051 u82 82) u118 118),(R u79 Z645 79)⟩,⟨Z1490,(R Z4855 u72 72),(R Z7728 u118 118),Z1490⟩,⟨(R u76 Z2275 76),(R Z5493 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3096,(R Z6170 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4288 u86 86) u106 106),(R Z7183 u82 82),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u88 Z1647 88),Z5118,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6455,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z6691,Z88⟩,⟨Z1259,Z4604,Z7357,Z1259⟩,⟨Z1932,(R (R Z5251 u84 84) u106 106),Z1932,Z1932⟩,⟨(R (R Z2699 u84 84) u100 100),Z5824,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z482 u12 12),Z3762,Z6825,(R Z482 u12 12)⟩,⟨Z1375,(R (R Z4775 u72 72) u84 84),Z7646,Z1375⟩,⟨Z2141,(R Z5369 u86 86),Z2141,Z2141⟩,⟨Z2977,(R Z5964 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u70 Z702 70),(R Z4048 u72 72),Z7104,(R u70 Z702 70)⟩,⟨Z1507,(R (R Z4883 u72 72) u106 106),Z7755,Z1507⟩,⟨Z2338,(R Z5535 u106 106),Z2338,Z2338⟩,⟨Z3116,(R Z6224 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z889,Z4336,(R Z7218 u82 82),Z889⟩,⟨Z1730,Z5157,Z1730,Z1730⟩,⟨(R Z2504 u104 104),Z5693,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),Z6515,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3594,Z6738,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1289,Z4648,Z7423,Z1289⟩,⟨Z2019,(R Z5284 u84 84),Z2019,Z2019⟩,⟨Z2775,(R Z5840 u106 106),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z550 79),Z3829,Z6843,(R u79 Z550 79)⟩,⟨Z1401,(R (R Z4796 u72 72) u86 86),Z7675,Z1401⟩,⟨Z2157,(R (R Z5399 u86 86) u106 106),Z2157,Z2157⟩,⟨Z3009,Z6015,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z727 15),Z4184,Z7127,(R u15 Z727 15)⟩,⟨Z1529,(R Z4900 u72 72),Z7786,Z1529⟩,⟨Z2356,(R Z5566 u106 106),Z2356,Z2356⟩,⟨(R u127 Z3162 127),Z6279,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z978,Z4376,(R Z7244 u82 82),Z978⟩,⟨(R Z1813 u100 100),(R Z5176 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2535 113),(R Z5734 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),Z6556,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,Z6607,(R u65 Z19 65)⟩,⟨Z1075,Z4460,(R Z7287 u82 82),Z1075⟩,⟨(R u40 (R u36 Z1836 36) 40),(R (R Z5204 u84 84) u86 86),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u49 Z2598 49),(R Z5796 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z300,Z3668,Z6767,Z300⟩,⟨Z1310,Z4700,(R Z7486 u118 118),Z1310⟩,⟨(R u40 Z2044 40),(R Z5307 u84 84),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2859,Z5860,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z611 76),Z3878,(R Z6881 u118 118),(R u76 Z611 76)⟩,⟨Z1456,(R Z4830 u72 72),Z7702,Z1456⟩,⟨Z2242,Z5429,Z2242,Z2242⟩,⟨(R u127 Z3063 127),Z6147,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4254 u86 86),Z7167,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5085 u86 86),(R Z7848 u118 118),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2384,Z5599,Z2384,Z2384⟩,⟨Z3216,Z6411,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R Z6667 u118 118),(R u1 Z37 1)⟩,⟨Z1171,Z4530,Z7334,Z1171⟩,⟨Z1912,(R Z5234 u84 84),Z1912,Z1912⟩,⟨(R u36 Z2664 36),Z5812,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z6806,(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),(R Z4757 u72 72),Z7629,(R Z1339 u82 82)⟩,⟨Z2121,(R Z5339 u86 86),Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z5907,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4014 u72 72),Z7062,(R u79 Z656 79)⟩,⟨Z1494,(R (R Z4869 u72 72) u106 106),(R Z7732 u118 118),Z1494⟩,⟨Z2295,Z5509,Z2295,Z2295⟩,⟨Z3101,(R Z6192 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4300 u86 86),(R Z7187 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,Z5123,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5640,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),Z6475,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,Z6700,(R u65 Z115 65)⟩,⟨Z1265,Z4612,Z7387,Z1265⟩,⟨Z1941,(R Z5259 u84 84),Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z5828,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3771,Z6829,(R u76 Z486 76)⟩,⟨Z1383,(R (R Z4780 u72 72) u84 84),(R Z7650 u118 118),Z1383⟩,⟨Z2145,(R (R Z5383 u86 86) u106 106),Z2145,Z2145⟩,⟨Z2986,Z5984,Z2986,Z2986⟩⟩,⟨⟨Z707,Z4130,Z7108,Z707⟩,⟨Z1511,(R (R Z4887 u72 72) u106 106),Z7760,Z1511⟩,⟨Z2343,(R Z5552 u106 106),Z2343,Z2343⟩,⟨Z3120,Z6234,Z3120,Z3120⟩⟩,⟨⟨Z940,Z4348,(R (R Z7225 u82 82) u118 118),Z940⟩,⟨(R (R Z1760 u100 100) u106 106),Z5161,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2518 49),Z5703,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z6523,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3613,Z6745,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1293,(R Z4658 u106 106),Z7430,Z1293⟩,⟨(R Z2027 u104 104),(R Z5288 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2779,(R Z5844 u106 106),Z2779,Z2779⟩⟩,⟨⟨(R u79 Z557 79),Z3847,Z6847,(R u79 Z557 79)⟩,⟨Z1409,(R Z4800 u72 72),(R Z7680 u118 118),Z1409⟩,⟨Z2191,(R Z5403 u86 86),Z2191,Z2191⟩,⟨(R Z3015 u106 106),(R Z6023 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4194 u84 84),Z7132,(R u15 Z734 15)⟩,⟨Z1536,(R Z5061 u84 84),Z7793,Z1536⟩,⟨Z2360,(R Z5570 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3166 127),Z6284,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z985,(R Z4396 u106 106),(R Z7248 u82 82),Z985⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5180,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2541,Z5738,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6564 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6616,(R u65 Z23 65)⟩,⟨Z1094,Z4480,(R Z7291 u82 82),Z1094⟩,⟨Z1873,(R Z5208 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2623 113),(R Z5800 u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3701,Z6774,(R u79 Z341 79)⟩,⟨Z1318,Z4712,(R Z7576 u118 118),Z1318⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5311 u84 84),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u40 Z2873 40),Z5865,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u76 Z615 76),Z3882,(R Z7041 u82 82),(R u76 Z615 76)⟩,⟨Z1470,(R Z4836 u72 72),Z7718,Z1470⟩,⟨(R u36 Z2247 36),(R Z5457 u106 106),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3085,Z6155,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z761 15),(R Z4264 u86 86),Z7171,(R u15 Z761 15)⟩,⟨Z1606,(R Z5095 u106 106),Z1606,Z1606⟩,⟨Z2394,Z5607,Z2394,Z2394⟩,⟨(R Z3225 u118 118),Z6428,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z6675,(R u1 Z44 1)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),Z4544,(R Z7341 u118 118),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨Z1922,(R (R Z5240 u84 84) u106 106),Z1922,Z1922⟩,⟨Z2669,Z5816,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z449 65),Z3741,Z6815,(R u65 Z449 65)⟩,⟨Z1344,(R Z4764 u72 72),Z7635,Z1344⟩,⟨(R Z2131 u106 106),(R Z5349 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),Z5931,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4022 u72 72) u106 106),Z7072,(R u79 Z660 79)⟩,⟨Z1499,(R Z4873 u72 72),Z7738,Z1499⟩,⟨Z2318,Z5515,Z2318,Z2318⟩,⟨Z3108,(R Z6200 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4310 u86 86),(R Z7196 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u40 Z2465 40),Z5659,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3249 127),Z6484,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z6708,(R u65 Z126 65)⟩,⟨Z1274,Z4628,Z7394,Z1274⟩,⟨(R u70 Z1968 70),(R Z5265 u84 84),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2744 113),Z5832,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3810,Z6834,(R u76 Z499 76)⟩,⟨Z1390,(R (R Z4785 u72 72) u86 86),Z7657,Z1390⟩,⟨Z2149,(R Z5388 u86 86),Z2149,Z2149⟩,⟨Z2990,Z5992,Z2990,Z2990⟩⟩,⟨⟨(R u70 Z712 70),Z4144,Z7114,(R u70 Z712 70)⟩,⟨Z1515,(R Z4892 u72 72),(R Z7764 u118 118),Z1515⟩,⟨Z2348,Z5557,Z2348,Z2348⟩,⟨Z3124,Z6254,Z3124,Z3124⟩⟩,⟨⟨(R Z964 u84 84),Z4360,(R Z7229 u82 82),(R Z964 u84 84)⟩,⟨Z1765,(R Z5165 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z5721,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z6536,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3618,(R Z6751 u82 82),(R u65 Z233 65)⟩,⟨Z1297,(R Z4668 u106 106),Z7434,Z1297⟩,⟨(R u40 Z2032 40),(R (R Z5294 u84 84) u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u63 Z2824 63),(R Z5848 u106 106),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3858,Z6853,(R u76 Z599 76)⟩,⟨Z1424,(R Z4815 u72 72),Z7684,Z1424⟩,⟨Z2218,(R Z5408 u86 86),Z2218,Z2218⟩,⟨(R u63 Z3023 63),(R Z6104 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4204 u84 84),Z7136,(R u15 Z741 15)⟩,⟨Z1545,(R Z5069 u84 84),Z7807,Z1545⟩,⟨Z2364,Z5575,Z2364,Z2364⟩,⟨Z3195,Z6311,Z3195,Z3195⟩⟩,⟨⟨(R Z996 u24 24),Z4412,(R Z7254 u82 82),(R Z996 u24 24)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5187,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u49 Z2546 49),Z5742,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),Z6579,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z6588,(R u1 Z5 1)⟩,⟨Z1048,Z4428,(R Z7264 u82 82),Z1048⟩,⟨(R u40 (R u36 Z1829 36) 40),(R (R Z5195 u84 84) u86 86),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u49 Z2551 49),Z5752,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u70 Z291 70),Z3637,(R Z6756 u82 82),(R u70 Z291 70)⟩,⟨Z1302,Z4684,Z7444,Z1302⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5299 u84 84),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u127 Z2841 127),Z5853,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z604 76),Z3863,Z6873,(R u76 Z604 76)⟩,⟨Z1433,(R Z4821 u72 72),Z7692,Z1433⟩,⟨Z2230,(R Z5414 u86 86),Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z6127,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4228 u84 84) u106 106),Z7160,(R u79 Z746 79)⟩,⟨(R Z1551 u86 86),(R Z5077 u86 86),Z7837,(R Z1551 u86 86)⟩,⟨Z2369,Z5581,Z2369,Z2369⟩,⟨Z3200,Z6336,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,Z6628,(R u65 Z28 65)⟩,⟨(R u88 Z1156 88),Z4504,Z7304,(R u88 Z1156 88)⟩,⟨Z1894,(R Z5226 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2635 113),Z5805,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3710,Z6781,(R (R Z374 u6 6) u24 24)⟩,⟨Z1327,Z4724,Z7585,Z1327⟩,⟨Z2084,(R Z5328 u86 86),Z2084,Z2084⟩,⟨Z2912,Z5871,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z3982 u72 72) u84 84),(R Z7048 u82 82),(R u15 Z622 15)⟩,⟨Z1481,(R Z4850 u72 72),(R Z7725 u118 118),Z1481⟩,⟨(R u36 Z2256 36),(R Z5490 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3093,(R Z6164 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4278 u86 86),(R Z7177 u82 82),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1631 u24 24),Z5112,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2400 u106 106),Z5628,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3233 63),Z6446,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R Z6684 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R Z4596 u106 106),(R Z7351 u118 118),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨(R u40 Z1927 40),(R Z5246 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5821 u106 106),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z478,Z3758,Z6821,Z478⟩,⟨Z1369,(R (R Z4771 u72 72) u84 84),Z7642,Z1369⟩,⟨Z2138,(R Z5360 u86 86),Z2138,Z2138⟩,⟨Z2965,Z5959,Z2965,Z2965⟩⟩,⟨⟨(R Z695 u6 6),(R Z4036 u72 72),Z7101,(R Z695 u6 6)⟩,⟨Z1504,(R Z4880 u72 72),Z7745,Z1504⟩,⟨Z2329,Z5531,Z2329,Z2329⟩,⟨Z3113,(R Z6216 u82 82),Z3113,Z3113⟩⟩,⟨⟨Z886,Z4320,(R Z7215 u82 82),Z886⟩,⟨Z1712,Z5144,Z1712,Z1712⟩,⟨(R Z2501 u104 104),(R Z5688 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3254 127),Z6504,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z139,Z3589,Z6735,Z139⟩,⟨Z1286,Z4640,Z7413,Z1286⟩,⟨Z1989,(R Z5281 u84 84),Z1989,Z1989⟩,⟨Z2769,Z5837,Z2769,Z2769⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3823,Z6839,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1396,(R (R (R Z4792 u72 72) u86 86) u106 106),(R Z7665 u118 118),Z1396⟩,⟨Z2154,(R Z5396 u86 86),Z2154,Z2154⟩,⟨Z3002,Z6008,Z3002,Z3002⟩⟩,⟨⟨(R u70 Z717 70),Z4172,Z7119,(R u70 Z717 70)⟩,⟨Z1520,(R Z4897 u72 72),Z7770,Z1520⟩,⟨Z2353,Z5562,Z2353,Z2353⟩,⟨(R u127 Z3152 127),Z6270,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z972,Z4370,(R Z7237 u82 82),Z972⟩,⟨Z1808,(R Z5173 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2532 113),Z5730,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),Z6551,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z6596 u118 118),(R u1 Z12 1)⟩,⟨(R Z1071 u86 86),Z4448,(R Z7284 u82 82),(R Z1071 u86 86)⟩,⟨(R u36 Z1833 36),(R (R Z5200 u84 84) u86 86),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5793,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u86 86),Z3661,(R (R Z6762 u82 82) u118 118),(R (R (R u70 Z297 70) u72 72) u86 86)⟩,⟨Z1306,Z4696,(R Z7481 u118 118),Z1306⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5303 u84 84),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u127 Z2850 127),Z5857,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z608 76),Z3874,Z6878,(R u76 Z608 76)⟩,⟨Z1447,(R Z4825 u72 72),Z7696,Z1447⟩,⟨Z2238,Z5418,Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6135,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4244 u84 84),Z7164,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5082 u86 86),Z7845,(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2378,Z5585,Z2378,Z2378⟩,⟨Z3210,Z6404,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z6660,(R u65 Z32 65)⟩,⟨(R u88 Z1162 88),Z4520,Z7331,(R u88 Z1162 88)⟩,⟨Z1901,(R Z5231 u84 84),Z1901,Z1901⟩,⟨(R u36 Z2655 36),Z5809,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u1 Z426 1),Z3719,Z6789,(R u1 Z426 1)⟩,⟨(R Z1336 u82 82),(R (R Z4752 u72 72) u86 86),Z7604,(R Z1336 u82 82)⟩,⟨Z2107,(R Z5336 u86 86),Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z5891,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4000 u72 72),(R Z7052 u82 82),(R u79 Z646 79)⟩,⟨Z1491,(R Z4857 u72 72),Z7729,Z1491⟩,⟨(R u76 Z2278 76),Z5495,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3097,(R Z6172 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4292 u86 86),(R Z7184 u82 82),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u88 Z1649 88),Z5119,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5637 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z6456,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z6692,(R u1 Z91 1)⟩,⟨Z1260,Z4606,Z7359,Z1260⟩,⟨(R u40 Z1935 40),(R Z5254 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2700,Z5825,Z2700,Z2700⟩⟩,⟨⟨(R Z483 u12 12),Z3763,Z6826,(R Z483 u12 12)⟩,⟨Z1376,(R (R Z4776 u72 72) u84 84),Z7647,Z1376⟩,⟨Z2142,(R Z5370 u86 86),Z2142,Z2142⟩,⟨Z2978,Z5966,Z2978,Z2978⟩⟩,⟨⟨Z703,(R Z4122 u84 84),(R Z7105 u118 118),Z703⟩,⟨Z1508,(R (R Z4884 u72 72) u106 106),Z7756,Z1508⟩,⟨Z2340,Z5538,Z2340,Z2340⟩,⟨Z3117,(R (R Z6227 u82 82) u118 118),Z3117,Z3117⟩⟩,⟨⟨Z917,Z4340,(R Z7222 u82 82),Z917⟩,⟨Z1737,(R Z5158 u106 106),Z1737,Z1737⟩,⟨(R Z2505 u104 104),Z5694,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3258 127),Z6516,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z194,Z3595,Z6739,Z194⟩,⟨Z1290,(R Z4652 u106 106),Z7424,Z1290⟩,⟨Z2022,(R (R Z5285 u84 84) u106 106),Z2022,Z2022⟩,⟨Z2776,(R Z5841 u106 106),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z551 79),Z3830,Z6844,(R u79 Z551 79)⟩,⟨Z1403,(R (R Z4797 u72 72) u86 86),Z7677,Z1403⟩,⟨Z2159,(R (R Z5400 u86 86) u106 106),Z2159,Z2159⟩,⟨(R Z3012 u106 106),Z6016,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z730 15),Z4188,Z7128,(R u15 Z730 15)⟩,⟨Z1530,(R Z4901 u72 72),Z7788,Z1530⟩,⟨Z2357,(R Z5567 u106 106),Z2357,Z2357⟩,⟨(R u127 Z3163 127),Z6280,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z979,Z4380,(R Z7245 u82 82),Z979⟩,⟨(R Z1814 u100 100),(R Z5177 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2537 113),(R Z5735 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z6559,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z6608,(R u65 Z20 65)⟩,⟨Z1081,Z4464,(R (R Z7288 u82 82) u118 118),Z1081⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5205 u84 84) u86 86),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2610 49),(R Z5797 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3670,Z6768,(R u15 Z308 15)⟩,⟨Z1311,Z4704,Z7567,Z1311⟩,⟨(R u40 Z2045 40),(R Z5308 u84 84),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2860,Z5861,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z612 76),Z3879,Z6882,(R u76 Z612 76)⟩,⟨Z1464,(R (R Z4831 u72 72) u106 106),(R Z7703 u118 118),Z1464⟩,⟨Z2243,Z5430,Z2243,Z2243⟩,⟨Z3068,Z6148,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z754 79),(R Z4258 u86 86),(R Z7168 u118 118),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5086 u86 86),(R Z7851 u118 118),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2388,(R Z5601 u106 106),Z2388,Z2388⟩,⟨Z3219,Z6412,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R Z6668 u118 118),(R u1 Z38 1)⟩,⟨Z1174,Z4532,Z7338,Z1174⟩,⟨Z1918,(R Z5236 u84 84),Z1918,Z1918⟩,⟨Z2665,Z5813,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z441 65),Z3737,Z6807,(R u65 Z441 65)⟩,⟨(R Z1340 u82 82),(R Z4759 u72 72),Z7631,(R Z1340 u82 82)⟩,⟨Z2122,(R Z5341 u86 86),Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z5911,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4016 u72 72),Z7063,(R u79 Z657 79)⟩,⟨Z1495,(R Z4870 u72 72),Z7735,Z1495⟩,⟨Z2300,Z5510,Z2300,Z2300⟩,⟨Z3105,(R Z6195 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4304 u86 86),(R Z7190 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5127,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5642,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),Z6476,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3561,(R Z6703 u118 118),(R u65 Z116 65)⟩,⟨Z1267,Z4616,Z7389,Z1267⟩,⟨Z1955,(R Z5260 u84 84),Z1955,Z1955⟩,⟨(R u113 Z2738 113),Z5829,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3773,Z6830,(R u76 Z488 76)⟩,⟨Z1387,(R (R Z4781 u72 72) u84 84),Z7651,Z1387⟩,⟨Z2146,(R Z5385 u86 86),Z2146,Z2146⟩,⟨Z2987,Z5985,Z2987,Z2987⟩⟩,⟨⟨(R u70 Z708 70),Z4132,Z7109,(R u70 Z708 70)⟩,⟨Z1512,(R (R Z4888 u72 72) u106 106),(R Z7761 u118 118),Z1512⟩,⟨Z2344,Z5554,Z2344,Z2344⟩,⟨Z3121,Z6242,Z3121,Z3121⟩⟩,⟨⟨Z941,Z4352,(R Z7226 u82 82),Z941⟩,⟨(R Z1761 u100 100),Z5162,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2524 49),Z5704,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3262 127),(R Z6527 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3614,Z6747,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1294,(R Z4660 u106 106),Z7431,Z1294⟩,⟨(R Z2028 u104 104),(R Z5289 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,(R Z5845 u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z593 76),Z3848,Z6850,(R u76 Z593 76)⟩,⟨Z1412,(R Z4802 u72 72),Z7681,Z1412⟩,⟨Z2212,(R Z5404 u86 86),Z2212,Z2212⟩,⟨(R Z3016 u106 106),Z6027,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4198 u84 84),Z7133,(R u15 Z735 15)⟩,⟨Z1538,(R Z5062 u84 84),(R Z7794 u118 118),Z1538⟩,⟨Z2361,(R Z5571 u106 106),Z2361,Z2361⟩,⟨Z3175,(R Z6286 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z986,Z4400,(R Z7251 u82 82),Z986⟩,⟨(R u36 Z1820 36),Z5182,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2542 49),Z5739,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),Z6567,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6619,(R u65 Z24 65)⟩,⟨Z1129,Z4484,(R (R Z7292 u82 82) u118 118),Z1129⟩,⟨Z1885,(R (R Z5215 u84 84) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2624 113),(R Z5801 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3703,Z6775,(R u79 Z343 79)⟩,⟨Z1320,Z4714,Z7577,Z1320⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5312 u84 84),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R Z2881 u24 24),Z5866,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z616 76),Z3883,(R Z7042 u82 82),(R u76 Z616 76)⟩,⟨Z1471,(R Z4838 u72 72),Z7719,Z1471⟩,⟨Z2248,(R Z5474 u106 106),Z2248,Z2248⟩,⟨Z3086,Z6156,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z762 15),(R Z4266 u86 86),(R Z7172 u118 118),(R u15 Z762 15)⟩,⟨(R Z1627 u24 24),Z5102,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2395 u106 106),Z5619,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3226,Z6432,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z6676,(R u1 Z45 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4548,Z7342,(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1923,(R Z5241 u84 84),Z1923,Z1923⟩,⟨Z2678,(R Z5817 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z450 65),Z3745,Z6817,(R u65 Z450 65)⟩,⟨Z1345,(R Z4767 u72 72),Z7638,Z1345⟩,⟨(R Z2133 u106 106),(R Z5350 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),Z5935,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z669,(R (R Z4024 u72 72) u106 106),Z7095,Z669⟩,⟨Z1500,(R (R Z4876 u72 72) u106 106),(R Z7739 u118 118),Z1500⟩,⟨Z2319,Z5517,Z2319,Z2319⟩,⟨Z3109,(R Z6204 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4312 u86 86),(R Z7197 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5137,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2477,Z5662,Z2477,Z2477⟩,⟨(R u127 Z3250 127),Z6492,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R Z6711 u118 118),(R u65 Z127 65)⟩,⟨Z1277,Z4632,(R Z7395 u118 118),Z1277⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5266 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2745 113),Z5833,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3811,Z6835,(R Z510 u106 106)⟩,⟨Z1392,(R (R Z4786 u72 72) u86 86),(R Z7658 u118 118),Z1392⟩,⟨Z2150,(R (R Z5390 u86 86) u106 106),Z2150,Z2150⟩,⟨Z2991,Z5995,Z2991,Z2991⟩⟩,⟨⟨Z713,Z4148,Z7115,Z713⟩,⟨Z1516,(R Z4893 u72 72),Z7765,Z1516⟩,⟨Z2349,Z5558,Z2349,Z2349⟩,⟨(R u63 Z3127 63),Z6255,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4362,(R Z7233 u82 82),(R Z965 u84 84)⟩,⟨(R u36 Z1770 36),Z5166,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2528 113),Z5723,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),Z6539,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3619,(R Z6752 u82 82),(R u65 Z237 65)⟩,⟨Z1298,(R Z4672 u106 106),Z7439,Z1298⟩,⟨(R u40 Z2033 40),(R (R Z5295 u84 84) u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z2826 63),(R Z5849 u106 106),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z600 76),Z3859,(R Z6854 u118 118),(R u76 Z600 76)⟩,⟨(R u76 Z1426 76),(R Z4817 u72 72),(R Z7685 u118 118),(R u76 Z1426 76)⟩,⟨Z2219,(R Z5409 u86 86),Z2219,Z2219⟩,⟨(R u63 Z3024 63),Z6106,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4206 u84 84),Z7139,(R u79 Z742 79)⟩,⟨(R Z1547 u86 86),(R Z5070 u84 84),Z7814,(R Z1547 u86 86)⟩,⟨Z2365,Z5577,Z2365,Z2365⟩,⟨Z3196,Z6316,Z3196,Z3196⟩⟩,⟨⟨Z1023,Z4418,(R (R Z7255 u82 82) u118 118),Z1023⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5188,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u49 Z2547 49),Z5743,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),Z6580,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,Z6591,(R u1 Z6 1)⟩,⟨Z1064,Z4436,(R Z7269 u82 82),Z1064⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z5196 u84 84) u86 86),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2569 113),(R Z5789 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z3639,(R Z6759 u82 82),(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨Z1303,Z4688,Z7450,Z1303⟩,⟨(R u40 Z2038 40),(R Z5300 u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z2846 127),Z5854,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z605 76),Z3864,Z6875,(R u76 Z605 76)⟩,⟨(R u76 Z1436 76),(R Z4822 u72 72),Z7693,(R u76 Z1436 76)⟩,⟨Z2235,(R Z5415 u86 86),Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z6128,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4232 u84 84),(R Z7161 u118 118),(R u79 Z747 79)⟩,⟨(R Z1552 u86 86),(R Z5079 u86 86),Z7839,(R Z1552 u86 86)⟩,⟨Z2374,Z5582,Z2374,Z2374⟩,⟨Z3201,Z6339,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,Z6655,(R u65 Z29 65)⟩,⟨(R u88 Z1158 88),Z4510,(R Z7305 u118 118),(R u88 Z1158 88)⟩,⟨Z1896,(R Z5227 u84 84),Z1896,Z1896⟩,⟨(R u113 Z2636 113),Z5806,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z406,Z3713,Z6782,Z406⟩,⟨Z1330,Z4728,Z7587,Z1330⟩,⟨Z2095,(R Z5329 u86 86),Z2095,Z2095⟩,⟨(R u49 Z2914 49),Z5872,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z3984 u72 72) u84 84),(R Z7049 u82 82),(R u15 Z630 15)⟩,⟨Z1482,(R Z4851 u72 72),Z7726,Z1482⟩,⟨(R u36 Z2259 36),(R Z5491 u106 106),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3094,Z6167,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z787 79),(R Z4280 u86 86),(R Z7178 u82 82),(R u79 Z787 79)⟩,⟨(R u88 Z1643 88),Z5113,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2401,(R Z5633 u106 106),Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z6448,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3515,Z6687,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1235,Z4598,Z7352,Z1235⟩,⟨Z1929,(R Z5247 u84 84),Z1929,Z1929⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5822 u106 106),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z480 u12 12),Z3759,Z6823,(R Z480 u12 12)⟩,⟨Z1370,(R (R Z4772 u72 72) u84 84),Z7643,Z1370⟩,⟨Z2139,(R Z5362 u86 86),Z2139,Z2139⟩,⟨Z2969,Z5960,Z2969,Z2969⟩⟩,⟨⟨(R Z696 u6 6),(R Z4040 u72 72),Z7102,(R Z696 u6 6)⟩,⟨Z1505,(R Z4881 u72 72),Z7747,Z1505⟩,⟨Z2330,Z5533,Z2330,Z2330⟩,⟨Z3114,(R Z6220 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z887,Z4322,(R Z7216 u82 82),Z887⟩,⟨(R u36 Z1723 36),Z5146,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2502 u104 104),(R Z5689 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3255 127),Z6511,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z6736,Z141⟩,⟨Z1287,Z4642,Z7417,Z1287⟩,⟨Z2015,(R Z5282 u84 84),Z2015,Z2015⟩,⟨Z2773,(R Z5838 u106 106),Z2773,Z2773⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3827,Z6840,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1398,(R (R Z4793 u72 72) u86 86),Z7673,Z1398⟩,⟨Z2155,(R (R Z5397 u86 86) u106 106),Z2155,Z2155⟩,⟨Z3004,Z6011,Z3004,Z3004⟩⟩,⟨⟨Z720,Z4176,Z7123,Z720⟩,⟨Z1526,(R Z4898 u72 72),Z7775,Z1526⟩,⟨Z2354,Z5563,Z2354,Z2354⟩,⟨(R u127 Z3153 127),Z6274,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z973,Z4372,(R Z7238 u82 82),Z973⟩,⟨Z1809,(R Z5174 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2533 113),Z5731,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z6552,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3392,Z6599,(R u1 Z15 1)⟩,⟨(R Z1072 u86 86),Z4452,(R (R Z7285 u82 82) u118 118),(R Z1072 u86 86)⟩,⟨(R u36 Z1834 36),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2594,Z5794,Z2594,Z2594⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3665,(R Z6763 u82 82),(R (R u70 Z298 70) u86 86)⟩,⟨Z1307,Z4697,(R Z7484 u118 118),Z1307⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5304 u84 84),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u127 Z2852 127),Z5858,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z609 76),Z3875,(R Z6879 u118 118),(R u76 Z609 76)⟩,⟨Z1452,(R Z4826 u72 72),Z7697,Z1452⟩,⟨Z2240,(R Z5424 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6136,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4246 u84 84),(R Z7165 u118 118),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5083 u86 86),(R Z7846 u118 118),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2382,Z5586,Z2382,Z2382⟩,⟨Z3213,Z6407,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z6663,(R u65 Z34 65)⟩,⟨(R u88 Z1165 88),Z4524,Z7332,(R u88 Z1165 88)⟩,⟨Z1905,(R Z5232 u84 84),Z1905,Z1905⟩,⟨(R u36 Z2657 36),Z5810,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3722,Z6790,(R u65 Z434 65)⟩,⟨Z1337,(R Z4754 u72 72),Z7611,Z1337⟩,⟨Z2108,(R Z5337 u86 86),Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z5895,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4004 u72 72),Z7057,(R u79 Z647 79)⟩,⟨Z1492,(R Z4858 u72 72),(R Z7730 u118 118),Z1492⟩,⟨(R u76 Z2287 76),Z5499,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3099,(R Z6184 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z794 79),(R Z4296 u86 86),(R Z7185 u82 82),(R u79 Z794 79)⟩,⟨(R u88 Z1650 88),(R Z5120 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5638,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z6460,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,(R Z6695 u118 118),(R u1 Z92 1)⟩,⟨Z1262,Z4608,Z7361,Z1262⟩,⟨(R u40 Z1936 40),(R Z5255 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2706 49),Z5826,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z484,Z3764,(R Z6827 u118 118),Z484⟩,⟨Z1381,(R (R (R Z4777 u72 72) u84 84) u106 106),Z7648,Z1381⟩,⟨Z2143,(R Z5371 u86 86),Z2143,Z2143⟩,⟨Z2981,Z5968,Z2981,Z2981⟩⟩,⟨⟨(R u70 Z705 70),(R Z4124 u84 84),Z7106,(R u70 Z705 70)⟩,⟨Z1509,(R (R Z4885 u72 72) u106 106),Z7758,Z1509⟩,⟨Z2341,Z5540,Z2341,Z2341⟩,⟨Z3118,(R (R Z6228 u82 82) u118 118),Z3118,Z3118⟩⟩,⟨⟨Z922,(R Z4342 u106 106),(R Z7223 u82 82),Z922⟩,⟨Z1757,Z5159,Z1757,Z1757⟩,⟨(R u49 Z2510 49),Z5697,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6519,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3596,Z6742,(R u1 Z213 1)⟩,⟨Z1291,(R Z4654 u106 106),Z7425,Z1291⟩,⟨(R Z2024 u104 104),(R Z5286 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2777,(R Z5842 u106 106),Z2777,Z2777⟩⟩,⟨⟨(R u79 Z555 79),Z3832,Z6845,(R u79 Z555 79)⟩,⟨Z1405,(R (R Z4798 u72 72) u86 86),Z7678,Z1405⟩,⟨Z2162,(R (R Z5401 u86 86) u106 106),Z2162,Z2162⟩,⟨Z3013,Z6019,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4190 u84 84) u86 86),Z7129,(R u15 Z731 15)⟩,⟨Z1532,(R Z4902 u72 72),Z7790,Z1532⟩,⟨Z2358,(R Z5568 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6282,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z980,Z4388,(R (R Z7246 u82 82) u118 118),Z980⟩,⟨(R Z1815 u100 100),Z5178,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2538 113),(R Z5736 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),Z6560,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,Z6611,(R u65 Z21 65)⟩,⟨Z1083,Z4468,(R Z7289 u82 82),Z1083⟩,⟨(R u36 Z1838 36),(R (R Z5206 u84 84) u86 86),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2621 113),(R Z5798 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3694,Z6769,(R u15 Z320 15)⟩,⟨Z1315,Z4708,Z7568,Z1315⟩,⟨(R u40 Z2046 40),(R Z5309 u84 84),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2862 40),Z5863,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u76 Z613 76),Z3880,(R Z7037 u82 82),(R u76 Z613 76)⟩,⟨Z1465,(R Z4832 u72 72),Z7709,Z1465⟩,⟨(R u36 Z2244 36),Z5439,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3071,Z6151,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z757 79),(R Z4260 u86 86),Z7169,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5087 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2389,Z5604,Z2389,Z2389⟩,⟨Z3222,Z6416,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z6671,(R u1 Z39 1)⟩,⟨Z1181,Z4536,Z7339,Z1181⟩,⟨Z1919,(R Z5238 u84 84),Z1919,Z1919⟩,⟨(R u36 Z2666 36),Z5814,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z446 65),Z3738,Z6808,(R u65 Z446 65)⟩,⟨Z1341,(R (R Z4761 u72 72) u106 106),(R Z7632 u118 118),Z1341⟩,⟨Z2125,(R (R Z5345 u86 86) u106 106),Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z5915,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4018 u72 72),Z7065,(R u79 Z658 79)⟩,⟨Z1496,(R Z4871 u72 72),Z7736,Z1496⟩,⟨Z2303,Z5512,Z2303,Z2303⟩,⟨Z3106,(R Z6196 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4306 u86 86),(R Z7191 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5129,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5643,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6479,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R Z6704 u118 118),(R u65 Z117 65)⟩,⟨Z1268,Z4620,Z7391,Z1268⟩,⟨(R u70 Z1957 70),(R (R Z5261 u84 84) u106 106),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2739 113),Z5830,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3774,Z6831,(R u76 Z496 76)⟩,⟨Z1388,(R (R Z4782 u72 72) u84 84),Z7654,Z1388⟩,⟨Z2147,(R Z5386 u86 86),Z2147,Z2147⟩,⟨Z2988,Z5988,Z2988,Z2988⟩⟩,⟨⟨Z710,Z4136,Z7112,Z710⟩,⟨Z1513,(R Z4889 u72 72),Z7762,Z1513⟩,⟨Z2345,Z5555,Z2345,Z2345⟩,⟨Z3122,Z6246,Z3122,Z3122⟩⟩,⟨⟨Z960,Z4356,(R Z7227 u82 82),Z960⟩,⟨(R (R Z1762 u100 100) u106 106),Z5163,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2525 113),(R Z5718 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6532,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3615,(R Z6748 u82 82),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1295,(R Z4661 u106 106),(R Z7432 u118 118),Z1295⟩,⟨Z2029,(R Z5291 u84 84),Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R Z5846 u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z594 76),Z3849,Z6851,(R u76 Z594 76)⟩,⟨Z1421,(R (R Z4806 u72 72) u106 106),Z7682,Z1421⟩,⟨Z2214,(R Z5405 u86 86),Z2214,Z2214⟩,⟨(R Z3017 u106 106),Z6028,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4200 u84 84),Z7134,(R u15 Z737 15)⟩,⟨Z1539,(R Z5064 u84 84),Z7795,Z1539⟩,⟨Z2362,Z5573,Z2362,Z2362⟩,⟨Z3177,Z6290,Z3177,Z3177⟩⟩,⟨⟨Z990,Z4404,(R Z7252 u82 82),Z990⟩,⟨(R u36 Z1821 36),Z5183,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2543 49),Z5740,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),Z6568,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z6620,(R u65 Z25 65)⟩,⟨(R Z1150 u24 24),(R Z4488 u106 106),Z7295,(R Z1150 u24 24)⟩,⟨Z1886,(R Z5221 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2632 113),Z5802,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3704,Z6776,(R u79 Z344 79)⟩,⟨Z1321,Z4716,Z7578,Z1321⟩,⟨(R u40 Z2050 40),(R Z5316 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u88 Z2892 88),Z5867,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z617 76),Z3885,(R Z7043 u82 82),(R u76 Z617 76)⟩,⟨Z1478,(R (R Z4842 u72 72) u106 106),Z7722,Z1478⟩,⟨(R u36 Z2250 36),(R Z5481 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3087,Z6159,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z766 15),(R Z4268 u86 86),(R Z7173 u82 82),(R u15 Z766 15)⟩,⟨(R Z1628 u24 24),Z5104,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2396 u106 106),Z5621,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3227 u118 118),Z6436,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3498,Z6679,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z4552,Z7348,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z1924,(R Z5243 u84 84),Z1924,Z1924⟩,⟨Z2684,(R Z5818 u106 106),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z452 65),Z3746,Z6818,(R u65 Z452 65)⟩,⟨Z1363,(R (R (R Z4768 u72 72) u84 84) u86 86),Z7639,Z1363⟩,⟨(R Z2134 u106 106),(R Z5352 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),Z5939,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z671,(R Z4028 u72 72),Z7096,Z671⟩,⟨Z1501,(R Z4877 u72 72),Z7740,Z1501⟩,⟨Z2326,Z5520,Z2326,Z2326⟩,⟨Z3110,(R Z6211 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4314,(R Z7198 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2492,Z5676,Z2492,Z2492⟩,⟨(R u127 Z3251 127),Z6495,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R Z6712 u118 118),(R u65 Z128 65)⟩,⟨Z1282,Z4634,Z7396,Z1282⟩,⟨Z1977,(R Z5267 u84 84),Z1977,Z1977⟩,⟨(R Z2750 u118 118),Z5834,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z512,Z3813,Z6836,Z512⟩,⟨Z1393,(R (R Z4787 u72 72) u86 86),Z7659,Z1393⟩,⟨Z2151,(R Z5392 u86 86),Z2151,Z2151⟩,⟨Z2992,Z5996,Z2992,Z2992⟩⟩,⟨⟨(R u70 Z714 70),Z4160,(R Z7116 u118 118),(R u70 Z714 70)⟩,⟨Z1517,(R Z4894 u72 72),(R Z7766 u118 118),Z1517⟩,⟨Z2350,(R Z5559 u106 106),Z2350,Z2350⟩,⟨(R u63 Z3128 63),Z6258,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4364,(R Z7234 u82 82),(R Z966 u84 84)⟩,⟨(R u36 Z1771 36),Z5168,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2529 113),(R Z5725 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),Z6540,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3620,(R Z6753 u82 82),(R u65 Z238 65)⟩,⟨Z1299,Z4676,Z7440,Z1299⟩,⟨(R u40 Z2034 40),(R (R Z5296 u84 84) u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2834 127),(R Z5850 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z601 76),Z3860,Z6855,(R u76 Z601 76)⟩,⟨Z1427,(R Z4818 u72 72),Z7686,Z1427⟩,⟨Z2223,(R Z5411 u86 86),Z2223,Z2223⟩,⟨(R u63 Z3025 63),Z6112,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4212 u84 84),Z7144,(R u79 Z743 79)⟩,⟨(R Z1548 u86 86),(R Z5071 u84 84),(R Z7817 u118 118),(R Z1548 u86 86)⟩,⟨Z2366,Z5578,Z2366,Z2366⟩,⟨Z3197,Z6320,Z3197,Z3197⟩⟩,⟨⟨Z1025,Z4420,(R Z7256 u82 82),Z1025⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5189,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u49 Z2548 49),Z5747,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),Z6583,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3324,Z6592,(R u1 Z7 1)⟩,⟨Z1065,Z4440,(R Z7279 u82 82),Z1065⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5197 u84 84) u86 86),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2570 113),Z5790,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3641,(R Z6760 u82 82),(R (R u70 Z295 70) u72 72)⟩,⟨Z1304,Z4692,(R Z7451 u118 118),Z1304⟩,⟨(R u40 Z2039 40),(R Z5301 u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z2847 127),Z5855,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z606 76),Z3866,(R Z6876 u118 118),(R u76 Z606 76)⟩,⟨(R u76 Z1439 76),(R Z4823 u72 72),Z7694,(R u76 Z1439 76)⟩,⟨Z2236,(R Z5416 u86 86),Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z6131,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4238 u84 84),Z7162,(R u79 Z748 79)⟩,⟨Z1553,(R Z5080 u86 86),(R Z7840 u118 118),Z1553⟩,⟨Z2376,Z5583,Z2376,Z2376⟩,⟨Z3203,Z6340,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z6656,(R u65 Z30 65)⟩,⟨(R u88 Z1159 88),Z4512,Z7320,(R u88 Z1159 88)⟩,⟨Z1899,(R (R Z5228 u84 84) u106 106),Z1899,Z1899⟩,⟨Z2645,Z5807,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z414 1),Z3715,Z6783,(R u1 Z414 1)⟩,⟨Z1333,Z4732,Z7594,Z1333⟩,⟨Z2104,(R (R Z5333 u86 86) u106 106),Z2104,Z2104⟩,⟨(R u49 Z2917 49),Z5875,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3986 u72 72) u86 86),(R Z7050 u82 82),(R u15 Z634 15)⟩,⟨Z1483,(R (R Z4852 u72 72) u106 106),Z7727,Z1483⟩,⟨Z2274,(R Z5492 u106 106),Z2274,Z2274⟩,⟨Z3095,Z6168,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z788 79),(R Z4284 u86 86),(R Z7180 u82 82),(R u79 Z788 79)⟩,⟨(R u88 Z1646 88),Z5114,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5634 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6452,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,Z6688,(R u65 Z70 65)⟩,⟨Z1236,Z4600,Z7356,Z1236⟩,⟨Z1930,(R Z5249 u84 84),Z1930,Z1930⟩,⟨(R (R Z2698 u84 84) u100 100),Z5823,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z481 u12 12),Z3760,Z6824,(R Z481 u12 12)⟩,⟨Z1371,(R (R Z4773 u72 72) u84 84),Z7644,Z1371⟩,⟨Z2140,(R (R Z5366 u86 86) u106 106),Z2140,Z2140⟩,⟨Z2972,(R Z5963 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R Z697 u6 6),(R Z4044 u72 72),Z7103,(R Z697 u6 6)⟩,⟨Z1506,(R Z4882 u72 72),Z7754,Z1506⟩,⟨Z2331,Z5534,Z2331,Z2331⟩,⟨Z3115,(R Z6223 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z888,Z4328,(R Z7217 u82 82),Z888⟩,⟨Z1729,Z5147,Z1729,Z1729⟩,⟨Z2503,(R Z5692 u106 106),Z2503,Z2503⟩,⟨(R u127 Z3256 127),Z6512,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3593,Z6737,(R u36 Z160 36)⟩,⟨Z1288,Z4644,Z7422,Z1288⟩,⟨Z2016,(R Z5283 u84 84),Z2016,Z2016⟩,⟨Z2774,(R Z5839 u106 106),Z2774,Z2774⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3828,Z6842,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,(R (R Z4795 u72 72) u86 86),Z7674,Z1399⟩,⟨Z2156,(R (R Z5398 u86 86) u106 106),Z2156,Z2156⟩,⟨Z3006,Z6012,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z726 15),Z4180,Z7125,(R u15 Z726 15)⟩,⟨Z1527,(R Z4899 u72 72),Z7782,Z1527⟩,⟨Z2355,Z5564,Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z6278,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z974,Z4374,(R Z7243 u82 82),Z974⟩,⟨(R Z1812 u100 100),(R Z5175 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2534 113),(R Z5733 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z6555,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z6600,(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),Z4456,(R Z7286 u82 82),(R Z1074 u86 86)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R Z5203 u84 84) u86 86),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u49 Z2597 49),Z5795,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u86 86),Z3666,Z6764,(R (R (R u70 Z299 70) u72 72) u86 86)⟩,⟨Z1308,Z4699,Z7485,Z1308⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5305 u84 84),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z2855,Z5859,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z610 76),Z3876,Z6880,(R u76 Z610 76)⟩,⟨Z1454,(R Z4827 u72 72),Z7700,Z1454⟩,⟨Z2241,Z5427,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6140,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4252 u84 84),Z7166,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5084 u86 86),Z7847,(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2383,Z5594,Z2383,Z2383⟩,⟨Z3215,Z6408,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z6664,Z35⟩,⟨Z1167,(R Z4528 u106 106),Z7333,Z1167⟩,⟨Z1911,(R Z5233 u84 84),Z1911,Z1911⟩,⟨(R u36 Z2661 36),Z5811,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3733,(R Z6791 u118 118),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R Z4756 u72 72),Z7626,(R Z1338 u82 82)⟩,⟨Z2109,(R Z5338 u86 86),Z2109,Z2109⟩,⟨(R u113 Z2940 113),Z5903,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4008 u72 72),Z7058,(R u79 Z648 79)⟩,⟨Z1493,(R Z4868 u72 72),Z7731,Z1493⟩,⟨(R (R Z2289 u100 100) u106 106),Z5504,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3100,(R Z6188 u82 82),Z3100,Z3100⟩⟩,⟨⟨Z811,(R Z4298 u86 86),(R (R Z7186 u82 82) u118 118),Z811⟩,⟨Z1655,Z5121,Z1655,Z1655⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5639,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z6474,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R Z6696 u118 118),(R u1 Z104 1)⟩,⟨Z1264,Z4610,Z7367,Z1264⟩,⟨(R u40 Z1938 40),(R Z5257 u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2707 49),Z5827,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3765,Z6828,(R Z485 u12 12)⟩,⟨Z1382,(R (R Z4779 u72 72) u84 84),Z7649,Z1382⟩,⟨Z2144,(R Z5372 u86 86),Z2144,Z2144⟩,⟨Z2984,Z5980,Z2984,Z2984⟩⟩,⟨⟨(R u70 Z706 70),(R Z4128 u86 86),Z7107,(R u70 Z706 70)⟩,⟨Z1510,(R (R Z4886 u72 72) u106 106),Z7759,Z1510⟩,⟨Z2342,Z5541,Z2342,Z2342⟩,⟨Z3119,(R Z6232 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z926,(R Z4344 u106 106),(R Z7224 u82 82),Z926⟩,⟨(R (R Z1759 u100 100) u106 106),Z5160,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2511 49),Z5698,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6520,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3602,Z6743,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1292,(R Z4656 u106 106),Z7429,Z1292⟩,⟨(R Z2025 u104 104),(R Z5287 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2778,(R Z5843 u106 106),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z556 79),Z3842,(R Z6846 u118 118),(R u79 Z556 79)⟩,⟨Z1407,(R Z4799 u72 72),Z7679,Z1407⟩,⟨Z2189,(R (R Z5402 u86 86) u106 106),Z2189,Z2189⟩,⟨(R Z3014 u106 106),Z6020,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4192 u84 84) u86 86),Z7131,(R u15 Z732 15)⟩,⟨Z1533,(R Z5059 u84 84),Z7791,Z1533⟩,⟨Z2359,(R Z5569 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3165 127),Z6283,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z984,Z4392,(R Z7247 u82 82),Z984⟩,⟨Z1817,Z5179,Z1817,Z1817⟩,⟨(R u113 Z2540 113),(R Z5737 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z6563 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z6615,(R u65 Z22 65)⟩,⟨Z1085,Z4472,(R (R Z7290 u82 82) u118 118),Z1085⟩,⟨Z1871,(R (R Z5207 u84 84) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2622 113),(R Z5799 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3697,Z6771,(R u79 Z340 79)⟩,⟨Z1317,Z4710,Z7573,Z1317⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5310 u84 84),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u40 Z2871 40),Z5864,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u76 Z614 76),Z3881,(R Z7040 u82 82),(R u76 Z614 76)⟩,⟨Z1469,(R Z4834 u72 72),Z7711,Z1469⟩,⟨Z2245,(R Z5447 u106 106),Z2245,Z2245⟩,⟨Z3084,Z6152,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z760 15),(R Z4262 u86 86),(R Z7170 u118 118),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5093,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2390,Z5606,Z2390,Z2390⟩,⟨(R Z3224 u118 118),Z6420,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z6672,(R u1 Z43 1)⟩,⟨(R u88 Z1217 88),Z4540,Z7340,(R u88 Z1217 88)⟩,⟨Z1920,(R Z5239 u84 84),Z1920,Z1920⟩,⟨(R u36 Z2667 36),Z5815,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3739,Z6814,(R u65 Z447 65)⟩,⟨Z1343,(R Z4763 u72 72),Z7633,Z1343⟩,⟨(R Z2130 u106 106),(R Z5348 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),Z5923,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4020 u72 72),Z7067,(R u79 Z659 79)⟩,⟨Z1497,(R Z4872 u72 72),Z7737,Z1497⟩,⟨Z2304,(R Z5514 u106 106),Z2304,Z2304⟩,⟨Z3107,(R Z6199 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4308 u86 86),(R Z7192 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z5648,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z6483,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,Z6707,(R u65 Z118 65)⟩,⟨Z1273,(R Z4624 u106 106),Z7392,Z1273⟩,⟨(R u70 Z1959 70),(R Z5264 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2743 113),Z5831,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3794,Z6833,(R u76 Z497 76)⟩,⟨Z1389,(R (R Z4783 u72 72) u84 84),Z7655,Z1389⟩,⟨Z2148,(R Z5387 u86 86),Z2148,Z2148⟩,⟨Z2989,Z5991,Z2989,Z2989⟩⟩,⟨⟨(R u70 Z711 70),Z4140,Z7113,(R u70 Z711 70)⟩,⟨Z1514,(R Z4890 u72 72),Z7763,Z1514⟩,⟨Z2347,Z5556,Z2347,Z2347⟩,⟨Z3123,Z6250,Z3123,Z3123⟩⟩,⟨⟨Z961,Z4358,(R Z7228 u82 82),Z961⟩,⟨(R Z1763 u106 106),Z5164,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2526 113),Z5719,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z6535,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3616,(R Z6749 u82 82),(R u65 Z232 65)⟩,⟨Z1296,(R Z4664 u106 106),Z7433,Z1296⟩,⟨(R u40 (R u36 Z2031 36) 40),(R (R Z5293 u84 84) u106 106),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u63 Z2815 63),(R Z5847 u106 106),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z595 76),Z3854,Z6852,(R u76 Z595 76)⟩,⟨(R u76 Z1423 76),(R Z4813 u72 72),(R Z7683 u118 118),(R u76 Z1423 76)⟩,⟨Z2217,(R Z5406 u86 86),Z2217,Z2217⟩,⟨Z3018,(R Z6103 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z739 15),(R Z4202 u84 84),(R Z7135 u118 118),(R u15 Z739 15)⟩,⟨Z1542,(R (R Z5066 u84 84) u106 106),Z7804,Z1542⟩,⟨Z2363,Z5574,Z2363,Z2363⟩,⟨Z3194,Z6292,Z3194,Z3194⟩⟩,⟨⟨(R Z995 u24 24),Z4408,(R Z7253 u82 82),(R Z995 u24 24)⟩,⟨(R u36 Z1822 36),Z5186,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2545 49),Z5741,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),Z6571,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R Z6623 u118 118),(R u65 Z26 65)⟩,⟨(R Z1153 u24 24),Z4496,Z7296,(R Z1153 u24 24)⟩,⟨Z1892,(R Z5222 u84 84),Z1892,Z1892⟩,⟨(R u113 Z2633 113),Z5803,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3706,(R Z6777 u118 118),(R u79 Z346 79)⟩,⟨Z1324,Z4718,Z7583,Z1324⟩,⟨(R u40 Z2054 40),(R (R Z5320 u86 86) u106 106),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u88 Z2903 88),Z5869,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z618,Z3886,(R Z7044 u82 82),Z618⟩,⟨Z1479,(R Z4845 u72 72),Z7723,Z1479⟩,⟨(R u36 Z2253 36),(R Z5488 u106 106),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3091,Z6160,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z767 15),(R Z4271 u86 86),(R Z7175 u82 82),(R u15 Z767 15)⟩,⟨Z1629,Z5106,Z1629,Z1629⟩,⟨(R Z2397 u106 106),Z5623,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3228 u118 118),Z6439,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,Z6680,(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z4592,Z7349,(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R u40 Z1925 40),(R Z5244 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2694 u100 100),(R Z5819 u106 106),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z455,Z3747,Z6819,Z455⟩,⟨Z1364,(R (R Z4769 u72 72) u84 84),Z7640,Z1364⟩,⟨Z2135,(R (R Z5356 u86 86) u106 106),Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z5943,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z690,(R Z4032 u72 72),Z7097,Z690⟩,⟨Z1502,(R Z4878 u72 72),Z7742,Z1502⟩,⟨Z2327,Z5521,Z2327,Z2327⟩,⟨Z3111,(R Z6212 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z875,Z4316,(R Z7199 u82 82),Z875⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2493,(R Z5680 u106 106),Z2493,Z2493⟩,⟨(R u127 Z3252 127),Z6496,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R Z6731 u82 82),(R u65 Z129 65)⟩,⟨Z1283,Z4636,Z7411,Z1283⟩,⟨(R u40 Z1978 40),(R (R Z5278 u84 84) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2767,Z5835,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z531 15),Z3814,(R Z6837 u118 118),(R u15 Z531 15)⟩,⟨Z1394,(R (R Z4788 u72 72) u86 86),Z7662,Z1394⟩,⟨Z2152,(R Z5393 u86 86),Z2152,Z2152⟩,⟨Z2995,Z5999,Z2995,Z2995⟩⟩,⟨⟨(R u70 Z715 70),(R Z4164 u106 106),Z7117,(R u70 Z715 70)⟩,⟨Z1518,(R Z4895 u72 72),Z7767,Z1518⟩,⟨Z2351,Z5560,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6260,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4366,(R Z7235 u82 82),(R Z967 u84 84)⟩,⟨Z1782,Z5170,Z1782,Z1782⟩,⟨(R u113 Z2530 113),Z5726,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z6547,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3632,(R Z6754 u82 82),(R u65 Z239 65)⟩,⟨Z1300,Z4678,Z7441,Z1300⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z5297 u84 84) u106 106),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u127 Z2837 127),(R Z5851 u106 106),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z602 76),Z3861,(R Z6861 u118 118),(R u76 Z602 76)⟩,⟨(R u76 Z1430 76),(R (R Z4819 u72 72) u106 106),(R Z7687 u118 118),(R u76 Z1430 76)⟩,⟨Z2224,(R Z5412 u86 86),Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z6120,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4218 u84 84),Z7158,(R u79 Z744 79)⟩,⟨Z1549,(R Z5072 u84 84),Z7833,Z1549⟩,⟨Z2367,Z5579,Z2367,Z2367⟩,⟨Z3198,Z6328,Z3198,Z3198⟩⟩,⟨⟨Z1045,Z4422,(R Z7260 u82 82),Z1045⟩,⟨(R u36 Z1826 36),Z5192,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2549 49),Z5748,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6584,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37749 ok37749)
