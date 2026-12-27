import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s35094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7305793456577180106802) (lf 57349)) (node (lf 10805813389) (lf 79168327221264) (lf 10805813389) (lf 10805813389)) (node (lf 12027736546106338197510) (lf 13825065036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161895) (lf 1004423677276291154) (lf 7584161895) (lf 7584161895))) (node (node (lf 1006739467) (lf 3359035) (lf 8560262138778398425162) (lf 1006739467)) (node (lf 6912663591) (lf 837753097467363352) (lf 6912663591) (lf 6912663591)) (node (lf 13893197967) (lf 666607515869544456) (lf 13893197967) (lf 13893197967)) (node (lf 70926084186217) (lf 9002776794681489833992) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187983) (lf 3195235) (lf 1187983) (lf 1187983)) (node (lf 63225878470707) (lf 138548935098396) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711884953) (lf 828743699524943892) (lf 16711884953) (lf 16711884953)) (node (lf 16577781975) (lf 8117369110137863028748) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 1116982327987077144) (lf 48929945329673) (lf 48929945329673)) (node (lf 136351858475160) (lf 1008906378532012084) (lf 136351858475160) (lf 136351858475160)) (node (lf 12987084341976450695200) (lf 1099000916571226162) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 8560262109091584475156) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335443) (lf 3440913) (lf 8707908135768241799218) (lf 1335443)) (node (lf 778263) (lf 1134986279256490000) (lf 778263) (lf 778263)) (node (lf 1777861) (lf 1008926169741606988) (lf 1777861) (lf 1777861)) (node (lf 16040960235) (lf 1062972122370768988) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3260741) (lf 13624369291) (lf 13624369291)) (node (lf 860169) (lf 7600923333064909127704) (lf 860169) (lf 860169)) (node (lf 63227757748243) (lf 945830694914506760) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105585) (lf 9002839845076273135624) (lf 2105585) (lf 2105585))) (node (node (lf 82814444134824463330082835) (lf 3506545) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852171285) (lf 100060658843692) (lf 7852171285) (lf 7852171285)) (node (lf 121510733373595) (lf 1044957719029415956) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445145505848) (lf 8117450174931155845132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119307817394325) (lf 119857706909740) (lf 119307817394325) (lf 119307817394325)) (node (lf 16980123835) (lf 138546787221556) (lf 16980123835) (lf 16980123835)) (node (lf 1925349) (lf 1098979471933300792) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 7305739406784581795878) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 8117477220718175928376) (lf 10000375941)) (node (lf 1826959) (lf 117657408552976) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385855918146) (lf 119861129461846) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 7748263089678137262088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 3490127) (lf 86321394720907) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 119856968712216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151126) (lf 1004393985764278284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315731) (lf 9002983960264349253640) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836929063844724740) (lf 3219847) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 131948912148524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1044957720237375526) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956054201) (lf 8560280119092047478796) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107144219) (lf 1080969474624847936) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1080987063388209204) (lf 1564847) (lf 1564847)) (node (lf 860261) (lf 1062972120760156228) (lf 860261) (lf 860261)) (node (lf 2056383) (lf 6789203553321033809962) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 7969903274725300846660) (lf 13355786375)) (node (lf 10805780625) (lf 8264843990133075312664) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688525) (lf 8855446079352376918102) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 6272640657369000624136) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3391835) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 100066027552796) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882073) (lf 1004421473555382284) (lf 66526426882073) (lf 66526426882073)) (node (lf 136355885498596) (lf 6272640659568023879692) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10268893331) (lf 864780748316999696) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542169) (lf 1117010363385823276) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135030266232520860) (lf 1062942977796333610) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 8707664924895688933396) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 1135039058432458864) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 927847081589702720) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1099000917913403462) (lf 7986815079) (lf 7986815079)) (node (lf 8657838145) (lf 8560199070791429079082) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155655) (lf 3457287) (lf 8117450195821876772914) (lf 155655)) (node (lf 121506572181645) (lf 9664036880) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 1117005965339246668) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803303) (lf 1062972121699680338) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3522875) (lf 8707908148962381332554) (lf 2885804043)) (node (lf 1035927981531652258) (lf 10200973336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1843407) (lf 1004393985495842824) (lf 1843407) (lf 1843407)) (node (lf 1657395039200723048) (lf 7453286321284087955464) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715085) (lf 3342691) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 11677319212) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278171) (lf 1004410478975811604) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039929) (lf 7305739392490930634764) (lf 2039929) (lf 2039929))) (node (node (lf 84626873552489231146975240) (lf 10940022812) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104751532957909034) (lf 1080966172666970164) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304993) (lf 891813887665029176) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719085) (lf 9003001981259928535060) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3424531) (lf 7453367412465659838520) (lf 1409359877)) (node (lf 1319063) (lf 105562780467216) (lf 1319063) (lf 1319063)) (node (lf 14564237449) (lf 117661569302606) (lf 14564237449) (lf 14564237449)) (node (lf 16040943819) (lf 1099005860212703327) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3211591) (lf 15944059559947) (lf 15944059559947)) (node (lf 32438747504683) (lf 9150449835259330035736) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668770955282) (lf 990866690986729480) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896979) (lf 7453376393276635529224) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161191059) (lf 3195253) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1135007169977434156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1099000914557960212) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554745) (lf 8560181039900245147660) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715631349897) (lf 138549404860460) (lf 101715631349897) (lf 101715631349897)) (node (lf 16913006778) (lf 1080977167783411764) (lf 16913006778) (lf 16913006778)) (node (lf 1925351) (lf 1004411581708681284) (lf 1925351) (lf 1925351)) (node (lf 1007679) (lf 8560118003799113007142) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1105927) (lf 3440927) (lf 8117513249515194957880) (lf 1105927)) (node (lf 4362346525) (lf 138548129792016) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 138552827412566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630988) (lf 8707493781512778776584) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 79174300680324) (lf 3227987) (lf 79174300680324) (lf 79174300680324)) (node (lf 7315234829) (lf 8043744270026546003992) (lf 7315234829) (lf 7315234829)) (node (lf 135804250415303) (lf 828739301478432780) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 3473789) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 963883575726948396) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 1099000915765919782) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445854497302812229816) (lf 9003056020057410568204) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 123156241842252) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320480) (lf 864791189114060854) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 9002812842170206535722) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 9002920942854914785348) (lf 13355901063)) (node (lf 15100813457) (lf 864774695634173976) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 9298240000213807661152) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 8117315064743311228936) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3178845) (lf 11745222791) (lf 11745222791)) (node (lf 16174817455) (lf 963856087936237596) (lf 16174817455) (lf 16174817455)) (node (lf 1549304248486510616) (lf 1044940126306500620) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8121147495) (lf 8560036924712169029644) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 981874338628845584) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 1135030259721961516) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 1004403883919212594) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 7453313349478921994260) (lf 16846119099) (lf 16846119099))) (node (node (lf 10477894764999764770828) (lf 6715299469142098378768) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459208065340948484) (lf 113262583201856) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 6912794663) (lf 1004421477716131914) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 9003001993354556440618) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 8560181060790966075442) (lf 1138821)) (node (lf 270363) (lf 819734300642934800) (lf 270363) (lf 270363)) (node (lf 14564253893) (lf 16107044940) (lf 14564253893) (lf 14564253893)) (node (lf 16712016101) (lf 1044953867785855064) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033517067) (lf 3440961) (lf 8560280160873489334360) (lf 5033517067)) (node (lf 466983) (lf 1134990677303001112) (lf 466983) (lf 466983)) (node (lf 1974497) (lf 828737104602660872) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 8560090965708674318344) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187977) (lf 3244397) (lf 1187977) (lf 1187977)) (node (lf 8929061901273685835922) (lf 105557411659820) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 1004413777510744084) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077785) (lf 8117396131735627300876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84122774184073) (lf 105564055535660) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824091) (lf 1008911876090232884) (lf 12550824091) (lf 12550824091)) (node (lf 942181) (lf 972882535221231672) (lf 942181) (lf 942181)) (node (lf 17249050845) (lf 8560054953404329705510) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 106501) (lf 3277077) (lf 8560172056890246201400) (lf 106501)) (node (lf 1269911) (lf 9150449830861283524624) (lf 1269911) (lf 1269911)) (node (lf 1908873) (lf 138552290541646) (lf 1908873) (lf 1908873)) (node (lf 15772246187) (lf 5460866824533992112136) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 10994736881380184383498) (lf 981868287690899480) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089988771729391762) (lf 1044957718224109576) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 7969903241739952013320) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 12885426220) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 882796792805621798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 8560199054298754662412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6789122479188201341064) (lf 1335348) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16913006748) (lf 15033172020) (lf 16913006748) (lf 16913006748)) (node (lf 1925315) (lf 1004418178778546244) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 8560172046994641551398) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 8560262128882793775160) (lf 2617368583)) (node (lf 6509830169) (lf 9298140877041540218896) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 131956428636256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 6789068426640514777096) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852390) (lf 85767007600668) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571270) (lf 1004410478438940684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724918087124272316468) (lf 6789068428839538032652) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 83572884127876) (lf 3383707) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279136309) (lf 1135020364117164076) (lf 66524279136309) (lf 66524279136309)) (node (lf 105181121531399715726917660) (lf 1004410480452206634) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056315) (lf 9002758786880050085908) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 1135020366734786638) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 1008906378532192310) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 1004421477447696454) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 7748461266753439596586) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677860873) (lf 3309875) (lf 8707854102468317904964) (lf 1677860873)) (node (lf 1400995) (lf 963853888912719896) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 122607895044152) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 6567806576947399835656) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 16107700398) (lf 7896134290838605381660) (lf 16107700398) (lf 16107700398)) (node (lf 136904298930391) (lf 1062972117002059788) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798647) (lf 7305676342096147333132) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 107212584615960) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 105564793733166) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 1004411580500721714) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 8707691946493453205524) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86322065875085) (lf 8043465042451602014224) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 123158187999296) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 1044946171204460618) (lf 15638257831) (lf 15638257831)) (node (lf 17248952545) (lf 7231952437086679138354) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 8560235103986494619698) (lf 1204359)) (node (lf 221207) (lf 9664102416) (lf 221207) (lf 221207)) (node (lf 1908935) (lf 1008923970718318668) (lf 1908935) (lf 1908935)) (node (lf 7315742795) (lf 1099000919121363032) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3547567) (lf 9003056064037875679324) (lf 13624254603)) (node (lf 7046897703) (lf 8264961083723387158552) (lf 7046897703) (lf 7046897703)) (node (lf 131956429406352) (lf 891787499385962504) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952557) (lf 7969822176946659196936) (lf 17248952557) (lf 17248952557))) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (node (lf 7852171315) (lf 123151745187884) (lf 7852171315) (lf 7852171315)) (node (lf 121510733439179) (lf 1004421474092253204) (lf 121510733439179) (lf 121510733439179)) (node (lf 66527500640313) (lf 7305793435686459179020) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119307280507017) (lf 1335340) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856923) (lf 117653516156980) (lf 16845856923) (lf 16845856923)) (node (lf 942187) (lf 1044936275599810616) (lf 942187) (lf 942187)) (node (lf 16980484317) (lf 8560090982201348735014) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 565253) (lf 3424537) (lf 8117459206319666413624) (lf 565253)) (node (lf 1237135) (lf 1116971880478769168) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 8265123242996786741326) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 6789032397843495747592) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361715851) (lf 7896134288639582126104) (lf 129204361715851) (lf 129204361715851)) (node (lf 48934106587207) (lf 1099000913752653832) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662547) (lf 9002920909869565952008) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 622636) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1004418176765280294) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 8707809035685718540300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969822190145161576584) (lf 105564055633984) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516143) (lf 981902372551442484) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1004423676336767044) (lf 1876069) (lf 1876069)) (node (lf 2105535) (lf 8560280133385698639910) (lf 2105535) (lf 2105535)))) (node (node (node (lf 79187223900077411688054791) (lf 3309861) (lf 8707854095871248138296) (lf 79187223900077411688054791)) (node (lf 10805813401) (lf 702645109854011416) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688581) (lf 138554572243056) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 8117233999950018412552) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301723147) (lf 3211609) (lf 5301723147) (lf 5301723147)) (node (lf 16040452267) (lf 927827290380206108) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 1004413776973873164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 8117234002149041668108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691192343) (lf 734170311808974864) (lf 3691192343) (lf 3691192343)) (node (lf 3825655833) (lf 16107044908) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 1004421475568648234) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 7231925398996240449556) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 1008923975214694486) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 136351656640566) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1044957722384859206) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 8707691958588081111082) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10268778629) (lf 3424567) (lf 9003074065242245660740) (lf 10268778629)) (node (lf 827437) (lf 1116976278525018136) (lf 827437) (lf 827437)) (node (lf 12322920488879339913230) (lf 122610311200831) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 7969759126551875895304) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784712) (lf 3490145) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16107700368) (lf 119857237147676) (lf 16107700368) (lf 16107700368)) (node (lf 136903762043033) (lf 1004393986301149204) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 9002776796880513089548) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759301641) (lf 864780748853870616) (lf 31337759301641) (lf 31337759301641)) (node (lf 136902151184537) (lf 864791188308672564) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 1044957721042681906) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619436) (lf 9002893894868871446548) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14832345243) (lf 7600761199080276983824) (lf 14832345243) (lf 14832345243)) (node (lf 47834057990151) (lf 8265105220901695832128) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 1098989367538212938) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 8117396152626348228658) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 7453367409167124955186) (lf 90117)) (node (lf 121506840682637) (lf 864770297587662864) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 963883575726948428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032807) (lf 1044950569250971730) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812045835) (lf 3391803) (lf 8707836091368343273546) (lf 1812045835)) (node (lf 100617059360903) (lf 864774695634239512) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 860268901815189512) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 6789203534629336137736) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 88520417976457) (lf 3228003) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920813158069854226) (lf 8043744272225569259548) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1117015867454570648) (lf 828743701672427540) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781943) (lf 8560090967907697573900) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 89620667007004) (lf 48932092846101) (lf 48932092846101)) (node (lf 1116998273120780440) (lf 1080963973643681844) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12987084341976450662432) (lf 882806686598291512) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980599029) (lf 8707836061681529323540) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 9003056040948131495986) (lf 7158066364012550996100)) (node (lf 778255) (lf 100065222246416) (lf 778255) (lf 778255)) (node (lf 1908933) (lf 1080987063388209228) (lf 1908933) (lf 1908933)) (node (lf 16846266603) (lf 1099000919389798492) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 7046897673) (lf 105563317338136) (lf 7046897673) (lf 7046897673)) (node (lf 12470512453668972421186) (lf 1004418174752014344) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1990771) (lf 7453367386077380771848) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 12214255660) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003407855819) (lf 1062930883168428052) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955257345633878072) (lf 8560172032700990390284) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101715094446217) (lf 123156241842220) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980074653) (lf 13825065012) (lf 16980074653) (lf 16980074653)) (node (lf 1990885) (lf 1098979471933562936) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 7748461264554416341030) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 8560199078488010473528) (lf 13221601413)) (node (lf 8191210140627507527822) (lf 119856431841296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 123159664394326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930605) (lf 7969624018563054534664) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720901) (lf 3539279) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020251149) (lf 123155503644696) (lf 3020251149) (lf 3020251149)) (node (lf 103367511432038939215052822) (lf 765688908842614796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315699) (lf 8560280116893024223240) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931262867980292) (lf 3375485) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 136347495530540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057741) (lf 1062940778773078054) (lf 68725987057741) (lf 68725987057741)) (node (lf 136904835801273) (lf 8707854071681992327180) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959644179) (lf 1080969471201927232) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 1135030259721961524) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1098986069003329604) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 7231925411090868355114) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 8117477227315245695044) (lf 11208351879)) (node (lf 12953329817) (lf 783709901133545496) (lf 12953329817) (lf 12953329817)) (node (lf 59928551710733) (lf 9298167937122211463254) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 6789149491433807593480) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3440987) (lf 13892722831) (lf 13892722831)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769369) (lf 990868890211549196) (lf 66526963769369) (lf 66526963769369)) (node (lf 138554908754148) (lf 6789149493632830849036) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10268893319) (lf 89619861962768) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023605) (lf 1008926169741606956) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297944732) (lf 1062972119015325738) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846315707) (lf 9002812830075578630164) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069845) (lf 5756068777307456864272) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 12885524544) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 945866978798223434) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 8560262121186212380714) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 8560172053591711318066) (lf 155659)) (node (lf 14832345237) (lf 963849490866208784) (lf 14832345237) (lf 14832345237)) (node (lf 127008023109831) (lf 14362001484) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 1099000918718709842) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033287691) (lf 3350935) (lf 9003056054142271029322) (lf 5033287691)) (node (lf 1035923583015338118) (lf 963853888912785432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1974479) (lf 1004396184519131144) (lf 1974479) (lf 1974479)) (node (lf 1657395039200706664) (lf 7748434226463977652232) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10805715085) (lf 3178857) (lf 10805715085) (lf 10805715085)) (node (lf 1089973376620322978) (lf 1008901980485435436) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626206978123) (lf 891794096455729172) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393833) (lf 7453313345080875483148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054144109948558278664) (lf 1080953531236483100) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11585104751532957909018) (lf 105558217064500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272225) (lf 1004411580903374904) (lf 15101272225) (lf 15101272225)) (node (lf 141304224719069) (lf 9003056024455457079316) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 73733) (lf 3178773) (lf 7748515317645549535288) (lf 73733)) (node (lf 1319055) (lf 7896071233846752313360) (lf 1319055) (lf 1319055)) (node (lf 15637979273) (lf 119860592590926) (lf 15637979273) (lf 15637979273)) (node (lf 16040943787) (lf 1099005867393450088) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 3227975) (lf 42332338626571) (lf 42332338626571)) (node (lf 10994520702001000833034) (lf 927825091357147160) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 102158438020456222074355730) (lf 990866691188293640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 8117459179931387346952) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 102259682132012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1004396186532397094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456473) (lf 8707754992490189996044) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119307817394313) (lf 11678277678) (lf 119307817394313) (lf 119307817394313)) (node (lf 138551351525532) (lf 1135020364117164084) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990887) (lf 909834883244310596) (lf 1990887) (lf 1990887)) (node (lf 974943) (lf 8707691956389057855526) (lf 974943) (lf 974943)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 8707809059874974351416) (lf 1543577607)) (node (lf 6509830173) (lf 8265105194513416765456) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 123159932829786) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 9002641686692668473352) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 85771571798154) (lf 3277139) (lf 85771571798154) (lf 85771571798154)) (node (lf 1433647) (lf 8265123213309972791320) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 828739303625916428) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 9003056017858387312648) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 702645114753925252) (lf 3506557) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558581) (lf 981897974504865836) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492374438441861196) (lf 828755794152849450) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9187586568371679461560) (lf 9003074034455920082956) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361555) (lf 131952334995532) (lf 10537361555) (lf 10537361555)) (node (lf 1581241) (lf 105565330604086) (lf 1581241) (lf 1581241)) (node (lf 958565) (lf 945864779774967878) (lf 958565) (lf 958565)) (node (lf 1958079) (lf 7231952432688632627242) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 8560262135479863541828) (lf 13356032135)) (node (lf 15101075617) (lf 83567984345112) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468941) (lf 9298276037806919712880) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 8560036922513145774088) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3244381) (lf 13892706439) (lf 13892706439)) (node (lf 16174669969) (lf 981870486714155036) (lf 16174669969) (lf 16174669969)) (node (lf 12691900407449987498008) (lf 1044912086343999500) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147479) (lf 8707610877302113878028) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 1080953530431176720) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 1117024657037197356) (lf 4362543129) (lf 4362543129)) (node (lf 778331) (lf 882803388063408178) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 7969822183543728963604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 7084234350616960499728) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940561512599404548) (lf 9150512907644345892928) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 990902975072010314) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 8707908131370195288106) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 9002902918560800620594) (lf 1204357)) (node (lf 270359) (lf 837748699420852240) (lf 270359) (lf 270359)) (node (lf 15637995717) (lf 16643981388) (lf 15637995717) (lf 15637995717)) (node (lf 16712081641) (lf 1044957723592818776) (lf 16712081641) (lf 16712081641))) (node (node (lf 9597722763) (lf 3473729) (lf 8707908156658962727000) (lf 9597722763)) (node (lf 319497) (lf 7084369463003828371480) (lf 319497) (lf 319497)) (node (lf 1843345) (lf 1004403881100640264) (lf 1843345) (lf 1843345)) (node (lf 1974511) (lf 9002812823478508863496) (lf 1974511) (lf 1974511))) (node (node (lf 1319057) (lf 3309933) (lf 1319057) (lf 1319057)) (node (lf 3825639475) (lf 5100699692) (lf 3825639475) (lf 3825639475)) (node (lf 104575551798932480008470554) (lf 945837291984273428) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077753) (lf 8560117989505461846028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 10939367468) (lf 101715094462613) (lf 101715094462613)) (node (lf 16845856947) (lf 1080969471201902644) (lf 16845856947) (lf 16845856947)) (node (lf 876647) (lf 1004421476508172344) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 8707628905994274553894) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 8707746009480191049784) (lf 4630618117)) (node (lf 1269903) (lf 9664299024) (lf 1269903) (lf 1269903)) (node (lf 15638143113) (lf 8043744299713359953998) (lf 15638143113) (lf 15638143113)) (node (lf 9224444023324234301610) (lf 6124949611188743929864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3162443) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736881380318601226) (lf 1008889885857775640) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1089990970752647314) (lf 1062924286098661384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 111830139851395719213236274) (lf 8117477194329896861704) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161436819) (lf 3375481) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 1008911876090232876) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1004410480183771174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283609) (lf 8707773006888699510796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7969714099905612644488) (lf 1597492) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532543) (lf 16107044916) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 972885278027612228) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 7748542329347709157414) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 8707836081472738623544) (lf 4764852231)) (node (lf 4362346513) (lf 9150593946049359642640) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 136354475212896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 7305577260705321746440) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973579) (lf 3424599) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567594819598) (lf 10469343260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 891789698409218060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781798452) (lf 7231790286609372577804) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85771907383428) (lf 3408255) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543159) (lf 14362001452) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441746460) (lf 891806191083634730) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8389615707) (lf 6789167512429386874900) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 14631067738) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 1116992771199696950) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 990900776048754758) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 7969822195638356869162) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9739988966106397196292) (lf 3375413) (lf 9003002007648207601732) (lf 9739988966106397196292)) (node (lf 1466531) (lf 981868287690637336) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 122608834625599) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 6789167505832317108232) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3408225) (lf 9346855575561) (lf 9346855575561)) (node (lf 16107552912) (lf 8265069172313467502620) (lf 16107552912) (lf 16107552912)) (node (lf 123709622509721) (lf 1098955282677751820) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 7969759128750899150860) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 89620398637080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 11677564974) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827035) (lf 1004418177570586674) (lf 1827035) (lf 1827035)) (node (lf 70926889558109) (lf 9002839851673342902292) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537361557) (lf 8264825971336519286800) (lf 10537361557) (lf 10537361557)) (node (lf 125357547602052) (lf 131954281152576) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 1044957722653294666) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 7305739413381651562546) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 8560262125584258891826) (lf 1335431)) (node (lf 221199) (lf 963849490866274320) (lf 221199) (lf 221199)) (node (lf 1630345) (lf 1080981565829988428) (lf 1630345) (lf 1630345)) (node (lf 7315742763) (lf 1044956066809110620) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3178821) (lf 9003074078436385194076) (lf 11476787339)) (node (lf 7046750217) (lf 8855256894083166552088) (lf 7046750217) (lf 7046750217)) (node (lf 1728595) (lf 1004411577682149384) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 8117396129536604045320) (lf 1974509) (lf 1974509))) (node (node (lf 3422724115) (lf 3408241) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 131948911951916) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 990873288258060308) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 7453367388276404027404) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 119309428007063) (lf 548908) (lf 119309428007063) (lf 119309428007063)) (node (lf 138001260109979) (lf 119852807847988) (lf 138001260109979) (lf 138001260109979)) (node (lf 942147) (lf 1044957721445335096) (lf 942147) (lf 942147)) (node (lf 9445872513900345131228) (lf 8707664934791293583398) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 8707755016679445807160) (lf 9463472261)) (node (lf 1564823) (lf 113259361976336) (lf 1564823) (lf 1564823)) (node (lf 43435877294091) (lf 8855419053356566134862) (lf 43435877294091) (lf 43435877294091)) (node (lf 68726792478765) (lf 7231754255613330292744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017453136398098442) (lf 3359055) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837765199679471754) (lf 8265069170114444247064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106488855) (lf 666609717040283660) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 8117540244724680163336) (lf 16443662515) (lf 16443662515))) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418967) (lf 117653516156972) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555816989) (lf 1004421475300212774) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641107641) (lf 8560262104693537964044) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161560200) (lf 927847087293972544) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581247) (lf 1008923970718318644) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 1044942872669577284) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 8707908129171172032550) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 8707908139066776682552) (lf 9597689991)) (node (lf 10805813393) (lf 85772107743256) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 138555109113976) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168868) (lf 8559955857719852957704) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301723143) (lf 3277145) (lf 5301723143) (lf 5301723143)) (node (lf 11745419407) (lf 10469408796) (lf 11745419407) (lf 11745419407)) (node (lf 1777753) (lf 945832893937762316) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 8559955859918876213260) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 734172510832263184) (lf 5838675991) (lf 5838675991)) (node (lf 8120639543) (lf 16643981356) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 1004423674591936554) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 7305712375291212873748) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 1117010366271782998) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 8265123229802647207990) (lf 680003) (lf 680003)) (node (lf 1099008067021611204) (lf 1062958370959122502) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034753) (lf 9002839863767970807850) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10268844169) (lf 3473719) (lf 8560199086184591867974) (lf 10268844169)) (node (lf 1315106070263595012) (lf 1134990677302935576) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 100949364644899552838074382) (lf 127558314950719) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 8117333079141820743688) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971768328) (lf 3514795) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1004396185324437524) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 6789203536828359393292) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 963859940656201752) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565532897432) (lf 100060658843700) (lf 105565532897432) (lf 105565532897432)) (node (lf 70925010313305) (lf 1062947375842844722) (lf 70925010313305) (lf 70925010313305)) (node (lf 14020102025499227619420) (lf 9002902902068126203924) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88521223348365) (lf 85771570872336) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687883271) (lf 8855446067257749012544) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 1099000918181838922) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 8560118010396182773810) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7748515314347014651954) (lf 155653)) (node (lf 14832378013) (lf 79169937834000) (lf 14832378013) (lf 14832378013)) (node (lf 98531217821735768159698950) (lf 981897974504865868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 1044957723190165586) (lf 8121098345) (lf 8121098345))) (node (node (lf 2885787659) (lf 3440955) (lf 8560280153176907939914) (lf 2885787659)) (node (lf 127005875364007) (lf 83567984410648) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 666607518017028104) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171752) (lf 7231925392399170682888) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731940489) (lf 3260771) (lf 9731940489) (lf 9731940489)) (node (lf 11289920815357093109778) (lf 8265105201110486532124) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1794139) (lf 1004403881905946644) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 9002812825677532119052) (lf 16577650871) (lf 16577650871))) (node (node (lf 48930482233353) (lf 89620667072540) (lf 48930482233353) (lf 48930482233353)) (node (lf 136352328261784) (lf 1135007169977434164) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305049) (lf 882806688410271800) (lf 15101305049) (lf 15101305049)) (node (lf 16980599021) (lf 9002983966861419020308) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1089541) (lf 3490065) (lf 9003074055346641010738) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 7896026197850478526480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613961) (lf 1117015860944044108) (lf 1613961) (lf 1613961)) (node (lf 15906726091) (lf 1062977062656868447) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1333122668064718856) (lf 7896071238244798824472) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12470404365078690807826) (lf 972852292678778888) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679251) (lf 8117450172732132589576) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1080963973643681836) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1062972117538930708) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 8707745985290935238668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119307280490633) (lf 123151745310764) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980123805) (lf 963883575726948404) (lf 16980123805) (lf 16980123805)) (node (lf 1876163) (lf 1099000916973879352) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 7969822193439333613606) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 8707773031077955321912) (lf 13221666949)) (node (lf 2214830105) (lf 123154966773776) (lf 2214830105) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 131955757547606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722466349) (lf 8117197971152999383048) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 702640716170477700) (lf 3162451) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315234859) (lf 131951596797976) (lf 7315234859) (lf 7315234859)) (node (lf 119311441748167) (lf 801717705861644300) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 8707854069482969071624) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931263069331460) (lf 3391869) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651826838) (lf 138546787221548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555702301) (lf 1062972118746890278) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360920) (lf 9003001976861882023948) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959644171) (lf 1135012670153392192) (lf 3959644171) (lf 3959644171)) (node (lf 1441187619047669792) (lf 1135039055815114804) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693637) (lf 1099000917779185732) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 8117369126630537445418) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 8560199085085080240196) (lf 13355835527)) (node (lf 15100813465) (lf 83566373732376) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468997) (lf 8855446081551400173658) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 7453232278088559411208) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 3490139) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 927827290380402716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956297302) (lf 1004423672578670604) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 138555110105316) (lf 7231871351402665394188) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12282175639) (lf 927831143100301328) (lf 12282175639) (lf 12282175639)) (node (lf 3825639449) (lf 1080987063388209196) (lf 3825639449) (lf 3825639449)) (node (lf 138553499295900) (lf 1098971775352168490) (lf 138553499295900) (lf 138553499295900)) (node (lf 16846250203) (lf 7231952420594004721684) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 684626311150501904) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1008911876090331200) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1004418179181199434) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 8707836073776157229098) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 9518817189505810874372) (lf 3211529) (lf 8707746006181656166450) (lf 9518817189505810874372)) (node (lf 14832345229) (lf 1008885487811002384) (lf 14832345229) (lf 14832345229)) (node (lf 8486466157489704943750) (lf 14630469708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 990910671653404760) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885902347) (lf 3375425) (lf 9003074068540780544074) (lf 2885902347)) (node (lf 1035927981061849222) (lf 1008889885857579032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695889) (lf 801715506838388744) (lf 1695889) (lf 1695889)) (node (lf 16175194349) (lf 7969795155348894924808) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187981) (lf 3211625) (lf 1187981) (lf 1187981)) (node (lf 1089971177395601554) (lf 1135002771930857516) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398212635) (lf 1004411578487455764) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440295513) (lf 7748461250260765179916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84628054252200188107210772) (lf 10939170860) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104751532957843482) (lf 12885426228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9445746397716005191840) (lf 1004413779926663224) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050869) (lf 9003074038853966594068) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 7969876246530466807864) (lf 4630585349)) (node (lf 1564833) (lf 8043645186436697161744) (lf 1564833) (lf 1564833)) (node (lf 1908953) (lf 123159127523406) (lf 1908953) (lf 1908953)) (node (lf 16846250187) (lf 1099008059235991647) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3260743) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994736881380318609451) (lf 10201169944) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1089990970954113218) (lf 1004423672310235144) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332435) (lf 9002902895471056437256) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161207443) (lf 3309941) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 12482723884) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 7969903243938975268876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119309428072601) (lf 100066497314868) (lf 119309428072601) (lf 119309428072601)) (node (lf 138551351525532) (lf 14362001460) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 9002839861568947552294) (lf 909407) (lf 909407)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 9002956965054864048184) (lf 2617319431)) (node (lf 2214797329) (lf 8265123208911926280208) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 136354072559706) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 6272559592575707807752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 85771370446980) (lf 3293523) (lf 85771370446980) (lf 85771370446980)) (node (lf 25841409253391) (lf 9150593950447406153752) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164759) (lf 1004403881369075724) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936103172250681444) (lf 9003074032256896827400) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702645114753925252) (lf 3539325) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655861) (lf 1008919572671741996) (lf 3825655861) (lf 3825655861)) (node (lf 12839366271999406604316) (lf 1004403883382341674) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445854497302006923448) (lf 6789149498030877360148) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361547) (lf 981897979403911246) (lf 10537361547) (lf 10537361547)) (node (lf 1581217) (lf 9150449851752004452406) (lf 1581217) (lf 1581217)) (node (lf 827461) (lf 1004418178912763974) (lf 827461) (lf 827461)) (node (lf 9445859000902036996286) (lf 7305739408983605051434) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 8707836088069808390212) (lf 7305658333200028598407)) (node (lf 8265006124671490523280) (lf 927825091356885016) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12249124504285601153092) (lf 122605479125012) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194319) (lf 8707610875103090622472) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3277149) (lf 13892968591) (lf 13892968591)) (node (lf 16174817425) (lf 1008892084881031196) (lf 16174817425) (lf 16174817425)) (node (lf 1549304248956297240) (lf 1044957718492545036) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8121147447) (lf 6789167508031340363788) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 1134996725959720976) (lf 12282159239) (lf 12282159239)) (node (lf 8120705081) (lf 1135043453861691436) (lf 8120705081) (lf 8120705081)) (node (lf 778327) (lf 882803389875388466) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 8117396136133673811988) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 83572547584016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1459221259480481796) (lf 117660629778496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 1004423676739420234) (lf 16577798375) (lf 16577798375)) (node (lf 17249018081) (lf 9003056036550084984874) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8560199075189475590194) (lf 1335429)) (node (lf 270351) (lf 864770297587728400) (lf 270351) (lf 270351)) (node (lf 13356277897) (lf 16912449612) (lf 13356277897) (lf 13356277897)) (node (lf 1117024664621465828) (lf 1062968266563772504) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403029131) (lf 3506497) (lf 9003074076237361938520) (lf 10403029131)) (node (lf 860199) (lf 819738700165857304) (lf 860199) (lf 860199)) (node (lf 1974417) (lf 882780300131205128) (lf 1974417) (lf 1974417)) (node (lf 16175177961) (lf 7231952413996934955016) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 426028) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 1004418175557320724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 8707691942095406694412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 119307280507029) (lf 5100822572) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550758555) (lf 113254932774964) (lf 12550758555) (lf 12550758555)) (node (lf 942183) (lf 990893079467360312) (lf 942183) (lf 942183)) (node (lf 16980549869) (lf 6789203551122010554406) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 172037) (lf 3326229) (lf 9002893914660080746552) (lf 172037)) (node (lf 1564827) (lf 963849490866470928) (lf 1564827) (lf 1564827)) (node (lf 1044953874094915720) (lf 8265105228598277226574) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941613) (lf 6272523563778688778248) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 3195211) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082649227) (lf 1116976278525280280) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 1062972116733624328) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 8560199052099731406856) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1116998268757737516) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1004411579695415334) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 9002920912068589207564) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7969822190145161576596) (lf 123156241842228) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516155) (lf 16643981364) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1004421477313478724) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 8560199068592405823526) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 9002983986652628320312) (lf 4764917767)) (node (lf 6509830161) (lf 9298167898639304491024) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 138553498501216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302051044) (lf 7453151213295266594824) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3154255887) (lf 3490135) (lf 3154255887) (lf 3154255887)) (node (lf 11745452199) (lf 1008892084880769052) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571222) (lf 1004411577950584844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250566708) (lf 7453151215494289850380) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 85772108734596) (lf 3506559) (lf 85772108734596) (lf 85772108734596)) (node (lf 35737953558553) (lf 14630469676) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 1004411579963850794) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 9002776801278559600660) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 15033720928) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 117659958689846) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1004423676470984774) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 8117396148228301717546) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 8707908145663846449220) (lf 84122371432583)) (node (lf 434221) (lf 1008889885857513496) (lf 434221) (lf 434221)) (node (lf 61028197556239) (lf 122609640030271) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040911055) (lf 7231889363602151653384) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224988445433233416) (lf 3440993) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131954281660560) (lf 9150512887853136592924) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711885015) (lf 1099000914021089292) (lf 16711885015) (lf 16711885015)) (node (lf 16712130803) (lf 8117333081340843999244) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 83567380430872) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 123156980039726) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1004421476105519154) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 7453367392674450538516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 9150269686876188377104) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1062960569982378058) (lf 16040911015) (lf 16040911015)) (node (lf 17248821441) (lf 7748461271151486107698) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204363) (lf 3375377) (lf 9002983983354093436978) (lf 1204363)) (node (lf 778267) (lf 1008885487811067920) (lf 778267) (lf 778267)) (node (lf 14564253833) (lf 1117010363385823308) (lf 14564253833) (lf 14564253833)) (node (lf 7449960523) (lf 1044957723861254236) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 3195205) (lf 9003074085033454960744) (lf 13624270987)) (node (lf 466953) (lf 9297978751853001097240) (lf 466953) (lf 466953)) (node (lf 63228026216531) (lf 909801897895477256) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 8560117987306438590472) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 3457393) (lf 5570207763) (lf 5570207763)) (node (lf 3825639445) (lf 138546787024940) (lf 3825639445) (lf 3825639445)) (node (lf 121510733439131) (lf 1004423673115541524) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 7748515293456293724172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88520954912905) (lf 1597484) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 123151745384500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13060808272824844976194) (lf 1062950674377728056) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056891) (lf 9002812839971183280166) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 9002902921859335503928) (lf 10000343173)) (node (lf 1826967) (lf 7896134284241535614992) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 9298140911126400680014) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564993069) (lf 7305541231908302716936) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 81000834017453136196747268) (lf 3440975) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1053944579064422562) (lf 9150512885654113337368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426780905495) (lf 1004384090159480844) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8560262102494514708488) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182728842672787832836) (lf 3539321) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 119852807847980) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605901) (lf 1004423674323501094) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185305) (lf 8707836057283482812428) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1080981565829988404) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1044957722250641476) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 9003056034351061729318) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 9003056044246666379320) (lf 10134560903)) (node (lf 12953329821) (lf 7895909108658213191704) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 8265123247394833252438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8707529810309797806088) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3293529) (lf 5301985295) (lf 5301985295)) (node (lf 16040452263) (lf 1080949679992504348) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 1004418175020449804) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982863588) (lf 8707529812508821061644) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659591) (lf 89619861700624) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136281) (lf 16912449580) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295962) (lf 1044928579018416170) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599003) (lf 7969795161945964691476) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1080983768276009050) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 12482871354) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1062972120894373958) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 8707746001783609655338) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 684626317392527492) (lf 3506487) (lf 8560280150977884684358) (lf 684626317392527492)) (node (lf 1368103) (lf 783709901536215064) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 630578720997998600) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 8560054936911655288840) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 3539297) (lf 9731956877) (lf 9731956877)) (node (lf 32439284441139) (lf 131951865233436) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101272217) (lf 801722103908155412) (lf 15101272217) (lf 15101272217)) (node (lf 16577880279) (lf 7231925394598193938444) (lf 16577880279) (lf 16577880279))) (node (node (lf 48930482233365) (lf 963877532842246168) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 12214255668) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 1062972119552196658) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020102025499227553884) (lf 8560199058696801173524) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805813397) (lf 8264843985735028801552) (lf 10805813397) (lf 10805813397)) (node (lf 12027736550504854511682) (lf 9150593972437638709312) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 972892974609006674) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 8707691962986127622194) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 7969876243231931924530) (lf 90119)) (node (lf 10537312397) (lf 927820693310373904) (lf 10537312397) (lf 10537312397)) (node (lf 14430101703) (lf 1008919572671742028) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 1062964968028889170) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3506491) (lf 8707854105766852788298) (lf 5033271307)) (node (lf 819750800901554310) (lf 927825091356950552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092016033906830) (lf 1004384089891045384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 7305712368694143107080) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731940489) (lf 3309923) (lf 9731940489) (lf 9731940489)) (node (lf 102816619585683) (lf 95662612267052) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 7231952416195958210572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48932092846089) (lf 864780749122306076) (lf 48932092846089) (lf 48932092846089)) (node (lf 1531963) (lf 12482723892) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 1004410481391730744) (lf 17248821469) (lf 17248821469)) (node (lf 16980599005) (lf 8560280123490093989908) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 872488965) (lf 3522833) (lf 7305793459875714990136) (lf 872488965)) (node (lf 1319067) (lf 102264245534736) (lf 1319067) (lf 1319067)) (node (lf 15638143173) (lf 1135030259721961548) (lf 15638143173) (lf 15638143173)) (node (lf 15906726059) (lf 1062977070374420584) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 1004421473286946824) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679219) (lf 8707745983091911983112) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 1116992771199516716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 1098983322371915796) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554777) (lf 9002893890470824935436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119309428007061) (lf 131952334995500) (lf 119309428007061) (lf 119309428007061)) (node (lf 12886425756) (lf 1008919572671742004) (lf 12886425756) (lf 12886425756)) (node (lf 1876131) (lf 891820484734795844) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 8117396146029278461990) (lf 1007711) (lf 1007711)))) (node (node (node (lf 882786900221427845) (lf 3408159) (lf 7969939296925250109496) (lf 882786900221427845)) (node (lf 2214830097) (lf 136349106503696) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 136353804124246) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792233005) (lf 8559919828922833928200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 702640716170477700) (lf 3195219) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403964941) (lf 136349643374616) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415315) (lf 1004400582834143244) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 9003001974662858768392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 13825065004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 1098969576328912934) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 8707908114877520871436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107127819) (lf 1335372) (lf 6107127819) (lf 6107127819)) (node (lf 11806492703664705568800) (lf 102266795671606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 893029) (lf 909835982755938374) (lf 893029) (lf 893029)) (node (lf 2023615) (lf 8560090984400371990570) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 8707773037675025088580) (lf 11208417415)) (node (lf 12953329809) (lf 819738698689380376) (lf 12953329809) (lf 12953329809)) (node (lf 51132458639373) (lf 9150666047623862812768) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 7969741112153366380552) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3539291) (lf 13892706443) (lf 13892706443)) (node (lf 12953444497) (lf 10469605404) (lf 12953444497) (lf 12953444497)) (node (lf 1549291054346977304) (lf 1044912086343737356) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 10939924496) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 1117015860944044076) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 7305739396888977145876) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 684626311687372816) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259950268482) (lf 1116998268757835840) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7449927751) (lf 972888576562495562) (lf 7449927751) (lf 7449927751)) (node (lf 17249050849) (lf 8707854088174666743850) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 9002893911361545863218) (lf 1106053)) (node (lf 8117288054694580748428) (lf 1116971880478507024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630405) (lf 15033172044) (lf 1630405) (lf 1630405)) (node (lf 16175145189) (lf 1004423677678944344) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033385995) (lf 3408193) (lf 8560280157574954451026) (lf 5033385995)) (node (lf 8486322024707295297670) (lf 1080947480969248792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079631) (lf 1004400582565707784) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 8117369107938839773192) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715081) (lf 3178861) (lf 10805715081) (lf 10805715081)) (node (lf 1089973376418857106) (lf 100059182432300) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 909808494965243924) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926621122665) (lf 7969822179145682452492) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252200188107210760) (lf 102265520603180) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824107) (lf 963875879145439284) (lf 12550824107) (lf 12550824107)) (node (lf 843877) (lf 1004418177973239864) (lf 843877) (lf 843877)) (node (lf 17249050861) (lf 6789167522324991524902) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 8117450199120411656248) (lf 1409392645)) (node (lf 1826977) (lf 8265006115321614434320) (lf 1826977) (lf 1826977)) (node (lf 1777801) (lf 136353267253326) (lf 1777801) (lf 1777801)) (node (lf 16846250155) (lf 1099008066416705644) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736874783114616842) (lf 963853888912982040) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 981902380672499858) (lf 1044909887320743944) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332403) (lf 7748542312855034740744) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 3342709) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 105558217064492) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1004403883113906214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775325369) (lf 8117477196528920117260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 119309428007049) (lf 102265520603188) (lf 119309428007049) (lf 119309428007049)) (node (lf 16912957596) (lf 14630469684) (lf 16912957596) (lf 16912957596)) (node (lf 1990891) (lf 945863680263340100) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 7453367402570055188518) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 8117540271112959230008) (lf 4764803079)) (node (lf 4362346521) (lf 9150566924451595370512) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173398212802) (lf 138553095848026) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824868412175078228012) (lf 6567707497755597504520) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 85771571798148) (lf 3342675) (lf 85771571798148) (lf 85771571798148)) (node (lf 61026049810471) (lf 85765396987932) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 882782499154460684) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936103172250681396) (lf 6567707499954620760076) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 85772108734610) (lf 3359103) (lf 85772108734610) (lf 85772108734610)) (node (lf 31339772813337) (lf 1117005965339246636) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839492374438441861148) (lf 882798991828877354) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854496202495295672) (lf 8560036929110215540756) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550643867) (lf 1080977171206242382) (lf 12550643867) (lf 12550643867)) (node (lf 2105537) (lf 12214435894) (lf 2105537) (lf 2105537)) (node (lf 15906709733) (lf 972886377539240006) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 7453313361573549899818) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3162419) (lf 8560280149878373056580) (lf 1122313)) (node (lf 1368227) (lf 10200907800) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 122606687084582) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 9002758780282980319240) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12886327440) (lf 113260167282716) (lf 12886327440) (lf 12886327440)) (node (lf 15101272279) (lf 1062926485121916940) (lf 15101272279) (lf 15101272279)) (node (lf 7986896951) (lf 7231889365801174908940) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642887) (lf 89620398571544) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 963865983540690990) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1004410480989077554) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 8560117993903508357140) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164982626875817996) (lf 7895891089861657165840) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940561512599404548) (lf 119859653066816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 1044946177043005514) (lf 15638257863) (lf 15638257863)) (node (lf 17249018049) (lf 9003074050948594499626) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 9002920932959310135346) (lf 1138823)) (node (lf 778273) (lf 79169937899536) (lf 778273) (lf 778273)) (node (lf 1777863) (lf 981902372551442508) (lf 1777863) (lf 1777863)) (node (lf 1925227) (lf 1062972122102333528) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3522881) (lf 8707908158857985982556) (lf 11476770955)) (node (lf 3825524745) (lf 100065759117336) (lf 3825524745) (lf 3825524745)) (node (lf 16175079569) (lf 1004410478170505224) (lf 16175079569) (lf 16175079569)) (node (lf 16175177961) (lf 7453313342881852227592) (lf 16175177961) (lf 16175177961))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 117653515960364) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357895706) (lf 972858889748545556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621024345) (lf 9002839847275296391180) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 101715094462601) (lf 113260637044780) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856939) (lf 622644) (lf 16845856939) (lf 16845856939)) (node (lf 843843) (lf 1004423675531460664) (lf 843843) (lf 843843)) (node (lf 16980549853) (lf 7231925408891845099558) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 7969885253729721565240) (lf 4630683653)) (node (lf 1826971) (lf 1008885487811264528) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 6567671468958578475016) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000833945388945089052676) (lf 3244363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 113259898847256) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 1098953083654496264) (lf 1761367) (lf 1761367)) (node (lf 16846332147) (lf 8707773004689676255240) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 113254932774956) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1004413778718703654) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238745) (lf 8560235083095773691916) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7969822186296669536392) (lf 123151745310772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516151) (lf 16912449588) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 990899676537126980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 8560262118987189125158) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 8560280143281303289912) (lf 4765048839)) (node (lf 6510092321) (lf 702645108243398680) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 136355548954736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168874) (lf 7969660047360073564168) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301739535) (lf 3178841) (lf 5301739535) (lf 5301739535)) (node (lf 11745452175) (lf 1116978477548273692) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061472918) (lf 909804096918732812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028083) (lf 7969660049559096819724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 15033172012) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 972870984376451114) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 6789203541226405904404) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 123157516910646) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1044943972181205062) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 8560118005998136262698) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10268778631) (lf 3408183) (lf 9003056050843736145988) (lf 10268778631)) (node (lf 368645) (lf 1080947480969183256) (lf 368645) (lf 368645)) (node (lf 12322920488879339945998) (lf 122610042732607) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 7453250292487068925960) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784716) (lf 3473761) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 131954281660560) (lf 117658213859356) (lf 131954281660560) (lf 131954281660560)) (node (lf 14564384921) (lf 747678908379611156) (lf 14564384921) (lf 14564384921)) (node (lf 16712130791) (lf 8560054939110678544396) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346069) (lf 819744752580083736) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614297241) (lf 131953073193006) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827023) (lf 1004423675128807474) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 8707745989688981749780) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361549) (lf 702640710196887568) (lf 10537361549) (lf 10537361549)) (node (lf 56630687948871) (lf 138551351017536) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 1062972121162809418) (lf 16577781959) (lf 16577781959)) (node (lf 9482761497348356702400) (lf 7969822200036403380274) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335435) (lf 3408145) (lf 8560280139982768406578) (lf 1335435)) (node (lf 188431) (lf 1080943082922737680) (lf 188431) (lf 188431)) (node (lf 15637995657) (lf 1135024762163740748) (lf 15637995657) (lf 15637995657)) (node (lf 7181262891) (lf 1062970465587028060) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 860217) (lf 864774696439644184) (lf 860217) (lf 860217)) (node (lf 50033618214931) (lf 1004413776705437704) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974505) (lf 8707691939896383438856) (lf 1974505) (lf 1974505))) (node (node (lf 5570453523) (lf 3482023) (lf 5570453523) (lf 5570453523)) (node (lf 7852204085) (lf 864791188308672556) (lf 7852204085) (lf 7852204085)) (node (lf 138003542139083) (lf 1044916484390510612) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643491687329514818043960) (lf 7969876222341210996748) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715631349909) (lf 117658683621420) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953542813) (lf 131948912148532) (lf 12953542813) (lf 12953542813)) (node (lf 1892581) (lf 1062972119954849848) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 7231952430489609371686) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 7969903268128231079992) (lf 13221568645)) (node (lf 1564815) (lf 8265069165716397735952) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 9150593980134220103758) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930661) (lf 7453115184498247565320) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 81000834017453136398098436) (lf 3457359) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1053937981793255562) (lf 117657945423896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215151174) (lf 747674510333100044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 8707836055084459556872) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931263069331474) (lf 3187075) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7010591510958326464662) (lf 123151745384492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398229021) (lf 1044926379995160614) (lf 51133398229021) (lf 51133398229021)) (node (lf 141303956185273) (lf 9002983962463372509196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 981890282822516800) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1135024762163740724) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1062957271447494724) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 9003074048749571244070) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 9003074058645175894072) (lf 11208302727)) (node (lf 15100813469) (lf 8043483061248158040088) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 8855419057754612645974) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 9002677715489687502856) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 3359067) (lf 9731956871) (lf 9731956871)) (node (lf 16040452239) (lf 1134992876326256668) (lf 16040452239) (lf 16040452239)) (node (lf 53332287348761) (lf 972854491702034444) (lf 53332287348761) (lf 53332287348761)) (node (lf 138555110105330) (lf 9002677717688710758412) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5838921751) (lf 89619861766160) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 1008923970718318636) (lf 4362543157) (lf 4362543157)) (node (lf 123160135155868) (lf 1044957720505810986) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980598971) (lf 8560090972305744085012) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1117015863829921888) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 123157785346106) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1098987168514957382) (lf 7449944167) (lf 7449944167)) (node (lf 8657969217) (lf 8707755008982864412714) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1138699) (lf 3522871) (lf 8560235117180634153034) (lf 1138699)) (node (lf 3691372583) (lf 819738698689445912) (lf 3691372583) (lf 3691372583)) (node (lf 16040714443) (lf 1004379691844468744) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946281) (lf 8707628889501600137224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956873) (lf 3162467) (lf 9731956873) (lf 9731956873)) (node (lf 63225878454323) (lf 136349911810076) (lf 63225878454323) (lf 63225878454323)) (node (lf 136904298930329) (lf 1004400583371014164) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577880247) (lf 7453286323483111211020) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 1008895936929988632) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780440) (lf 963870381587218484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106390194929471084095537184) (lf 1098983324385181746) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245805) (lf 8707773011286746021908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682645) (lf 9150287701274697891856) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 9298276011418640646208) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1004421478253002834) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 9002839868166017318962) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p35094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a402b8402900b214c087c9411019040e2dc810f20a2174c8168039100a040c87e827a8207043c82885cf20a617442e9902d221a3c3c2d385a50b4236446c982c52202232c8948fd31f4a0afc1ca829305ae3a6401d8103224a041412190af00f9201642c88051146043c82885d3221d43f608790510ba640b42e885cf20a64434787905506420c647b58ff721df049c86bc041040e054a827c10d0191411e0ef8505206f1db42b148cb8b4e1684162910121ae3f4a459c89b07d9217e2ff8434900301ac21a474f8ebe1f323a5c74f0f661d2a3ffc7e50f351fee4688951106d043e087859b85423a621f3c77508d6193a087c10f084a40b2087c10f20aa232c35290470b361664400807f003a16e42d285a310be413c87783e711361fec45987ff1e1e0264884903e8fff217c827880121de0f943ff90fc90bf043c82a88cb0d4a411c400801d0b4a168c42f903f0132146478784b5006612dc08790550d4a411c28c859b0b2a16e42d285a1089e11bc23e903707da0ff488ac8a71135217e400801110be3c3c083820d019d44262238505096543f608785ff0bb5217e087905511961a9c7fb859b0b321654400807f003a16e42d385a308ba1ffc87f905311361fec42f90fd1fa60b1c1588387061d43f60199108a1df119c22c91149197232c87790530bae40b440090fd1e1e119c82791138d36440e3cc8656a1fb004404c8105207e033c22c820d209d232e87790530bae40b41ea880100fe007400b85b90b4a167c6c990ff11361fec45988ff0ffe3c3c04c8097207e3f4c30f859d088e11142f2850508de3e942f19037081a169c2d285a30b3e0a3425990f08fff16e408790551002175c81690ff1146201442c889f0ffe205c893801721fa40fc46591031fa5232e44d87fb10be01fc00b85a70b3e0b0c30f8295055e232c7d250fd80fe00740088d911b26028c050809d1fa60b0c05e90f303be43f47b550ef8c6a043c2ff84250bb5232e165828a9003446408790552226169c2d2913121de40b401f8023226e44747b580350bae414c2dc85a10b3e440c1458fd30596186c162827b10a2215c3fd880110be0abc04888cb207d44de35286a7208e04cc7fb51358eea1b4a465c8cb08a944a62d385a1058a44a288ed1130b4e167c6c88d93052a3e9414582db223944ce01882c904f544c62d385a506420c647b58ff7007a049c01150efa262216440288a321dd44c601c91130b7209ec8818fd305863c3c891c03b224544be1ea83eea25b186c163864ca25709640da512985823f4a893c5d7007240b2892c05d00b6003c0818395048544262dc83eb11361fec47f859d0d4e44247fb5123820e0322890c3eb223f193c88dc89f122324c448851178cfa0bca081c20102060312889c05f2231043e88991170bb240b401c85d520a616e42d385a50b3e36446c9911b04f60a541508fa51d32017c881828d05163f4c16d911d1ed60c5c7fb83372242008c0978243021e447a890c61b07aa16e42d385a3002600ec1878f0f070e11a40429110a20b441442f511f8b4e1694011807d060e06d412c8263074d44762d385a5007a008c86a819d021e01f288dd1170baa414c2d385a1058a3f4c15f82d522330a547d251038b4e167c14a9102a22f1764816803907aa175482985b9222e0fac2ea9053220201fc00b85a70b3e226c3fd885f052a3e9414582d50596431c7e9511788b611a488ad03f01323c3a889c859100a228c2ec910fa05a43be01c83d50b720fb2465c8cb125643bc3698775209d44361648635006241542dc85a70b460f541f284690bb6443c88690f31fee3dac093830f070e0e3c7e980850c364446158885f0ff6226c1f7510f88d20f542dc8859100a228c1f7510d8b72174482a82c9063209ea885c70502e20d0a884c5a70b460e3c18751079166441649f889aa2073e9416a828aa2030b141648fd3012e3c3a87fc3d507cd43f60a690fb833a064412150f98b9200dc1f750f78d861da418750f5823a050a879c5cb064209ea878c70502e21352877c5050a32411c1ed86a5023a12a2876c77b01f225144a3881ea1d7215c418c9171061211e28b822511c2251c42350e98e4a1cc43e6483b907623ec49d41558eba14ba0a7c1550026053a873c09701894396395873d0f99436e1f090daa1c717c419980670519438686f819f0295437e86a82430326052a86ec61908be193a86dc6310146114a86cc09721af0b5415f50d5824a048c12150d38aee19e424350ab84e642aa457c8ef115d43464a88918a19f24fc45948a78ff6229a45cc91f1171433649f885ea19700740a948b5915222d2864c3cb0709431e30d82aea18b059c12150c39002232a486c5e308011ff63fe890c91531ff445450c1916e24c446450bf87ba0fca85ec3dd0bb20fca85dc12702a542e61e583a690c724c443150b78252054a85ac2510ad201c42c090b381f642c647b8823923e208a32dc16b02de008a32bc65b0b42195a857c16302c2008a856c06b05192f361d983c88dcb049c18646df8dca168c36f4a4786be0d9c1a68bcc9483291c52284dd148142ae09386bb061942a6854902f08ba4102854c46108ce40a260ecab5184a137c60e50a784b205940dc50a5a14a41142349028a14b118c22e9032a147018c0338242a14301040a943e987aa0fa284fc257078d) (ReplayFast.packedGroup 6 0x255c3d7490592a61eba481c9550f5d24064a787ae8d672494359459d920a167247fc9030b39213e480859c909b23fc2ce484b92121672424c9070b3908964268224908b212c1124829909e0892404c8490449201e4228224824320a4090405990120162006c8070019200e401800c8ff31fe4006483d849615a42c088f3128e20f40df81ed128a1d543bd88f112a2220418d838aa42f11f422b5215808a42fa1c5c3b507150e361da838c8a2b15ac28a44bf8ada12fa260c56d0981130e2b684c288f715bc23d44798ade11e2221c3d90885111e1ec844688830f6422044a987b612a22bfc5690afd15f62b4857ca3e709c48f943f387ba0fca8f4c57323d105562b98154a38315c48e051b184de46c28e2c3dd2389472613891c8a3770f8c8dd51578bf6455a909c25522e5427e3f0909ea31b187c8c6515387c2454a8aac3e122a94576362915ca2770f8489d50f987aa43e2899c5c7226543de13990f6a24f0ed4893514187c24502406c3d710190b961e082e4890f15dc24342bb84e20aea15fc271057d0af613882bc8a5715cc295445787c2115a228c3e108a1113e1f0844e8dcb09cc3724341877e0d021a2c3bf06890d1e1df8346895b0f8c256439d877a0e72146c26f05190a261378288851f09bc14742c184e20b02184c27306110c36139830c896b0f8c25a44af87c612ba143c26f050d13662ba84d889af15d426b44d58aea135219fc3bf067d0d0e1df8342862309cc188430b84e60c2a187c273061d10361ef840c88a70f84229445587c21152259c3e3096513462ba84d089a715d4269458d8ae21632299c5730a6514be2b9852e8a5b15cc29645318ae614c28f3c3df23cd478e1bb91e2a35f0f8c8d751a384e2468a878c57521e14436139910ca2170efc88550e384de438a908c0452179483e2e886dca41b082c0a7520b91ea20e649b8838a41342b414685f10869481e177849505e10a2e2fd828aa40b07cc1215203806e0fb2900d17f07d947fe2e8861523fb16ac36e51cd82ce47340d948d591f6235243cc93710f147de8fb86d0a3f71b448fcc3ed23ef228c49651f58236473a8f9c2d701360afa8f8c833125947be03191e5228547b62fc85f10e8d0fce2eb83f2a3d7099427e81b8a3d307640aa480180be2002171c7cd05c6090a8f3c06b0bf610328f2c0e901ca008a1f6c3d507d9478e1df86fb02ca0d0a258c3e30961478612588fd03da210e44c8842a397095c8e551df84c206c22c1c5690b0519a633586690b6d47761df8165067d476e47a8935926e24d28ecc5f10c29475e02f803d00f9475616a82bca3a70b7434882f09e6b116c2348f34a3a31ecc3dd879aa39f0f5401b814122fe0fb2258c6c5096147362ba90ad23621c0426b44b1826612c288ec7e5223a46b42db51cb8ad21f842bf9131179947261f086310b6d471e2b884fd04ca1f9c2c651c580860fca8e1c227046206c28e0c4fd04ca16328dfc61b010a1674157890910cf222c43351bd845e08f40d851bb825212ca8dcd1ad236146de01e814d236b006403e51b38aea15c428151b180be0a328d7c5730aea12b28d6c5f90bea1f328d5c259036146a61f18129096144763f2911ca34f0f8c258481191de20428d2c2610371434613785f1051121a68688868a34718c405182c08557021415551a18cee19cc2db519d897213a2888c0850561120e21a848308193cbe16391109daf3b5c0c381811da13b5e787817f1dad3c86797919d1e42116c7a1519d9e5e467422c8f24a33f16fc1f6519d88be3cba8cdc47f08ad3cbe7998f2f08ca3c6a8ccce731ea606047e951978f761ec43a651958fa21dea8c9c3bd0d6e1aec1ce507188c21174838519180660fba8c7c227046206ca8c6c09105610fbe2e283eea22311a42e2861b07aa02140199110914723bc451518b844e08c40dc5189823a00d419090f321d743ac0a0483391de20ca34ec69d0d221f328c3c27302c604ac14685ab061946162ea87950db9460e3cb86dea3030f5423381e721f244048bfc8a5106b222c41a517d88ca119c724517b8b5216ac3b550ad8bf642b28bcc5cf0be245128bbc7d10ea6190429e877d0d0e246e4a2894712350f263e983b304ae0f228bac7d5078d45ce2b487dd0b0145c68668850a2df45143f187cca2db0f7c2bb8575081945ae0c381811ec945a6396873f0f99459e0c08140a2cb0b9404e80ed08a5458e04882aea2c315545ae486f927e21ba5b4cb690c8619146134b69967e19045b4515f853a0a4c7cf41bb8b96171c83c41b7836e08a40dd515d826612d2194c3b70651043e087889ca2b7137c556509f8766427a1f5c02d07d545661ef806501da1032145c26f00d60b741455157865a42b28aac09908a1454e0e881cd08a145464a8886883d715a42c081eb229f23cc8a6c9471079452e131914982ce06e28a3c7dd0ad2198423c868921a222ea8a2c75b0eb216da067c6290cf5032e0658011019d450e137828aa283026422950ad84de42b289fc62d08a6113c00f87610b6d44f62e887390c2944ee04c8454a273173c3128654a26f15a412b909f0b0244c644a88f991f623e2894c16504c60dcc0dc51278eae07241c55125877a1d9c88ec6690f99443e2b983bd0ed21f32886c6c502660c32884c6b50b6e1bdc37051018636046c0a150fd86d6232e1ac8bc8901b)) (q (ReplayFast.packedGroup 6 0x253297ac88312094bce2e683eca5e319843434c699d3e06047b84b6998d22da45b252478496070429d92470afd421e1ae9086a5df0d740ac86ed065531a65b48c690c8e308a976d2ed20b61c5484e52ed8e221c6482f52eb89c2310a2d8d1a304e214cc04f81d5058216c401152358c0a48d2974c17109b1482e128920aa5cf09440c752e38dd61c72843c15925c5418e790894120c611a48435083826204b4121506da1063cf422e906c96db19143208b6ca5cb150c2a28b00a5c71f6412884e324154b8612787d506c20f1a96fc3bd039e090a961c15f25854b7631382bea497095c92552898d761b8289bc5490c821f441259289226e488294dc90125354a7694e80f6a5b700ec06251d58ad2137c0ad91d50b054b4e96981d506114b4e88692d306154b6631782c0a5af092c94452d58ea61df2969c6c30a5d4b463dd90f706854b3e0b4833e917f22fc47b52cd867e1bfc18752cb85fa449a90fd21f23294b260938308a58f05c426b52c582ce135a910c7d324414b0e3798328a58300640a552bf8fa2091c32180ad230d208641488c2831320840c4488780de03e241fc0f9107e07b2421c84303dd21064208886929b06fc3aa894d03dd4af60d3814ea49f190c927513791ee1e9489b483d8a8e20f295dc16722c54ae605c92b7903622921f9c04307e54ad601e805d00454ace02e807ca56320e444883c6a55f05940da52ad8b4216bc370522fa45e11da955c5d10dc14aa6126807101f14a9e5e681ef10822252952c0d701ed4a8e93e83ec91a323444788582a543072c0e68022a53f1ae48d4529d9046211294dc9190d0d4a662ec86e0a52f193c40d8914a5071f5494152958dfa1f32949c66708ed4a4635f87cca51f225447c8582a51b1fe4428827aa45f48bc07b528b8f860b92944c5470fa6100a1c6c1bf0eaa0e32943c627057943162ba90c4a50b1f545e6877d111f2424447528384a602c493552818292051c011514989e6452290cc257243148de91b8686a417160c905818ea4ab1f7c92a48219072208293fc21b24d549f642d88a4a16342c42c15151a2a2207293dc239036149e63ab84390a2d49de132858ca4eb151c92452738ed214ca924c24b015a484c92488f70436208c07b52718eaa06fc1da85470fa6092c2b488f111e622048a68909071a0e2c0f681ef0efa1dec88080850c361a9c08d80af0c9a243c866886f109a0abc18186f10cca2402937c165068549063309240a4db0104063526b979a493407b5255a4aa48e4343494d8efa210e421894c9de73bcc1648fe4a4d308ac11c81b2a4cf05941a252658be2498e02f9142a4c31f4c2a1864724434884201525f8be2450a92ec7d51799496e0e88530a4b3198423b52578ea6145a924c24b2491493e3e8924f24251a2e0ed87690a611a1634587a10d0949561249250a49f23cc47b8909122e493a929c49305f149463ef8bcca49f1df43d28686a49b209444a524b8fc22f32924d213248f453c0f7524591f221b290cc7e12431490e0db816506f9490606b8476a47f245c344523d837e07ba91dc1ef229e100a91cc897124548de9188582a46b19843445233880648c647c8920a45f22ec40e522d8cce0b4a915c5f1236148a607c88270d1120fe411883ea44f430c450522592361df2911c239037148863be921f921223ca90ed213216203e290dc9090ef948665e68895241323e420151ef90ce212a8eac80711e1473603880ad01f542ce12a80b12166100a02ec05b00ba090a8dcc8031091467e2e78614a33742cc9095191844a240a8c3c0f723031a1c413c827124545e600b807ca2eb17248fd5167920e16728b2c5cf23b1458e20384d6a27f035c07c5137922e1a1a47ec88911f944d609986c5061d4486007911d8032054a880c77b0b861df2879c26f223922ce2e488b285c70f0417150d987c2466a838c3d52241255e137920892ab09bc8e6495384de46e20f5c24b03d525461f09164929f09bc8f749478052459a4a2c5c322690f9e2e183e687670ecc89b494188c641c249fc469232124de016919e926309bc8ea492b82ca461a492c26f22f1247e1d9917487df0f541f743eb87aa0faa48ec0372301243630f916291f70f5c48648ef806a43ca472c3e1227d226601b91008b0309c486c444987b21122201c5690b010ff61eb83fc87730f5c201432b876e0caa169c3b905a511161ec8444864f0edc1934389876a0e22168c3b905a10f1e1d983c6878b0ecc1e244a787b6129a1ffc3d707fd10061eb8400880b0f5c20244a387b6128a255c3db095512961ed84a48a2715ac28945178ad6145a23bc56f08ed20a644c8828912f226444b48899132222243fc89910fd209e44c8826844b23ec112484191f62102460c8fb1181222e47d88e4904b23ec412400d9116003242dc88b10b5206e445881a9027222c409480391de200a46ec8ef11b920664778818919b23bc4664059923e016248bc91f123922fe48f88be90d7247c435485d923e2172090c9370241234e49b88d29213251c4a248e1928e2382441c947110524064a88900900f254440348df92a2237a468c95111a122ee4a888ba91032544440487592a221d2483c917125523b648b88ec91b7245c46d48eb926223aa45bc931116d205e498881691b3250446c484d927e21323fcc93f0ff1231649f88c48f5f) (q (ReplayFast.packedGroup 6 0x18ee9b484a2892f0f2c1d44411807e01140128013001e1044726849707e24fb224bc0850586185c2d485af0c4618943108e5508ea39643cc84970c7619945db44979caa1a942e5849b0a0a14cc0ed86e910a2125c13d46e987b6433c462884d0892128c23783f7096e103472946659cb218d435285cb190232141ed8b550a1e18ec13d885110ae43344268907055e1b4433287cf0dd2486c482463b8f32321c6418319063e393c728830d0662195c31d87cc892f0c3c18c8e4e88eb126c29a8496882300fc02283f10022126c31384111caa1154313847526160b02654c38f0581104601f804507e210dc24d90470f0a11d429584111cb111d63cc904682bb11d40ae8eac8efb1d7429544978a561046283846118190576352811d07e200fc01283210b96125c0ae90f5105620c441988c510ae24b425488ef0da60b0c3b686590c4e189473d85071ced057624b85cb06421a9431a811d07e200fc01283db03ca07840f38cab19523b048238e7b058602148c488ef10a2215c46287f9120e129c254815d0da61b443a987cf09c21df475d894b082208940298eaaa08f189c32c4ec18b960c843b686d3125e216c47780b3172d125e2e58321023a009476088ef208e43d40ef80b3015a28cc3cc8496a5bb189c32a44978cae125c2b250478d4a20ac41988c5125a12a436985050eda195c248855c9d970b5496e4ec18b960c84352811d208d3ab601f84231d9611d41f8802500260044007840f08423ab476084b927da3ab42f185c1023a0f6c24d86170b5e189c74082c327a2214486693eb109a444460586b1070e4ba41888e92a7a3170413d8317063a0a547498ea11cde0cb49e885ab05194fb634d8654a7d7229c46283fd094a11bc21c8eb927d318942294475884611d29e9caad09c6303a23ac03f004a0044007847527a540de36689458c82181a3b8c7110c0d18ee3c887f10ab911d6352811d0642172c23a8ec92266214442c8857118a20cc48384a921ea2514369850503be40dc76144758b960c84352811d08ea18ec7628771208f214442c8857118a20cc48384a921ea411c369477191de0b0c14a8e7f1cda0b5415f876f8b52450a31dc3210d4a04740f390f5105620c44628857095223bc282850705863adc73f85178c62115223ac5cb06421a9408e83db226643ac31d885110b2215c25384a9219e20cc483856d02b6141487a9351128a1b4c36881df03ca07843b687710ede1c4c385818f0ac620dc65488df1202201c28b8475279d4f4e01f8ecd1d9600fc2dd811d004a004c008840f08423ab476085e309724fa41fe880d08de39bc9f593d3226643ac4288183118a3a8425386b1279a3a4a9f5c3db0d4616bc253845321863ae430c859ca7d3047445888ad10b6430c89984a70d464f4a9f3c2d522854f96043846301714f8e0d6819b04854f862ae856527bf074429953dd871e0c3a9e7c0870c324f3a31dc321119e430c462885b124e23bc36986d10c0618ec2ce53db8bc64f660278400a7af186c1639110a7ab0cb414653d3862e3a4c9e882951cdd4f4618e830d065a3a829e7c46308894f36196830ca1d743ac89952e98e0a4ba29e5c01708a54f2601c827aa78f00c40158e3aa74301049d08152a78b489c89753c38d7246ee28c91baa783007406453bf900e22329dec249254d4eee08680caa7731a5c89c53b7823e1ac425453b58baa1b8a9d9c5d50c4a196249ec89712794ec63ed871d127a225c1e353af88ca0fba028c08900a200329d6c04127594e062d09380a75b081c85b5375a6ea21c29d5c61b0c994ea600b80c8a74f004c9d2c01d018d446e897911b0c994e8e1f69227094d4e8600e810d018d4e7e1e083bb05ed4e7630d83e6a737141c2235399817a150486e53978d72469a087c10f07d94e560ba91cea72722bc4245391a20a44ba9c7c5a90cb14e3634d82f0a717175436d93898b5e194241dc83b03194e1e2ea87930db54e1628c84aca7071c4c5da53818b5e1b729bfc00f003205429bec7950dc54dee04280b8a6f300e413d937790b2228c897537591460fb29b9c61b10994dc625b8c1d09ba1384559536f8f2e1b6a9b6d21503654d9e2de831b26cd4dae2539369a18622b29b3c6a726a14d96358884ca6c7184c3a25361802e031a9afc47d21b54d7625c8c46a6b7178c1fe53598a3244ea9abc0910c3e111a9aac6970cad4d4e10781e715f54d4638886d0a69f11a4897534d8bb247129a5c6b90db54d261e083bb021a0bba9a3c3bd07824a1a9a2c14123e21b429a1c6bb06154d0604280bca67f0824850533d8e222ed299dc5e32673013c1dc44c5898a46a299bc6b1023e129a99ac12902a14cce13d86d12663241c42b532f87820eec903532d8d4e1b42995c11105dd4ca634f82f0a64f174c90a532586a62e32991c69f05ed4c8635c91baa63f0efc1e0931d80be0a1a97cc4e125f14c6e1da8755120149ae3ef825324d54a463619290a6331d543be41ef815e091c0f753178f66135a443c5ff110e10d298ac6270ca14a4e06e9292a627059c0d9531182b61f64987c251261b063441c88f50b054c2e0ed87690a5d4c263f68748a60f1fb497f524da49a0f1a982c1bf26071d541c553018fa614e420152ff84be163297ec2550b051bce379815f06554bee2a381eea5f3056c37584c0a5ef21e4442494d8a92) (ReplayFast.packedGroup 6 0x12e42078dd8a71f167c9c7543d8aea15cca1e8e0507c645749cd84af235e4f446bc8d21002604542d18e2b063642fc6de85c9239d47c618d85710ae60fcc2ae855f1b7a1db40ef85c90da647c444c543d9c4e510ca2283e71be62ae428394492879511671383e71be62ae42b994451c3a141ca258e13097237642079446a8970f9c6f9850728930f9c6f985730842511e60684591b7951163c9942aa8873aec70e54418bae4852a1fc45d225d50f62b8857318961edc3e28e130e8a1374626543b884a10840d9543987960ec2a1bc7bf08e90eb61e583aca81f4e6c690539d858e4e72a02c5750ae615dc228844f003a451e2d784b487cf15d42b983e71c0a15dc8a38457003a12ba8a3c3e71c0a16bc8d743e78ae615dc1f3915519d9245648988a3127d0f9ea028d212236389c2b8857307ce11aca038e1c87cf00c4a0d94051a42446c71382c90b8e50d46af80850c362ae42ba8577281e077c10580bd1c3a206c48a864f07ce1db471586df286e1cec0d18e13196212e48a354378f6e1f146cd874d053a0694658540fa86a503c6af54358ae615dc051863108ad503ea028d212236389c55c94351b7a1084207940f1c2550d61ed861b0592171c49f8f2f114a227c1c3885b122244cc327876d07560f2c6cd831f062638ac6bc9433824e50c635d830ea80b5014a17d11b1c4d5016a179405284e36f2a02c02f023a0f6ca02893ea85f079c70e81df285b15c42b9855e8ac31db42b0542b8ae215cc2ae54298ae215cc2af8e27284a36f4a138df308c6083467654278ae615dc228844f0022168485f542598be116c6f940db81b2036c3fc5423920e1b329b8c7b70ae21f14709874526e1223e4478778a837506c5444ac18ae215cc56054218aea15cc93f541f871e0e9aa0ec467225d506e13a8a6ea833049c0a85417828250568f886d2a82746cc7094ac195822b0c29d8a5aa8231aec371540f89723762a06c31d1a41447e2b9857722aa113c86d8451223633b430b85a91abe005c713916d058e37641eb85c518be447c49f540b8ae215cc10587970ac1501e105855e95732ae411e8575045e2afca038dbd084a10840dc54098a6e302aa03d4071be615d462f8c0aa80f15cc2ba8c410aee2e946145405a2fe04f29b6c4e71593236444e4ab99592125455c51479bb20a4c8f38d40957315c42ba85730aee2ae461a8c5d183210e46f9844f08a2317c2d08011217e36f255ccab9183715d42bb8c2895732ae45648c1b186f15d46054c1b986e306c2128dbd18be37cc22d869b1c4d30de2ba8573084236f462f8df30872310260dc23d045e06cc61b8e1d0a6e306a61bcc371b7a317c6f9845d19da08240654c5f8ae615dc8aa911b19da11a47134c378ae615dc60d92150872168460fc44f1be52b262b8857709322b2460dc5750ae63102564cab9047a15c42ba822f0ae615dc5648c35183210e49b68df2959303c455c823d045e01ec6588ac91a4206cc0148421082e36f46ec804f00e6202c40988a7114a39ec1dc4b49a7a23812564cab918361f742ba85730aee2b248aa8df316922e9621c8c0a9693029c09b85750aee300c29b8e1d04122bc40e081ea95932ae42bb807b1962306c07883490aea33b45648ba504ea2d22564c7dd0aea19843448921124623e444b8c3708064c0429b853b183e2b241d28ae8986f1f7433086891242230401382150496451c23b804f0872021c03980b7102e203a60dc23d0ae215d411785730aee30dc60d8c5f087237cc24c936da2aa113c88d807b19da168471384691b7a10849b6523fa47e0f1aa01c7dd242650069188688a7fb0f2c17c4ac98aea427c5f64ab98aea29c42bb8575157215cc5648aaf28024ff421c8ced1c4e37cc16390db1abd48fe91f8892a7fb15dc2ba8ab90ae62b2488d93fca80315dc2ba8ab90ae62b248aa93fd955e10e46f9521ba7fa486a9ffd39b19b94ff6676829f199a0a541508cc118fe4fee02f803d03464fe6088807ca7df04a425a521ba436338467687b70f8a32f49f78cf50e8a4fce388832117694fbe65e8ced24361edc3e293f30e9a00dc2df83ed114a20d49f753f78cfa194a9f7d3ef0f2a0a5466083cb0762077c0a1813d062e05d466393f5865a0dea9f9ccbd27ea4fcc5da53f5997a00dc2df83ed114a20d46708cbd27de4fc49f9d1850d760c5c66353f18ae215d40a084e3177713845dd521ba43633b29f7c5750ae6045408e811b19ba331c36284b4a73715d42b9939aa7d7046c8e7817523654f4635c91aea73704a425753518e76140a93fc3e322b9486e2df8039053e333414a82a1198231fc1e581af06f60e1419687090e76331c67a83190d4e47ea8c4c7990416158266accd523ce330288dc5730aee3b06312844e9d7715c42b987990ab93ab63f3855b25fd39fe2a48e7e9d5701ec17c4e7f815e091c3e8927f254d39ee2c783ec9cef171488d4e5b8d5e1d541824e598fd61d323a7c7e50e9d395e2de93509cab0e1c1604e53906623340a084e1094d39362f893d49907021c230939a99030b24477488391060e2a332c2c31cfd167618c83211c9d10461c791a282bb00fc022815d1cbe10442078e52882300fc02285cb082239742118e5b0d4a00441ed85e30842395c25c86650b3a212486188af094e1ba600483b88ccb185c30c8e5508a61154237850507fa)))) (q (q (ReplayFast.packedGroup 6 0x15ec22248e388ba00cc04485bf27a2380404383d90aea15cc2bb8c0b181a3004897849d093e10f444d857b8ff2213402483f90af5230e867889b225d11ee42387bf11c616fc23a846127a211ec4618e0891c74f443df84751b61234e01980bd1036229489748479b5a211c6f684671bee230e2b88573181a303c29c87951829211e6f68dad08ce0b2459c483785aa0a3a414cd111a3a4f44a1b8d148f43141c9db457d8ffa181a23dc46b006644bc44d88a5113e433c40d891108f515ee2ee916d1ba91426093830e88f7021c30c84470592021c9cc443f8d36194a21dc5cd27910fee9a092b707dd0f9e2b9857722a9071e45388c5094e12942ca843907f905e62b8857511cd022646980891b7a05e49088d2082f302246de88e307cd023e2b8857301171e5c2ae40898b9a00e446993d11c0a0f9c0ba85710aea11ec281873b1b36022408a811d1a42054401e829d1961022623d83ed113615ec20b8dd911a615d49e88e0507b615cc2bb80891856310406d83f90ff2022c046808f18bd022e2b9857518820f9c0ad85771856094463d85671052230c8ea87a108ee10ec606408988f60fb444d84171bb2234c9e88e050ae215cc044808b0a12144470e8df3223e1db42ae408b87ce15ec12888d30ae215d40ba85030e76366c26d93d11c0a31ec2b3808b0a0e11cc2be842f11e232c40bc880681170f9c12888c5114e234c9e88e0507b631ec2b380db0116129c2ca86a30d620ee46bc81c70d5a015442341c78aea14e429d8c4915ee0e8c5d6830f024e5032045c3db093a10fa044c47b07ce234c2b8857502ea140c39d8d9b011234840bf842f1961022646993d11c0a15dc2ba8c29093a0f9c0ad847b07da226c2bd84171bb2094426d83db18f6159c2b981370112014c02783fb0316213441b8617100e144460f4089826e0f9c2bb85751852056c23d83ed113615ec12888d30ae205d4281873b09b64f4470283db18f6159c3fc81c716ea062c41b88070116022462fcd5f1be52dd614e8d9a9573015c2f484008af7234c2b8857507ce05d4281873b1b364f4470283db0ae615dc6258c43185a127c24e843f1bb2479c20e8d41052e32c221fc5730aee0fe41fb87f9109a01fc21f861708ae37ca23dc3ed11a64f4470283e70ae215d4709857b188612e46ec847b1a42060420d8cb088f71f143db857b0ae215d41f38e1325d6314c3a68577185a234c9e88e0507b6226c2b98c4b1886127c06d84b9114223b40ba814f03be11ec3b68ab91c3a1e4ca148c0e9573141c2a98c5f1be511ee2b888d317620f9c0ba814f0aee15d46ec91e7185a15cc62593d11c0a1f241208c55041638742838df3286a0b945ba866708f6230c44b92e107962fc22bdce1311360f9c3db85710aea1f142b984df09c63104623874d0af6312429c855d1c3915ee1a483e709be15d42b98c410aee30a412888c511a64f4470283db18f6159c5d68ced094e036c3588d79157234840bb813915ee1e5c1d28e1d17da14242bd93bf078d2ae646983e702ea42ac0938ab899db234c9e88e0507ce05d408a811d023e34846bc90ab15730544196803d1a820a4c65848d38ae215d42b98e2b11a62ae46de8c5f0b9250946f98e2708b2117470e8ced0abe15740ef82090eda348401b83211cb638141f1915d235e35e435191f09cb71a94a0a90f49573234c2b98577157233b48aa8df31cb6389c22f943b1c39396e4698ab907e633b255cc3e7284e37cc2318e2728823484471c42519620604a2248d391a636f41f381750aea302c210937091a700e471585c9225e228448388d30d4a238c55c83210da1357ea1a8d5e95730f9c71588d30d4a1724897889b118a238c08e84a702ea2ae249dd1db0e4111c63758721127624cc46a890108e2130a5a4c2c72681238e1f381750ae215d447187092366384c473c4e325d5238e6908e2b11a61a9446485c9225e228448383e702ea1b34471920d1c39238e2838775285e37ca469c8c91c56172489788a1120e226c43788a507ce31ec2ba85670ae638141f1915d1af2503c028c6a7106a17241ea831b1132046c36986d1048a070472d83050606150428a815911c6239c43c888910524bbc028838c9013234c4044ab98e121384a0948c98ae630321f3c3e71be650f430c8ab91b7a116c5a48e1d288e381428388c927ba38ac35284a900160014223910707dd232622d86191192430c45b88a1088e000c1f753dda892348455c8dbd16923874a238e0507ce37cc283943d08b6186401c83ef1136433c4628447276e02446bc8d5f0d76049c9ee5449957236f45a48e1d288e38141f38df30a0e50f422d8619283600dc08e83ef1136229486788c5106a111c9db84a9027a05040488d790d46077c6af838f074e0c2c1b9831d1b35511ea1e83e71be62ae46de845b0aea15cc1f1915d1af24e6c690803702360fbc4528835062e0502a21c06122d92d262b985710abe157429a943d157236f41f38df308b60e94607921917c52ae61f38df3287a15c42b98b490a6a50ec67684630aba157c607820b074a2ae45f184db239550ee2b88573041a157a5a4d43b1c0a2d24715943d0c6a0f9c6f987bf0f6e15cc70e879b0a0e1dd46274ab9a8763814a0d8ab9047a08bc70981b3097210546ec543ba736506c11e822f28752d265a49443288b108470954439572) (ReplayFast.packedGroup 6 0x186c688943519f5244e48983f9197a022463691c51a1131b66368d6387ce3442636c03907b617046268c6d0ace116c897889b113e4334867884d12221ab435486b11ac6377467d8091058a46344868445088e19340e4838b0cce1a0497a4ddd812e413a6b1c03b0542321a676c10d093132c62ba85730d4a1a9c68a927f19fd307e104942c8ee7049c3b94b7584aa466a59ec5bb26e52b2e186839c922b0d84958818c92274f4468a449d88d2127246ac6370c0d1276838876d285510f61ea891527390fe621e80891596307c1fc8d250e1612749cd8e088e1715d42bb85e50bc61c2a24ec8d5286a2dd42e085730aee127430b844e91ab0214a1a8b75006215cc2bb881505420a7c14a8cb51b3e351401e81a323ae03c405a81df08a2127e00e814a893b0f6c866884d22221ac435283871afa50cc71743f9983e10f4a1a8acb16ea022446a849d0aee15d46268d15052a33e48f38d0d0c36021401885c10542321c1fc8469084a342224ed40508790fe61ed85750ae615dc59e8b371676127c1fc849d2371235660f861b087a50d45658b75006202242e085710ae615dc228844f0022005c00e85a90b4232c4150829f052a244c90a88d50c9a19f424c912f01e2229440d937a996311a490a82a1053e0a5446a4913810a243c48990cd10320abc9a082cb03be450c0a58c89034634ba63dc3cb05ed307e21e943519f650d4044829f1a9a0a8414a8c8b27f634aa60ec05f27f12dd616482c31ac52b2e88d843c8afb15f444e483f848e20fa481c03d236a054246acc971b0e4fec69948c98416068c0a7456183be15823b9c20b02a51c3e01e93f88e1737748f38d4488f70c7c5da443d88f610f430ec5710ae6501a285c1a300f913062b88573231112fe31382c088f710f4688847b1a1200cc04485bf08ba44bc44f8911114a206c04385710ae615dc2af855d1d76077c3b68d25016e18645ba864888f7023c23d84631d76349223dc23d045e109421081b31a3202243db85710aea1f1469487450e22307223ac7970dc510f60538089045e08dc23d84751a3a34441078acb0ee634a468e8d09014e08bc11b820f09b610f468e8461119110f662685bd0066507445089071136229c1ec8c6d0aea159c2b985070a1634541f1915d19fe1a9c60f870b0e1e213430e843d1206235463d84bf098201542004c7b8ae215d42bb8c350a762bc2626c5750aee17942f18cf923ce343260fc6a718f51dce6948d1d01121edc2b887c50ee515ee2bd8c4c959734a404487b70ae21f1421087739a321d143888c1f0af7314c29d8afe88eb11ec2bd8773159611d421084610f6e1f143a28c1288eb15ec23d877315964e6c21085710aea15cc23a8cb11c3111d604487bf0e2211d46ff4acb811237ec6768acb0e261c446c68de91b37069c8d94ced8f6e1f14210874495972b2c2108de895974e6c6f28575081e4d746e447738af611ec0448acb273633b41ea85bf0066119c3b98d9b1bca37ec352912f113621346ecc5750aee17942f18d3723ce37226cdc0890b7e37641508d9a9bb3119c01988c31905366e9cd8d9a8ee72b2c044939b0ee60a846cdc42f19451dce04487731b3637461508c9e9043208423b4d9b885e2b2a558c49f07f21fe23b9c47b159602243b982a1085e32e23b9c5990af62b2c6768467006602242df912f1136231428384a909460454867808708861e8430f88a111da241c452881b0c2e136c2178ab11b360a846478c8b0ee60e3c00882c09b3715cc6cd4ab18e262ac40d382a119252ac638984db0ae215cc610931115611dce36687730296077c05b854d1b7b035c12a90b101f1366e2808c4c99db10bc6764d798aea15dc2f285e31abf34cc8f38da899db02241508c9698f70c643684acb8af611ec04487b70f8a1d145658dad1b8a36d43888c1f0a0e4e6c6d84c1f8ae63132565c7c508f61edc3a2857b01122b2c60f87130e22364c14a85750aee34ec8f38d5e983f00cc2df941d113a1ff463d8c1e98b715d42bb8d3b23ce3742565c089159617942f18c5e9597022470c80330b7e507444d90cf1bf6316c44e87fd114e0f543e287b70e8a307c38c8da519da0fd44268acb1a92357e9fd84349a4304448eb4acb87ea15c42b9880d15721374270843d1596068c21a4ced8112317c6f0841b053632e2658ce0b0a0e312c26e8c4098f700cc2df85710ae616542f285e318be50746268c53114214e4a114c5f8aea15dc6a491e71bc1307e60f8dfb273615cc70585071899316e2ba85730b321a8c64193ef1c15307e01985bf0ae215cca0e88a1120e307c6268c530a7214ec3668c5b15fe1a8c35386a5074614246b94c1f8b7e15d42b983e322ba04a425a86a30b5e168c36686d10eda1dd418c8d7d27ee181a2bdc47b0af52dd6078867d0931238e65684151ba915ee2bd8033004e36e4423c425195915ee711939b1c021a9404485bd1bda021c42394411b7211742ba85730aee302c6068c01225e127c21e857b1135211e04383d91c4602247108463108e4e6c70085bd0aea15cc210842f1b7232b41f58c0b181a2dd444d48479c4602243db87c50e8a383c3888c12905315d42bb85e50bc634f48f38dd488f702244149211108e11ec4718db896eb127c3fc8b751baa12e40278e0f085e32b25bac5750aee479c69e841b009a32b22bdd0cf07b2)) (q (ReplayFast.packedGroup 6 0x34dc0bd85750ae6296466081071a7a116487f88a1120e335469c84b90a0e310266ac5750ae617fc1f1915d27364f446968cd5109129661f98d330b7e05ec2ff849d1a6e15d42b983f9005e50fc22e88a1120e296469c83e322ba4f446968cd5a6ce352252cc4b91815041e1f98d330b7e05ec1fa85ff09b610d403085710ae615dc08384990abe19f40ef8209109200dc1f688a5113a20d43fe860719aa05e49e8813d023a34e21f9cd2b19820fcca1d8d3c87e734ac6608043093a34dc1f98d4508be136c3db87c50bfe42fc2ec8a589a57136c11e822f046e17fc05383f9026e34ac69e820f084a079c64481b30302296a695cd2b1d763512695c49d1a6e118c04784db0f6e1f142ff8a598e8a3354609449d8bfe296488d8d450b76509ca1a8d2b2236351430d83e719820b1c1fc802f093a34ca52cc5ff07ce33041fc8d3d286a34ac52c8d330b7e00dc1f683e7114a330440d846703ce0b0c9a04a59826e34f426d823d0ae208bc11b857307ce330410781e7084a32240d9818114be296429b8a6099f723bc8b8890c99ab35243888d3a98e70cb41c042b38f6e1f142ff8321063a0c5c1598dc51a9236946c0832d08521d141c0c3cb06f90ace18b831d056610a46998d871ade0cb439d81af07010ace18b831d02f615cc2bb8c73084a34cc6c38d6f00be0cb49ea94210d760c3418582870b5236c4009801d070e0e3c165845719aa35446d681750122187c1e582b306fa219438488dd2339335602f832d00fa0a1c173837a98e710946da4c5b8f6e15c42ba87c5237a3792414c3cb27e9165e2ba85771abd1076196837c82f705ec41441e3848e079c0f1929c82f715cc2bb817b0b5216ac20d8d3500be1704212842f1b52316c01c81110b2e31cc1f6889b114a2274866883510b61ff414f8d2f0796335413d8317083a0cb41858287061a0e3c165801d1aaa115c4868dc899ab1704030827505f24fc467d45978836165a64dc42f036931ce2ba8573022a047425a8dcc98df1e543294809840e49b2301c32d0dc9165e2ff83f919aa212469a829f18da34ba0bdc17b083a165c72d417ba88634d402f823d0f8a0bec0bd83430519130e437884d060a185c72a417ba88634d48d8926302f600d418b85c1059634d42618cd505aa3554161808504f62144866886f055e166463944c3862e170408d8d3500be00ec21281071b524e5403e417b9a6a17fc1fc884918da3352030c5ff0bba17942f182a11936510c03083f9109233540bd841d098634bc0d185e1840e053a0bdc5dd0bca178c1508c9b288601842cb817b1a5d165ea2190b880c317942f182a1193601842ee8d35062e0c7420e8e2b1a5d130e1898060883b15d42bb8e2682f701842f185e50bfe0fe44248cd5062643bc6b840d98ae215d49a840618bc603646bc85e500c2108462d40d99b1600dc2f185e500c2316c8278c6f0bc2163c2ca85970bba15d42b385770c06317c39d83ed1136229446288352222479c8b6841d0092326c8738d2d2842373408e84a9094e473c0a187f90382056c261817b1c0a036440451119b1600dc2c7904f0bc617940308c5b0c06317c39d83ed113621bc2ca85dd1a6a31cc8738d710d760c3400c828ca1cf4fac62d4c73864a0cb46b8811b0605180e6c580370b1e16543014c6f8aea15dc63991e718dd362e2f185e500c2316c827858f0b2a17fc4248d630072317c301c60323f501862f185e500c2317c26d8d8aa17334d4715c05f27a901862f185e500c24f446e640618ae215d40308dd997621c2e26f8bac80c3018438585e50bc620a61508c9a8e17413c2f185e50b2a17742ff84151a6a46c402f93d5064a35c408f830310e220cc32492111091192601a814080c335e482785e30bca163c2ca85930ae215cc2ff8e2b105242e41fc806119aa1c2c01c8bb1175e376423286010a72227c4888648a173163c2ca8571217138ae2b88e2b2173047401b91cf07da226c46284a709be2ec2715c5710ae60fe44248e2b19a9413e2f285e31cb70a7c6974e2b8412157a713cd7123ce34b26e6c5750aee34e48f38dcc9c0b15dc5d14c9b8aea15dc64d91e7191137662c785730aee44bc22d91551bb137963a385029b171b242f185e50f6e1f142ff8de49a5f15d42bb8d8b23ce34ba6f2c745267a316a030ce0510920fe404485dd0bca178c66a8de51a6a45b40308e129c3b010410390e69bcb37943df8237073a081c85c4cd58aea15dc66a4e059092381419686e50b5646c4424812721ae0fe404482a118fd381642483f9011243bc7024e13852a0a846444e05852a33026fdc04102a137ce34d82f29bcb189c2c04d9b8baa4df2658c9131961358e39d8d9a8dd3229c3744d25820a01f2688c813116132f642483f9197a244c9088cd0997b0fe4489921a977732f45dd8a8c997b13742718a8a9963486c6684c6d834604148eb484987f232f442489131a493136196830a922715c42bb869b19d921261fc8cbd1ac631b44898d291962022462685c107b22124451884f0ffa0fe465e810d1a22342401c845b225d344604485c1189a15c42bb84211a3212643888cfb8cfa181a489cc6d011217041fc8cbd1226167c2d085d91a1200e46f08d1108b644bc44d90cd1bca33ec2c0829519f13796162890d05420b2c14a8c8724c633e26f0c5730aee026422b4c6d8c32) (q (ReplayFast.packedGroup 6 0xfaa572c085218d2b062e483ec9563146422a4aafa1aa054a52ec705258d293e2f585ed0f99290e2f893e684071bb4194410b803a004c0858203018d28b60e8852e945708c4114820e944b019412149f193e20c6418b8f7a93e33d6c190901293df27bc81183211ebd27be18c83171f15277e948830e81c715dc071824293b7093c0c6497d84de0f7c2fd914492f725ec4be85b68567137415948df93b6137c4ef48d195c62e3409c8aa286470bf4191484784961f8495343b38fc20eca3d4c6430fa21a1a23cc0d70cc211e238bc26b0fea1632386c0a10a42115236ec09705811ab63f187448a271984a014511a15e06c2159c7d925c5078e353830282f31f6412888d125f103660bd83d7045e08dc2b985770bfe03649e881e302f233846ff83f9005e04dc047820f1c1e079c28882b31bd250d4228911b1ab201fc70b82c708d602f45758ae515622052159c50708c22baa0bcd3d1056605e40478e0082f30acc0bd81e302f2036403085ff097208f42ba822f046e023c9088849041e1ab42898425036632b40c08a5c8d5b212411e8575045e10940d98cad03022aba289cce5005e02bc423804f03020ee46888072856705ec0f181790ae215d411782370ae614d415984b92422083c2888513183214fc62e45138aea15cc51245118ae215d42b98ae9160614dc58242b38a6a078c0bc93d101b208bc11b85ff19ba0fe409b820f084a04dc11e822f0366328c0c08ac083c74d340bcc0d902f60f5c03085730aee17fc15985bf02f20fe44248cbd2736078c2888ce11c2e37fc6ba80390d62144c426889b225e116c8aa8de88a27185c30c8de11bd114460f185ff02f221249cd83f9056616fc0bd8511198e3374358811f097200e49d1451183c617fc0bc8849273603640bd8cbd056616fc08383d707ea018421a83e700720fb444d8c6d053e363c6c68d691b3e18649b244e989724cda0f5c7bf046e38741ce41e38bfe05e442480d902f60fe408383f521560cb421a81eb1a6a078a0f5c29f1999078e0bd80d9056617fc0bc83f9197a212408390ab065a4e6c0f185bf00c215d41f3829f1b1e367c6c680390972186422d83ed1136228445390cf11b60ee48ce84e7000e1c5c22385070a22365c0f5820915ed078e14f8d9282f3078c0bc82b30b7e036427485151ae913a60bc81070d5a017c15980d90b7e00dc1f6889b219a15cc2bb94210d7637fc08e91cf063a364c19693d5050e0c3418585a9059600741c7845704ea35644868de883c705e408386ad00be01bc15980d902f616fc01b83ed1142236c45288351136229c09b811109d212e40f184ed0e121c642898c7327a235cc28ac11b062e473a289c23d045e06d46c7807d00261b720f1c107056600dc0bd85bf07da229441a81790972144c25d84dd03c5144e0a2813d022a046c36e8d730d760c3418e832d1b1d078e15980d902f616fc01b83ed113a1ff403086070fba05e4356889b114e04dc2b9824b03c6086c02988fb08e6035c289853b1485144e201870d11e2237c28941e3849601bc09b856703c6100c47888f711be208c07c870d038214543d488068e1b08f4117857313e2293c0da837906920ecc51641e38a76159c2b993d1148631d40f144e9826e05ec03085750ae60ee427484e70012015402987170e1a1c6409e824b13de28962a2853b182d27be11e8575045e0ecc20188f511ee21e4411832b01f227bc5128a2b10bf0dcc0da46dd8aea15cc35c84b482f3041c35685750ae605d40bc86b9096a004c60e4179856603642df803707da22743fe81790dba05d403086070e120dc48648d928dbb19f436e86ac82f31ab415985bf006e0fb444e87fd00c205e427086070cfa1b762b88577022212620bcc6dd056605ec2df803707da22743fe817d1136229c03083fd0772014c2df80610ae215d42b981791882310c30387dd0cc2100c47888bb174a11da36ec6ad056616fc01b83ed1142236c2ba857302f21b74272940918811b7629a8175026e041c0bd8571045e08dc26f84b91a5a4d4c66e46ad81b205ec1fa885e856703640bd83f50bfe10d415993d11b610ace35680d91b6a05ec2ba84b905662eb2356c0d90bfe0fe44248cd102f6041c1fa85ff086a34b40d1829f1b0d1aa635d86dc81b30364210829f1b0e0a8439d8d2f192d10fe8bf814281b30a7c69b85bf020e17fc06c873b1ac6212408e8c73087e0e140ba81af239e0a8418b8c8e887f0f2c06cc5ff01b233341fc802f02f616fc1f6889f1222229442d881b1136433469b811d18e2041c1eb80610ace0a84649805f087e367c899846905920c5c6b48d511a9a2cf430d80851e5e4dec9a086a90d5a193415787f9037e0794340867f01aa01548c84d5185aa0e3c93185a9057910fe2ea8795087e16a43128627228636346a682cb1a8b0b0c4864d3b8baa34e63138c6e9a6f4f4414f8d8f0e764f441508ca31a5f06bc86440d9853e036408393d10542363c6978ca29a6b05d46964d338baa46143ca93889a5b00ec6964d2b8fb2491a06cc5ff1a56358c42480370b7e0fb44528835020e0a846978d631092047439d80d902ea192418b8c73191d34be01d81af1a5b017c6924d2b853e0a842178c9299ab0b5415d4cc18412053a083c1071a7610bc7094a5986b22df224ed32516f90fce00083ec820f0fcc69985bf093a) (ReplayFast.packedGroup 6 0x39a673482a105263ee22fac5f505112b1e56393a4988b311456251ef8c3e47bc48652338fba48cc343543d87064ba428154378c32186c7e74fe59fca38d2a17cb2f06a62c829f5ce47053238ca736d3eb053a0a4473653eb9d3e0a4c7d552519e2a0b0c7ec4fe585923f9271ac2c91c693f9614993ea9e7b3f941618f3ca47348e47dd82931d9148e615082951cd90b4613f82d0958f48e45635131a2624942a15d1310789491e9239324a26348e489854298fba48cc34151e9a3d24fa2734ce69052a3b0aa12c2931dd1508e14e82931f5950762eb9324a373015c8dc540d9c660a5472351dfa15e477a951c43b0b9a00e4951527d823a473a7d4d27d182d20160158073100a09ea735cfa9281a0a7c1488e6aa81b503474e4fa9853a0a841498fa8a82b17042e385cd20e9504e2fa9142a81f17d416e9142a81b0a5473154099f560b147c754058d4e1b4aa01ce7d052a39829fbc6a50da51c7e302871ea7eb3a641498fa4a7e30a841498f909c6b0b1471a53eb858a3b827f5c2c31fd519963328e489de70b1477953e7a15e06e29eec03722e927d636289f4a52f186c1638085252e02e29e4c2c51ce54f1e1628fcaa6a30dbc55952f98fba500245fc8bf2525241629d8c0c86bb0d7448252bb8c8a44c291dcb4309c629aa3edc24f06de4e9238fc7db0e3e0f1a91bd083095d44c63ef86868dd748c434242d186561bac16850678fba48da551cbf525f22a8a6f0c2570fc2160c898924a958f1f7c34148e7988e137c56343df91ce4d4456143dd87be0f7421a48fda5ae23f41c642b38fb213746f082b2814b08c411c80a5215d2226314847f089d21de43b82028f5f0ed4376835105fa1ebc43f888920c7080c790c219071524f612a893c92833c84831894108d6119c833493d815e151491d471f927a1c7a441d13525d121de44188769463190498c486b8aae496a375c86b10f513ce27981b4817f1f6437584dd017d285627b92ba93eb04cc25943698aaa1e6a1b0ca1506c228c41b489ea86c30d841b189f4942b2ed450a836f13cd475e02b91d6a5c715bc97153bfa0b63c4c2349030a74b1f7c1e353a3825205329cec6e10f353dde22e8f76a7331aec1864bfb8fb21f6c5fd539581be01b2134c2690b19491e2cf93948f3f491c56343e387c61e7a241c4830be610d29cac5a10cf54e263758b7ea6fb18a42295379812a024c1215373801e00440775371801e054a9b2c12f07220c229b0c62b057d4d7604f8242a6a713dc962535189ba2afa066c00f002e033297cc4e317e12e6e2a18539173543ce31582bc95c304e457048e18c8619145d047578b5616bc33d41c98ade07243ab88e0920b0564376871c8ff71fec97c47cb8f961ef43e487c30cd243cc138827312094cf61a1834102da450a482c905068d25c64b88b56920b08c41ce457f8c42194a0f6c26f04e60d020c6c2450afe23d44798839229a07b40c648e191c224122f5c5eb0c294c963108654a63f414c81684691e1d4c461a58e269d770564128834f1d754c36020814c87c70f8c1ef84d0a3e309cc1f186c50b6d25c68f88a6e92df25bc4b885b6a5f705941bb91a4a5eb4784537479f8cb6135a391c6b90dc11c7e391879f0e3d4bbe0e8820ea5d703bc12152e388722082298c4d70a621342970c09b057d4b568d385329cb70dbc72d52c78fa6482a95bc5850e8920ee2ac925a8e3b20ec38e52a7803a0064077528f82e20d1a57ecafd02722eca8f0cad302722c52201d1e1080549e61ba8746a4bb0e84187524782722bfa071c25b01c514c60b584b28a5714c429581d5234d486e3ee8582988b137c62251fba1aa05ca8f8c4e316b5476e8528f151e0e116c78545a59d923ad42318e468a23169c2d28510a3af17a420251d588b60fba8e6c1db03a612ca8dfc1710689425684a8b60a33742247a3845d20e943ae09790eaa1b31d0c86c48438382210c96a459d8b3a397c18b8e92a32343bc29841ed843207b28c4c3211a5d20f63e9883ca30b0004897517180ce0a32846c0952119444660886431829315e8888c56a2db076c1ce515d80d6450a8a4c73b0709413e033904ea23f395497f80caa2232b142718c50a1df076c0e883aea1d70e441874d2b89c634aa873c7cf0d961c7286cc73b0bb542e6007936094e329d426e8a70a12b138c2708b5e96c329e45b384df16c142360fb80c4a0e3116c1f5493b808224ea827c3330519404e23184769c4f095c71346f3912221e43794f7b9136229c1dc4f5b872a0b0272dc24f1cb52c7658e864116253aee09c930c9cb7138c7134e55841a032a715d0d50295389e3f0928f213d387600e84529c0b1c4c84a4de5962a2d743658b5a9277081c9d2814a817f24ec2c140bb817e000c05d4de1a3b6160a6e6c0970191372683c908d08ba3d2a6d4c12b0619362e01d80c89af311fc8a04d7182b6482a6b1c11b03c5357e00b82be91670f544594d59806243aa6aac2472399354616391be9a8318a486c4d378b8a41c269ac24b25f5254e98f895292a30f044a84d2f8b9a4de2688c10525b505e626e817898df17546374cbd806650fa63ac5bf24051d3e1de874e98e300cca0e41c9839249e260bc5cd21fd2b961638ae4974b00e49e342498492497259ec265229124fe1ea893e926f0f5449b4b03820e3502575c3a90762073c1ce4ae98b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x24c43b68d3d04320e2614a8088809b189c1908035038650d46f683d9038a15d42bb804d124e0e2469e91e712623b2c6ea8305002e21c452188030112013c72b8cad0852383a1c4c2950647108c044404da86a37b41ec886f0ff20c144988d3d00ae01344714305870e0e3c1828d7683c7388c1938321038650d46f683d9038a172c04b81e3064635dc1c5886f09860c141c4838719aa34f21c5c3ad0716160469e43ad864220ac0e185a9071634f416a9263195a251c1508e0f084e02221c5c295052602242158cac8647025c1908035286a37b41ec81c50b9650841c78e0105820aec30b82d51a7a0e24426882b21ea077c1498322871301842f48089082637520f1c097014e388c1938321006a070ca1a8ded07b207142e58c790ae2159c2bb8db903c635dca10838f1c0212fc16082bb1c42185c22d83ef05aa226c45288a11a7a23144268835120e179425384a921ea192436986d102b613842878d2b05221f3c2388c2c83c70c9c7118321006a070ca1a8ded038a1efc3db83891c421e6c22d83ef11362294437883503c60c1444c864906b20e1c0ef83ad1b2d0e2619080350b9612fc1c3937506090c9e1c48089064e173c31386970ca90c9e68e8e2105920c9a1c4cd1d0bfe0fe4193cce5012e081c086926c86473444656421d99ca244c71042198b9e1a5c32941c3823a046c0e1421181120a7c15082951b2e32b40a281071c460714101832126661c449518e0f085236e2101cd1d07f231b467241c58d4e1a940e1cd772842380202cc35105fa1bb43aa87cf0d96223443a821110e624cc4a1891f0646439c38d877b0ef200d426d85bb0a6a0c9c4429305224e0e2c1c4821b043208740e181c50c360b1410187af10f621fc33f85df05420a54333813d105620bc416891111b219342a184e7134a21343fc86b309720162333c4db09c613844d28667115a22a48619063109d26964d287171385199e33388cf1096418e25286b28ccf219c00682af00b2199c1fe49c38922270a193c6cb0eaa1f3c17e835110ea1bb4499871b10f20a54193421186a20bf4108487590ea220483154d78df21342a6ac3c10cee1f32a69ce370632392a0eac1d903a952a601d94a8a9a3027422954cf82ce533612c81b2a9971fac3f286daa99304e45d846518baa1942a63c6f909ea458aa5cc3e10baa52e20eac1d50045514ea2987cca4e7076c93947618ec21d942db54c5a6d20ffaa57c5c9295d530e384919ea9830054010814c893f004424f54bf8c8236faa5ec56f0ad230b2a5dc2d51ca5000e2b7856b0005528ea5194aca97318942db48c38066230ca4d54b78ade15ac048861f089152d62b7856b0ada15a462e8407187152ce2d48654a923527ca48854aa9631fac37c8744888752c41f640039156229c45b889b0886000c89754b195921392a4dc56f0ad6526a2a5c56b0ad2152aa57c3ed244e52b62b5856d29571a9425154a98132008a2a5c7750a95529e45383fea94b15b42b4818109ce5254a51c8c511ad528646d88aca93f15bc2b5861908814d6e2b7856d26b5527646d84e6a937021c2215499806e0fa49139494a92f079c2a654958ad615b408e84a4a927110ca48d0cf11d1523e02783fe811b433404682b103861fe228ec51d096612bc37e92c480eb01d48d2548d8c32111aa45c4f928d552263f691c090db03744365487877e1bec3e645178146145a304c60d0c1216da9e0c0132781428e00a801f01910a3e851828ea90b0c8418c8f589e030c6478054838e02135a96cc39725b12106948830a83df06fc1c6884103dd4cce2e593328d831b0435e87cca90317c4146547f8d6e1ad43e6547d8e72460a916c75f0739364e06e922c9b23364c6c88242a8f71bdc37a85b6a8f3155c8e0524d84a64932a3bc37724cd51d63098e58a8e3094c038924da49a03e2298c60b28e110263ae87590f7613d435686d90a6210248a252fd8fba4bf2a39c44d090d51c63089144a8df1f8c3cd546d8dae1ab2a35c6f909ad0fee23483faa8d317dc3e6539d8b4216bc9ce5467a31e083aa32c149028e0f048f28243039a4a029cec75b2739518e13782e4a8c3468c172545f84a644c2945d28b068d21a61298bcc8d0f198c343886905a521b6333929310da0b4aa2ec1650361516e4518c16a8b31ae425654578cc244c2a2ac71705f13c862cf85a90ca51c7e1b6871e9087091c056884290ef18b422742138c46194a108c213042221da446c891111a21e44408f210651514e3068609228921b6460886c828b0364044413f828a001409f54518b9e16a431191690c2911de10d8476a89f11fc86d541d80520fb28dfc5bf19794576346941c97f71f5c5fd5095805a2b0241dc75d10753ede38291be9ca717ec8ae4d798c5235e2410c56f1041120e08e8e5287bb0f742414b61a2324142538c29f05223eda4eccb61212a29c24bdc9d912f62f9a4ecc36d06e22a7a4c0c2951f5925fe7d3829520ad25ee1b58ab491cf0f7c4738c5291bf25ec46f898092f725ec4bf84e113b125ee27184dd12f551365378b5709be2d4aa25cb2304fe2c22777c2c9058a3bbaa24c629089d3fae7f58f46a88f101c52e4c45988a3142a22c05f2825510e2a588eb91d6227a8fcc53f0a8a312a05bc1e70286002c05b4f3d8b9200dc8fc86d49de73bcc79e4acd86da2b32a1fcfe52471) (ReplayFast.packedGroup 6 0x451c558444d889a0a1a485c0a908d2044c14b8ff107a20be21f0c29307c11af614d900a87c302a423484632006044c23590090b12192c24c847d2002013c2378f9707c20a1c1468e4f0bba2194457840087c302a423484632006044c23590090b12192c24c847d20023e5c027822912160f84226c22922860bdc2fc83d106850f8613780a908d2118c801847d2002013c1eb847f08de009c1f0932f1ade0b547278fc310ca0214457880327b60ffc08a900b004610b422690070972401425a85a30d821af48ec873f0685242e054846908c6400c089846b2012162424c847d200211bc25b910b07fe0f4445882f710ce393a325c06f08d202a49978d6f08d6402423190030d3e1a4c24586a1201606b4800841705363e5c8f389570e0a43c43e6851910ed06b605484690d3e402c14d8469015211ac804869f201616ec23190030916436c7e185e30c3601bc1fa8435058e19f42c48e571216243c303864b05461c243b68ff10aba06b41e885192879395e86688a71c424f6a250c8af0bc60f5c2dd846b08d202a480484632006009c02793db267611bc43690db08a23f0c28c80851aa2401425088029c43118c23480a9200611bc43690db1c41393e054846905960b54710cae51f85383e23184690152400c00b80a322863f0c700c2cb15c937b6316851f08a93566306947a857f028c31882be928b1b0425948d5a93a22b2409c09d090211422e9c51f10ed12a629081f50abd02a62318423084a02a480a82a11d1102a62128423095202a47af82a11c9d02a6212842308d602a44a28e8e8153484421084231ab20fd490a859f0b7216842d191bb0ba602a4409901b204600c402784b90d4a0a4c14e8f991ff6413c26988d51016082c9068af702ea383a46ac8a7118a0ffc251846f0a0a113a2e9c421084a108c6ac8ded11aa174c74648d58b86213e1508e928b8712e42f183d70e221a942e18009077222b445388a9120e242c42788d50d9937b61508e8a9ab33564212840f05423a1a6acc423081e40422e1c6a50bc6170c25c8711094e231c46287fd124e40da409c4251d2102a62119018801b060408e83db005e013c25c8d590b2a0ee445888351026003409e80a900e535660c0811d005e013c25c84a71c42233a429c80510b202bc419813e8ba710846f644a98952004c85f85d310a610846ac8ded8542406a6acc4a90026214c85f85d30bb204540c08137054227bc6ac44a9884238046f684a910a604dc21182a1203640640c0811d1ab227bc3cb8e238bb21b8a710c835102604f4707c0af00e538066f684a910a6118c6dc8e009bdb214c2358dec9c03108c15090149bdb108c4a2c2a1203d12a642984a90542108c210901a8953168c85f80110b5e1a8c429846308d62514211840f203e40548088ab108a61154027901908de141408e84b9298a12a24a2c2a110a704dc231846b084a3a3c7448423081e10847488e871d1a178c42985d9217a00440098dd51d16047425c89450d4616bc2538453118e11bc45483fc928b11ac23a8e8e90a7171c2ce8e9322661c4442b8853120e1ff44a286d49bab1ae46dcc5190965365e2e885d3201d35de37d94769107220c8854d5f8fc61a3ca294d5b8b4216bc3714d3da6ee44ca69ac5af09651bc62ba92948ddf02cc9de438d9102151c3aa81bf071a4c6c98c91011a6a1bbc3788d509a571a9408e93449a3b17c43b7c2db22851606267840c842b43540a88153032a481207dc2d50ede160207ac0f5042a03ea116c22d047606ca688c0d724d53396790919e94631f445184cd58b3e16ac3714cad85120a1c2d48d5e90ff21fc4914c798dd6484a635c27515112db634d865696d71f749044a438576026c9ae49c3a2a203e24d2c37512671bec3a6418986ca01c4126813903123552471c6630fba500497e48cb86ca0dc45da42a58c0a0a92446c24f256122163e19445068921d6312845490e7232c54f4871a3f6090a417c5b30b4e1962416c7bb09b11ebea42900f062e3de23bcc5cd0b8240c238dd11116711b4e322864718b11ace5b68b6b0c8e31aa333c5a90b4218522efc5ad0b4e18522b3c27128c5143e87890ac88e329747298fb688531bec1a144138df6499a1f7ceef1fba0b0c792438b849e094c4f943278c36193a10ecae7182a151c60742118132448a101c0850ff1013610e804d011208441508295053e00d46568d3d0406365a10ec3ef043a01342e68327195a0e2c33e841308520fac44f8293122234f434b8e21275619346ad86170b0110a62b9857722aa37b434a845b1c41104e01c804d04210e2e10e85710aee33b2193c039009a0c9a10ec04d19ca00c410e8cad064f10c4108421d99ca0874711838b1bda00c40268211064e0fbe2118db8864f50d46ad80850b9600c40268327075a11a488d8e20875b4ae41f543278aee00c402682110ae20c9a1c5c21d1c46172c6728031009a15c42bb80870422108c6dc845d07d6229440d80b9064f03c4191c69f0931087610e8ce4860b0a84191421d806201341088293053a0c12026c21d195a0134149829d028a0c1669e8d970be21a7c89e421d809a10c40f1c3890289071608882f28387025c891404d809a356c16282c30439013671181c50b9650d46f6832703860c840f18ce50592021c7108627009a36e465e889b114221bc48383050da6)) (q (ReplayFast.packedGroup 6 0x43bc1cc917a9b2f1e149c74d6ba1f6083a57cc5370a8a2be26a8c5470496488269ac0a108ad347631086230f9931ee9bc92ea95731ae437149a59f0a0c647ae491b8fc61d32485d23b167d233e09990f0919b1ae425948bd8136027431948af8f861ed43a648618dae1b642db48219c0a424a40bc7ef1349203e12c94650369202e1e080e50142090a401c5f70df210323fcc93f00664ae22f2c5e51f4d1dde0b8840c8d7b05dc08b8648887f10fc897464ba26a442a31dc1670df213e426a460789be160a287c6450a8a48ca25ad115182d12be081861520a112861ad8b78889b1ddc48d868287c305948b842cfa40204fa0d6c705251d033e131945c81530bf496592f7258501ae23480a908c6400c067900b059e3a14217841b200e40042f183e1200a12e40d6806b07720ff4004846f089e141422688cf094911360548469059e3a1420d9001019e402c2f1842f200e0f8480284b900d60ff425088671c4101ae054846909423e5c226806b265e35bc2319003095e02741218011059e3a1402e88b110ce0444727807d02ca0a1a257c0a908d2033c80584af052a3e5a257c0a908d20b3c742841b2002033c80585e3085e401c1f090050972118c80181ad08a611bc1fe88b110ce4cbc6b7848d091611ac8048ded1c9e0bdc93183cf235906b60548469059e3a142179007019e402c20d900107c2401425c85e308c6400c2d486311f8606b428284a11f2e498c1658ae510ca22bc46683b900121292250c4690152033c25041ad88c611a405490030b524cbc03582cf1d0a35bc226805d1026090c0d68451002212d42578f96896b46c40b293f8895f11a4054932f00d60b3c7428d6f089a0174067900b05323fc4088819700f906b6054846908c6400c3188fc30b520b3c742841b200210bc80383e1200a12e4067900b0bc606b2226c0a908d20b3c742842f200e033c805841b20020f8480284b90bc611ac804846320061484050870d0a2e11442d48fc3035b11bc245848d07fa22c44338ae50596498c7cb829903590f8623480a900d64cbc6b7846b2012118c80185191026420c1f08d350e190f86054846908c6400c23590091ade4cbc03585191026420c1678e85048601741f08455089e0044246807d02ce12ba1f0c46901524cbc03582cf1d0a35bc231900308d6402428c88130486420c4448517083610bc2d485af0c5a12d452e84cd23621f3417281110d420f3c17b42cf88d202a406782a120150b3616a82be84db143c8f341218c764cea067c469015211ac8048463200610c421684191d0a401c800804f019e18c405190db0a2e2ac42378505200a12e41ff88ad218652ac054846908623a14231900308d6402406780a321b6122c6f6944f089a0a4c7cb40cf815211a42188e8508d6402423190031f861a7c06780f102423e5c13685191112204c17282f707960a5c7f8426d815211a420c90011f8604847cb85e9019e03c434f84311d0a013c2169007200a12e41dc88b110ce2b9414b82cb035b31ec7f8412188d202a434f8085083240041eb84311d0a013c013842d200e01ac9978d6f08d6402423190030242219445788cd100604540d682dd04da141428c851f200a113425c94aa84db17c434f8419200210c4742804f085a401c136895722e2005c228845508de16bc33383ff28d612e425a900484db35bc997869f035a0b7416d84311d0a09b4871829d1fe109b612180a10e1a37b43339169085106b62f890d12286005c03380631bda090c290870d1112199ca43873f0851048606780f10d3e393c17940cf8c36021416380a908d2106480083d708623a140278027085a401c6b5846b2012118c80180cf1016203c86688a7011a1fe440b8ae527ae045405a82cb070e077c0908f971c4217c4868826d07fe297499e84b90dfe06b480241219572203416682cf252612ec25c8821117a0794090426d80d611a4054932f1ade11ac8048463200617c48718e0f04da450a067c46901521a7c20c900108623a140278027085a401c035932f1ade11ac8048463200601cc0c38ff105263e5c87180cf0cce1c3412180631a39033e054846908623a14216900708324004027802700e6061c7f881811eb20a4c7cb85f102ea021416383d71ade11ac804846320061cfc06788651032200c05a811503be052c1e5800f00220dec8a18ded05ba521a067c5f108d202a434f8d6f08d6402423190031c9e383c8688ded290e11fc067426d80c6090c29081dc835b146425a406b84da02a423483e11f2e01ac800805f1d0a06b408983cd05f111369978d6f201e365c87491d884db11a4054826d2002106c20c86bd1d0909b613e83e108d202a4089846b20121624115822907ea01b4218807720160a647f883d1040a09b21f0c0a908d211347cb83e11d0a10c4250c29520151136054846902264cbc6b7846b2012118c80184a1089a450c24586a10b5246b428f844e894302a423483e11d0a106c80084312016178c2dd83d7085e401c089846b20121624231900305960b547278fc310ca21846a888af0ffa1a8c250846f093219f417486070e121c647f881a9070912862f183fd096e12e49c2900487c311a4054811308d640242c484632006192c24c846f08fa400402783e10022004c4858f97089a393c43288af09420ffc80584b7085a401c25c90050a32) (q (ReplayFast.packedGroup 6 0x25dc13f89a1234e10ac7318f4d1f5a3e8c13a827704f206046954993803604443e5899e80371f2c4c682eb0596006c00a807d05e61a5c4cf42ed931a0bac1659329021a1f2c4c6827105da264c4cf84331de5264e3e5826f04e6169c4c685ad0c2a0d0438482eb004216cc00a821918de1db41d2814b134609fc4c989a1084e3e924d1c27513592686175827304de09fc4c98f951e9a3eb47cf83171e79211e29d8846933f09bc1388e6d058a267c149829d2811267e13782711ce60a4473049979f260b0c77547cb85d60b2c1e587cb05dd25de4c9897706ca26b24c9c359069a25ca3e5c2eb05960f2c3e5882f05e126469f894028f97267417582cb07960bc42da82730b4e09bc4c78385074e0ec437d87cb068e08f43a7498d85d60b2c4c683cb05de04344c682eb05960f2c178826f04e226447f2869b2471264617582cb07964caa4c7c3cb06f52636137801b002a4fe4735498b80660fa24c4c9d5239626f24c3c6130df213d472c49839dc60a547894979846a418a0b6c7ef02d9230e22e88c292df074c91f45818bee16024b6c5c918e1033e1b980ce80eb058c03a438b84ae0e2a4b5c6f528d925a604b92d892cf267416582eb23c901462b58050816f00bc05b44038496100a459c0391165250e1628e78905f04344cc894304de09c4417869f022250fa4aec2eb135e0aa44c64943874a0bac165849505dd248e806806b1df921ae0588645230d159e019934088f30b2c88b42eb85d611e44d1827513690bae4d5895d01c2159c32e82e7021a04441758923134e26443ee8257249648648988893122e1a242ff886b08d6264a491c95d135609bc13882e7021a0444175894304e6169c00f85b30b5a259c4e08453137219543228923247239b430a8423227a1c241f78dc9005a0a4c13a91750d4e3e6a4b3c9ab12ba03842b3810d02220bac2d38967264a248a4b3c9ab12ba492c449891724321f8407085670cba0bac4a182a10d12007c2d98453139614dc2a2854313ba262c41d89e091bf09cc13781ad0b6a169c2d985ad23ba0d0446f496382ce522a4aec95d137a26ac4a184791f2d2576802924b112a209490c8257135609bc138866f0d361a7c17280d1214625744b380f892bb26ac29a8943003e16cc4ae896712461094229894112c5259e037826f04e23c0491c846b1fca264a4b2d22d074d258606b924c92b73eac14a905a92b327544c4853b13a5248e13886649233094c9d2489786da181488044799356271c248847890d709bc2adcf01281912f677182931c7111e624985b31286007c22985a72146195423c89d7112e156c4358919130602c425e4919928602bc12384bd132e268433080d7087248ba435c95d12b602cc25e455b8ab63ab42108940897b19144a1826f04e23ccc775886b0872259448c84bd13752466129891924d521ae4a189cd12d2344443548978b4e00542aa90bf128121ae138826f1dd612f44df4479928609bc23c896b134e27844e780b10c8e3bac14883cb1e2911e64a1929508f2225c49180b11e6621ac4e88d11138921ae05889430fa225644dd866101ae21ac95f898692b34a0c129891981a244c432e856690d7198406b84391a22461c4df824d10d6155c48c8978924725944b0896d0cc249548bb913112b625a4127886b0aae256448cc7b12381225e4b3826f04e202c477584bd87960a449284479a52a250c2da85a70b6616b44ae89971352035c2b786610fa24bc4490891912462094460889708f249641fa84391342451c4c7931b0dce21a44c887f5255225bc8e084fd28f24b1429a8983097a267a4e7c96b139e27044d389e101ae4a0a94ac6450c8226a24a5c36b28e1250e07686790acd12f60df83b5048e15bc3aa87d12632252c4a188c1044a240425e8478a527198412b9130a51f151490c4eef8fa23bba8a3c1db228d49c633982e4a4af41a43a586fb06f5357e4ce8d5ea47f0c1c1ce523b84ae1984880522185aa0bc2905ca8f0c862a42904c7270e661f32902c2092403026493648858cde22128fdc7c30f6a1d128dcc6f70bf918264ce87630ece18228a8c3d70bd2047c8dc514784e609c43b4839ca24f14cc296875d0ac944063ef923ea1cf414c1628fd2a1a70de417c50698fd64d8a7f4d3c91d3d38d637d94748ccb38d43324fc58fde1fac17a4f358df60d12793d0a91e211bbe0e0853f0ddd37266e48f3520d2118c79341c9876a1f5c33081c891173f1418c8fe888ef2304445843908ee495a5b5cb6b124141c611881b4a0db092c3309428a0cf3f6c1618f16997b173465e5063846e1f323d0c0390b9a1e82830c2c91e1d1e8622c93c50f4140de34d82f886831bec1a04f2d8ada15ac2554f1fa0da3cb483084631e3d3fde7fb831920a93cb622d84691e59193630c845b0c99406e9c88ae4a03317148385011a22a0fb2804c7bb0f621d22803c50726ad40161e182f8a003095407b4fdd8fae035c330860524513f0e19a828c9f2f0ba424c4f5d82b6137c9054f0185425092777c643263126ce27d8716933b267413a89b29d973c047a24e918cc2419a41ed2d7107a49c2746c0ed21a53a2ea189135025e05520b6c3750df60efc1a18341047a05b4a0787cc9d13184c27a94b09d0f0ddc9574e8584b24b7a72bc25925dd393e81a831d1ef138863e685231289383e23e93e89c0b) (ReplayFast.packedGroup 6 0x346217dc9310712023c0f588c9144a212420f82fb1a1a33e402b85e913c2342401c8f7b25e527862118848919307ac48988c9009924c60f58913009a23241c48d19011e297c42484b9083e34321c4c4310711130604783211c310e263db808f0f8a1d144f081eb071231cc581408f9226023c02642fb80be39320f5ccff05f636941908d05122601343e287b703d635a411e8d29068a4b241c384c10e92082c0938237048208bc4984d2999fe35bc489804d05f636941908d05041607ac6b48127048208f43db822f046e1f146d6838709821d24498cd291b21130667f89311a9a07ac6b482fb1b4a0c8468281271ade244c026842709824cfc6c38d9f1e5e33326d6c1271226013410585f11b5a1edc3e28509074e168c17491d90e9214040a74dada6e2450a498ccff05f636941908d0503d635a411e87c5071e4b2428483450b5e24c26b7ccff05f636940f58d69122601341908d0507f2049c99f8ccc85f70bec0f14145852a051217dccff03d635a42e886bb122611d402641eb862e0bec67f8913009a07ac682884928fa28920f5c1eb1b59317e00792c083d7244c026920d0632244c026940b041633fc6d292bd1c320bec9cd8d6f03463e440f58cf52872244c026940b0f3238bc9938dc5127e0a4c44d8f9718bd36b6489804d281633fc6d683191b4936b61fc8913009a502c17d8dad03d7244c026820b07960e9c08681ea9fcb244ca16804c9a5308f42b88575045e3f9267fc913009a40146948797063a0c4c4248cff0ba250421fdc2c707f534a618e831f1a514016489861d00993fbe01e81529fcb239c0a9803d03713ebe489804d058a38bc3cc93549f4b0c6c8fa4f9b8d2e33927cbc8c509d1345625c8d1526d24cda7c9c3a505f13e4665c8319191d1dc603087709eaf0b541794f4b8d2e467a799c5a924c5050e01b814322fe0fa268ac4b91019297e2b98575144a49fc52f8d149c13172c18c94049afb15d42b98d7d24fe3822775c10d05e53b860448e61028939e60c081831925398613e8e129c172ec45d7853b15b537de06b86610c86461a6f4c23d045e1cdc8d98433036137462e491f721fd370603b80229ae71a8c35286a7235e35ca48ac24f122936b667a8319198d36065ae853916a935be70583191ae5356668288490e863462489c91319db2e5c13a8b3899b304dc1fc4cd194c2303a658d15b18152eee0ad930e94c3305429c8c0c94bf0c847054a2593c234a418c8cfe93c30c8418b8d80920b241457349dd8b5e168c32a4913922627744f08a5e9227116422f846113c237044898cd093c3108c4ee8a2508c2278465889e113ba28942308a61084a244c63f4a618112298414d814494c327845309441109129864f089dd144a1184530842112263382530c13700de08f43db85710aea08bc3e284db0e8a06cc47349e193c2277688d89dc944b289452fcbbb1b5a37dc233891319b128964f08535047a15c411782370ae610942108c9f1bd2244c66c83f903ce04dc0c081b3041e298429b8a5e93c328942b8857719da2782512c5730aee28942278d590d3e022434d8df7177610946e84d598d361a7c044845908be370421282a11969289634d8a249a57003c9d44cf18d4a1a9c6d894211add28963e487bf13ba18cc4f08a25177637dc22c8dc09777119422f8dac944b010c24a8dcc93c3278467884611bed2786235845f19b127762b9857722aa509c4ee8dc108d633424eec46508ce33c24ebc3770df635dc3a685f124c6450c0db90a72241274e7a582c31fdd274601d92b2939f150c1d946fd8dfa05ac26949cd9e2e0c6477d49cb86423d5a48ac15b1229271e3ee8688938b196c0d949c18ba21b8a4dfc069144926f6308860b0b69210e2a088429377150c8b949b98a0251d24d7c999041d26b6309925681d703ac01149ab8182030c32d49a984aa487237ec4d114ba1bf418649a7800200240a0453da726100223bc53d0cc211da287c24b0a1d268e0229334933b17cca34480f933a203a430c99d10c126864ce8d58933f2674a544761933a1d820eac99d03a926664ce92a08a6326742984409933a10224c9c99d28f526364ce9464931326749f34985933a477a052c99d014925de4ce928092bf26748d0495d933a4ad24a7c99d129d19a64ce8668924b26744924959933a45ba417c99d22111f2e4ce91448cb7267485745b7933a196a011c99d004516d64ce85b68b67155c38b434197762ed2010c021002a0542177c46308d23eba176c155075509de14a8f6e8037006c4cc414b858a0b24770401b80360bac1658273003e09bc138801502960bb48ee834105de0bcc4d1827f04ee16cc1cf80c504ea257c4c280ad1dc20b1477545b384ea26ba13bc2eb04fe09bc1388387055209d413b8f8f06b6184c5da434185da052c088899e85db09c413983cb05d60b2c17782f1105e0e9c1d8922d046e08cc1189147077a006c1308015092201ec17684db12b22622176caaf0365052e17582cb02960f2c9c6414b85d60b2c0a58df284ef0bac137827104fe09d44ae8f91053e3e3a0a5c11100360bac16580210b4e16cc13785ad002a39ac34b821905e218541d2850102a606da00dc2eb059616d413980210b4e16cc13785ad002a26343e5801b05da136c4c98697043231bc17886150eda0e943f187490e120d040a589a30df2)))) (q (q (ReplayFast.packedGroup 6 0x1344e8480f809a2672405c04d1abd1ff602692088ff7013442047cd809a202a3e4c04d18f51f160268d6a8f7f013468e47b7809a38823b8c04d12891d3e0268e848dd3013440746c1809a21c210ac04d04291a7602690e48c3b01349f145e7809a290a2cbc04d29a915de02692368aeb01344ef4573809a26322b8c04d26f1158602686c08a270134a3f428f809a0a3a285c04d28a11306026948687f3013455743e7809a43ea1c4c04d149d0c8e026869c860b01343a742fb809a4a42178c04d25bd0b8e0269082859f01344ae405d809a0172121c04d05c5090602691ac847b01344a9422f809a45a20f5c04d12b1078e02690e8831f0134892417b809a43820a2c04d21bd041e02690d481b301343e6408f809a090a044c259145606d2030c03d0a15014602681f11c55013603080d9045e10c404480511bfe01340a2808f1c310136489804d1a320fe460f8ce0811f023c2df8c75114a228441a890702f5014606c8061045e10c40448c77011e01bc0f585710aea15cc24d93d12736508470c8d191aea00dc63a81070d4e226c45288a127ba21bc41a89070e2601446b18899210e05641228c5d0ff6063a0bdc08f006e07ac489804d0ae215cc87a856127ed041e04793d1284238646478d7480c308f4030808f011216fc26d81eb122601343db85710aea1f1401c8fe503be082442482cf03c605d41c4406182f6018425c810710920fe49ff4107811e05ec03084b903c6022463a88a1120e09040478c75114a216c0f592a3053e44cc14a82c3020e0bc46d28e2f1ace0f2c17d42f1811e05ec63a889d0ffa228448385bf00c212e40f587111e7a4d9c3b8876d1afa19f432b424199ba4f44a108cf526ce331a0bdc23d01120a540bd406180c215c42ba8c4280c315c42ba824111ce306c1788241047a05d406c808900c221241fc81a306461c6418243239b1a0f9c66643058aea311a030c08f0b7e01840f58c75239e1ba444d424189b603643db87c50482306c17881eb0aea0c8c5c7837516fe109c5b782e905ce2ef41828a1a884f09fc43643238692244c1d942f1986e07ac2ba857308722ee2047c08f084a0362047c08f05e10c1606c806f12260c12047c08f09b6371467880d900de07ac48987b70ae215d43e28577047a02243a285bd0e22239c3688c53185e24a403d87fd14821dc4182c0d713510bc61178db4848310c43a6423d88620362117c42f01b30c1406c8241194e0d2411e822f0372297a120c3050482144c0448305084e325c19182f11972172c26080d903d60a4464485f11e9632d42348d3c8a270a7c06c442789820c1406c834912260134a1d91b318fe109c66c91bc86470c14489804d006250ec63f42f1860a0bc409b842d06451306489804d0982502c17844c18e120c1406c834903d61edc3e28cb90e8e109c64b84c1273650846438d7327b913061828cb919461a94260432387f209061208c7e860b0a7406c42f181b20d246f481e281b3036430e80d905e2108464b42f1848231fc51281eb1226013417888a510b644cc21d8cb50586322c31383cb0f3208640448e1305f71a6c91042f1997a24fc64f911b19690906489943b0099036606c8ca70ae215dc12082a106460222120cca704820c146da4241892a329c015810d19c2090442c88a325e509060f58913009a44cc8818e1681b3289406c824119720bc439c8ee0848308f43db85710aea08bc3e286c9048206cc47383df0e8a144c35386a505f5144e3648423098109062e586c903d64e6c65186a504821b44497885b098207ac489804d2876510463f91331969130664b80391191036651280d905e307ac5da824183d615c42ba8237976213745d641858b46185206cc70903d6244c2ba80d90bfe1ce4309802b08462a1c2e5823719e21b44493892d114e20cc40888dd0526165c0278b030a2634249cd8db1233a12e40c283b909ca2ef48b985e725f108de38487390c262a1c2e5802b03d64bcc8ba88a10d46241c36a801b137a0f2c3b682f1122601343e487bf048208f4117823707520ec415b820b05ca0e740d984c0950f07ac6e292a3052635247d783cb2442359a52fc1eb0ae215d45d88bad09be297a289c1eb122615c42bb8181134e2a1c5468a8f0a2601ca06cc7b70f8a02243a28e6101b12c0e0ba837900e603c417c4a25845e08f467c81370362324c0f582410aea08dc2b98cff1cf236442108d87144a37a46d291b30e122c0a512c1370112289462d4cff99fe0c146c34cff83d6173493e8d8f27a250846d28c8f1ad133e66498241047a08bc11b8d0519f2364430ec2a10c3933e6489804d047a1edc2b88575045e1f1426d81b911ce502c3a44c8f8b923e92639c42d0e912c0e9ee86a30d4a12b46c74a5f83d62a22512c0d905360a6464949e18e124322498c5ab0dc123260f58c9722ea32e2260cc4d065a0e7c1bd42fb8aea15cc647927f194507ae0f58913009a0bec260882984164af230ec42d01111306047861d03d60bec19088490866130467f84db1ab228941498c7319f118760478a2505f607ac30e87430866130404781eb052631cc6a4461d811e289417d81eb01120a8465c81af052a20a458144c1811e32e41908c8687131d1447342fb87120bec2b8857504ea513217dc913009a08f411782fb0c3a06ca1c4c913009a15c42b984c1280e) (q (ReplayFast.packedGroup 6 0x2b341b5837117f92f2636291cd22692dee3ec8bfe86c746a429943578a3249fa1a8cbd706a22dec1ab8b8a86a30d445e9931117cd0d461b1835117912f5e6128b9d06c62f921a5cbd7151a0d2c54c4bd786aa2f5a64bcc9710c21ee2820c45b208145168a2808ea40704bc04751fd953e0d4c54a51f786d60d4c54b4acb803a075c565491f9d2a11a474f488f88c641022dbc7d5111e247a26ac5b709a918ce33486329c7f47dc71f845b1c9147de234845d1d6d08762bc92e5043947d6171877092c7150c61844f992c6059c27c841f03711bc637880d8a3cb0f841308945131a450a8efc367235a2cd28e7c3930615472e0508450a37b25148a151b3872615d2178c3b105e20ea28d7c51b0ab946b61af836d176946867138a74a33f29748b7cb5b22de2d5a8bfcb3f1bc22cba8bbc9a921d647724b2c9650761457e8af8e948b37166c8284e67853a0a447335175a61612c47645173851209069978240a2df13745a9516d877e1bec40586ad12d61e0c36c86691b5936c60fb8c769487454c6d846918fd61a443968a42a2d30a841498fb4a2b7028401151479f3e0a6c74a4cff99fe023a8a2c1d513ad44ae74d91258542415a88dcbe31bc2303a57ccc0f120b2be448251178a261b6a880cfd705863c4a554c8cb22020d7c1b38aa8a20344045da45fd8e0217f2884cf9f052a40c27dec2911f7944061b8836d150543ee7e582c31e0d43d676483a8a1d3264c5214a47877a023a250ca47094143960348167081943869e98c12a1bf0b141648ef6a1ab167c8fe50af8cb6008c08381b4a147401c14e8664a10f0a7475f50839abe0b2465c4acd959a2a9a831d0611cda0a4c1648ee2a0c338e41648e9ea03b0aec67f85e6a01b2e2c6f08b9c89432ed41b684a0a00f494416482c51dd9401683090529fcb059c3834fdf8bda1c1a7e1c283004505ce37c81729f5f303c1d98be29f4b09344fe4f5b893e20226b7cd3d068526fe69e926e886708e411589bf086606d26afcd6f1abd027e04f8f5a99cb138c5d846338c6616d260fcc1f19c91d8e3b3876313793e5e2e78ef09f23173c32a4c1f983e467a7c1c7d70e413dfe04c84869b0f0e3c88688990c6534e631393151a72264c3c787488f6b1f0c3da8748919f233c88545ef8bde520a0c7c18f1b0d3dee3b1839c9dc31eec7704cf199e2179a7bbc9930e893cfe3ca85d51de31efc3294e5d8c5e3972770c6331a793b560958aae9d931da48b64e85812e0e7c15d4e7d807642344084dff9bfe130273cc7ef109133fe00b8cfe8f9307dc2b887c9001e0322730c04d081939761cb82bc9c9b15848d34afd95fa2b12325c64b21e11c4e79d87131e7d23263f788c89c5f00740774e2b8a261b842cf87069c4325141434e1984b6083a43bc7870eba21dc4a0428f84820a3a70bc8991281358e3c38d6282f305e450e4e139a7a03626ffc7bb07260d0a6f4ccb1181d371627b94ce9b6b0e141a2475985960bac0fb80c30eb136c60fc89409a1334247b84dad8fc613026d2c66f05960bac1e087eb132603626cfc2410519364613189a89b1f0cd406c46fda21a1bf26c6cbef17c614dc5f84d878ec616d2378c6f10e0216d26bed41b17da137c5f84d758916479a4f5c25113d535ce8c983ae997332e472e81831d7d208697688209adf3b5c71881831c8535ae78a8f0b08be3c426b4c5611acf0b8c8d34d638f2203626afced71c71356678787111e2535367bb8f7e9a933b4c76e845b1da934f638186ff0b6934a616582eb07820ad41ca865b011d347676482c51cf934663f182cb05d61ca42cb88609a1b18b406c4d09862e3ff2682c7290e6a03623e2c2590f8933fe00e817299f31fec09a4cf5872a0e9a678c395011d33863c2878f01b11d06397874101b11d661e0865b1319196632c87590b6933760ca81a1011d336605093e8999b17e47e14cc7992e194a65cc18702fe3e0a17dd32f05f60ce43df85b4996b449c2af4ca78f761ec43a34ca3860a443c2ae4c9f8086373264bc99303d5324e2438498991f175c32a4c8b8a2616d2644c1a9032e15c2643c1a9032e023a0d5c1990356023a63fc571019131ee4cc808e98ef042407e808e9573176455c49ed93da286409c89fa98b708cc11c81348f971f2c3cd4c478cb644aa1abc357176930de0ea852e983f1e141c44c1b8b8e172c7c64bb9a94213925b7c8db09c91ee63e387b90e912c0e050809d07cd2abe17d830c94bf14a452f4a87950e3cac1618fde950f0b141648ef094bf18b422b45278a4e25e2527c75d03b9290e1de860901b1290689a868b24fd28961bc87ef0e910e661cc808e934b269419083172039277e0eb81d3004525760208191033a15c44ae80c703e201724ebc0a108a922fe45f92d693a3456472949bf845649ea4d4c3bf02ca023a4cec3770df614043f1891b0e92182c308886103d619cc4eb42f184b60bc24c6c26101c2023a4aec01b0ae201044bb80c692b31f9c2aa858c89e709940b384f292a7259c172494580ce018c047413382661b149e645158b9a1452497c5c924050c6e18d8d62925b00740a8492787f207c4047492588b2401a489c6f909f21d22464c6fb24f1227619092a29133114c228862d0a5d084e2e78925042521c62ea87950d2e0864109857f03c6199a424c6f909ea1d32026c04d137d210602692b29023) (ReplayFast.packedGroup 6 0xd341b28a931b5a2a9425b8d7c855309e499782a907922a241b5835917222de426f82d1171d0f26154932f04f20d7c1a6836515260b446be42a98bfe09e480487b5055219c45468a8f15060d4c53f8dad15224e6c1e4467186d62e32154c27906be0d341b28a9305520cae20c885c855309e41af8d7c84f30cac13c861326c509e613a8a8906561fbc13c932f04ea0aa426f86710dae1b641d289b1175a053c42486f905a2182c4de81eb277a1efc3158e6d058a4662338c2a909be0cac3f782750ce221245d646718552137c19587ef04f24cbc13a86110e4a182c7788bad05a24ef45d988e11cd911c692f933d128a1aec875432ba65e0cac24a94750c261fac3dd86fb1cd6367c90382d5271d0cae13a8a89055209e4997827509be0cac3f186d70db226c45c68bb3175a212437c85ff0c1626f40f5923b0ce22e8a195c2790656465c73582f9240e488416d82f115d604ac19b939886570aa426f8279265e09d42ff86110e4a1cc43058bbf1de20b449de8e6d065327445d942d18c22237c7db84712216233c8789179286219cc3b181e2855309d45d8427984ea40243da874b0bfe184c13c87ef0e92130437386f9177a0b445468a7f1516057c19483a514ae0aa44f380ad0d060cac13e80cb09791a0e43e887b11f2245c90986850a6a18d4a3742a985ce0e8453e82a915010ca63ee8a9124160ca453e82e713ce31e42a18a8485a31fbc9c942a985520b42194c66304fe1a0c43f832a84f309e43a5860b0c2618443da900904ea1c24563876d0fc636b43a486e70df22ef43858a8d12ea25cc5418a7f1516325c84f815f06511c2e3f187490df21c2c3f187490dce40243da8dad0eda1c244da89b717222e0464b824f274a0564194c617112221e4195832905260a0475086d50d4e459a563c74b0c2617fc13a8ac7151a2a3c54193a915212b1e3a5861305f21d2c30985ff04ea2b1c5d98b8d091a48ec5d14ac797222f045e1824f0c862b1c2468661174d4ef6856917128d52efe5de8b8f177e4ea684f939b9126245c9ab53938e921be46ec538f801e005c34d80c9200d4de63cb8ab8a6cf1cc43929366a6ef07cc4a245418a8229329bac6b70f0227029b8d0f1215a134426985f922e14da69b490529cb31be472c536985920b1478789691fa54d9e0f5851313814d8e3f58e6b232e205c1749172954b0d7c1b2834d1526481c55280e126bb05c417853578c861a120b7c471050e394c144816f290529e64658a7906ce299298dc7ef26354d1674d87751d3d4d0696087ef09824cce9948a6786ca0d34533532b81c20bc419b922115d54ca65328359161d4c6e3f582f8a5cb480c18752c1a5824b9292bc69f05f1319e249849105f12eee9d283c717f6319a4d6c9ad077e0dea4d6c385022243f417c91230d421a6c34984910916106c2178425236a006c1a489ad0e52144c3b28d0506f621748b692d907620ea40e7910f096615745dd8e171bd23bca5ddd44d177526b608882f9085e26b28fcc5af24ad2f560ac8bd4a2b70e744b7915a9f0747e457d493983aa472a42ec4f514b90a96152860510ba24e47c1531996620ecc5ab42d18cc60b42988cb59168e2cc491d8b56a61f16a48d89270a60b173c3058cc6865f0cbc1c8808e840b08140fc808ea5f307542994c1f8cce173c60f878f0ca54bde3a586f929ae246c55c52f3840207dc0474ee18f863b82901c12b24051e263c486568ee31dc43b080d8a5df041c0a852df8fda1f9c36f49338fda24ca948c6fb0e893dd612092629e4f42a4793929108b23c2a6a6cf6f062e3fea6a4cd491a9a118c2348f748eff17543df877f0ca52ef65e08a8f09be2ef28dcc28523712a7e54f92dea5d718a422751f58c823152558cab10b5e36e2293c52723e94b96588836b14c94b7e542836b1715291e9cc86bb025f04bc0958a4706154b2e3148454a5830d941af8a68a57f1974a1552bd8fc61d1a95ccb8d1a1b0dac5444a9f86ca0d7c54f47578eae144a314c6291a194ade6d6837aa56b1e0c59d52b38982367a958cb1306ca29aa957c62f0c563412950c4c106f54a561b2941aa52342a47834ed380723b4a942c7a525094a0e3f692b69c270efc7094765a6fa114c22887651a094a069be8ded01b149f62858f90a4f70dc41ac8bd8a4f31c0c9314ed3806200d47694b3b8f761ec43a244e1968629ac2708b3a830b16ac0c2526ba3ee2f2c1ac941aa4b33a3424c4a5b95f62bdc26f8a5aa4af168c32952558d4e37423c4c5d50f121efc32a5251a2f60902925c2410b6948fe2cf94b2a36b004c8da5237968218145a141c7838e20aa2bec5bf0af93b5680a83171ef915f62be83ec97773c7c8fe499d877e267258ec4df177515ce12c857293a3238458e423b84763b523acc0c10eb115262fd89d0881314c420441ef8a9207ba1fdc03307f5473e36191ce931b0f044c6523580724bca2c0c0690b0148be28c85a108aa00742d184b2a45b17e406c521d8fa211321d6c02d0759170e2de85c2a4131f5c91a51ef87b247ba28ec1310a39188612c94668a17188428551fd967e389c5975179a2160a148f850fd802245e2319c01b0c6535be87e91fc97ff2ffc553836517212ffe1af836b15192ff66b7826f067d2f9e5fe91ad06ce2f9a5fed1ad17152f5e22784510b522af600b914286db0db41b58abc959b))) (q (ReplayFast.packedGroup 6 0x195c0a4925d053a09d4148891515b602cc7194a8b819a0d8c13181b902c644a4540d481036e05845404a8384c606e40b191292902006c0b08239265e06dc54188711a721ed41724a83a9022a0673690d712850d8e33d8611019a098c0dc81632252520430985ff00361fbc11c914b265e06dc8c58a810c6a21c469c90090f6a1d2417293050dea0bcc3128363091a043488180a51e4e05246078ae718022be48368c109503098c0dc8163225252047368263037205840db90d7059212f215cc2b905c919ee066914b0cf645ba53fc2a11e2529f61b3834d164d19ee33d8a7b819a06dc13191290372058c53d801b265e462c735897312ae42b48b88e21008a16a41738989191e428c04c925894f70ba41438e6a8cf703348a5912914f612540c28fdf265e125460f866705ce1254246810d214639741e780d9071219ea53dc0cd04c606e489481b7265e1a7c60f914b030a3f7c179866702c2462c8d490d721460b641e780d925b20e5c00880a314e60e940a94a738ed60ebc105852c846f08dc5da4a5981da518252bd3bf052e451c48f846905363eaa50ece99263e01c45024a118a4e023a4f4ce6727e9279610380ca90ff4b7499282e48ce319e443f459b8b360a7c338487f81da0b9214bc87f27d60a8c14b8ee8936f35d421a49b59abe0b2436a49b185ca481a4bad27b283525ce16a8cac8e0f0364407870683bb005c0ee894492870a4414e82c91c6501ce0168072922b0a7448a82c31cea3a0492a8e70922b38ec72592551c6d238e01680371ca12176903885d05f123862e886148c5f26f4315862f03c521fe7898e3905363b8a188d203062103f60208f5b029a03f4084810690f70be443d920690fb01c41268fdc90f70404172484391421c445b7470b821a3952379d05b05423a7a375ce6b05f2205c85646d5997231a2367c6d50b221b3a238d16b1d290d0632187d110850336066834108e229e4375869f0b351bae066897108e311c463546839ab23c5a238c0cd119611c43418341092a414434d905305920b147878fd3193e10d4a5d91188d071a7c1a0c683019a0d0453c86eb0b351a0e066834114f21a0c375c0cd068225c2338c29d1d790d0613a8a89019a09d45da88cb06822f0427181030ce2166a1a0c0cd04ea2ed430288cb0dd641447358e9d0682138c9b88071030228747b789a3086a52ec08691008dd7033446584710d07040c338d1d927e911c6066827506b333945da432b8cce3e4217ec2b7240d0bc68fc93b48553025c13cc2d926c107b65b58684819b09e499780cd0e96465c2cd8e6b03da42b493584350fde17646cf800f217d07b68cb88af102e1bec6d6920728ea0bf2066c279265e184c0f680cd1cce0aa486882dd05aa49ac3f7832b0e4a0bc40f1432b84f207b40668e670552520486882dd24d61fbc17382d500c642b413786130c2240243a4899306560e9485c8ef30c4a324a195c6130bfe0cac1ac8a8d13ce2a3c90586eb25f90d669358613069a19c454c432b86ca0d645088b8117062e1497e923126ad0aa613c81ed019a399c3058613265e1bec15487ef0e9211c4179828305ba0b5495982f18efe421c14e894285531bec13c81ed019a399c137860b0c26184499782f923a61c2c3da90091b5a399c9959206819b182c3098611265e4fd4154948121a245c403182d51fa60b0c78792f301990aa6137932f0df60cac15491d305ba11c417942a98e624cbc0f581e31de24da20f6c1ed266607b430586130c2209e49978e9927ea09bc13e948121a245c49de82dd05b600649b3932f05521fbc1738aaf1fee29940388a008553415499782f905520bc43f18aaf1fee299458d8b11161e2c5c12886f327490aa65998b650fbe0aa20f6c60b0c26184413c932f0df607b443d92c10fde1d2443e8e6708e21a0c36b875103d51a0e99786fb0c22184c96087ef1de2421c36485ff10fe29ec4f28a7704aa238c531868303c605b446fc6bb12bd21fe1b289d1163521f658c836514e921ee37d81ed0c16184c308932f27ea0cac43d847105e60b749b344718df6099c173847090f71bec0f6860b0c224cbc8e9870b83c607ac3b183a886571bec80487b50e9236b43f7920705fb4cac17c42a9963229d45998b5f0642245213cc279055239ac17e90ad086a4bdca2642fd855239ac13c88af232e205c37d8dad240e51d416d82f926ba5132154c27905fa0aa499942fd85fa1c94195932f0c16184413c82a9289a4ef400d870b0dae0e940f5814f12be29bc8f0944b1e991c2e13c870b05f909fe5908b2b04fe2c1a3a8c95f05e51a0e3098a770c1618443a8876114e614e490f930085fb0cac3f782790d0509fe13f82fd1f29217607092708e1751344e086b90832535a341c7490df25132195c2792582184c2ff82f9091a4c42154c2790656513213cc2a90fde0eec13c874b232e205c73590ad1b3e10d4168c00f217909e6385827905a2296454442d18e162a2434182a907760b446ec870ba52a09e2341c2a90fde09e480487b50e92130437c929515120d645c084df16fd19c61a687ef09820d9454d85ff153a190c33889e918f2150c54a467185ce434432b8e6c855309e4154947507931bec93542a984f20aa445791971cd60be4903922105b60f243388a8306a629fc6d68aeb066e0bc21e4c27905520be48cb88af06be) (q (ReplayFast.packedGroup 6 0x534134807508e21ed4804934104d217fc03a814d0926184c17c848903de11c498486fb0df22a2c4d983cd265e476c270855703f2204c67f845089c301d4134814f0926506c257cad3141202bc6af44718926184c17c8489151626cc179801b265e17fc906879703de0bbc78f8d4923b6060c18e8a6485df26cc3cb87250912184430587ed11ca436c94092eb0c52078c05085b3137a0bbc7bd83ae83df28145358b41166e2d14038824d0cc2035c3e89228829b4cbc1348075092612242488c67030a0bcc1e687171516053459e918b036e03348f589a90416058c7ef948103de11c44ac8d63111213842578dc91e3e11ee38a847a89c3476c59c447184d211c42578e6d0d660d6c5928641165112be5a1835b164111c61348b3915a6282405784bc83df1e5c8ff414d80ea199c2ff826903de167c1538a79095e476c229844f002200742d9814d2836357c36a846908e10a9e5028a6b16862d0443e8b3683df01d438b87f50cce09a430a91d90bd617b41c48d6303de0b944a882390bde29e413491db14d6138450e41ef8e2e0a9c1cb917b0b662b4c5048b3922c207bc596476b80ea124c54e8a9905f109a64a180750ed61fb453f874b153a1a6c17c826915031e4c32b4a7f80ea250c34b8a9d24a5250e03a89430926319c540849114fe0bca4a1cac7036e1dac305807523d60f84a4480cd23161844309849300360be4179820b128649c417285b50f6a1b5c6b949438926182c24491eb07c2108c0db8a812912082c4a1900721b6476c54a49fb964e02cc05889fa964f2b9c0568a32958f01d43b5861309260be41798ac7150226cc90690832835250e54082d5128639b2563ca81200e0b548314a938922032c75686568fe31fc424a911e8ed701d45528a93214601d43b58c6694e734a41d4476b8ed6033403a8265036e1c5c105932f14f61dac03a8491019a124c17982d904ca4cbc0db8107167a1fd438b8e4d0912436c8c58ac7037210d487285810b5216ac4078d6314e52b1e3b581b700ea1c5c3fa80cd231609944d48b3d265e1a7c33381851fbe46a4249848905e6436c16c8d6301b229ce1cb8a728ed701d43b58aa5953a1a6c88182f904d21f9c32b4a9da2261c5a54dc5130bb24dba3b5ca990ed62a4c03a8a7f09260bca54cc49100e926d612091bc8ed72a4c3b58ef3200e19940c3941a8ed701d434f849305e60b5454c8e6700ea2a4c3b58ead029e26d23b5c0750d3e122486d849305e60b5c16c8667013e0be438b87f5079a0614549932f1536036496c83970ed616cc24f89b49537023c3dd84cd0a662a6c2b144cd899a359a54cc69f00ea124c17c87171526401454c8a9b841626d64da941a95332a4c34f842300ea122486d91db09260bcc16a8a9594662b9c05684bc952701d4545ca81021a0be43f8911e95031c2c38b4a7f9cd60b548514a7b808a0fe24f4cd29074d245636f878311bf38ac06c48cfa1ca10d2445c3a707620adc430487f808a42da438d10f075d217624a80ca8ee3059c52e94830519109e76582c3111509fe3cb856481d30f3c72e80d8819b08ac9114075819a06dc13f80e9084e1d2c735877105f24bec03a921112ad1dc63a58987242226da213c427265e03340db918b0ee201d48d291e502ca167c90a89568ee309fc17c869b04fe481c213885d050a03a42cd82f905ba0b5499780cd10e2428c3508771081e467a3b8c16504de06dc4db88cf0e0a43c406c87710bb64b449904871a14e032a42ec42701d203340db90ad086a011442e8259037242fc2cf917090bb03a421390ad086a03340db885d0b3e485242ec0e9084e03340db90ad086a011488e828c8cf729fc71c460fa42a06da213ce6b01d309fc99780cd231603a44f485f123ca495a1b1d1ad23be2c42177c8df0f6903a607480cd0be2462c99791e504fe495a074c0cd04fe481c177816301d2106403642ef8846033413f801b0c1e0d8c30982f9240e038430885ff231621fc7368427021a123433d942f05de436c42e887b137a1ed436b919307510bbe148829d05de38ca33dd15f091a12f42348b41166e2cbc91d8b3e884f184c903861105f2038400d887f234a183c54084268c1f481c0db816524ce47748d281b90f861bfc17c822b0c1e0b9469e82b70a110d8e13f80cd06c6059c34f916f05f20cac2508427821a418a1b1c27f019a469492b427f819a098c89481b902c609fc2cd948113d109fe06682630372058c997867b0fde09fc4579197256639aa13fc4230cf6184406682630372058c89494810c260d8c00d87ef02c208e49978915084e21c469c87b50e920b9498286f50c4a440c32b925d074229ec8af8f2704fe4a8a213c0cd22520d8c53d8426950744a453dcb23069a2c52213c0cd04c606e40b19129290239b433d861306c6006c997915f0b8a29ec25e8469006644bc452881b15060bcc078848d27ca2c8459b8427160d2a0e2e28469006644bc44d90cd0c221fbc13181b902c608e40db82cb15ca2a0c3da874905ca264c15b8617057234dc4bb876d075d2a0e0db860b0c22452c89490ab253e4d9c20c82d91fa23e3c7e08d151f9929ee066891584c606e40db820702c242821b1ca7b084619ec30880cd04c606e40b191292902184c0db801b0fde1c240b0932f06c62a0c1798a8b10e234e43da8749260a1bd4312810d014a) (ReplayFast.packedGroup 6 0x74e1d3839503a6075c1c88fc325151dfe3dd87b10efd2ff68ee8f3317f928be517897e85db4c2c17649e9a40e27a44b246cd8796481a2dec5bd0d992f067478e3a97272e4c1d98bc09d1f0a847474e3ba1320c6480f4e3188d64a5a59ad0df1fd52b5e59a8ad716864a3c5b3455383ce154a366c7110d9928be1488fb8871705940d94135871604d41268a2e8bdf09142f7406d8a6601b497c4d298d2613525b7c2c51df12a9e16b8d2889bb13745da4135871604d455343bf877e4bac228844f066a0ae257cc0331c612abe7538ea308c638ea37eca5d0df927ae57c8bbe826b09544f540c58036008c09a80c489ab13545574b3d8196010459e47bf8f7e2dba7c1c4910cad01665918b5b16ba2c5402c8b2c8dd72cfc59b8a050dd62d0a7bfc69b27f93dee5d9887d17453d6e7648331221d3a3e76383191d1d30d62b4856d0ade30d277ed26316664c72778c0771389218633794128b2f21844c985969d83140436f45f5851217d48bd922c917322e44a44b8b97160ecc5ce4ebd97622e5c2a18bb69d4b0a7414f8ec298b70b9462d89529d2310c40db4e81a716194439987270f7d14de29b8543189d04d64cc81348c1b18347484051846a01426fbc7d11bed267e85c899e8ceb19dc8dc462b8f623a022fec6750bf90ae607282b885c318ac1704a5f8142297a74ec5351281361e1c88d86871b1f4c1c64e2b8f6638aa748c7eb21d1290e0fb8a4290ef1e1443b42fb84e60bea493c041124d014611380509d031ef48d94821869220825cdcb9b1761396e06b929c985f2adc6168e5b185d39d65f48bf31d222fc2738c54716ad39b613c80d8845b08b471b4e67815e2822534d1a114d1296633c8a58899f133c0474e6189323a341794e37a31e10d49898e608bdb09442f64e33815a2c4a377cadb162a2ecc5cb8b8d175e1f7c3774e2f816227da170c2e125c1376616f82f495f32be45d845098a121b940b2874e86b30d645444dc18b561bfc99e44af895e44aa6dec0791b812e063d98b80895f12bc233867a9b7319e424c4d7581ae35ca467c8cf0371183e212860e983f480c184415d807e307c8b4815c9ae7091c05791869ab345648f382e497331f4494d44dd973a13745cc4d3da1d6083a69cc40f0842297268ad3cd0b564f5267fc1fd03e60172098c13100453396198839301b113561de8308893f127c9d184d4933f006c9d3899e8ddb1bb49c44cb983ba450a50dcefd08c2400a0bcca1b02f2279a656d12107f238bc0a94c978b0e3bc2649c287265e4ddc8904ba5813a4fa2075c0e701d5172e5d285cb04f64cc47044c6b814a06ca634d1e91d8117f620585fc83ff06cc0fac1ff03ea023a496c0111259307e75782931f650e6e047839b25c914fe56d8b970a7e2eba5f5c5cd0b96170483b4bd9a4a2450a2b0c56123512f0e87b8a2c97372e6c5db4af9975e14dc5cb4905920a3e0c57c463b8c7643c41be4ba78f662e9a5dfcb8d07662ec2342c6050d0914b60e8852c977b2e347138bb0974f1eec3e186f097231b94186816103652e3e217858c970702bc07a4b818f761f0c3e386f093af18944eb412f825e0c325bfc671215a3a325bcc625090245125b7c80f0b692dae22e846921112d961418b64942305c43828a1125d12d960b2857323552d7e316914086db25dc8d541ef86da2fac1b881ee967b07ec63f4a4f851209043af8a4e9667167c2d485ab0a1226fa527d32f05120a1c7108241002e00645274b2fa2fa3a9c2358e3a965307cc8e14b278ec214ca592c50100e92b5618f8dc8958f28340578ad4956b28dc0568aec95431c5438c8f4895374cbc66e4a99a40e1a4c1724a95a72e14ca44cc08f1c9a027444c4a7d94fa2ed41ad8b0e95170d9c1a68bd8950b0654541c57124d929fe093857494af16a49e54a1d898e1eda1a5cde10695280e3c187fc93e718a489d49e388d23a924dec0931efd239623488e492b3247c71c49439406389c50648e5806639da3fac0330c3639da3f6c96905c90a9e15387ed08ce11a482c47ed9e2a1194788476b8916436a379c8cb150a0d9c55a46eb8fb236f236acbe526a23092238c6d508e2119482046d5a066416422c90448d671a7c73545ef848e27ca2f6c2550496278a2f5d3c72065138604c80c880db08cc03644afa0620a8474a4471a05e117c81442ef8ae2031a153d033205e11ac78342699d420c8472841f98ac212b20f7c36d154105367c782931ce501d63b581ef029a07e43a585d900ea1fb4457932f0a26124424982f908ea1c5a0fcc07518ce01d4248932f03de0f3438b8493091207e40db80cd008a082c1fc41f984d20a9c1798a79029a07bc73582dd00ea1c5c3fa83cd04d24cbc37981f916b22a6c3208b5d1ac6483458a83390b3a0a846a641f98e2e1fd45ac864116ba3ab44ac87870742367c0eec01903b907be03a814d091210d40f78b3d23ce39aa0f7c075029a2a6424984350dd609a453c826900ea05342498a9909120a9c17c8a8b0e2e1fd41e682f3265e10d48ed8a5705160b6c13682e30ac236e20a6c42304d201d4997801b029a124c309860b0c220be41798a8b03de2cf48c581b7019a47ac1f081f926121ed437a82e523922ce454191da83f326cc105879705de4a7c2b193750a6507be03a814d0926184c17c8a8b136609a40f78ead241a506c2578b3883df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c00e8486919f1a547c84173898205ca460c67905e922ee89f8439103a22ec920487b808e0be2416d48909fe1e5c3a547db89c601c41b892c6878f0dac1e347598fa21904978436f81ae09341b787db0eaf50ac44a88251182404c07b47318c4a31ba377cead029d142e2858cc68da7124c4b8463ba5b239b22fec3cb13590ac630d82b08be734ec9388c6e8bbf0d94973459d87963dca293c2e31ba9135e06c83310ff50eae1d5856324e6436c764412da34e46a409681b4890f016c077440b8816135a1eecead1f050a3e7468487046608ac11c882d051d0e662fe876086db0a246cb917284c30cd414441cd86660e646c7415d854225e206fca1b08ce116477f40c389b625c403d944c818302cc2a28ed906423d12051c6d3222101ee37c86ac808f4cbc0e680470146125403d815d0182081c2ef81b68183057403d80a3039a0304061826113560db44c280df124d0576051815d03990a0e5399206842b47fc4e087310ead0736023807b085a01d424980a30d9a073431081f3032626320e6c07b00ea14d41e58349263209d45df41cb874a481a023c111008d06c60c981ca82bb1d643664047808e0984246815d036214043a59211119e10d42cf85ab0bee06ea0d8c28302bb12340238501014609840d9815d018626ac2d685a7217e08b20aec0a3008e140413081b302c606dc1bc92fb09261884366815d125633344b982dd1ac643d42ae415d808e140413081b3014606dc36682cb05d6188424a9103036214d40b083790692463c9348dc5091a4bec24981cd00220fc41ee91fb10f6436c2ad9239042a06f45c58b9308c627440ae896b1acd0f763b28797272e3354593855c842b0e3c60f41cd808e140413081b3014606dc36682cb05d612540d8816306f20d249348dc525f6124c85f90bd138a168c59d91fb1ace2e4443d82b50b6206f44f541b1808e140413081b30146188429a8163036e0de41a48dc5091a4bec2498435045a0f7440185ab1ac62e4466a81bd177d01ce2108074808f011c03a80730202028c0a48261042901ce2498047036e105c210810d04c201cc17389f11cd501ce05182610362470c70c81b723062fac26d945d02ea03c42508e6b125601ca023c0a3039a011a141c0a3039b064c1308101039707cc0474047821a09840238421036605941c04047808e0f2c08080a304c2481c1be82cb02ca26a417581b3039a072c01184170505109e19f927924dd028e99780a283371ce4498913c81470444051819b00e906ee3a5891b0dc5028e051842302220f2c08080a30336098453d81b3231e05940dd92068517176439a92af191506ee16582eb06fa0e9c1d881bb256a25ac3f183f11722257c4b28d05056e3dda0dec59d054227ba051c111014506ee1d889e912d62e42051c0a308321234249810d02020f2c0cd849524fa098407881bb026e064c0478cf5092a49f41a4828b0e7206f2145c349092a1bbc0de41bba40e0b2c17581b3008e05944e2837d0e721cb439f8d33037606cc0ba80a525d62f049898349074e45d4136c5352631028e2468493014604041e582610326023c890819b086a1254136923f13ba103431d91cd074d09b61308193011e33d49038261032644849d081370336125413692fb12ae21ec93887bd23f63464a1c426da40e023c21a834906fa109c945828b199a09b429387f70f1a06f2213cbc9065a18ec1ee887a837b06f41d381db0722472c2af890512822e2c2138aae814709840cd848d086a124c24a9313036649a48c78e3723ce05840b185ab0b5a17cc6b3810d008e008c1e5887b0146449c2af89051cd102960c980a4955f2b4459f49f1a8ba470c71049799c7e2aba039c073177914a6050852912f1127624e835f069a2f2a3d7d007053e2cd20cdc111021a066a2efc5010bbd06ee2e681ba80e71ebc2ce807313e11bbe24a81852555066e216932f0dde04040cd8bfb05ce3a8c67a8cdc9d470b9c1388421008e2614699c2b5074d2fee99786ef020209845fd86ef03360984a2e89731cd52fee0ca8cf08ddf13f421686ef092a2fec699932f0e661c9c79f4bfba65e1bbc08085010842066c26d8ea319ba428c7608bfb1cd53a8e13081b11cd624c41f04bc18cca0fbc0398a8695af3a9489546ef892a136c246819b15ae4cbc0808cdd084210b428084f70dde195c8518b5d16ae2d64569913716711bbe7358ea3092a48fc5e089dd235204dc24a89dd220631a456786ee9d47428c5fdc26f04c22fec17383a10fd22f045998a4e97f745fc1b182a70952476a294c52908a92f06173912122852b465688b410fba100a58fc35f069a2c7a56bd32f0202066c130945d0362470c2168e6b07c2388417382610b562b5a498c59f12612b5ea2e91c3025e2592567c75d0a551bbe0de8905092a43ac3778ad717822fec58c8403159d1bbe48286ef1d463b2a753d09b08d241ca6f0cb571bc22cc2751d11b01662b8c6f08afa9d1f159498540a5808e02920cdc3cb0335363e16e8d8e83a7250488d419b8a02069c0cd9207131a0b2c175810106fa074c210804680e7013c039410f86e6477493386bf22ed01ce039802d021d11ee78f91db08f6372271dc2911f612dae29091ca8f632dac23190648b970c642e5428385064e520ebc1d71e463d1c2328f4083af075c83a8467212d075e235846920dd) (ReplayFast.packedGroup 6 0x65c91590090f6a0b841ce82e51f8a08ea170c501056e065c1cf87b50506011c00d82f905fa183215bc283042a140439c81b7073e184c75542838a02085404d81b700f2096410a8501013606d4743874b232e08e415b83a3073e0a0a15bc1cf0e79026e28081cf056e065c3a7874901362cec1ce82d70d99026e3a482590a02085474382b7032e1d3c1d181cf077a0174394873501360e743de83bd0e521cd404d8ec9032e3354146841b0d9a51aca2c807918b5026e04d82e08e9314041bc801b0e9216bc2d186bb1eee1fac43d4749856e011c2808259042a3a1c1868379071e10947bf841b003a0d24384887b0cfa124489188010a6a4c6454383ef166a3b4c35fc5e30af9182616b9206856f0e8c2808215299a05840b1926906f2096474381cf056e4e64304839d0f7a335414689b08c130adc2808259042a3a1ca66816306f20ef466a828d240e0b6415a92d91a090ade1bc804705f214048fd8b3b042a53340b0926906f2096474381cf0fd613541ce920705060adc6d2869b07e2176a2b9c37910f5085610a8149028e064c3a789670d9908560a481470a02073c1de8259008e006c1678017164a15cc10a8d770df649947e2874c842b0ef40e78b2507ce0964280814702920b3c1cf8047003603ac00b85730f8a0e8c4c486bf2012182410a46bf95962bac35d86bf1f8a1d224c4c74b232e464c56547c584b20ef40e78501028e0524167820b012e026c3e28074859f006c16789888e7b291c1ce472b8e7a1cac7cb4b1b99aa47b258bc29f221108d6118823519e1133e26780d895ff011c1c2498b9eca3b447b6944313152b4601882c326f52abe35383190e223742541c625191d296614a8f8e817f2ed458c80bf162d0c4614685ab062128be2da895f057109863dd87b30482098250dc7b306621352368c6a50da126fe8cb88af2565213e1ca80fc8cb308e459e8c7f007649a22e0cba709a110ae311865885df08ac11c81b4856b007400882b512a501ae02381a1032a0bba033c0671f3a0a4c14a806b1d25031601e81a5274501ae218902280cf0314811806708623a4a033c0671afe09bc16e80c5204617c40358429204a1704782842b0a1704349fe442b818a1a7c81144298d2e173c2858f4a80d701ac5418e9280d701ac78280c52046019c16a8fc9137e00ec2149025058a10ac8078a2f1a5d01ae062902300ce0b547e482cb109e3a4c215900f137e4094572806b28b621924dfc0c5204648ac08885f10d2e3d2c17c821302d9213e0629023102b01bc53245c1818a408c0358814872f077c9dd439583422962098c0991c1d0316427806705aa3f2416d82cb1afe17041cb80c5072a3c12062c05f04de00ec696810518da065c0d48a33018a04c404744299ffe019c16d8d7f063a10a47b145c1a04a286c1cb44299a5a041484683e6872f0a7c7ff439580621704572806b10ca228c8978425201d019e033826f240e2abc7499263263a167c2d48373137d019e0338aaf1d264c749038395119229e42fe8ffe872b481c2148f051afe0b0c5688fc9072a0e5c1e68af9879e26d2568c2c9058640949438fc8955f019c1509022950b1bec95e44298d9a3ffc214829d1d2529660238a848853498c696931d0d9a167c0b28bfc80cf019c782869f1dd5019e92f806724ca3a4c2f882891afe205403590250d2e3d2c93e8428902b296440a8a83853a3ffa52ccaaf204a296443288a3182e2a0a40ac81507964c8a40acaaf204a00ac07882c915a202e440a90cd0d9a296616582d514b12b460438085202e0b347e44aaf9afe1a5c14e927d1ffd2a0e211900e94e7105c03a4a65885a01d252ccae51f9128ce64490fc945f116c8918099202d286e0888f7e80a3317c02d800f00a207ec02e49e99276081c0cf81931505275e89783eb15f120be06c87fd255a20ba4d5cfb71ca6220a475c42f0d65239e23e843490eb0e1443a413581ee400409a48759552239c28181029003006c0098019278226ba3e5c5a90b424ab43e54671a83630446008c1310fa28ca0fcc1f919f1169e00d851792be0bd2271c8eb225d13361d28c668247048c63b43df994e1e6a170d2d905c203621b7c66106dd02fe532825107be2c6c2668605017d13363848a7887bf1c2453c84951402299427187d900e235c2060c9c51efe03021b8ce6716710306552869b138a27a45b6849913e23a3426683a114b227a434d89c516da126433c83c10b9e33842eb88010b3e0a3419e89f114ba10d428b80c11d1a169c1e68b7900f20f7c1b845179d1a03b428b89d710ea19c40088017051a4fe46c882f8818317542e7874b01822ed2266c9c5206d03064f4869b138a2db424c83c10baa173c3a580ed0f3226ac06585d70b4e286c23e80c108690756266808e8183030401e91b707ce01dc0ea40c196b62bfc60980c118a5286e24c8e8d13e3106c03a49ef9e220c7c7a2497f92fe0a7c51749eb85863f5a1b8c10306e2506a4f4c69b138a0bca4e8c54516ad037e793831301bd27164e883cb008e26ac2ea85cf13a20e141bd8b3b23f636b41d849ab8d36195c4e289ab008e17542e7878f13d227ac948838493d7011c1bd49e9935627460888074938b26ac08889c1879601d24d5c69b206e0e9432b4573832215ca4c6cf6b1f0a3e043a59382930b443498592d292af25dc473491ba5ca)) (q (ReplayFast.packedGroup 6 0x10942078f490b3e168c7238f2900560a7478981ff10a20f4c78186a7109a17a47748e47053a3c4c674920d033e064c05543d3824e4f342ad41ff8b8e09ec08cc319041642ec781402999d2108479d81191e9242f4212800f0026103c7238f29053a3c0478981ff1e6e00a418b8d151e0507fe2ec86b9272e233469c851b1b3e0f4c2c3878b29961cd43fb411999ce33ac19088ef0906214442c8f37219e20cc46e86bd084a391c0c08947134e002c08c811b1e0612c44fa84b70a0a1124273880504aa396a091c20902464cfa0e3c70b0267003422d845f20de04cc21090908267003422f845b20de1094761800d08be116c837813308c63d0408682931f720a7482b8043217e167c82787008267003422d845f20de118c7a080431f0e109485f840f1d86176483e818121320c84014908f001a117c2e383211d8600d40ff81c7203e16740998e68872f077c06541ff86420034231845f1e82116c837864711de216441984390236407c0ff8397027d07fe26d81811d8610540ff4439928e109476141ff8dfa29020e3c11b0d4e505a08ec8a7118a0ffc21c84a28053047401481810972071c0a0400d801a1b4479886350f62410c212829d1d6900363688f3108d64214006920d0da23cc431a87b103fe108484041ff8c6a1b4479887b10b8e0b247be81ff20fe109475a802f081e0a4c83d8fb507ae013c3a48fe105aa1cf484590bd0d72003c00991a71a720a1a39ec18111de0c8442941ff884a3ad4210840f0e7900363688f310c6a1ec421286d11e6211ac84286350f6237bc75a800d084248540cf81930b3e0a4c7da80ab80c607fc53d400d8da23cc431a87b108421b4479886350f623ad416485c721023df40138175081e0a4c83d8fb507ae013c006907f0e923f8416a826126a612c476a873f015620123a4c08502661cfe7be90151daa046c946473da102003483d46d1821a032c368906508ca08348424123824a048c9d346d1808642fc212859f1d6a043414e829320863ed40658def209e018c979448390ae241c42c803506421a9424186d08be71f0c2f9472ba692249a00fc01f145d08d6119823480a34d240284395a6920e5238dd34913d119362e2864c878f093c1e3410f84c6043a380d34916790e6e3e0839a8dbb4d244ae43698fce0da2361c7c31435018e031876e88171c04205469187ca3b4a073c0e728e517be12585ee8c571f0431546158c4e47ca15cc67305710f0624a83c08c231d9c6c3438d8ad20e32307d09f17751836210860e893f530424f460b943a3932074c3bb01d117ce3e38e2a87371b0c1cd40fda69203f22d6c5ad1665167614e912486d31d741b443c182224d1c1e08047138217cc16c807506f60e1437d8ce10b3917ce1e085b19382481a2cec9c5262910a606092dc8783195c21482d505b20f0408885b10f0a16722d8c42905ce011c1c2842905aa04442168e6a8b3b1a743a08e6a8a831a748b244298cae4a1c1d0920685c74cbc93e420595a639c45ae41cd84b226ba09ac0f9104e271a085c255216204d2084d3590a3216bc40984b302160b8a05ac1091f1610c472f8293053a3d4405a8f72835f1cac7cd4109835e0a8472f40b58d9a1a7c05a838721c610c472f83491a4e0b5416e82db1eaa16740848f8d05f200ac60d80f11a4e0e9c1d48db1040a1db476f8e311f1104262f8826f085102d669381091f1a173c0e682dd0b6202d20e6d1650be20a241ba938c821304241a4859d240d042669382d505b602d47aa85411dbe0f2c9fe804702122bfc1bd873f039916c62f8826f0c2a1d8c1174541814e10c49eb88651146108c7bc85c508d2275a05ac2d51eaa0b6c16e90e30be20b2c2a08edf079602142188e5f004e0bac69384291f1a0b149eb88650d3e20641d382f903be03c405a45419a4e0f2c97983a6887f1a741178074835f10c47c58111035e3e347bf829f1ee506be0d782c91dbe0b140e18f54835f10c47c5829f1ee6106c08884311f1610fc03b81af1f0a0a547a88771199a4ff4248906922dd10fe1a4859d135910ce01d84e0877b1a6c32b810d1f264eea1dac31300cd0e661cc86f085fb1fcc1748bd885ef151c2a042e1837e07a215bca9905f10a0e01b843e847f1bf425840a9981a2f745e780a9181508ee12c801b00f201dc0cb8205135d07e62b9816383f209642808e87042a011c00d81b5036e22bc3a591970472058c0b3816100f2196c212841b05f20bcc3f7874d047608f437385f305ca0ae48d186dd1d1a4e5c2d883a5003609640da81b700f2196c03f81df05060adc11f91db0e36342215bcb15175e2e8c5c38bb30ad61d4c33083b50c862e62141c1df050608fc5db4283a3b6305211fd415063a0c4c7b08d491d9e3d6416488d283f314040fc87391d2107e6280804703f2434c0db41f983f2182c30882590a023a1c915823f008e006c28087b904b201dc03c90af1d56289437a8a2f05e508fe023801b00f201dc4cc8259032e4e7c04741f9808e10cc1bc81f901da0bda0fcc259046608fc280926900ba011c00d8079042a3a1c21983790506008c11c841f28d61cfc305861101de0b7c117876103f10a0e07282f6842b0964280821505060adc0da83790c2621ea15bc2830a02085400d82b7036e1a4410a8501056e15cc0db42b78a020a0c10a8239056e096474381cf008e) (q (ReplayFast.packedGroup 6 0x237a402d32f183d20069978ce48f7f4cbc3df47fda65e46f23fdd32f20391fde9978e808beb4cbc2fa4561a65e15823e3d32f192d07d699781f48f8b4cbc656460ba65e182a3e0d32f14051ee699789f28f6f4cbc44c47b5a65e26d2383d32f0e0d1ec699792e483bb4cbc0ee47a9a65e4b2a3c4d32f24051dfe997877e8ee34cbc6b3476fa65e4bca314d32f0c511d9e99792ea8ecb4cbc3b24763a65e4aca3abd32f0f111d4e9978ce08de34cbc3784749a65e445a3a0d32f215d1cfe9978d628e7b4cbc73e41aba65e06aa368d32f1b3d1b169978d048d834cbc3a0469da65e3882343d32f1289198e9978c76809b4cbc0264649a65e2102323d32f102118f6997880e8c5f4cbc405461da65e1ff2301d32f0ff517a699787b68bcf4cbc360459da65e1a722c9d32f0c3915de99785e68aeb4cbc2bb4571a65e15d22add32f0ae1144e997851287f34cbc1fc453da65e43121f3d32f07cd0e26997838886474cbc191405da65e0172117d32f045d07ae99781ea83c74cbc0f1417ba65e05ea083d32f020d036699780d8811f4cbc047453785ba5112284d32f1ad112ee0e0884680e710940394271a65e09c431744ab8a8e092c96b914f2479120e189831d1ebd11d618f80b4887f2ed47bd8a18887300448654415808e0bca1fbc03d21750fae16e9206877735dc1f587ef0776130412083f705ba498c067912128250eee13187ef02ca478c1bb87bd0776140474343f7a65e098c3f78d7706ee130412082dd24c62ca44da43eb80360fac10a899d07610fae00d899d07510f4e10a83a887774cbc6ff8a7e875b094c33080d70eae24621b8d32f087d063e3dd818e86db4cbc12c8c7a86cb2ab409c8b9686671194697409b860e026c1be43258b8a116c9c8890c860701bc03a42e7818204ca0a8d32f02a108d699782d51cba481c1e683cf046a26d2169d20701ba0bca09fc1e7064220d440d80b700e204fa15fc9fb06e22b4a14bc66f1b710a2e12c825d06f509e699787931d0109de44689da84cf12e49b59338844b09dc7a642038d8a180a0ffc42d1b65078623e914082ff056c5ea41518232448a0a2c2f9008e26b2099c62527d904660888a32822f0ccc71040dd82220f2c03a842d1cd6099c080849501ba0eec32b83cb022201d42168795082e1fa4173848d248e124c023836d1192284428140dd8222037421089c081bb0f2c08c811100ea10b408b848d021a0b9c735827d0266011c24a8a7714d629b453187dd01ba21b43438437027705740064119822201d421684db022e1234173849504a20464735827d02662cdc5838b411b26491490d4133822201d4216810d05ce099c1dd83cf026504660888075085a045c246810d05ce099c1dd8119086e0afc8518e6b04fa04ec0a2854315ae174c5b58af8828b2d444368b0c8277044403a842d1cd6045c246810d05ce099c1dd87e9074a21dc56989b50a8a2dac56b4119822204340238941241a04ea08bc11907761254023826705ce04440868493091a0f2c03a842d08420f3c09981168277476c4bc817f1a9104ce8518e6b046a39744da411987761254023826705ce04440868493091a0f2c03a842d08420f3c08091030cae277491f879507420e943c292e51cd62b5c08c89b5151a2acc66c80de82331db47358ad7149e26d465c9143150a33642828c5f11963c9c33d898b03ce2bb208bcb1916162d3459f8a7506ca045c88184ae822f476c15393bf086e174c5b5886d136a0a6c48f829681d314dc53040aba1e603a2046c7a90c861f44912404b8cc60b4a013c0850b8a0f5430d81e503c2009c69b8e7707d60eb43e8889b01e6433457286630d12248411281170096080a02bc6bb08e900ae91790bf0022004c5584029801a103c79480291db648447a480570056108420792111e920c6478186fd024e011490a81192176054425885a31786204c284402b881e3ca42e384250056013c723402b881e3ca42108f3b011a10dc21292151c8e1684015827b10a2433445383ff101a0ee4237859321b6114c77b807f10da0aba046c4b709723cdc8d485a32429015e1eb85c7001a18d431e8b35011a436c8d18ee908de0e3c2f480571e061a9c29e40298052108479d4029801a109472380350b8e18d414e8f13005222c442d855b015602361668b348053171c006840f1e521094723804f030200d431a80290bba16542f48ee9011a0ffc25b84b91e6e12c47818317023604cc4378303064a05044188857051209ec16a8b34826720ac324408d881e3ca42f48ee9084a391c14e8f13006a10dc23783f721b62cd4436808d10a202ae477827b1e920c5c2ec8f03217e1aec00993cc811b436c77b840f1e5217a477485950bba164c86688c5055e002c03f845308a216842d78505217e12ac00780131e6e0a3469c91a680530604027803507ae171c6738ceb0c6a4f641dc846f096e12e425d90db1e6e2cd477b84b10c363c0c18b811b04f62014428885901ae0234419929d048e04ea006c635001a117c22d84630266071c7918029166a109472380ab053a3c4a055c27119d202ac7a490bd0f2e460c0088cd504f20a2a055c3cb069202ac76d832118ce2efa055c4251c8e33a40229215041616848f9809f053a3c4c906819f028900a6006845b08c6071c79181330b8e18641ec80291db610840229211242a) (ReplayFast.packedGroup 6 0x17ee38884e4873315ac2b4896d08ce510a147c6f10732147c3b0851b0bf60a3a423cac1108744549ad47d790862b02303c29f053a32ba173c65703871eb42b5821704461e8c2b484cd107631948c38a4c80c3018471681c31bf2181c65b842f05cd181e30381c31bf201849dc8e2c8387018471681c31c5210c420c85cf0d2a32dc6ef86cb115622dc96e94b71ac9070e3eb8cf3054232dc20d81c31bbe35949ad88b5296d1f5e3eb8dc3084a108c3038cb68faf1734461471f8ade15a4248848b16991b4e3d6856b042e088c3d1856918422d8c526886b18c913768619494887717149a7406180c213746e1843b19e611a43698ddf096a1b2a369c0610542106471446cb8ade15b4a47460f88b6527a21dc43b1c520184086869f053a4ff46d14607854238a226ec43b084638a221dc2a100c332dc0888cb700c210c47144061996e137467984251b8611a416482230f4615b47d4843b052a0a7c6a38da300be018421783cb016a104c18b924d00ce28d48ab86fc89bb13742128dc289bb10741088df8883b15bc2b5861908b61104867889b182d0a3e974828e882715bc5f0856909122f9203fc431084a0d2403f885310ae0d7c232820d12fd01fe3078349240e0e7c03f912305761ebc589834d06ce2c842098b4280ff10bc3039207083a122c03f84250692183c42b9415073e072412c81df14e21b4c05586cb109e1f240b2816709ba0d341b38bd281570af405585770b5216bc0b28fe48da7183c90381cb084a0d2442b9415073e07243a591970da6356c15e46d3883a01fc0ef83490d96213c72a843312fe464466846cb814e1ebc46946ad8036197603c807712ee311a307c607084a10741a490fd0cba1ab4217860e8d5b0d24212841d21fa19741cf912305761ebc958465da2460d7a307c34912f638d46b7460785e6107608880dd083a011c935441d81ba10740868495069201d4910842d008e12541a48aa925821bec85186570eae4af220ec3491cd60d24532422f883a0b7411741c989fa0722279c425036d0ece92194cc86d7003c00b8ef083eb0a8476341c9808e1244a2a81c90292051c1b581f512ce011c24882f286d707240c9819100e907261d987170a6a12242d9836b092209641cf83cb02c606d4279823902ca20141e38bb5170e2ebc5d98b9717461bb40e443c79516228a1d9c49110f50dae24884cd03f21b7a1afc84710ad08b62448419083608b2061c2cb01850b8e2188370849f471421a40e19586532457d40c38186038402383b30926093c171835f18aa190c246945718590d7e17180e101860ecc1af848d24324a4c4b18c0086bf1254322911085c70f1c02380e105d6030c1d98493049e0444171864506d60d7c246860686bf0d7c6864607849e1f7c9d2942b112a198447c8c29185a181c55b436b8fc613d437c840900ea03641a492be85c70f1c3f182eb01c2124c08884950786011c6078b73155a0dac7d78e270a6a136c65880750d961be420482e2878f011c07080c30766124c127849507862aa43078893122e011c2468c2f0cc2482495d8c128767124c24a8b7701c2011c562836b02220bac6288e270766136c62b8c450a6a01d437c83c718b21b2c20487e305c71e6c17186ac878f12544e78c10849f095c1278ac2818703841758b090cba124c24a8b590fbe011c53783c7112a23e4127836b16ae030c3698b5c8187011c24a848d16ae2d645a38e27247617fc061465d892a2d643ef804714de0f1c44a88f9049e19745ae849316ae1b4e4dd8b388cbb1b24088865d0dae1b644af87c10d971b5c36c895f00ea1ce495a86c48cbb011c537824f092a2d645ad86d30e3d02a60548b968a1f03643ae876681c30374070425b8fa225320c6c6870da103865b880e11662011c24a8bf3283606345518bf104a22f8c322825a831b06345fa8047155212545f98b8d099a1b7c5fb86cb0c86195c023838520bd06360238aa911a2124c023941b15c612545f98bf50fae2a8c5f8818d0a8a2f8a070cb8d1662038457183b1074e124c24a8bf317e21f743af87e3008e506c28780d91b5a1be45e58d7d1d75143e24a8bf30cba143c5f140e181c2124c5f840e196622f8c070849517e61914023941b04a215e46be825b891a39d2070c49517e62cc40708be30c8a0444023941b04a215e412d84f5091a01d45f4837b0cc205c4919808f03a2363248ac643246505ae37c867922c6101c746816b0bd2535a486c97126a645ba46fc78301b1237628986e091930b7417a48a3914602d418b806691470c644e54899a0ce0c847a982c31da1223650c8bb3171a34445d14859909e260a42bc857221106ae0d5912290af2c5c71d485385220a7c7dd484f85220a7c77441ab812602540d590fc908f211c4ad84691305211e148829f1dd211a47dd4199846206643244119a65e0462091d32f024515069978540822f4cbc08b4109a65e0422420d32f190d0c46997831087334cbc1cc40e3a65e038a267d32f099d20ce99792ee859f4cbc16741afa65e06ba11dd32f047520c69978b0280d74cbc035482fa65e33fa415d32f109d075699781d48cb34cbc32c47c9a65e1f22413d32f12292046997882e8b834cbc2e0480fa65e26fa406d32f123518ee997863a89af4cbc26b432fa65e0cba293d32f0a4d0a3e997828e83634cbc0d8480ba65e)))) (q (q (ReplayFast.packedGroup 6 0x103c1cb84eb09c632bc48c8c9889d7347c48c8d0a89c708bc1508dd6872f17ec708422f8ada15a40c088d50d9501ee0868001084a10842118043072e01ec14e8d99040e04862f080c70326067c2ad407b8002108c210842500f60e5c03086a50ad615b4271822f0242373a117c49b045d138e2078000872f01840008caf194a24642078c9880f701ec45393ad00021094211856d1942380c99d840f1b9501ee0008421084601842b6856911ae4eb46fe8e030e2213ac0ba893a8003152c43d8001072e00b44a3877500f60a74271407b80020e5c2a5802d128e21ec3ba807b108e387a271c06100f6138c38d8d9c8eeb00041cb854b005a01843ba8927125e1f5c03d806112ba138c20b8e148faf01ec0308dd309c6376a3bac07b00c2346c2718d22872f21ec000802b00f601842b58569199e36fc6db87750fae23a41cb854e8faf0184453807b1b7e00046db87d71b561dd42a5856f0ad615a43658da708fa30b461583691861152e43d8001005601ec030854b199e36fc6db8c950fae10cc6d547d788be52422a5c94d10f6000403d854b1c3e32ac3eb8d1b0072211e0628deb040e48023ebc00100c200dc20d8dd3108e10c470d454b8a9600e403d806109c632cc2178e148a9701ec030854b196600e43eb84311c49152e03085c90a95253603085c9000200ac03d8cef19c6152e232854b11da228487f487b929a0434015887a929b0004015894d12c5138e2e484e2929b00b44a64963821a333a497c6cb222a24ba4aec4171c192536086894780c21724015807b19de338c271c46509c6152a1eec099012e0f724a2c10d240908262188c948003000410693bb000101ae020820900d603f248dc02d006e3212435c56f0ada15a427388d711b6229c450886a800300ac0308ccf000232ec01b891b19be1f5c6758927086231f2493c56d0ad242540c0936c923700ac01b8061082e334c42388d9885a33aa062c60f220e4752000c02b0002336c46c80c519bd236601580610ada15a446c8c7d212a228446d891b09cd2366015806100721f5c2188cea800300ac030849b000120a620b8cd2818b00ac414820b1996031414e8c7c8de304144cf462b8ade15b48eb4429810e15bc2b5846129261bc2117c56f0ada08bc4568429124e375a214c56d0ad21c449ad84e52946372a117c56d0ad2430c46d94ad09ca1c44701402b885200ac21088f8805710a403d802b1b7e108c2128e25054232ca015c42900c215bc2b688d9125208bc21184251bae32bc02783ff115a22ac86188b7279e37c421194ad1c0600ac459846b1c3508be494856f0ada369c6dd8431192a013c1ff88b110b601d41178c811a0d08be899829306321b341e58d311ada049c315822e9253103c20c8dba923705d490648d99236103c030842911b21c442b7856b0ada15a427288d7219e23149e794ad1b5636bc23e935f1166353c23582c71b6e14645a5491b80c210a446c87110ade15b42b4891b1b4e139446b90cf118a4f3ca568dc71b9600ac459846b1ba5246e46c89198e2215b42b4891891b336cc21285fb85423292214c07b00c200cc2fd88d908521f5c70a8dcf108610ea214c5fb08520184019807b1236211c6ed491b8b92230c01984690876226c45088a711da4d6c6e3891b0a96374a48dc56b0ad214642c28c2091b317ec019807b00c22b0444d88a7116611a47128ddb08621b2c65948b38ad21dc42448c0e8ee315bc60045fb885201842e488c3006601ec2b7856b0832105c5608771114238946f888ed08d2152c23e85fb1c351dc603085c9118600cc03d856f0ad62b043eb88a11c2a379c47684690a9611f470685fb8a323012214c061006652bc03d8e070876226c45384291b96106420b8e030fae37f2214d35b0d960e667018431194101ee03083bd0bf601ec2e48399000200cc461871f295e378c31291390caa380c06084171b964d6c45388b2800315bc2b68cdb295e52b4000802d118e31f4454841b07fe334a1ccc061077a0e6434d86d31efe332c214842d085e33ac1518c7c885315b42b480c10852337c32a8cc30e2a18942728cd711ae433ca5b44ad89321dc42778585159e12b2369c56f0ad2246a1ccc0610bf601ec2b7856911b21c7c32b876d07321b4c48dc493091a30b2369c6250caa030421789dd119e3dfc3b884890da6146470d8cab054636523b8c499174a13bc2c587708e3f15bc2b484950e3e122c2488c07016228fa46cc69b00c217ec03d85c91186195c3b683990f3237aa2fdc4210bae0ef4030840f084617ec099891a8bf7108c20785d70ade15ac2b685690bf6373c6698dd7010e1c4427288d711b2433c49494b70892354c2cc90470b7b1db42de45fb884a15bc2b685fb26b6249e1ff804f195d17ee45688ab11b622dca5b89270bf6247c6ae49279aae247e34d84288bf715b42b485fa923715b42b48df11b8e379c388891997724d6a03dc56f0ada23e4060807b0862106464a8da7009e0ffc45588b70d2a4b7489c83dd9a9e52dc6d5407b91f236cc1de8ccf00c215bc6dd871100f6124c24483dd1efe1d2c5a78af50166302203dc56900f63dfc3a58b6714a602c4612407b8ade15a424a848d0cae30d403d8c3e91f310b42178dbb116b0a8464a487b822231f2435c3f307fd213e34693248faf15b42b487d68de315ac2b48461292d) (ReplayFast.packedGroup 6 0x49e1827708ae43c420b92e888af00842b7856b0ada30cc61a855709d509de00093c308fa4ba4010856d0ad212242468c19149602bc1058b0480af00042b68569215609dc9e187730022015c23e848925d2310a02bc4530b42015a13bc001215650cc2a580110d76115c8d4870504ee11b4a5e8277800242ac35d94330a96004422b91a902e21c140938137004208843d1856908fe1224a238a15298e17a426d80610dbe1fa456684f1156609dc20944f1802a008423484671c3d115e2b5856d0ad24c2c22b847d091213c22a5d433217650641d182150dbd13c69748c5c88af00042b7856b0ada15a422b8c3918664ab427890f088db114c96f862888171ae46cd43ab800e529a015c7830d89005600080150b82122c2058a811b7e008400a802b0a960eac2e0848b081610a42b58569189631442ac91f4885315a4607440b802a11b42e084071b4e123400d83ab004200ac2a581df1a0e00042b48db71456531c2a8916308161ad42148dab297236fc2358c0e8aa300042b58569085e10b464a8dbb004a22b447682a31b0a3dfc6df86df08d61db42a845c1a97a0eae010802b002a152c2b7856b091212442668f831b7e0eac61d8c050c8230f22a5cd070ade152c2448493180215bc2e0855d13f117062b780b3015e281a2a5d4bd000215a42a58aed03ce09fc6db454b891a15a42a589fd0abb02c4569454b891a15a40598ac688db00842b6856908da13ac5828c35091a30640578a4a89d715bc2b6849309122bc460180af147911b600a856f0ad615b423684eb0912155c61944eb8ad615b42b48c5d186a15642458c1918c6195ca5f8c6088db00540158db708da15bc2b684910912133412f86571806290c10743ab8aae074412f820e802b00ac1d580150a6a152c29a8a2b0002103c210846d0bb213aa2a5c3ab145615bc2b5856d04be083c0e8840f0842122497f9317186513ae269946b0e4511b629a80210f5a15ac2b6856918ba306461a81d108d6122c246820f18c2292c12e945f17f1005601583ab000217642a58421217a103c00880150be213ac21b855d0b8211b4244855708a111b600086c90f4e1e8c2b6856918c61dec45c846c8b831704a6b938088db15b42b48c19186a11b4245864118c115763cb800089d700043cb80010ade15ac2b6855d0db64e0435b85c127c24f7c275455d8ade15ac2b694d70d1a13ac2ae468d8002074466a8b268be3000485e8013119a156455c42f18d360bc22a5c42519560a842118e1a8a37103c68544dd8d9608bc45684dd1bf90eae2a58423084a146c01083ab0842108c20782a11bae08bc70842f18f2a0bc22dbcddb045e38521d5c423081e000421286c90f4e15ac10b8569195e32649ad88ad11da0a7c64883cb075632ac2a78ae715c611ac2db43ab8bb21e5c02b83cb0aca2ae424483aa8a9700842108423081e00042ec84250a96146c2f88caf19324d6c3cb805711621594646885b1f060c5c8998cb28be317c42fdc2a11c2117c600094a5045e4de46e5454b8842108c20784250042146c0f38e0d195608bc6e9451b990a0a8468f44eb891230ca271c40f1252106c45a4279a422369a015c02b04f108263658208805700ac104802b00021a7c14e82931b0a34c42f8913c84f300ac6dd82791169116634d84418e62000213ccdbb052a34c414f93fb1b09018600085d50c4a1c7c32a402ba4220002012d35b0d9632ba010c001005632ec0109211199d008622c8cd30042336c220806109b600ac65d80010ad615b42b48419083633ac63e89371136228446288db276e1394662870904e642ac36f814f125a4dfc87884cd12ad0086000802b19761164669844100c215ac2b6856900424cd40a7802503be17341f6889b1142433c46d88ed04f2139467187090a9e1db436f445988b2132e453889b24691166220802b197618ac3658cbf1a4231f2220c06102ea0a3e2b6856909ce236c450923484f300ac65d8001253e1ae499084cb2376146c66b860f296e33bc66185d50f261efc34c931480c300ac65d8cdf088231f403081a7053a332a030ccdf11b200041478cdf04f233bc2328ce3082e334c2208c7d0d9622b48618585005632ec0308cdb08b2140c97490ab198a131e358811f1e591166000873b0546332a220c28f19be09e4677846519c600ac65d81a524190a3e66f828f085e31f2147ccdf085a33ac574889b114e1b2c41442798002175413c8795005632ec000929f09ea4d2a13cc0010baa00ac65d856f0ad615b466d8279182e226c45390cf118a128c9db84a50b3216543518cc50012110413992892866101466b94b90dc61ccc3af863d19a509e6000827919ae1e549d9800084f300042ea856f0ada15a421b845919c609e42c2879327c21a3434a869913aa15746168c430c460a3a1cbc5bf07d901862c280010d72105c669935b115622dc0308cef0c1e335c6ea8519270a00742ae84c70f161ea2030c5850d721e4c3fb9387235e1a3430e402b8056333c0308c7d0836334c2188ceb00f7210c63a40618056333c2b6856900c2334c20b8cdf0302139c46d88a1126e106467540618056333c365822f114e337c44d8c7511b100ae212840f084231f4669822f19bd0006030802b000201ec63e4001884a000203dc02b00c2000421182a119d50186000842100f600042118061084a)) (q (ReplayFast.packedGroup 6 0x117c6838dab1af2000435c85d12642148c0f186e080070014001808b00d61194459408b8b8a00b480886ca80d700546508cab02123272001c56f0ada171422d860f0006433c1ff889b230900960028009004a36bc0358de3083a005408680a71c0e4eec34d82e680d700140128015013201ac8918ca080d7001400480251b5e132c3654025801223e4217806b004a000435c86e10e761cdc3038d9880d7009400086b90bfe10bc370873b0c0e0a8464840258002174403584b5004901ae02b80010ba2175400a8e25038e11940848e1a80af132c9ad4009800217648e28014800b000424d8009000a015c9088d17084a1374652405788420016002806b00ae341a035d495118e22a400480051b6607fc012c42f0049015e00480051b66126c1fa801500d6015c26388c711521b2c2178c9480af00540208137000215ac2b685691ada42ac093943321764ba402b930b03923172004c0050012231c454808b018a341c1178c9526b610c46dd40c58012231c4548423084a0092045c8c711520014000921126b608246dd4009800a15bc2b5856d292a12942518009022a165420288ad11b615b42b484e702ea015a030c29b19ed015e00a8dfb002a00049a68d06800b15bc2b5856d00ae129425180050115015e2b7856d118e430c45488a107fa0ffc2c783f2804316441f6401580ae08b410b8021002a00cc2b7856b0ada018425284a3011700242c8901107fd018600a822d042e0084019856f0ada231c86188a9114239ec1fe4057845a085c000808b018a01842c482230b0a015c00a8d131bfa08bc03d8398845b000404580c500c2162411185870b0a015c00a83e5004215bc23e85d30c7a106c1168491150209dc6898dfd1942381c0c08469155509de0008061018a1244540858500ae005401082771a2e3854234949884ef0004030808b08fa03142488a8100ae0054010856f04ee13ac69142778002018406284911502106c00a8021293252942348cb2844714644098526842f005404580610042000424484910e62376c2348770818b022c03080010ade1224248873109e23002045c08b04ee015c0108015006615ac2b480c51bd6343c0f3854d11da22841f440c5811609dc01080150066526c867889b07d1022e030808b0aaa14d400a8021042e1174a4d90cf113646fc010801508ba018401980010d921eb43d3856f018a300460a921d091e304210bc061002a00842b782171bea11a42448c00842f018404585551f05022e0308585002a0084000856f0ad615b410b845d08d237d42ea8793188230ac045938b0df21f1a10bc56b1819018610b806104fe000210bc0610042085c24a848b0ade15a45798c07015e28fa10bc56f0ad2088c6038569042e088c0108061091a2ad2111c00104ee1cc42784217842e1234a5e421780c200842b480e3958e2cfa030d4bd00ae00541f280010d921eb43d5856b042e088c3d1856d0ad20184515835d09e2308460c81d11cae038c1078a3704ba104c5e688951126209448b848b298e101c6118c250daa1a249d884db110d0d76178800080c352f400080610f26115a045c7930baa125434c866d0d2e1d247bf8e5880c3000404594bd091614d40ef80150042000436487ad0f4e15b42b4855906ba018460c8c23184e101c1d58df5243a16fc46143ab80420054019856f0ada171421d86431186226c46983ab1b8d0d762ac94bd091614d42b4847d16d2015c00a80010d921eb43d387a30ad2348c6ed807b18a2113462a4057802a0084000805706ba10a422e846904ee37d43c9844a88af122c32b444b84161592214c35d08510f8e86084c686bb122402b856f092201846004277802a008422e84671bd5018600a80210002117423484671bea2a046f5405780ae018400092df04ee47040a742778002018402b92df099a4bfc27d86de844344840e4937e81cf471c0a740578ade15a4616806108b213c422b8057000215ac2b4847f090211f4073822126424ba45ed422188ae04dc00086c90f56085c11087a30ad22f449748a5d2216148c29284db0c3a2a6c1a48c250e3a2aca073c47d090211fc030845909e2115c09b801507ca00042b4846d2642148c29280e7089627241ae84cf04ee1be40f183e3007a239a267c5691392115c00092c507ce2e042e888e684ef15a461280010d92085c3d1827715650d7609b80010d92085c3d1856909b6187454d8c2506ba2aca236c47d00c211642788457026e000436482170f4615a423684db099e136437c8c2506ba13dc55944cf80c211642788569026e115c23684db00021b2410b87a302ce2acc1ae84f5184911b62b5856909a2134c3dd82310a5e312a22bc56d0ad23062030c457091215b42b48c4300c2115c23e80012786133a13bd0e106b901862548457090211fc13b813700422a6c2a5806108d9152e26d80010d9215ac10b87a30ad230845598bd10a3e0d7430e8c2488db000422b848109522a6c23e93c300ae005401084691bb6381c6bd84c7118e22a4365862b196634846a14457a97a015c00093c308da115c2c284cfa9ae460a236c4570ba62dac23685890b0e152c4098889099d11b60008015004215bc2b48c07083211a423687930c4a1c7c328454b802a00842b785551f06106423684eb88d23002236c021002a00cc7038d7b1c4a131c913839684ef) (q (ReplayFast.packedGroup 6 0x162c24c41ff8f2a4aac59a86e10b721e343c18057104e07fc25b8a870bc644bc44d88a7267210bc33241ff89921c1a0fec4890d760c3400e934307420e3c3cb8985032a061c13984db0f2e1e343c181fd128245fc0ff866d118107fe26d878d0f06015c30e882706a213248038e8d0d9907f622a88890b4220420eac46108d63ada0cac6bb032a071c1874195832a071e00990bc832b0e842ec86bb04e6065428b81950d760c341d0838f0bb243ac3cb878d0f0609cc26080571c261c8c19c8ee102aa204c93882f4832b1aec18685d90f2e1e343c182730cd213043e58e12830f04dc06541698482450a09bc6bb07460c3c9e083a5074650cc35d87971a7a08ac745830f003a04dc6a091a30616015c19c82b6826f1aec1d1830f0616006400e878d0f060e9409b8c4d0662135c31d82b701df0b7c0778dd8826f1aec1d1830b061e05a41d2813700ae0fac1a2413787461aec187801d061604dc1d2833905f2448c359418185ae0aea09bc3a328661aec3cb830f0026006413981cd0f1a0e9408486bb061e007400982730f9642f4160894112f6401c59c40ef8cda03ba084c7950dae1b6409b81088263006c3344109826206043cb87830d8a1b6402b87e3030e022437c84c1074a13340ca8075084a25046f48109200a2ce20cac13103021e5c3c186c50db2015c3f1818701120e8c26086f9074a13348d18195289a37820e1d0bd00264e5a0c3c7e3098207f40f98187028e0524167801b132622f4013808e830f061c37c85e70202240c03a4195a4d6401a0c3c00f002e0064167937e83070134401413183021e0c1d286d70db2072c09886c500120be4082807483031e0c36b86d90c3a04de0e5813185960bac4af4109869621ca07ec2d921e503161198797041d009e0c98191032a01d2000c001004d022e000929c80f70004422406b8002201a030c0011201015e3c688de80a31e5c515403f807e42f2012d2c106c600941dd8b1e805b090c3da402b8d0e0a32012cb1125820d8c1a983bb161d008e1a484a128ba2aa2010c16506d9005665387628013006c36b86d90cd200ac3c186d900361b5c334861d0fd6006c33480d90dee130434d80090c661254219807480131bdc24a80971a56448c41b86b2800b074454a4003a40e19d41bd4001800210640024001800600046e7842d000b000c0048dd705420012004c0050002105c2fd4005800a00046528003082e3262002c001000610bc20d8dce8003000401080150012106465740018042001400080370ada15a41cb8023114205d40c0818311b632444f084e48047001400080370ada15a49b683968043106c00ac003001232640028001051e05d40c185fd1b110026002800103020a3a000c003002a0004271934d1b4d00160018009000a146c6834005802a00140fd8021003a428400a4021802a07ec011801503f6011c93640058012008400a80050036009401681f1009a25da016c009000a011c00a926d004b00540008093012a26a429e90ab253e4d341ee8daf07c635b2011c0fd0029008600182790001002600a800100121ae401080412352009401680230ab6059c10393a280470054020801b02520884011402d84ca097c9d14025802a04a4016802503f64282016c015003604a402080eb2979009600a802504621caa012c01500021ae48d4804109b6075429e8207093d008600a810d0012136c00a8025190a00b45498d2300a214d4010806a80a3005426d802d1526348c2448d1b08ca1dc2016c025190a000c68584db002a15bc2b494b5005a348c7bf8131036e340c06581871076115c55d402da97a000c685856d0ad211f42038d0f08b63062010d019220e183a004c0030012342c20d8020804b000c20d8d0a804300240018d0b0042106468f40218012321448d8d13004200940c38d02804b00042b5856d126e226c46284a5098e045467e9399065a0182004c015021a00241478175000615b42b492351136228486788c511b623b42728709004a10646e540258ade15ac2b684a50946002c08a85990d46112400a8041000215ac2b48cc1261a483c0ef876d0a9e13846f54009851e05d401280150ad615b470192351136231400440218ada15a4273856b0ada235c46d88c5114200842514025805a009400a8049808e1b72016c025002a01040288d250029009600a856b0ada15a40128ca1246a226c45088c511b61294273811502ea37ea012c5bf0ada15a401683ed1142236c27381750009002625281151bf500162f08014800700941fa8003001210d40018025000a0fd4000856f0ada01ec02b8e031a3e1ae48d48a5d011618ac1ff83fd1a7e01242ee828c8117132c045405780ae022a03dc08b00060094062807b1c210316045807b000600542e6923510d6226c0ba88a70c5634b469f408b801200946d980051b5e00540458c95045e4eb4683408b8012000c6dd935b002a22ac45b83dd2245000e0018431011632cc00a810d001236fc36588a7113622ac45b8015018a37d4a5b8d611b9a010469185cd2839031601283f5002a138402085b71a45022e0018015014e1a5c22093550da6070c06540038862000a035c0151a1e042468d4003800217440048005002a000c6d78c950d721b2c45588b700d636dc0848dab296e353c13886e080d7002400a80251b6600146d788b3045e) (ReplayFast.packedGroup 6 0x433448881951ee20434768818f038b44b423c8ae4821b071c7b281c51ee2074c0868039035600ec218822509c23da41798f5705963d4c1628324835739440d582a11edd074e24a8d2b038e3d947b681c51ee2119434f8f6f0cfa074c11282c501f63d4a0e2c1e11ede06540e241e1832a29920e9c5c521fe227c48885ff0c9a4eac7b48f53059a08920e3c4231ede10940e2c2a11ca106ae40a8e50832b06542188224832b08d47a983bd1da20b0c29b81ab1ede017c212869b032a48fc32b86230c4a0a346d68799215248da0d5c11124561a5c932916504260b7498d84c0832b1a6c0ca865483331e3c3c286d102d20ce416e8752832b10bc0604191858601f47a9418f846a3d4a0c0c2cb05a505ee1e983b082e7473c9b2818c82e30a2434e8e0522e5051607e826882571f843e98b7a81d30e94074812b003605141e4862e828b0d240748109028904ae0748349021204ac0a2ca85074a49aa095c349074a0be40888a6481d30e9455440c98f021e2c06c40c784c60de427c8e788153089c838409f93024172049c03d0bc20414404908d01260f9a04acf95052a3fea03ec91f0d360f0481b86570c4e027c30a83cd011e0f041d084bf0022066417982d525ba173c735404184c601f40da8239002a25548d885ab0bf2167c91582e900de09f409781bb126201042cf85ab037624c44d28bb50dda2df45d9835b054901f602f81a50346064400d807d0dd20e7c77e407d8346064402f83f700fa109c143407d80be00f40d281a304c6006c03e82db0e8101f601e90ca80870e7c2d6404189b6005498e91b10b560b6c13189550796098c26d8015046e04bc1e3401584c6059442f40098bc6099a002d239058a2642001c69f0fd603a400184952782032c69580410036001403a8435049e031c0218c9f0b3e4a443a28b3b01922664146828b0126023c15b837902e5001634d87eb01d20254001849501964f04695842500760544219807d1b9a00548cb880f130e0eec10a800912a64e5c00293e100fe11c405440e98006010434791fb115e0544063c4350bb2093a04ac7f10007025402084210a021a4c34d90d90e5e1d0c3f5801b0d821b34174800303d6063c24b4095884212540d58d2b0d66218424a81ab0d661a7c69580150012025466a9142812b1a7c00a800905d2335434f869b0fd600543938009092a06ac3598d2b09b60a341dd83a9221e1ee427d910f1946446c2388bff01d22b5a00ac4951a561fac3a5801503561aca034c747194e1bec8b94065892a032c3508693081e01a4032848b082e106420d8041012a031c17494cf0709031e24a82e91a5626dc20685f70c7a031ca668db50705031e11c87ec812b1b34034c41b14e5019620b841b00ea081c24a8120808312540328041082e122c03490b9274e031c4018093012a05eca3a40698916105c032804103f607c40c1947500d208e40c9883280d312543804065892a4f0420d885d0916019420b880320d2002466a840d1b8a51d43f5812b09221a4c06c83cb06f643c48d788cd0d160ea2032c49500d201943b790b8826f1a4c06c412b8c520782090c0410241044e17b8a510a762952080c481090d03f618e847481df03f42b8801d03021e22026c09725b500b601686bb21d61e540b88195255624c4077804d026e04041fb8113028a49741e68013025606d432441458d7643ac0168171032a4aac49880ef009a0be4903802d092203bc3ca86bb21d605c40ca92ab1262013409b83a7060e507c08086e10cde015c382833910ea01e44a94113820203bc1e58331240e0514337805682031aec875802d02e20654955893101de013408083cb0662088402b4101805a01d2026c111086a044c080848d009a1ddc04740ef84e61e5c3c68795032a1f2c0b8802d0d7643ac3c18da926860e8c1d082090d760c3400e9343071e261495580ef086a07fc90b8941167212845f18ae7181a0afc80384bb06fe49dc60740ef8d760c3400c801d221a36a4077880b0836134a077c11101de503c15b41958db200b43c186bb04e606540f1872506461ce44af81c500e9065636c810902e200b43c686bb04e606540e393430742085c35d878d005a05c40848195038e0c343ca86d9268600741d0879704e6015c4c982f9091618420e3c6d9005a1e343c186bb04e613048b68750832b43ac08889c1086a0e9c0ff8113020212341868183065e1d320b8c02d0d761e343ca87830bb206540b881c7061905c608886bb0dc209cc260895f0b6100b601681fd09b61aec87587970f2a03740ff810d02260404047817106764e5c02b81550926108444481d2830f0ce4121402d830e00b40fe822d04431a4c17c418784424524016c3cb0d764974095801d0f2e0e8474582210f2a06540c381fd21d60f343c48813030225043c687950f062ce40169006844307f411083a104c60dcca19842f28b908860fe8795026e1aec875878d074e0884111822d80ae0ce447582f884471f0c34988c924cd088640085930d263762016c3490de61bec79a83cd0059085e33485a68413198c0c341fd8d760c340fe81ff822604043c441fd8d760c3400e8797221a43ac3ca8187032a07f470b8b390d7643ac3ca81870f2e0c3400e910d032a4d0c0fe8e1707420e3c855878307de1a44104861d03fd082635d830d003200740778693148e))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e02382e6860718a42944091892a024217dc2010f9102960cb80a485ef51241df42eb90a6256a173c22b0cb10b7e3f183de859f0594213426f84de2d920d8c1050e79067e0cf81b083a3135419c81d0858720bc62f409f813e0a7c7de42c180a60a7c1488f4e816b02d4033831511450a961e5900685370f2c788428f879600e2146c3cb051706ac4e64171949e05c2112c01b044a01e4553839c850738cc50b427984f2085a059c221141e02cc4ff4279844202cc50040299e8e00a40eb4277a50a44c2139c25524c109c612585470c8624543d28d5084b72b9c0a7825a84d307cc04742678df23a243f5840912d61b6433480d884b70d940294219870a0df4132838a838f1b0c11141bb8c82096a0dcc105019506be7a182c31fcd06663f18783029b1b642cb4143829e448409383f7125634540dc4141a6e61f1209fc6a50972129a097c193033e023a089c1a30bf903c62cf85ab0dee06ea06dc66f0cd619b455e937c8187030c90340b79d2a02dc74d846508ce3a7c1de8e38816f1c2c8899060812319bc33692a681171a6c24c8087885e2a9201cd0070d36022c01c807321f60b0c7ea808720ce1754637840b0266185c7e88fcf197a441c6414087a00e024403990fb0072022c1618fd508ce1734019896d1136228445390cf120e036c4f580b70c2e16bc3128fcf010e320c2238fd10a0a03c49f78103096e1c44221853904ea1b3a05bc96d1142241c23382c30d36044c08180c1155e02dc3298fc1052a1e143c7827324963e3a089c2c3085e0a8473940f1a352131425b8fcd085e4cec73940db885a173c0998fcf010e25b4450890711362314233810301b63f4428386a5094612e420c8fcc81b7173c0998fcf219e044c30b85af088e03c428286a727de036c7e041138b9e08643b687850f1e38241c491f11f8103c62e781331f9e433c2e683d50d36111c42685050bba530c6e883191f8249fc06dc4190df902de35185bd23f1024604881c7200d024602990070d36022c01c90fb012217341618fd508ce31c445288351036036c8338899123a04fc05b8fc11ce603c429b805f05a610bc17c819905b603041e78f210ca60bec98740db80a60b0c7ea81e70baa04bc7e0811b062e119c0a1409180720b0c048814d086227aa048c2c314b1022e88990068073401c34d9103200e3bb40e38f0700723c5c2e48f11011603040998f0b1e4e024430f80db1136228448390cf088e044c49285051e1a49fc4f886fc82273c1c78b85c907aa3bec353884d0bba27347838f170b924cb43848f4b0d05036e87f8f068117401c77681c700721a6c04591391e260a842178e3881173c4478b8f070d363bb47858f270116014c30f8091182e226c45090cf120e111c49285051e1a04a44fa84b31df647e43b68e08811710bc7838f17064219ec0d784bc807317540998f0b0c3e024434d8a81038e3c9c788877f1e0e33242e680390f2a15fc1338103225e226c8678447088a2494282850d1e1a4c84029808b025e3bea045c0390b9a44bc452883511360f5418b811b02820a0c35e80db1abe05f4088808b1f06044a133c61d0d524d2c77d87a11e19071e34d8421038d097e31494130a51093e196807703520a1c16d8841044a0c42121c5131c45090634d835e825f1aec01686e281bf037406f87e90f320f345c7849881bf3dfc097862305e60b7403a85410842037a097cf910caa175c7bf80df85e60e94065807513ba0b6c16e87990f0a1d4c1e6812f093212b44d991c709de31a456b852b0ce2037c29f41af8d2e45943848f3d0eda06bc03a422f89d2489c91a422d84c600541778a46844b01dc03c89de84470f2c5754221815e157210bcae71c5e2b4a10ac14f11a2014a109d2f5029e014a104c6570df61d5c542410386063a64212810320a6085481683031d32084c01c811105e60b2c16a8fd321ce082401d84e1064a40fa104c10306063a641098111042a0bcc16a8fd30596414c81685cd00723c3c104901a8207084c1818e990206085481685cd007204440998235077a0bcc81f8fd31e1e0b2c22e93911a89085634d83031d32084c02f869f0d42203c10b803b092a122c2488214842f084c1818e9900be1a7c350880f20a6125433e902d0072122c248821501f613848739437207e116c73b42158606401410486ea84270c0c74c843116c108261818e99084a4c7a0ffc42d21c607f6218807483d70a9c8aa847083c30c8407e806a83a7041432341d181b20e4c2b841c7881e2a0c5528e61038e323c311865722ba011c06e92b70709071e212807483570c7c1da412f867204ba0cacd8116ad064604b82b6831f145405a414b8d3a07442fa413584aa04d2086c14b132d02e6388800d25d901ae03584251d4101ae211805585424172029c053038e3d92029c0531ee2043488180530d363dc2029c10d00a61c2c7684053832a3dbc1508191035600cc0ca8f6f1ca2106c7b3843b114a206c44d88a7219a178c23485c51a020a5411281d30802001c029805511a602e412380f9103a01ac0df93d7031d074e7b4846f21b63d4c4368ae48357394408685350356106c7b341ab810e11a401985c50876234c44d88a5219e206ca4693cf27ca0704239883e832b10c45324191859206447b8410d835604340ca8425022210c41128f65054e505460b889b113e) (ReplayFast.packedGroup 6 0x6ea020c0f106161f74046801f2836028c06383a1008204d410292f52426100c47b821b10464aa209ac30b014603c400f80c70742010493a8134818f031c0b5941b03322e1c5e3815903122cb20ccc30b0fba06fc49e8cec82d70dd427a864a81e3028c00f8a1901e20dd494a828281e32864a0d8a23069e263c14140a38146282413a8a188147007ca0d80a306160e7c1d280f1026a150c6764135803e506c038830b0fba1fbc5db92951eba312427a81990bfe04d4618816b05e5066627a87ef1092205c4c740f180e21f7490988f3121203c48598cec81e32d745968a3119d9028e0468bb104ea2d5a03ec07d0071023600f941b061603c40cc808d1492093403884fb091233b42d98c311176313a046c08d06161f440cc80f1003e33b4051820909f612242d98b4716aa11dc49092f0841333b4a0d824d016237dc2448275174502360cc808d073e289a046ca0906161d5424489b3147614d4330808c833303c400f941b061606644f682090fa2082c2448aef19da198406b864123024aa2105c30b003e506c078819904121f444f68139061612245d18ced065219846ba4209960204e45db4199803e053c07883cb00a6066494a8bb68333007c0a780f104122c5418586430331082600f83cb029e06ee94a80528333195c06582bf1db903c61e58ced099a007c0a7941b0616032c15f80f113da0a0c5048a19069e19145118edd153a10b410440f199da506c26683a1057e031c12280cb029e06645c1881f229a03c48f082e1165903c60788275170d066627d8ed681e333b41228b83103e453491e85351365007e1bc80f9003e031e569827515b501065698b01043a493a00fc2f3003e06640638b5d149202b41bc850100ea0104107843110b1007e280819906f201d4020843112d6082c07886d9003e085a0ccc1df0331031e0ef80c70333522472a837909fe0eec3f7807500ee10c411d8198818f0eec18582f30596031c1388a4516ae091c05681bb19d909c63aa81bf25ae09c46a884ab11fa23c4479899b164618dc31f8ae511024534484838d10c64c0c32f830111fd031e179876d03be098c3f7830b05ae29145ef8b57048e0d040568c4b1bee30b406380ed0cf2142474742d785e60c2c2a383bb06f2098c3f792d704e223d447988f716462cb443c8909122e2c541a6831505ae4654364891316a60c6496143158bfe14040808075232e0e3c11243118a8a33b2185c30b16b10c360618f92861709d45d94309804e46aa182c0c314510b5e3ce87a50d110b0e01390ba85731a2c92d83a6856b268c013887e853717bc2f68fa48507053c4f6805284f3009c310402b85b626a4015410589161f12026c105009904d606b86610269058e0138fee8123024430140f9804e058a03dc0f9104601ea048c30901222012134c0272999093e0618f7e83330afc42c41018a0201d403c81010a0207f2080c50100ea0eec98d80770476006c8cb88af0e96144c4a982e5003a08cc177865d0dca0e740808d5b033220b410b410182020eba11dd22b101d066603b850100f20eec30989b905d219bc40786f7033208ec115888b05c908ee32d8741036a08cc16b90ab12c9085e03c801b0a0201dc17c82630e8203b424c419985720ad40cc83ae83f3009c0fc420f85e600ec270841b24b1082e1bc842f0e9507ce167931c83bb00f416193f8831f0b245b740dd81ba10c484e40dd81ba0a7c82f40dd8862427406e82951f7d037600d93fb084a41e42fe8175049e063c03340c381ba030a0c6c33d031906be14f829d1c8d067e16e87b4832b085c13c8282816b228c18f80b48147028c5ae86411671060e0ee81688113009c12c820f0c420224119823a829317fc0a3d007046a0baa075c3a7060a0ec202ccb2f1c8a278c762404785423ae2021c01b06d5009e0a38149004e010c3a78967073e481a021c269033e009c0a3814904b2011c0f9808f12ce0bcc075804313721b7a021c0eb061a009c12c8147029207cc04789670aee016410382690752011c17982a5033e010c18892c9035626e45da835b16f903ae13483a9061a009c12c8147029207cc04789670aee081c02c82a5033e010c18880eb1516082c186802704b2051c0a481f3011e259c2bb8059040e016c134830a81d71f0c3dd820b061a009c12c8147029207cc04789670aee0164103805b04d20ea41e781c9018e158451682751735016e0d782c505923bd202cc147004e067c0a4825903e6023c4b382690752010c18892c9040e082c2bb801b01d60c340e4805b00b21fbc18a87bb0f861be40c18561145a065414d8fd5207241647d390491ff2186c04285c700621ac48a84315828e009c0cf814904b207cc0478967008e26e4179405b828e009c0cf814904b207cc047896704d20ea40218311008e0bcc53e89b9008e051c0a4802704b207cc047896705e609a41d4819f00860c4453e80c7079e082c18681c900361eec3e18561145a065402d8977117a26844bf405b80b60dc456b4311a59a499a134c027028e052412c83a5240e259c134419f8796051c0a4920712ce067a021c1f304b2324c02187fc861b051c0a4802704b207cc0478967008e37ca0e3c7bb038d07d60fa90988617072475e4307a5da20840814305a3a20c120a6c66f12a504063f1814c81ff03fc08040c58456031208bc231022d)) (q (ReplayFast.packedGroup 6 0x42c1e5849100461a6c24a83a1005a1e0c055816d1356003c16790fd0576032c0e987af14f1032e2488502801f0ba4034802d079602ac6e083a113561e0c0b683cd09220e943f280750d66060c3da816903b2003c370850322421442055c69b00d2042c05586b50f860f2c1d287e505d20f34527878307421e5c248802301961f0472c80e91cb20342074c7fb01d2084c533821a81d3043414740d180ea006c096807700f230dc482897e8197122c05580690be61a6c01183cb074a0ba41d087970fca4e7415e80cb02ce0f3452786b3092a03440de81b481a30f2c1d287e505d201a4055869b00460e843cb939d057a032c27b85f281571f940348783026d01a634f80688123063c4e9406981220f2c47587e500d20f2c1d2826305d205c404883a1085e033c89085ad2285024603483cb074a098c174809100ea00f424a8104812301a41e5874b0d360e8405583a504c60ba401187e5092a00540488a4f016a2ed40ca8683021a29f204cc7e50916143a034c2e901321b3424880d10a061f9403488ea81a30ba436683a5079a02641d087e51356293c475409985d2026434d83a100461f9424a86cd074a270424891b521fa0aec07480b501a103a6349857081a31d2c1ac898d1de64bd2065c975200e084a04cc2e90396053a011c85d041a12540658495004602641a480a70fca1a6c1d18003099a072c10081f7074a4f043378381070a15c44d4816501a203b430482db068e06b43dd86ff23a2042c3db92d50d921a6c24a8e69000a03c46c640998232362a011c4950046008406540238fca125434d89e501964f0403a83a3000613340e5820103ee0e9426d84210cde1acc2b882db0ede1a7c07487ff016a02645af900d004611c2074c783031a015a04cc69b0ffe176c3ad875d12fa44ec746408b82ca0084184407f841e392202ecfb712e9000604284690b8a000446940218116096407481cf00ba01fc676802700361a6c03c8425085e122c177865d0042007404c839f039a476c90386a10d26174c26a822481331a6c24a809881d3125404580e905d233b4013869b084a10bc2188015263a0bac42b835f08ca39544bf40e9885e052c074808b00ee125400d8079133201fc6768259004e1a6c177865d036a26a41f090ad0bf210944b981e10133026472a8470829710bc04584950036197400e807f004e0bbc03c8ced084a122c0c8869b23b6436c0a681cb075103a6045807719da1fac074407f99da022c03f87eb00ee03a63098501101e1094001824080ff01fc0a5839f094101fe0458259092a01fc07481f324c616ac245880c80ff01fc074c08b04b2009c17480e9094101fe34d807e8297022c12c802701d3059464d408b89221a6c24a842f01d2040c0fc82e904ba0e7c87e81b105760a94045814b1215022e07481f904ba06c424a90fd05d21fcc34d8431084a122c0cc808a83f3125487e8d8b01d210bc248869b091610940fc91db0116436c29a8039263107e6081849121c2052e3508431020612444248de881d310bc34f86930d4207c4350842508361a7c074842f0d361254174825d073e43f40ee81b105763b4c0fc8817029601fa0fcc69f0d3619f453c8b351de62a1c1f787190d7d07c6554926b232e13020f0c10309221a6c803890c83a7040c80389d881570ba413180aa81df0e3c07741bd807a1f12086cb35053204320ccd1db06be114428f8f74832701240fd81f103a5058605792a482a7009c72b40cd82aa007430540c9824e0742036c5730a0213cc036804501f20fe2036c501084a033201fc1e100a5004e0fc803f02c210842128269007e004c036403f8fd600fc10f83771a5101b621287eb043e00fc0cc8377221a108c21090bd217e1d148c7848b092216843618e1d196900fe211821f003600fc06481f90fd610940de8045004e069c0c99215056a054c8908b3b0922157c207848b0b4200743b1845300d906f610f803f003603242118425037a087c0fc8379069214d42488bbe81931ca439a85d90192144c6ad8cd50b6907e62b9821e807f108c01f850123f500fe2ec821f0e761a4c3de9215007e42f40fc918f00221e5c55c85650ac614cc2448764843f108c280874b0bb2183210ec2911cdd086e9948212842f474463982de81c3053c070805283db19140f640a39d3e3a540518e38841f0a847a3420b92661bec085930882bb0574104c00d23350816320827683d3081c41541bb8ec230da0cdc2c32831066602282c2831711a43fc41899f963bb42348fd882ff3b8c7d584691f3d04461538f270c4a233c257808b82220a9c04582a71e4e1894217848b018219520b5c31d06263d820adc1af0cf5056694a92b8826b18c49384017802e00449fc410b886203de53280f38d3e066a078c0f104a6095c50640f1878a225441280f7141e28341598a0a818f035c08540a387f639ca020c2f9003f03c4046801f2836028c1858041018e03cc56d8af714b6056c97e88f5107201c42ef40f3803e0234051941b053603c402080c70616053c0798139175a137c97e88f71046355497a40f386161f74a0d80f306920dd458e817f175a06245a940f3a836014c07984df252a2eb2079d41b25fa23d447988f71072453441192a90436087c0c580f303d1031e0a780c728350106051801f029e0234a0d8041018f2bec5d881390796) (q (ReplayFast.packedGroup 6 0x3a5471c843d010a0b1c31a893f1e5e028c0c5889b037e433457280d5107d012e71c8e730c360b1c31a89591d2a43e4472889b0cfa43340c08ae4806718d44ac8e3901da09f474a80330b8a44bc44d88a5219a206c05982c915ca2b442b380d50096091c4e140ed8c6a256471c90611d2a1fd4059c2351ce501fe29b81d0809f2cfc5a2810d107a2caa022cced008a07241224045809e011499384fd02ce04840d1807e808b048402784fd02ce3c940228107092215e40ba80b3083203cc7958dc9212a228446d84ed09ce1c2425b84b9030a46a479c40b38242013c27e81671e4a0114083857902ea08240598dc90e22425456484ec816713f40b3812100db03b44a0404f89fa04840368107008a013c0d1813a809f13f40b381a3092209940e4857902ea10640798dc90616190432285cb052602cc027892304063b92059c45b1dce050c77f404f9e363c6478e804f09721a94273811d11ad01b6993800d0542011627e81070242068c0b38979242201147258e49081e108c71e85a50b860ad4720404584ca124427e81670242068c4bc806d24220724083804501ba4c9c2d28711016501160d1816703aa04844bc80452422118c7598eb9264e485420785a50b3e168c75485c3052a3abc7328129235214744a7853c820f04840d181671e3e108c08381099d62390c2318ebe820f0a8406140ed8796460c3cb817a81c3534404740d980121d2a066c29302fe07fc15093be81530894a3781b52569016e2ac815280a301443f28023085e1acc34d8aa917ce470c956827f1282114c22780db0199014636f800f00a2053c0ce8163020e04941fb92ad23e62592028c49100ea1acc210814f0342448436f802312624ab434d805122860b5401581db09161e5c69a89051282016c59c40518dbe014400783a680a3008c0108309004e0142020c0090fc6085a004c7970f061f8c098822b0982127436c878302621b1430e87e301b21bdc084822b049a130437c80ed042600b408180e101521b5c8d49121037606c430b81e302be415c7fc9059209216ec08f86b103823a6c00490391006122c02041c18206067401e83f9038242f481741c18d620f6c91a822f113640e442685490bc906ee29781bb007a462a0afc10901da2412054c109049a1e0c09886c501da00b402980a9062e24147fc40a9821208ac12687830fc604c426086c501b21be4076861d0206038405481b70dae2b3c2978ced0de2070c08840e1829e08540708a5b00a6427c09c828d11222afc43c8317258503b611587830262187410987e301b21be436284c1049a04240af87972912163401691f7044e52240a78ced2776044485e81c3091203a400882ed08a203b20afc7830fc604c406c86f90d8a13041158109060a2b8c5e58bed048e0edc0af828f291215546768bef038212242488be90616035c33092e2851f49ac10a41318dae1b640988040849b09345d8822b171a042456d928f19d909360848adb045612446768191015e1224126428d95c22a5a115c00f003d0506115814082c3091c0b042578c26095a0e7c027039d0486103812081ff027407f41178452045a141c0270729037606e8ecc85032a74060427182ce11ea09dc635027502e636480b8830f0cdc0c34269801e0bf210ec21d2775092e01383b2826f1a8409b416d8496091c0b6424f879e0b740e840df84d203040b384210d36093c27d85851f0613f426693bb0436037c554426982ce10bc0b3842d049e39aa0b3caa50183030421780c1085a059c112c69b0081086e0888cec82cf2db434d830d0d36440c0608421077a093c0b380ad032a0d9c2578cec82cf0ef4127815a8267089416940c18d36195c178869b049e48fc060884f0436059c1348213074a4eec099819504e22ed2099c2690d36030442782f1049e48fc10d81670266440c1228271050215ec4f742818efa1a2c15c9135051909c63418aa10e2509a634d82f1049e0304427923f04360cac0b3c2e30e9502b60598ae7168602b40b34267a7760e9410942638b4a109410441f7955a01c40864151890a4df2002c50b02a20f2c9dd81f7040e000c13380050b260eca002c2670a161a7c13186cd02a20f2c12782e705b6182426d80051bc1099e28580032191098e248850a818700348494069818601a200dc01b1b7906ee00d81ba818f030c063408d81860232020c0c30081007e061801e8203030c08041418186050212bc01b04cd02ce06180b2832b030c0ca41c581860712090c0c302410936061888c81c7030c071424581860afa11dc0c3087d08960618296843f030c15b421d81860bea10dc01b0855029600d80a48427030c81b4179818605e2107c01b18d5083606193a68403030c69541fb8186250a0fcc01b22b5078600d893883b3030c8da41d380361d020e7c01b188d073606189ec8397006c37441bd81864f020dac01b0a6106c600d8992835b030c1b0419981864ff20c8c0c31431063e0618a12831b030c51041838186279a0b8c0c3140105b60618a0c82d7006c2da4167818628e20a6c0c3143d052e0618a0a825b030c50b411b818627da08cc0c3093104360618a04820b191467640f19cd6042ca11821d1d4103b66b5846b111d03a60b58d0881a304a401e81632669032e06182f8815721bc08d831b0d4e0a0426140699d0a0bd2007c2e900d2) (ReplayFast.packedGroup 6 0x6c001867d00ea2b4c21086b301b61a8409b850f0ece174c3b481110045008600c802b00421aca015c01b00320084001869b0056124403a84db009a0ba401291fd0066012c0668308809b006c00c80210d2600ac350827d22a610dc001804f240e022c007825d009a01443da88cb0ba600cc08881f680a3013c260862d16362af4229402b80e6006624883cb0d9a19bc86d801912a218b409b87b300a20b94072845104661a7c015805b07020cc44b2405ba1b60f2c366866f00322544316801b026e1ecc02883490d361b140bd826d28dd014695083848057000c02d82230752026c0e3401981b600643f983d105d2098408b86290606038200cc0db21b6481c00c838506f61fac030401981b61a6c028837d003202848e5852122a61d94075401980a20df490390db00ca1bdc66686f5005600649e6896480cb01441be87eb01b61d9c287910f0751014690390db066a0cb4142802b026e297c4b2402ba2a60964015404f8512295c143404b80ea136c01981fb00e229a200dc0030ed6012c027803900361fac349869f240e0144217810103e101463b5869b0006013c851401b809e012c3b5800300722aa4250801b00ea1284554808b074e0ec43af896f0fca1a6c245849108421acc02880db03a203ac5b5896480371dac027808b00960e9c1d8875f12de059403c8077110a006c04c81f9013a0ce410f404f80961dac001869b0cfa1a7c9038b35009e10bc20d81130bfa122c2128a871da601e403b81a9032e0fbc2f181e10f9a15f442084530e1201a49c0802d018a2592027c04b0ed6000c90386a10d26122c0278381070a0bdc7ad83a700b60ea2027c76b00961a7c90386a10d26122c027837b00c30bdc2608f5b0eba0ea2027c48b0a0205ec04c807d04ae1bdc0098d590869012e17486cd0ed61a6c001869f0f5d008e4ca804e8007000c002806080070014001885d00ea008c34d84210d421a4c34f86b3091612440328201037a03ec04382e9073e09740b49143050e07a40e890d50e160874441826928ba2d7c05a81570a5a02fc5da849b02f20214379829f00963472042c69b006611c40428aad0fb62e72043c0750d66124424586a110ba136c90382db012209bc0498087228218a419e876e8127008c05381ad159a04ac06381ee8123080424586b30d421b445af84a1010f01d467684210d361c2c2384085952201c40c6407d801202a2034c0910e223bca026ca6d10da298a025c00d053a416a01ac61b055a0ac443680aa806300cc0308033037200cc20d8031023210bc00b86ad026626f2018c0330062005e00b9122806307249dd4011806610c40258033002200d481480311e0e01f4818804d052a3e7a030c02103710136049805f1a5a08d42178fcb009a481c00a931c809b014c1658cfb206a24ac11681cb005a0ec2018c0350022012c0198087206601f43bc8031214a018411a8fcb009a017c169920700421a84007816907260eba030c04b10ad00d6008804b006600d47e5806101fe0b4c90386a110ae017c98e8169066e0f341cd4061810e40cc30d82111e0e0214018807d0ef240c416582af10ce215c16d804d0836409c1eb85e310961a8c0308ad30042032c1cf825d0f610186108811108363c1c057842f204e040c37e814b09720d5c815404d8c36021416582af219a243c4328819017a0c9c89681df0eda19f406583af079e0f341c98391030e05ca01ac4110023012c019803500c20844783808720663fc4026803d00a60c5c899885512222144866801104223c1c043903315ca0b2c3bc8857038a0b4c903926302221a841e685a90e1a37b43da404d84223c1c0439033009a21448668857059a30747e58e0103e501867e582cd10ad01367f88087206644cc42b831700be3074029842f033a07cc41882db03a500d60258ff1006601f43bc9029016e3c1c0268fcb00c2039c01a806880c3012c783885100c24eea073c27b062e01a6049805280c3012c8188033010e40cc03e802116b219fc34080e70c320f643bc8d83219a21348c686af0d560bfc030881d01ea05c2026c04d004201a416a8856816f012c01980872052429407680b71f9503b60258ff10066021c819807d0ef240c4076913310ae0c5c02f80530e1e03440f980e720560b2c35891ee81db214442a90cd12220712073c5e30836409a043c087018101f607383bd00f9039e2f580b7846a215a059c42f050102ae00388fa812f0c84029404b884a00ce01980731d2900be0f3802f169100ce0198e9f2226012c0198b6d1d3d012e0258ea11d3600cc74f80c10af20f943b684cd012e38e4088896d114223b42a980e700a5025e01982671d3d012e01982f11d3d00ce1f28097009638e40558e9b0b8a18d4830803301e24d144b685cb113e3a0c48890dd071e468c74b4097812e081c415807481570f9431a80ab12b233b2055c097128a3a5c22d8cec812f0f9431a80b31fd208d431a80b320c23fa44b482a9012e01d405b80531d2a17141ea86b31cc639ac07b859d1d42051487c889b0156199c6548e828167014c31a8e9501662564019918901e102ce74a88e300a61714059870b1d3611949d78333113e0c5c4888e83046a39cc9d5867d05a6032c16d824f079a1e22059ce6b01ee3a8474a889d00a5028e3aa90ec8097012c75080f7006639aa025c04b1ce6)))) (q (q (ReplayFast.packedGroup 6 0x108438b402f80120b7a006c011001a007c0ac400d8fce1334006879b19da4eec2448876801b0044006802d00ba13343f3939d277612244ba92cf067e4e5c1188155089e25043794011899a096c9dd80730221003602087e72382122400684cd005e1e0c4ba86d105a20042017c7e7238213340a78041091200348e883690ece25d4003825b00a607ac00e8423084201ac05c859a803b1e7c5da400d803a1f9c0068229067a08c43c1819f00ad00360068343005a007624487e70f3613340398ced277621da006c7e723a21bfc37d870300ee4a648e084cd09120034008d2ad04b611c48a08110801b1f9c2668aa904d6022c5c793bb035d002e003842f02ce002c183842501fa003438a871920ee4a8c162809f046a3fb2006c29f01fa41ac95182c514e208d47f1400b800e10bc07e874b1769001e0338007003a10bc0b3843100de004491a889b219a014c006832100160372006c06f0022051c951400b81d20084006822d0015003678a802100460f3c1e682cb01de3f6480382aa80170e1c0ec9430800f10bc0b3800700ce01bc0089235114a216c00e889f1222226c86685cd07ca10c40108f13277e44cc0e283cf079a35340778fd6800f021c20d806f002248d444d83d50b9a001c31c842f003a1914300884d0d46014c9518317052a229442d88ef08b611a445390cd07ca059c018817f1e123c5c77d8235031200d401b838703b20c3a003c06f0c0a180420d8031000e0b24017803c800f0a542ff806f002248d400e80531142236c44d88a70b9a10bc08192a3062e00e4005805b000e003403d8235012901ee217823e80b708d47d04007a33a12e409c83b9000e234a006c2351f45002e0378011003a014c91a889f11364334452881b10b623bc00692a3062e228446d842f0206352c7e68fc100161bf409c919d09623f4201cc01d00a601bc00892a3062e48d4452885b11de0a5444d88a7219a3c2401e8f171df608d435d8eed006e07641878387231a00d201bc01d085e08b402d402f80de08d40188038801700dc2e283ed114a206c41a806f11a602ec0058083010204f40be817700f5003648885c5006e186c797912d005e0fec163937b0c9e1a040f2800d014500f614a8ee2803b07742178167003a01bc008819d01a2412c91a889b118a009c01e810307ee0fe47fe84e9266e40ec25b841f0a920baa00ec19d004e00f41fc801d00ce02448c18009003e0ec2048c06f00220f9410d406780de00c200ec42f02c6045401e819b0122021c00e806f002248d444d88c5085e040c0498099209a019c1179337207a12dc20f8549013d02660378011246a226c462842f02060c647fa86a5027e129c7f984b7083e152404a4093a46a228448388a510b64a8c89986431df6382478b40918252058a046cae5220a24fa045c0ad06ce065200ec01d039e0832044c105010d000e001808c803f000c00f408780060c2a042c00315f901de00188e080db000c20a4069800608ea032c00301f10186001832880bf000c0cc405b80063aaa028c00315b9013e0018b88809b000c5d4404b80060532023c003151d00ae0018bc4804b000c5cf402380060b4a010c0030195006e001847f1112155408c4001858e0002007c0030231003606a80d3218d000e00d83cb0036000c1bd802109b60e143f5869f25220024007800d0cde090a007cced0d3e006c00189ad00550036366801a8007006c366800d00360f2c01084db0006003c1d8817b23060222007c66f001a003c2ec87e500122372007cced0d36003400d800f000601b2006c69f001e000c34d802319da057400d83cb0046008426d804704960e04676869f001e000c34d800d0b4a012c026802508c60372026c00f00061a7c34d85a500421c44056404ba81a392c196871129a62ed2006c40f0036011c1c0849119da008c01084db0d3e003c34d8a5d0542003484e9239065a408418c8236808f008c67680470006004c01084db04f2006c1e5869b0042136c34f91fb01d5011e34f802b801e000c34d815c804b011c845402380360f2c0d18491084a006c1a4800f00061a6c6768e9d1b9235241908bbe8043003c34d8003004233b478f842f0d3e0572010c42119da1a7c34d800f018610941508020803733b400780030d36008c8ed8421003601d2011c0230546003c03980030d361a7c1044023801e1a6c001801b00e625e2010c0030d36042200dc431084a01bc00780030d3633b48ed829f04c5003e245800e803301e403b81e101fe2102007c02300320094212869f0042436c001800f003633b408885d316d61a8409b823d0672259200dc003048233b2007c01b00320084248802500461094569842f02061a7c21b8003001e0ba407f802b10b209040718b37168a22fc583402b85d21fcc00d926300be05bc02785f904be203c4ec83e700290096011842f084a124434f80210032006c01287f3001e0ba407f802b01b6498c5eb85f910e100ae0128003005629c41208817021e242a015c00310b209040ca834d1641008e00c86b301b6008c010801b00ea00943f9800f05d2013c0288bd714f2033c87781411535008e24880190036008c01586fb0d6601d4027850105d2012a015c69f00461b9c00c8021003600cc248800300ea2b4c26d816d02b6038c05687d90b0623d449a82a10e41008e24880210032) (q (ReplayFast.packedGroup 5 0x2c0158051091209240268895104a0584012401d89122b6200dc0130912004c0e4800b00362a440178baa80372e8c00d8bb50322094c00e8661112d006e3ea80130392064427d93070a6a00c406b801b0322094c1e182770052190454f40318322094c0268205172900be5d08013001600ac0c8836f075a2ed41a4835509f6082c5c2402983221f541d6896100e22ab200ec7d50322035c00981c90037252c02340198026002c5db4013962a06445d88013010e0c4492440139762004c0108051074a00ac025839f009e1d5413980248027008400c801302360e940c640138032008400d83a517621f745d080b100262a4475e90b4802700841e583a500322e840098bb100ca3af45da860503d9006e01083cb0026006c5d880c1032a4eec7058ae716ea07b432282a30291006e010801915be2ec41e783cb01821d740ca93bb15ce191478a801b0a6a31e41518b7480371e6c020810b176a1814014401997620644927876d1d79004e01083cb1762094412a81830096046c1d2839f031a063c32180131dde252448b868500ca2ed2009c18d1762150c0964007800e00ca006c23900c60d12005c00d00164834006801300161554244804510262dac0974013801a1614009800b0aaa006c21880d9009210943cb84890032133421c845104e22ce200dc02f001900660069113001a002c0918585099a02243cb805f03fa036418380ad1e2a0a7c7a34013801a002c2c286ee801700741e5801d0016004c006858502ce0064676838508461cb4002873f0036352200ec00d001610c40098585099a506c38582451abd0066006800b0862004c2c284cd19da073400c941b0e1608846af4019891213340098031039a0214a0d801f003a21f400c8ba280630d2424484cd002607340428ced11a20eb45d18ab7003304e4577400b803200343cb800b005f161403a40198032004c8644019801a002494186fb131e004e0068797002610c4005801906f2008200cc00d0aaa004c24484310f2e002c2c48585008600bc39f8ccd0032001421280348033204c22781350031004e0068031002616140db83cb043100c600685890b0a06cc017873f091216040b281b7086a1cb41c0402f805e003400d87c30f2e1614385803108624a0c01acced02ce352478f8dc927e60822018c00d0e16006c2c28589036e06cc05282d90d9900be03682d9001a16242c2842503664c4c33b867302ca15549348575036e0014009801b0f861e5c3c3820f07e205ac363880507420862006c00d0023122406f400d801a1f9c8e085fd219213ec03e8717099a00343f391c1029e0862006d1c700220034211802f1552) (ReplayFast.packedGroup 4 0x54037842f0796001c14f8313063a003c07e810b045a3d7a007c00f002a109400183cb00de001c14f8291062601e400b819b062606ac0858f98802f0f3c0598537046a10c406481f31f8e402c78190210596023200ac1dd000601bc00a831d0bfa001a00ac00303b201bc2fe8007053e0c4c07e802102160f3c160807f1ebd003e00b8021085e00ec0dc81931bba072400a802304222dfc007401d80ea006e00d81a7002613f4210802708720304569850105060694001801d024e33b44e8801f004a460c3c8802900562b548ed402b8952054454d40298ae20e840104025822210b418f802d03e9007e00d802700262b4c27e8ced13a2069c21080c10a020a0c0018ec11bca159475389ee803b006c0d380270506000c00e82450515007600d84fd034a0a0c0098421085a03042808b392306016415081d68037017c010814f074a004c00f8de50dbe10bc2168a7900aa00ca00cc0fd007d004e13a8002802303f404b905e801700440604003810e004c244801b171a000c5da80190f9e06440058ced00c22e8c06b866100d235cc56d81c91511006e00d80250fbe00a200dc895104a064400d80130016007456f8ba102c212245d5401d8026224c48b8025003600ac5738759003900ae01281911cfe33b2014c86903210096009801b0322))) (q (ReplayFast.packedGroup 2 0x1b2400380f100420f341e78173066e0ce40478cd50019000600080050016004600380748017000400280070042008c1e6842d1cd60b6c3c4824e8003017c00580150002004c9514001800e051407e801105420a4c02983211e2e36847d68001046a3f6a00ac00301fa025c727400f89063532003c0210006) (q (ReplayFast.packedGroup 1 0xca000c001016a042c0074001800a00840018001000e0f2c00e8018800b1aec0008e2300124a62000c05f0002006c008400180be000435d90eb005a) (ReplayFast.packedGroup 0 0x2f8007000a01d4001801b00010016003829f0542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35094 : (runProg 6 (evenMask 217) (s35094,get4 s35094 0) p35094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z7588,(R u1 Z3 1)⟩,⟨(R u94 Z711 94),(R (R Z4785 u86 86) u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z5789 u42 42) u102 102) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2654 20),Z6660,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z7809,(R u1 Z195 1)⟩,⟨(R u20 Z926 20),(R Z4967 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z2007 104),Z5957,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2870,Z6792,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3767,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1248,(R (R Z5177 u42 42) u106 106),Z1248,Z1248⟩,⟨(R u100 Z2288 100),Z6121,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3061 127),Z6967,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,Z4114,Z580,Z580⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5517 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2478 u40 40),Z6448,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3209,Z7164,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,Z7630,(R u65 Z31 65)⟩,⟨(R u15 Z737 15),(R Z4825 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5807 u102 102),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2727 113),Z6696,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z5004,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2099,Z6007,Z2099,Z2099⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6828,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z429,Z3831,Z429,Z429⟩,⟨(R u18 Z1308 18),(R (R Z5343 u86 86) u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2330,Z6160,Z2330,Z2330⟩,⟨Z3096,Z6997,Z3096,Z3096⟩⟩,⟨⟨Z604,(R Z4294 u86 86),Z604,Z604⟩,⟨(R u94 Z1530 94),(R (R Z5558 u90 90) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2526 113),Z6489,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z7334,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7663,(R u65 Z66 65)⟩,⟨(R u79 Z755 79),(R (R Z4883 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1892,(R (R Z5838 u42 42) u106 106),Z1892,Z1892⟩,⟨Z2767,Z6725,Z2767,Z2767⟩⟩,⟨⟨Z275,Z3686,Z275,Z275⟩,⟨(R Z1074 u86 86),(R (R Z5037 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2212,Z6040,Z2212,Z2212⟩,⟨(R u113 Z2955 113),Z6877,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3868,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1389,(R (R Z5387 u86 86) u102 102),Z1389,Z1389⟩,⟨Z2358,Z6284,Z2358,Z2358⟩,⟨Z3116,Z7031,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z622 15),Z4542,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6564,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3256 127),Z7411,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,Z7743,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),Z4917,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1933,Z5857,Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z6764,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3735,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1171,(R (R Z5120 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2252,Z6084,Z2252,Z2252⟩,⟨(R (R Z3015 u90 90) u106 106),Z6917,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4006,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1406,(R Z5406 u86 86),Z1406,Z1406⟩,⟨(R Z2397 u106 106),Z6343,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3162 127),Z7105,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4726,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5717 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6600,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3274 63),Z7465,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3345,Z7593,(R u1 Z9 1)⟩,⟨Z715,(R (R (R Z4792 u42 42) u86 86) u106 106),Z715,Z715⟩,⟨(R u100 Z1799 100),(R Z5794 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2678,Z6668,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3596,Z7815,(R u1 Z206 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4972 u42 42) u90 90) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5968,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6810,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z393 88),Z3774,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1282 u90 90),(R (R (R Z5320 u42 42) u86 86) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2302,Z6132,Z2302,Z2302⟩,⟨Z3071,Z6973,Z3071,Z3071⟩⟩,⟨⟨Z586,(R (R Z4162 u42 42) u106 106),Z586,Z586⟩,⟨(R Z1469 u30 30),(R Z5529 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u104 Z2495 104),Z6459,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3214,Z7169,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3405,Z7644,(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R (R Z4852 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1859 100),(R (R Z5817 u42 42) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2738 113),Z6707,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3644,Z249,Z249⟩,⟨Z1025,Z5010,Z1025,Z1025⟩,⟨(R Z2108 u42 42),Z6013,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2926 49),Z6848,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3843,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R Z5351 u86 86),Z1364,Z1364⟩,⟨Z2341,Z6168,Z2341,Z2341⟩,⟨Z3101,Z7006,Z3101,Z3101⟩⟩,⟨⟨Z608,(R Z4310 u86 86),Z608,Z608⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5563 u90 90),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2530 113),Z6536,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3240 63),Z7340,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z7674,Z88⟩,⟨(R u15 Z761 15),(R (R Z4888 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,(R (R Z5842 u42 42) u106 106),Z1897,Z1897⟩,⟨Z2774,Z6729,Z2774,Z2774⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3701,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u18 Z1095 18),Z5042,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2223,Z6053,Z2223,Z2223⟩,⟨Z2965,Z6881,Z2965,Z2965⟩⟩,⟨⟨Z496,Z3877,Z496,Z496⟩,⟨Z1394,(R Z5391 u86 86),Z1394,Z1394⟩,⟨Z2368,Z6292,Z2368,Z2368⟩,⟨Z3120,Z7035,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z634 15),(R Z4606 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5599 u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z7422,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,Z7747,(R u65 Z129 65)⟩,⟨(R u79 Z793 79),(R Z4941 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,Z5870,Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z6775,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1217 88),(R Z5159 u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6090,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3023 63),Z6929,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4030,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,(R Z5414 u86 86),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6404,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),Z7110,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4738,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5725 u42 42) u106 106),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2610 49),Z6612,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),Z7485,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7602,(R u65 Z20 65)⟩,⟨(R u15 Z726 15),(R Z4813 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1846 100),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2687 100),Z6679,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3616,Z7843,(R u1 Z213 1)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4978 u90 90),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5983,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u88 Z2892 88),Z6815,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3813,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1287,(R (R Z5329 u86 86) u90 90),Z1287,Z1287⟩,⟨Z2313,Z6140,Z2313,Z2313⟩,⟨Z3085,Z6978,Z3085,Z3085⟩⟩,⟨⟨Z593,(R Z4270 u86 86),Z593,Z593⟩,⟨(R u94 Z1479 94),(R Z5538 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2511 49),Z6474,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3219 94),Z7304,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3417,Z7649,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z747 79),Z4857,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5822 u42 42) u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2745 113),Z6713,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨(R Z1048 u17 17),(R Z5024 u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2133 u106 106),Z6020,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z6858,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R (R (R Z5366 u42 42) u86 86) u106 106),Z1371,Z1371⟩,⟨Z2345,Z6255,Z2345,Z2345⟩,⟨Z3108,Z7013,Z3108,Z3108⟩⟩,⟨⟨Z612,(R (R (R Z4394 u42 42) u90 90) u106 106),Z612,Z612⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2535 113),Z6548,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z7359,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,Z7679,(R u1 Z100 1)⟩,⟨(R u15 Z765 15),Z4897,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R (R Z5847 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2800 u102 102),Z6736,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R Z1151 u24 24),(R (R Z5079 u86 86) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2236,Z6064,Z2236,Z2236⟩,⟨(R Z2989 u42 42),Z6889,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3881,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1398,(R Z5396 u86 86),Z1398,Z1398⟩,⟨Z2372,Z6312,Z2372,Z2372⟩,⟨Z3124,Z7067,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4646,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R Z5621 u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2569 113),Z6584,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),Z7428,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3560,Z7764,(R u20 Z158 20)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4946 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z5906,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z6780,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3758,Z353,Z353⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5166,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2274,Z6096,Z2274,Z2274⟩,⟨(R u63 Z3036 63),Z6937,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4060 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1414 20),(R (R Z5457 u42 42) u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6416,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,Z7116,Z3188,Z3188⟩⟩,⟨⟨Z702,Z4746,Z702,Z702⟩,⟨(R u100 Z1754 100),(R (R Z5734 u42 42) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2624 113),Z6619,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3298 127),Z7568,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z7620,(R u65 Z25 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5803 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2706 49),Z6688,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7850,(R u65 Z227 65)⟩,⟨(R u20 Z979 20),Z4987,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5995,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2899 104),Z6824,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3826,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u18 Z1297 18),(R (R Z5336 u86 86) u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2326,Z6152,Z2326,Z2326⟩,⟨Z3091,Z6992,Z3091,Z3091⟩⟩,⟨⟨Z600,(R (R (R Z4286 u42 42) u86 86) u106 106),Z600,Z600⟩,⟨(R u94 Z1483 94),(R (R Z5553 u90 90) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2518 49),Z6483,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3223 94),Z7329,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3434,Z7656,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z751 79),(R Z4874 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z5828,Z1873,Z1873⟩,⟨Z2756,Z6719,Z2756,Z2756⟩⟩,⟨⟨Z270,Z3675,Z270,Z270⟩,⟨Z1065,Z5030,Z1065,Z1065⟩,⟨Z2191,Z6028,Z2191,Z2191⟩,⟨(R u113 Z2946 113),Z6862,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,Z3862,Z471,Z471⟩,⟨Z1382,(R (R (R (R Z5383 u42 42) u86 86) u102 102) u106 106),Z1382,Z1382⟩,⟨Z2351,Z6272,Z2351,Z2351⟩,⟨Z3112,Z7025,Z3112,Z3112⟩⟩,⟨⟨Z616,(R Z4518 u102 102),Z616,Z616⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5572 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6556,Z2541,Z2541⟩,⟨(R u127 Z3252 127),Z7392,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z113,Z3495,Z7683,Z113⟩,⟨(R u79 Z785 79),(R Z4912 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1929,(R (R Z5851 u42 42) u106 106),Z1929,Z1929⟩,⟨(R (R Z2804 u86 86) u102 102),Z6744,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3726,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1159 88),(R Z5107 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z6072,Z2241,Z2241⟩,⟨Z3002,Z6897,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z518 15),Z3974,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1402 20),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2384,Z6332,Z2384,Z2384⟩,⟨(R u127 Z3151 127),Z7097,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4678,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5636 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6592,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),Z7432,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3575,Z7768,(R u100 Z182 100)⟩,⟨(R u20 (R u18 Z877 18) 20),(R Z4950 u86 86),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R Z2002 u40 40),Z5938,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6788,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3762,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5173 u42 42) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2278,Z6108,Z2278,Z2278⟩,⟨(R u127 Z3050 127),Z6945,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z573,Z4078,Z573,Z573⟩,⟨Z1439,(R Z5510 u90 90),Z1439,Z1439⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨(R Z3199 u30 30),Z7136,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),Z4760,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1783,Z5739,Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6627,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,Z7574,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,Z7589,(R u1 Z4 1)⟩,⟨Z712,(R Z4788 u86 86),Z712,Z712⟩,⟨(R Z1789 u36 36),(R Z5790 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2656 20),Z6663,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3591,Z7810,(R u1 Z199 1)⟩,⟨Z960,(R Z4968 u90 90),Z960,Z960⟩,⟨(R u104 Z2009 104),Z5958,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2881 u24 24),Z6806,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z390,Z3769,Z390,Z390⟩,⟨(R Z1259 u17 17),Z5178,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2291 u106 106),Z6123,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3062 127),Z6968,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z581,(R Z4126 u86 86),Z581,Z581⟩,⟨(R Z1445 u84 84),(R Z5518 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2479 u40 40),Z6453,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u94 Z3210 94),Z7165,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,Z7631,(R u65 Z34 65)⟩,⟨(R u15 Z739 15),(R (R Z4831 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5811 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2731 113),Z6700,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z990 20),(R (R Z5005 u42 42) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2104 u42 42),Z6008,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2912,Z6840,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1311 u30 30),(R (R (R Z5345 u42 42) u86 86) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2338,Z6163,Z2338,Z2338⟩,⟨Z3097,Z6998,Z3097,Z3097⟩⟩,⟨⟨Z605,(R Z4298 u86 86),Z605,Z605⟩,⟨(R u94 Z1536 94),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2527 113),Z6491,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),Z7337,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7664,(R u65 Z68 65)⟩,⟨(R u79 Z757 79),(R (R Z4884 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1893,(R (R Z5839 u42 42) u106 106),Z1893,Z1893⟩,⟨Z2768,Z6726,Z2768,Z2768⟩⟩,⟨⟨Z284,Z3688,Z284,Z284⟩,⟨(R u18 Z1082 18),(R (R Z5038 u42 42) u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2214,Z6043,Z2214,Z2214⟩,⟨(R u113 Z2956 113),Z6878,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3873,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1390,(R (R Z5388 u86 86) u102 102),Z1390,Z1390⟩,⟨Z2362,Z6287,Z2362,Z2362⟩,⟨Z3117,Z7032,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z630 15),Z4543,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,(R Z5583 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6567,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),Z7413,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7744,(R u65 Z126 65)⟩,⟨(R u79 Z790 79),(R Z4937 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1934,Z5859,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z6767,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3737,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1174,(R (R Z5141 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2261,Z6087,Z2261,Z2261⟩,⟨(R (R Z3016 u90 90) u106 106),Z6920,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4014 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1407,(R Z5408 u86 86),Z1407,Z1407⟩,⟨(R (R Z2399 u102 102) u106 106),Z6344,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3163 127),Z7106,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z678,Z4733,Z678,Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5718 u42 42) u102 102) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6607,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),Z7480,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7594,(R u1 Z12 1)⟩,⟨(R u94 Z716 94),(R Z4793 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1808,(R (R (R Z5796 u42 42) u102 102) u106 106),Z1808,Z1808⟩,⟨(R u100 Z2681 100),Z6672,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,Z7816,(R u1 Z207 1)⟩,⟨(R Z966 u84 84),(R Z4973 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5972,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6812,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z394 104),Z3793,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1283 u90 90),(R Z5323 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2303,Z6135,Z2303,Z2303⟩,⟨Z3073,Z6974,Z3073,Z3073⟩⟩,⟨⟨Z587,Z4178,Z587,Z587⟩,⟨(R Z1470 u30 30),(R (R Z5533 u90 90) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2498 104),Z6460,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3215,Z7171,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3412,Z7646,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z744 79),Z4853,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1860 100),(R (R Z5818 u42 42) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2739 113),Z6708,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z251,Z3645,Z251,Z251⟩,⟨(R Z1044 u17 17),(R Z5021 u102 102),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2109,Z6015,Z2109,Z2109⟩,⟨(R u49 Z2927 49),Z6852,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z5354 u86 86) u102 102),Z1366,Z1366⟩,⟨Z2342,Z6236,Z2342,Z2342⟩,⟨Z3105,Z7007,Z3105,Z3105⟩⟩,⟨⟨Z609,(R (R Z4342 u42 42) u106 106),Z609,Z609⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5565 u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2531 113),Z6539,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3242 63),Z7341,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,Z7676,(R u1 Z90 1)⟩,⟨(R u15 Z762 15),Z4890,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R (R Z5843 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2775,Z6730,Z2775,Z2775⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3703,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1129,Z5047,Z1129,Z1129⟩,⟨Z2229,Z6055,Z2229,Z2229⟩,⟨Z2978,Z6882,Z2978,Z2978⟩⟩,⟨⟨(R Z506 u90 90),Z3878,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1395,(R Z5392 u86 86),Z1395,Z1395⟩,⟨(R Z2369 u42 42),Z6301,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3121,Z7036,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z645 79),(R Z4610 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5601 u42 42) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6579,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3261 127),Z7424,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z7760,(R u65 Z130 65)⟩,⟨(R u79 Z794 79),(R (R Z4943 u86 86) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1944,Z5872,Z1944,Z1944⟩,⟨(R u127 Z2837 127),Z6776,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1218 88),(R Z5160 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2267 u36 36),Z6091,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3024 63),Z6930,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4038,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u20 Z1411 20),(R Z5415 u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6409,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,Z7113,Z3175,Z3175⟩⟩,⟨⟨Z693,Z4740,Z693,Z693⟩,⟨(R Z1735 u36 36),Z5730,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2621 113),Z6615,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),Z7486,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7604,(R u65 Z21 65)⟩,⟨(R u15 Z727 15),(R Z4814 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1847 100),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2690 100),Z6680,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,Z7846,(R u65 Z221 65)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4980,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5984,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6817,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3816,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u18 Z1290 18),(R (R (R Z5331 u86 86) u90 90) u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2317,Z6147,Z2317,Z2317⟩,⟨Z3086,Z6979,Z3086,Z3086⟩⟩,⟨⟨Z594,(R (R Z4278 u86 86) u102 102),Z594,Z594⟩,⟨(R u94 Z1480 94),(R Z5539 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2514 49),Z6476,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3220,Z7305,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z7650,(R u1 Z42 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1864 100),Z5823,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2750,Z6715,Z2750,Z2750⟩⟩,⟨⟨Z267,Z3661,Z267,Z267⟩,⟨(R Z1049 u17 17),(R Z5025 u102 102),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2134 u106 106),Z6023,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2935,Z6859,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R Z5369 u86 86),Z1375,Z1375⟩,⟨Z2347,Z6256,Z2347,Z2347⟩,⟨Z3109,Z7014,Z3109,Z3109⟩⟩,⟨⟨Z613,(R (R (R Z4396 u42 42) u90 90) u106 106),Z613,Z613⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6551,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),Z7371,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,Z7680,(R u1 Z101 1)⟩,⟨(R u15 Z766 15),Z4899,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),(R (R Z5848 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2801 u86 86),Z6739,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3719,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z5081 u42 42) u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,Z6067,Z2237,Z2237⟩,⟨(R Z2990 u42 42),Z6891,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3882,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u20 Z1399 20),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2374 u42 42),Z6315,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3127 63),Z7070,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4654 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),(R Z5623 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2570 113),Z6587,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),Z7429,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3563,Z7765,(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4947 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,Z5918,Z1990,Z1990⟩,⟨(R u127 Z2847 127),Z6781,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3759,Z354,Z354⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5168,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2275,Z6099,Z2275,Z2275⟩,⟨(R u63 Z3037 63),Z6941,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,(R Z4066 u90 90),Z562,Z562⟩,⟨Z1426,(R (R (R Z5474 u42 42) u102 102) u106 106),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6428,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3189,Z7117,Z3189,Z3189⟩⟩,⟨⟨(R u94 Z703 94),Z4747,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5735 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6620,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),Z7569,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,Z7624,(R u65 Z26 65)⟩,⟨(R u15 Z732 15),(R Z4820 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5804 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2707 49),Z6691,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,Z7851,(R u65 Z232 65)⟩,⟨(R u20 Z980 20),Z4988,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6825,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,(R (R Z5337 u86 86) u90 90),Z1298,Z1298⟩,⟨Z2327,Z6155,Z2327,Z2327⟩,⟨Z3093,Z6993,Z3093,Z3093⟩⟩,⟨⟨Z601,(R (R (R Z4287 u42 42) u86 86) u106 106),Z601,Z601⟩,⟨Z1492,(R (R Z5554 u90 90) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2521 49),Z6484,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3224,Z7330,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z7658,(R u65 Z62 65)⟩,⟨(R u79 Z752 79),(R (R Z4876 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1875,Z5829,Z1875,Z1875⟩,⟨Z2762,Z6721,Z2762,Z2762⟩⟩,⟨⟨Z271,Z3680,Z271,Z271⟩,⟨(R Z1070 u86 86),Z5032,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2198,Z6031,Z2198,Z2198⟩,⟨(R u113 Z2947 113),Z6874,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,⟨Z1383,(R (R Z5384 u86 86) u102 102),Z1383,Z1383⟩,⟨Z2352,Z6276,Z2352,Z2352⟩,⟨Z3113,Z7028,Z3113,Z3113⟩⟩,⟨⟨Z617,Z4522,Z617,Z617⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6559,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),Z7395,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,Z7685,(R u65 Z115 65)⟩,⟨(R u79 Z786 79),(R (R Z4914 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,(R (R Z5852 u42 42) u106 106),Z1930,Z1930⟩,⟨(R (R Z2805 u86 86) u102 102),Z6745,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3729,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1161 88),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2242,Z6079,Z2242,Z2242⟩,⟨(R Z3012 u106 106),Z6898,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3978,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1403 20),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2390,Z6336,Z2390,Z2390⟩,⟨(R u127 Z3152 127),Z7098,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4686,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2593 u82 82),Z6595,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3271 63),Z7433,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3577,Z7773,(R u100 Z185 100)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4951 u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2003,Z5942,Z2003,Z2003⟩,⟨Z2855,Z6789,Z2855,Z2855⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3763,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5174 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u100 Z2285 100),Z6112,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3051 127),Z6959,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z576,Z4098,Z576,Z576⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5512 u90 90) u102 102),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2466,Z6443,Z2466,Z2466⟩,⟨(R Z3200 u30 30),Z7144,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z708,(R (R Z4761 u42 42) u106 106),Z708,Z708⟩,⟨Z1785,Z5747,Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6628,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,Z7575,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,Z7591,(R u1 Z5 1)⟩,⟨(R u94 Z713 94),(R (R Z4790 u86 86) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1791,(R Z5791 u102 102),Z1791,Z1791⟩,⟨(R u20 Z2665 20),Z6664,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3593,Z7812,(R u1 Z200 1)⟩,⟨Z961,(R (R Z4970 u90 90) u102 102),Z961,Z961⟩,⟨Z2019,Z5959,Z2019,Z2019⟩,⟨(R (R Z2882 u24 24) u40 40),Z6808,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3771,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1260 u17 17),Z5179,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z6970,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z583,(R Z4134 u90 90),Z583,Z583⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5520 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u104 Z2491 104),Z6455,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u94 Z3212 94),Z7166,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨Z35,Z3397,Z7632,Z35⟩,⟨(R u15 Z741 15),Z4832,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5812 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2732 113),Z6703,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R (R u20 Z995 20) u24 24),Z5006,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2105 u42 42),Z6011,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2920 49),Z6844,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3841,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R Z5349 u86 86),Z1341,Z1341⟩,⟨Z2339,Z6164,Z2339,Z2339⟩,⟨Z3099,Z6999,Z3099,Z3099⟩⟩,⟨⟨Z606,(R Z4299 u86 86),Z606,Z606⟩,⟨(R u94 Z1542 94),(R Z5560 u90 90),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2528 113),Z6492,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z7338,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z7665,(R u65 Z70 65)⟩,⟨(R u15 Z759 15),(R (R Z4885 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1894,(R (R Z5840 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2769,Z6727,Z2769,Z2769⟩⟩,⟨⟨(R Z294 u86 86),Z3697,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1083 18),(R (R Z5039 u42 42) u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2217,Z6051,Z2217,Z2217⟩,⟨(R u113 Z2958 113),Z6879,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3874,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1392,(R (R Z5389 u86 86) u102 102),Z1392,Z1392⟩,⟨Z2363,Z6288,Z2363,Z2363⟩,⟨Z3118,Z7033,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z632 15),Z4550,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5585 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),Z6568,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),Z7419,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,Z7745,(R u65 Z127 65)⟩,⟨(R u79 Z791 79),(R (R Z4938 u86 86) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1941,Z5863,Z1941,Z1941⟩,⟨(R u63 Z2824 63),Z6771,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3739,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1181,(R Z5157 u102 102),Z1181,Z1181⟩,⟨(R (R Z2263 u36 36) u42 42),Z6088,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6922,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4018,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u20 Z1408 20),(R Z5412 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6347,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3164 127),Z7108,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R Z4735 u86 86),Z682,Z682⟩,⟨Z1712,(R Z5721 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6608,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),Z7481,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3352,Z7595,(R (R u1 Z18 1) u17 17)⟩,⟨(R u94 Z717 94),(R Z4795 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1817,(R (R (R Z5797 u42 42) u102 102) u106 106),Z1817,Z1817⟩,⟨Z2684,Z6675,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z211 1),Z3614,Z7817,(R u1 Z211 1)⟩,⟨(R Z967 u84 84),(R Z4975 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5979,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u104 Z2888 104),Z6813,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3794,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1285 u90 90),(R Z5326 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2304,Z6136,Z2304,Z2304⟩,⟨Z3079,Z6976,Z3079,Z3079⟩⟩,⟨⟨Z588,(R (R Z4258 u86 86) u90 90),Z588,Z588⟩,⟨(R Z1471 u30 30),(R (R (R Z5535 u42 42) u90 90) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2503,Z6464,Z2503,Z2503⟩,⟨(R u94 Z3216 94),Z7172,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,Z7647,(R u1 Z39 1)⟩,⟨(R u79 Z745 79),Z4854,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5819 u42 42) u106 106),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2743 113),Z6711,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3647,Z261,Z261⟩,⟨(R Z1045 u17 17),(R (R (R Z5022 u42 42) u102 102) u106 106),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2130 u106 106),Z6016,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2929 49),Z6855,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1369,Z1369⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨Z3106,Z7011,Z3106,Z3106⟩⟩,⟨⟨Z610,(R Z4370 u90 90),Z610,Z610⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),Z7342,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z7677,(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4894,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R (R Z5845 u42 42) u106 106),Z1912,Z1912⟩,⟨Z2776,Z6733,Z2776,Z2776⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3704,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1141,Z5052,Z1141,Z1141⟩,⟨Z2231,Z6056,Z2231,Z2231⟩,⟨(R Z2986 u42 42),Z6883,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z507 u106 106),Z3879,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u20 Z1396 20),(R Z5393 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2370 u42 42),Z6304,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3122,Z7056,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z646 79),Z4630,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5606,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6580,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3263 127),Z7425,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z139,Z3542,Z7761,Z139⟩,⟨Z810,(R Z4944 u86 86),Z810,Z810⟩,⟨(R Z1945 u40 40),Z5882,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2840 127),Z6777,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1228 88),(R Z5161 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6092,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3025 63),Z6934,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4046,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1412 20),(R Z5417 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6411,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,Z7114,Z3177,Z3177⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4744 u42 42) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5732 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2622 113),Z6616,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3296 127),Z7487,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7609,(R u65 Z22 65)⟩,⟨(R u15 Z728 15),(R Z4815 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1848 100),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2695 u84 84),Z6683,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3618,Z7848,(R u65 Z225 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4982 u102 102),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5991,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 Z2897 104),Z6819,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨Z1291,(R (R (R (R Z5333 u42 42) u86 86) u90 90) u106 106),Z1291,Z1291⟩,⟨Z2318,Z6148,Z2318,Z2318⟩,⟨Z3087,Z6980,Z3087,Z3087⟩⟩,⟨⟨Z595,(R (R Z4279 u86 86) u102 102),Z595,Z595⟩,⟨(R u94 Z1481 94),(R (R Z5551 u90 90) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2515 49),Z6479,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3221 94),Z7320,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3420,Z7651,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z749 79),(R Z4870 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1868 100),Z5824,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2753,Z6716,Z2753,Z2753⟩⟩,⟨⟨Z268,Z3663,Z268,Z268⟩,⟨Z1063,(R Z5027 u102 102),Z1063,Z1063⟩,⟨Z2135,Z6024,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6860,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1376,(R Z5371 u86 86),Z1376,Z1376⟩,⟨Z2348,Z6260,Z2348,Z2348⟩,⟨Z3110,Z7015,Z3110,Z3110⟩⟩,⟨⟨Z614,(R Z4406 u90 90),Z614,Z614⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6552,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),Z7374,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,Z7681,(R u1 Z103 1)⟩,⟨(R u15 Z767 15),Z4900,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R (R Z5849 u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6740,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1156 88),(R Z5084 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨(R Z2991 u42 42),Z6893,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3885,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1400,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1400,Z1400⟩,⟨Z2377,Z6316,Z2377,Z2377⟩,⟨(R u63 Z3128 63),Z7081,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4658 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5632 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6588,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),Z7430,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z172,Z3572,Z7766,Z172⟩,⟨(R u20 (R u18 Z875 18) 20),(R Z4948 u86 86),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1993,Z5930,Z1993,Z1993⟩,⟨(R u127 Z2849 127),Z6783,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3760,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5170,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u100 Z2276 100),Z6100,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3045 127),Z6942,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,(R Z4067 u90 90),Z565,Z565⟩,⟨Z1427,(R (R Z5490 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6432,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,Z7129,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4749,Z704,Z704⟩,⟨Z1765,(R (R Z5736 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6623,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3300 127),Z7572,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3392,Z7626,(R u65 Z28 65)⟩,⟨(R u15 Z734 15),(R Z4822 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1853 100),(R Z5805 u102 102),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2712 49),Z6692,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,Z7852,(R u65 Z233 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4990,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2095,Z5999,Z2095,Z2095⟩,⟨(R u88 Z2903 88),Z6826,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u18 Z1302 18),(R (R Z5339 u86 86) u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨Z3094,Z6995,Z3094,Z3094⟩⟩,⟨⟨Z602,(R (R (R Z4288 u42 42) u86 86) u106 106),Z602,Z602⟩,⟨Z1499,(R (R Z5555 u90 90) u102 102),Z1499,Z1499⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6487,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3232 63),Z7331,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z7659,(R u65 Z63 65)⟩,⟨(R u79 Z753 79),Z4877,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z5831,Z1885,Z1885⟩,⟨Z2763,Z6722,Z2763,Z2763⟩⟩,⟨⟨Z272,Z3683,Z272,Z272⟩,⟨(R Z1071 u86 86),Z5034,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,⟨(R u113 Z2952 113),Z6875,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3864,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1387,(R (R Z5385 u86 86) u102 102),Z1387,Z1387⟩,⟨Z2356,Z6280,Z2356,Z2356⟩,⟨Z3114,Z7029,Z3114,Z3114⟩⟩,⟨⟨Z618,(R (R Z4526 u42 42) u106 106),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5574 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6560,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),Z7396,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,Z7686,(R u65 Z116 65)⟩,⟨(R u79 Z787 79),Z4915,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1931,Z5853,Z1931,Z1931⟩,⟨Z2806,Z6746,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3730,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1162 88),(R Z5112 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2248,Z6080,Z2248,Z2248⟩,⟨(R Z3013 u90 90),Z6899,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z530 15),(R Z3986 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1404,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1404,Z1404⟩,⟨(R (R Z2395 u102 102) u106 106),Z6339,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),Z7102,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6596,Z2594,Z2594⟩,⟨(R u63 Z3272 63),Z7451,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3578,Z7791,(R Z188 u84 84)⟩,⟨Z917,(R Z4952 u90 90),Z917,Z917⟩,⟨(R u104 Z2004 104),Z5955,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,Z6790,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),Z3764,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1236,(R (R Z5175 u42 42) u106 106),Z1236,Z1236⟩,⟨(R u100 Z2286 100),Z6119,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3056 127),Z6961,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z578,Z4100,Z578,Z578⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5514 u42 42) u90 90) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2476 u40 40),Z6444,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3201 u30 30),Z7149,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z709 94),Z4764,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1786 u36 36),Z5748,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6655,Z2645,Z2645⟩,⟨Z3320,Z7576,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z7592,(R u1 Z8 1)⟩,⟨(R u94 Z714 94),(R Z4791 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1796 100),(R Z5792 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2668 u36 36),Z6667,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3595,Z7813,(R u1 Z201 1)⟩,⟨(R Z964 u84 84),(R Z4971 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2029,Z5960,Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),Z6809,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3773,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1273,(R (R Z5318 u86 86) u102 102),Z1273,Z1273⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨Z3068,Z6972,Z3068,Z3068⟩⟩,⟨⟨Z585,Z4146,Z585,Z585⟩,⟨Z1447,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1447,Z1447⟩,⟨(R u104 Z2494 104),Z6456,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u94 Z3213 94),Z7167,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z7643,(R u1 Z36 1)⟩,⟨(R u79 Z742 79),(R (R Z4842 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1858 100),(R Z5813 u102 102),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2733 113),Z6704,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨Z1023,Z5008,Z1023,Z1023⟩,⟨(R Z2107 u42 42),Z6012,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2921 49),Z6846,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1363,(R Z5350 u86 86),Z1363,Z1363⟩,⟨Z2340,Z6166,Z2340,Z2340⟩,⟨Z3100,Z7000,Z3100,Z3100⟩⟩,⟨⟨Z607,(R Z4302 u86 86),Z607,Z607⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5562 u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2529 113),Z6535,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),Z7339,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3462,Z7673,(R Z87 u82 82)⟩,⟨(R u15 Z760 15),(R (R Z4887 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,(R (R Z5841 u42 42) u106 106),Z1896,Z1896⟩,⟨Z2773,Z6728,Z2773,Z2773⟩⟩,⟨⟨(R Z295 u102 102),Z3699,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1086,(R (R Z5040 u42 42) u106 106),Z1086,Z1086⟩,⟨Z2218,Z6052,Z2218,Z2218⟩,⟨Z2961,Z6880,Z2961,Z2961⟩⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,⟨Z1393,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1393,Z1393⟩,⟨Z2364,Z6291,Z2364,Z2364⟩,⟨Z3119,Z7034,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1629 u30 30),(R (R Z5591 u42 42) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6571,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3259 127),Z7420,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,Z7746,(R u65 Z128 65)⟩,⟨(R u79 Z792 79),(R Z4939 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1942,Z5869,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6774,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3741,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1216 88),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6089,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3018,Z6924,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4022 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u20 Z1409 20),(R Z5413 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨(R u127 Z3165 127),Z7109,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R Z4737 u90 90),Z689,Z689⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5723 u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2606 49),Z6611,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3293 127),Z7484,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z7596,(R u65 Z19 65)⟩,⟨Z719,(R Z4797 u86 86),Z719,Z719⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2685 100),Z6676,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3615,Z7837,(R u1 Z212 1)⟩,⟨Z969,(R Z4976 u90 90),Z969,Z969⟩,⟨(R u104 Z2064 104),Z5980,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z6814,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z396 88),Z3810,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1286 u90 90),(R (R Z5327 u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,Z6139,Z2312,Z2312⟩,⟨Z3082,Z6977,Z3082,Z3082⟩⟩,⟨⟨Z590,(R Z4266 u86 86),Z590,Z590⟩,⟨(R u94 Z1478 94),(R Z5536 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2509 49),Z6472,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3218 94),Z7295,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,Z7648,(R u1 Z40 1)⟩,⟨(R u79 Z746 79),Z4855,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5821 u42 42) u106 106),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2744 113),Z6712,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨(R Z1046 u17 17),(R Z5023 u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2131 u106 106),Z6019,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2930 49),Z6857,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R (R Z5364 u86 86) u102 102),Z1370,Z1370⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨Z3107,Z7012,Z3107,Z3107⟩⟩,⟨⟨Z611,(R Z4374 u90 90),Z611,Z611⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2534 113),Z6547,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),Z7354,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z7678,(R u1 Z92 1)⟩,⟨(R u15 Z764 15),Z4896,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),(R (R Z5846 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2778,Z6735,Z2778,Z2778⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3706,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1142,(R (R Z5074 u86 86) u90 90),Z1142,Z1142⟩,⟨Z2235,Z6063,Z2235,Z2235⟩,⟨(R Z2988 u42 42),Z6888,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3880,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1397,(R Z5395 u86 86),Z1397,Z1397⟩,⟨(R Z2371 u42 42),Z6311,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3123,Z7065,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z647 79),Z4638,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5618 u42 42) u102 102) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2568 113),Z6583,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),Z7426,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3553,Z7763,Z141⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4945 u42 42) u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z5890,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6778,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3756,Z349,Z349⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5165 u42 42) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u100 Z2273 100),Z6095,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3031 63),Z6936,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,(R Z5425 u90 90),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6412,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,Z7115,Z3182,Z3182⟩⟩,⟨⟨(R Z695 u30 30),Z4745,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1737 u42 42),(R (R Z5733 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2623 113),Z6618,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3297 127),Z7488,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7611,(R u65 Z24 65)⟩,⟨(R u15 Z730 15),(R (R Z4817 u90 90) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5802 u102 102),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2700,Z6684,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3619,Z7849,(R u65 Z226 65)⟩,⟨(R u20 Z978 20),(R (R Z4984 u42 42) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2076 104),Z5992,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2898 88),Z6821,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u18 Z1296 18),(R (R Z5334 u86 86) u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2319,Z6151,Z2319,Z2319⟩,⟨Z3088,Z6981,Z3088,Z3088⟩⟩,⟨⟨Z599,(R Z4282 u86 86),Z599,Z599⟩,⟨(R u94 Z1482 94),(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2516 49),Z6480,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u94 Z3222 94),Z7322,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z7655,(R u1 Z44 1)⟩,⟨(R u79 Z750 79),(R Z4872 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z5825,Z1871,Z1871⟩,⟨Z2755,Z6718,Z2755,Z2755⟩⟩,⟨⟨Z269,Z3665,Z269,Z269⟩,⟨Z1064,(R (R Z5029 u42 42) u106 106),Z1064,Z1064⟩,⟨Z2189,Z6027,Z2189,Z2189⟩,⟨(R u113 Z2943 113),Z6861,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1381,(R (R Z5382 u86 86) u102 102),Z1381,Z1381⟩,⟨Z2350,Z6264,Z2350,Z2350⟩,⟨Z3111,Z7024,Z3111,Z3111⟩⟩,⟨⟨Z615,(R Z4407 u90 90),Z615,Z615⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6555,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),Z7389,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z7682,(R u1 Z104 1)⟩,⟨(R u15 Z768 15),(R Z4907 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R (R Z5850 u42 42) u106 106),Z1923,Z1923⟩,⟨(R (R Z2803 u86 86) u102 102),Z6743,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3725,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1158 88),(R Z5086 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2240,Z6071,Z2240,Z2240⟩,⟨Z2992,Z6896,Z2992,Z2992⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨Z1401,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1401,Z1401⟩,⟨Z2378,Z6331,Z2378,Z2378⟩,⟨(R u63 Z3140 63),Z7095,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4662 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5634 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6591,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),Z7431,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3574,Z7767,(R u100 Z176 100)⟩,⟨(R u20 (R u18 Z876 18) 20),(R Z4949 u86 86),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R Z2001 u40 40),Z5934,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6785,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3761,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5172 u42 42) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u100 Z2277 100),Z6107,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3049 127),Z6943,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z569,Z4070,Z569,Z569⟩,⟨Z1430,(R (R Z5491 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6436,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,Z7135,Z3198,Z3198⟩⟩,⟨⟨(R u94 Z705 94),(R Z4754 u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1782,(R (R Z5737 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z6624,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3316,Z7573,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3393,Z7627,(R u65 Z29 65)⟩,⟨(R u15 Z735 15),(R Z4823 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1854 100),(R Z5806 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2719 49),Z6695,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z5003 u102 102),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2096,Z6000,Z2096,Z2096⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6827,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1303 18),(R Z5341 u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2329,Z6159,Z2329,Z2329⟩,⟨Z3095,Z6996,Z3095,Z3095⟩⟩,⟨⟨Z603,(R Z4290 u86 86),Z603,Z603⟩,⟨(R u94 Z1529 94),(R (R Z5556 u90 90) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2525 113),Z6488,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),Z7333,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,Z7662,(R u65 Z65 65)⟩,⟨(R u79 Z754 79),Z4879,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,Z5833,Z1886,Z1886⟩,⟨Z2764,Z6723,Z2764,Z2764⟩⟩,⟨⟨Z273,Z3684,Z273,Z273⟩,⟨(R Z1072 u86 86),(R (R Z5036 u42 42) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2210,Z6039,Z2210,Z2210⟩,⟨(R u113 Z2953 113),Z6876,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3866,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1388,(R (R Z5386 u86 86) u102 102),Z1388,Z1388⟩,⟨Z2357,Z6283,Z2357,Z2357⟩,⟨Z3115,Z7030,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),Z4534,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6563,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),Z7397,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7687,(R u65 Z117 65)⟩,⟨(R u79 Z788 79),Z4916,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,Z5854,Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z6747,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3733,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1165 88),(R Z5114 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2249,Z6083,Z2249,Z2249⟩,⟨(R (R Z3014 u90 90) u106 106),Z6900,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3994 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1405 20),(R Z5404 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6340,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3154 127),Z7104,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4714,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5689 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),Z6599,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3273 63),Z7459,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z194,Z3579,Z7805,Z194⟩,⟨(R u20 Z922 20),(R Z4966 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2006 104),Z5956,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2860,Z6791,Z2860,Z2860⟩⟩,⟨⟨(R u104 Z386 104),Z3765,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1242,(R (R Z5176 u42 42) u106 106),Z1242,Z1242⟩,⟨Z2287,Z6120,Z2287,Z2287⟩,⟨(R u127 Z3057 127),Z6963,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4106,Z579,Z579⟩,⟨(R Z1443 u90 90),(R Z5515 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2477,Z6446,Z2477,Z2477⟩,⟨Z3208,Z7150,Z3208,Z3208⟩⟩,⟨⟨Z710,Z4766,Z710,Z710⟩,⟨(R Z1787 u36 36),Z5752,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6656,Z2647,Z2647⟩,⟨Z3322,Z7577,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35094 ok35094)
