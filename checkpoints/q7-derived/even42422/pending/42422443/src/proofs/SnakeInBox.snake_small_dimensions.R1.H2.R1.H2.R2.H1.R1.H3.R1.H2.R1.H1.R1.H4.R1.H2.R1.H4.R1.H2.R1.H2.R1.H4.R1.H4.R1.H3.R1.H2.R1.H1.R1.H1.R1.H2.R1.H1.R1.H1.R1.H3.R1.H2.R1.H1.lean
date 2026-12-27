import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 1004411581171810364) (lf 57349)) (node (lf 127005875298439) (lf 14631067738) (lf 134148204101668) (lf 127005875298439)) (node (lf 11953940565910645915652) (lf 1080956277062271016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 8043735292514105196622) (lf 1892581) (lf 1892581))) (node (node (lf 756683911430455428) (lf 3277113) (lf 1044956066809110620) (lf 756683911430455428)) (node (lf 1351139265865973796) (lf 102264245534736) (lf 103361341259824) (lf 1351139265865973796)) (node (lf 8781650092566125297862) (lf 138550143057966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621449384) (lf 891817738707189768) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14161240211) (lf 3506535) (lf 747678904554389524) (lf 14161240211)) (node (lf 33538661720085) (lf 117653515960344) (lf 8560226102284798001212) (lf 33538661720085)) (node (lf 5704818709) (lf 100060658925622) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 122607492284452) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684861589) (lf 138549404860440) (lf 1044926379994693668) (lf 12684861589)) (node (lf 103916399583387) (lf 756690503600504860) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 1080987063388209216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 105015306240048) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1204363) (lf 3522833) (lf 990899676537126980) (lf 1204363)) (node (lf 57727112241161) (lf 954876381639639118) (lf 7674692302657953431590) (lf 57727112241161)) (node (lf 963883583311200390) (lf 1134999473396121640) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315726437) (lf 9150566962934502342742) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537279621) (lf 3293509) (lf 9002677715489687502856) (lf 10537279621)) (node (lf 8781505959233624260750) (lf 138548129792016) (lf 990906273405468720) (lf 8781505959233624260750)) (node (lf 12396716473473078771788) (lf 100059853537332) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584194637) (lf 1098983321566609416) (lf 7584194637) (lf 7584194637))) (node (node (lf 116558702747794) (lf 3195253) (lf 765693307761541140) (lf 116558702747794)) (node (lf 135802102669479) (lf 117653516058648) (lf 1098986069003436100) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 9298113876334496874550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187076642734132) (lf 115461539381284) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 111055640854564) (lf 1319063)) (node (lf 4094124085) (lf 954848888547082268) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057693) (lf 119860592590926) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 120959097602096) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1220741) (lf 3490079) (lf 1044943972181205062) (lf 1220741)) (node (lf 128105521160329) (lf 1080987066810892384) (lf 846770195682263082) (lf 128105521160329)) (node (lf 981897982089117834) (lf 8043744278822639026216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047274567) (lf 105013293342740) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892722831) (lf 3178833) (lf 6936723444023752441864) (lf 13892722831)) (node (lf 62126769446929) (lf 85767007469592) (lf 846774593728774194) (lf 62126769446929)) (node (lf 50033618231379) (lf 136347495432244) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 1004403881905946644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3825410057) (lf 3506559) (lf 7674647256766074994708) (lf 3825410057)) (node (lf 66524816023607) (lf 116553870311448) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 14362001472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 122606686961702) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362346525) (lf 1008913531129298998) (lf 891813885987192868) (lf 4362346525)) (node (lf 139100906021021) (lf 113260167282716) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218653) (lf 123159932829786) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 882803389875388466) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 1098989372571549770) (lf 13355901063)) (node (lf 1053944579064422562) (lf 7600761199080276983824) (lf 882806686598234160) (lf 1053944579064422562)) (node (lf 44535523139655) (lf 95662612414510) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282160193960349040680) (lf 1004393985495842824) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10805715081) (lf 3490139) (lf 1044909887320358920) (lf 10805715081)) (node (lf 33538930286643) (lf 1008898681950502936) (lf 7748569360841078079544) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 954876376337989684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175186128) (lf 1044940126843371540) (lf 16175186128) (lf 16175186128))) (node (node (lf 8043618171440365453450) (lf 107214597963800) (lf 9002902902068126203924) (lf 8043618171440365453450)) (node (lf 136901614297257) (lf 1117009263874179096) (lf 136901614297257) (lf 136901614297257)) (node (lf 1549304248956272664) (lf 1008919572671742016) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8121032761) (lf 105014769352746) (lf 8121032761) (lf 8121032761))) (node (node (lf 1400995) (lf 116559171977280) (lf 990899676335603748) (lf 1400995)) (node (lf 96718788228421268288241712) (lf 8265105201110486532124) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827023) (lf 981901273039798348) (lf 1827023) (lf 1827023)) (node (lf 1827007) (lf 1004411580903374904) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 90119) (lf 3227913) (lf 105015977803836) (lf 90119)) (node (lf 8486322021408760414342) (lf 16107462768) (lf 828753594659766310) (lf 8486322021408760414342)) (node (lf 125357547602052) (lf 9150404808059149271080) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876131) (lf 8265105228598277226574) (lf 1876131) (lf 1876131))) (node (node (lf 5033517067) (lf 3350935) (lf 1099000919389798492) (lf 5033517067)) (node (lf 61026049810471) (lf 1008885487811166224) (lf 936856480001851440) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 9150512897748741242926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7181262891) (lf 909801897895477256) (lf 7181262891) (lf 7181262891))) (node (node (lf 46731190542357) (lf 3228009) (lf 828743699055018004) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 138546787024920) (lf 990895279363031100) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 1116992771199598646) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 122608163455012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414157133615939732) (lf 927831143905607708) (lf 846770192460890148) (lf 8117414157133615939732)) (node (lf 138001260109979) (lf 783712101364776988) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817037) (lf 1135039055815114816) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 122608163455024) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3178773) (lf 107764958199876) (lf 1597587)) (node (lf 31338833158153) (lf 1080977171206242382) (lf 828755793683021866) (lf 31338833158153)) (node (lf 1663051) (lf 117659019165736) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 9298167937122211463254) (lf 7852630117) (lf 7852630117))) (node (node (lf 10470162570) (lf 3227975) (lf 801715503818375176) (lf 10470162570)) (node (lf 7583703087) (lf 1116971880478769168) (lf 990907372917112880) (lf 7583703087)) (node (lf 12396716473473078755344) (lf 1116992771199516724) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584211023) (lf 122605478903828) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 3252619) (lf 882786895388868628) (lf 1237015)) (node (lf 135801968320663) (lf 136347495432216) (lf 936859780415881290) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 954865381221597242) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 120952655151140) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269903) (lf 10939269172) (lf 127550328537124) (lf 1269903)) (node (lf 8389107771) (lf 1134992876326256668) (lf 8389107771) (lf 8389107771)) (node (lf 68725718491165) (lf 138552290541646) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 127550328922160) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1098987173548294214) (lf 2617319431)) (node (lf 1044936279962468488) (lf 1117024662070427760) (lf 936842188229836842) (lf 1044936279962468488)) (node (lf 44535388921925) (lf 8855446054063609479208) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927463) (lf 122607895044152) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706439) (lf 3162451) (lf 747672312182259720) (lf 13892706439)) (node (lf 63225878470707) (lf 1080949679992307736) (lf 9002947954557074407474) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 14227767348) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695729) (lf 1004410478975811604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6107144219) (lf 107212047908880) (lf 7674674278363839266836) (lf 6107144219)) (node (lf 35737953542185) (lf 131948912148504) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120885333) (lf 16643981376) (lf 8120885333) (lf 8120885333)) (node (lf 16712130743) (lf 1004410480183771174) (lf 16712130743) (lf 16712130743))) (node (node (lf 6509830169) (lf 102265520652346) (lf 101162317971492) (lf 6509830169)) (node (lf 138551150198940) (lf 123155772080156) (lf 138551150198940) (lf 138551150198940)) (node (lf 9298167940976811344028) (lf 131956428636256) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974943) (lf 936846585403932722) (lf 974943) (lf 974943)))) (node (node (node (lf 22541129293831) (lf 3506479) (lf 990906273606893648) (lf 22541129293831)) (node (lf 3288686629) (lf 8855193839290336739344) (lf 945857082320945200) (lf 3288686629)) (node (lf 43435743043599) (lf 1008901980485582894) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803303) (lf 74773166424072) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3293533) (lf 6936804508817045258248) (lf 1204243)) (node (lf 33538661834789) (lf 95661806960664) (lf 9002947957855609290808) (lf 33538661834789)) (node (lf 7852433491) (lf 1008922871206674484) (lf 7852433491) (lf 7852433491)) (node (lf 7852679251) (lf 122605479493652) (lf 7852679251) (lf 7852679251))) (node (node (lf 85837127663781805736280084) (lf 10939269144) (lf 9002947938064399990804) (lf 85837127663781805736280084)) (node (lf 136351858475176) (lf 1080981565829988376) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398212635) (lf 1008922871206674496) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 860290894329774122) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368103) (lf 131954482479168) (lf 108858899480612) (lf 1368103)) (node (lf 565315) (lf 783718698434543656) (lf 565315) (lf 565315)) (node (lf 6510321697) (lf 981902372551442508) (lf 6510321697) (lf 6510321697)) (node (lf 8658067553) (lf 990893079467360312) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3391755) (lf 891820491177246788) (lf 1106053)) (node (lf 31338833174565) (lf 16644595832) (lf 909818389160394790) (lf 31338833174565)) (node (lf 47834057990151) (lf 8855274917277769089064) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 9150666037728258162766) (lf 1892515) (lf 1892515))) (node (node (lf 1400971) (lf 3473729) (lf 1099005865245966440) (lf 1400971)) (node (lf 96218744414351) (lf 9664299024) (lf 1098986069003108400) (lf 96218744414351)) (node (lf 44535523155985) (lf 8855401021365870575662) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250155) (lf 1004418174752014344) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840616371656237074) (lf 3244397) (lf 936830091722522644) (lf 83418980840616371656237074)) (node (lf 30239992635415) (lf 954863182198259736) (lf 7453376426261984362564) (lf 30239992635415)) (node (lf 121510330785941) (lf 123157516910646) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867093) (lf 108864469516324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 221207) (lf 11275624488) (lf 1044928579017981988) (lf 221207)) (node (lf 9224227824150620029082) (lf 7822203199355556839452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605901) (lf 14362001484) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 108858027065392) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 1099000917779185732) (lf 2483101701)) (node (lf 57728186064937) (lf 1008922875703066708) (lf 909820588183650346) (lf 57728186064937)) (node (lf 99740291233317385855918146) (lf 136350717116456) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852564517) (lf 8855446081551400173658) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154255887) (lf 3162443) (lf 891787497707962376) (lf 3154255887)) (node (lf 4362477609) (lf 8265105194513416765456) (lf 120953527566384) (lf 4362477609)) (node (lf 132506252353681) (lf 954865381221548084) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 105013292957716) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642899) (lf 3187075) (lf 990873288056373268) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 14227767320) (lf 9003056057440805912656) (lf 9076653868811560468630)) (node (lf 7986667591) (lf 12482871354) (lf 7986667591) (lf 7986667591)) (node (lf 9298276040563618513108) (lf 127558314950692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1564823) (lf 123156241842228) (lf 846774590507466788) (lf 1564823)) (node (lf 68723839311925) (lf 9297996768450533867548) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890978005) (lf 131955623329876) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 134153237332016) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 945866978798223434) (lf 4765048839)) (node (lf 3959808043) (lf 79169132363792) (lf 846774590507466800) (lf 3959808043)) (node (lf 59928551710789) (lf 95661807009838) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 12818677855) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398537) (lf 3293523) (lf 765686710691774472) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 819747494782369816) (lf 846777892263657528) (lf 92487031319405306755432466)) (node (lf 118211795902611) (lf 16107044916) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184944) (lf 909808494965243924) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10537361547) (lf 954852740864573456) (lf 7748479269057321205780) (lf 10537361547)) (node (lf 66524279119913) (lf 963883575726948376) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120885273) (lf 117653516156992) (lf 8120885273) (lf 8120885273)) (node (lf 16577650871) (lf 1004418176765280294) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805813393) (lf 1008908582051905594) (lf 909830483788398628) (lf 10805813393)) (node (lf 516155) (lf 927827290380402716) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 138554572243056) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 1044940128856637490) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740061023700435124228) (lf 3162419) (lf 990907373118521426) (lf 9740061023700435124228)) (node (lf 7315218469) (lf 8264925050528321617936) (lf 1098979471933243440) (lf 7315218469)) (node (lf 131405666967755) (lf 11677564974) (lf 131405666967755) (lf 131405666967755)) (node (lf 132506789388457) (lf 1004400582565707784) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 7674692286165279014920) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 1080959575597105176) (lf 7748515319844572790844) (lf 64324987412517)) (node (lf 51132995624981) (lf 1135024762163740724) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 122606686879780) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537361557) (lf 113260637044760) (lf 9003001981259928535060) (lf 10537361557)) (node (lf 33539064487979) (lf 1117012562409111576) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 1008923970718318656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905708437688) (lf 891806191083634730) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88859811120682653817520134) (lf 1335372) (lf 1044949469739221028) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8855220874082240544808) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 1008926169741606988) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658034753) (lf 122607895412792) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 936856481008582724) (lf 1597573)) (node (lf 26940786663433) (lf 116561319460940) (lf 1098969576328527910) (lf 26940786663433)) (node (lf 12027736550504384708614) (lf 981877083783823400) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 9150593983432754987092) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3178821) (lf 666607514057605128) (lf 11476885643)) (node (lf 855780147877691534) (lf 119856431841296) (lf 936859778536783920) (lf 855780147877691534)) (node (lf 62128917192781) (lf 9150593962542034059310) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194667) (lf 1044909887320743944) (lf 7584194667) (lf 7584194667))) (node (node (lf 117108525670547) (lf 3482023) (lf 747678905225494548) (lf 117108525670547)) (node (lf 101717107957927) (lf 524312) (lf 9002956971651933814852) (lf 101717107957927)) (node (lf 134705007206597) (lf 7822347328837284118582) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582389332) (lf 111057050353700) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 778263) (lf 1134999476013858856) (lf 101158828245028) (lf 778263)) (node (lf 35738222026805) (lf 837755296490618908) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 16643981388) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084829) (lf 114362027737136) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 945864786217418822) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 1008923977362178134) (lf 93465736511530) (lf 89464347826477860678582280)) (node (lf 129207314800843) (lf 7896134297435675148328) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301985295) (lf 3490125) (lf 74774038741000) (lf 5301985295)) (node (lf 7583834161) (lf 9150666003643397701648) (lf 134148204101680) (lf 7583834161)) (node (lf 1080987069898670224) (lf 116553870213172) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943791) (lf 801722103908155412) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 3506557) (lf 6789203541226405904404) (lf 963870385950048390)) (node (lf 31339772813337) (lf 16107044888) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 138550948364346) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980628) (lf 134153237332004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140627507527822) (lf 837769597188259894) (lf 97863783039012) (lf 8191210140627507527822)) (node (lf 4094074909) (lf 1080949679992602652) (lf 4094074909) (lf 4094074909)) (node (lf 121510733455517) (lf 123159664394326) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104999932092) (lf 1004403883919212594) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 1044946171204460618) (lf 13355786375)) (node (lf 129205167055019) (lf 1008885487810838544) (lf 1044932977064558640) (lf 129205167055019)) (node (lf 59929625501773) (lf 1080959575597154350) (lf 59929625501773) (lf 59929625501773)) (node (lf 15503777959) (lf 105012487553032) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072136) (lf 3277145) (lf 882780298319101960) (lf 82209907429036952849072136)) (node (lf 1089973376620322978) (lf 927833887449874456) (lf 8117450199120411656248) (lf 1089973376620322978)) (node (lf 8929206034056162730178) (lf 117653516156980) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279994892218925104) (lf 945837291984273428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14698111123) (lf 1080971122617221136) (lf 7748515297854340235284) (lf 14698111123)) (node (lf 66524816023577) (lf 963886874261880856) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967193) (lf 136347495530560) (lf 8120967193) (lf 8120967193)) (node (lf 8121131113) (lf 105014501408806) (lf 8121131113) (lf 8121131113))) (node (node (lf 319523) (lf 1135009371618508858) (lf 1044938474622779428) (lf 319523)) (node (lf 1564855) (lf 8855364982673246896156) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1080977167783411788) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 1098983324385181746) (lf 2023647) (lf 2023647)))) (node (node (node (lf 92918464454791) (lf 3359031) (lf 115461539594322) (lf 92918464454791)) (node (lf 7315365937) (lf 9664102416) (lf 936852081955274800) (lf 7315365937)) (node (lf 131405532717255) (lf 119858445107246) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150666052579048063144) (lf 1004406080123928584) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3162467) (lf 8560226073697495678984) (lf 14161191059)) (node (lf 64325524332597) (lf 4295393304) (lf 7674737350748855124028) (lf 64325524332597)) (node (lf 6241820741) (lf 1135030259721961524) (lf 6241820741) (lf 6241820741)) (node (lf 16846332147) (lf 6375735332) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805813397) (lf 123156241842200) (lf 828753594659684388) (lf 10805813397)) (node (lf 94905178124558541550600218) (lf 1135030259721961496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139083) (lf 1008926169741606976) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1044940128319766570) (lf 8389615707) (lf 8389615707))) (node (node (lf 127005338443943) (lf 14228676692) (lf 120953527566372) (lf 127005338443943)) (node (lf 1613893) (lf 11274715176) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1117024657037197388) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 882808887433527356) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 936852082962071612) (lf 90117)) (node (lf 6715398561535624495238) (lf 14631329882) (lf 765703199339659302) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 1134999473396023336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8265096221399022469198) (lf 1925349) (lf 1925349))) (node (node (lf 92368171745412) (lf 3309881) (lf 120959097733212) (lf 92368171745412)) (node (lf 1433647) (lf 9664200720) (lf 1098981670956531760) (lf 1433647)) (node (lf 8191291231262545068174) (lf 1008901980485681198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 891787499385962504) (lf 1925227) (lf 1925227))) (node (node (lf 14161436819) (lf 3539303) (lf 765693303332306964) (lf 14161436819)) (node (lf 64325524299813) (lf 123151745187864) (lf 936852083834486844) (lf 64325524299813)) (node (lf 7852433429) (lf 927841584031465526) (lf 7852433429) (lf 7852433429)) (node (lf 16846315731) (lf 105015708942372) (lf 16846315731) (lf 16846315731))) (node (node (lf 14832345237) (lf 89620667072540) (lf 91266713174052) (lf 14832345237)) (node (lf 138001394393259) (lf 92369446043676) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 1117015860944044096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 122607492284464) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335435) (lf 3424531) (lf 1004423676336767044) (lf 1335435)) (node (lf 31339370061861) (lf 963883580894396494) (lf 8560136018197622521894) (lf 31339370061861)) (node (lf 1035941177349128326) (lf 11274911784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852597349) (lf 9298140915524447191126) (lf 7852597349) (lf 7852597349))) (node (node (lf 85771571773572) (lf 3342661) (lf 747672307484622856) (lf 85771571773572)) (node (lf 3288719401) (lf 927820693310636048) (lf 1044949469739221040) (lf 3288719401)) (node (lf 12396644407632502292496) (lf 12214255668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8389501005) (lf 1099000913752653832) (lf 8389501005) (lf 8389501005))) (node (node (lf 116558232961156) (lf 3277173) (lf 801722100888240148) (lf 116558232961156)) (node (lf 135802102669463) (lf 119852807749656) (lf 909835983628353606) (lf 135802102669463)) (node (lf 990909030104334484) (lf 8265105215404137693238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028083) (lf 115455096930340) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319055) (lf 1080959579020197934) (lf 114354578391076) (lf 1319055)) (node (lf 33539064504349) (lf 981870486713958428) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556749) (lf 123159127523406) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658288700) (lf 120952655151152) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1613957) (lf 3178789) (lf 108864469827654) (lf 1613957)) (node (lf 101166412513416) (lf 1117015865977405536) (lf 9002857878166480322602) (lf 101166412513416)) (node (lf 1053955576127045770) (lf 8265105207707556298792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047274535) (lf 14965792804) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3211601) (lf 7231871349203642138632) (lf 11745222795)) (node (lf 91882494649641645491159056) (lf 954848888546885656) (lf 9002857882564526833714) (lf 91882494649641645491159056)) (node (lf 102158438020456222141603906) (lf 138546787123252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1004406080929234964) (lf 1974385) (lf 1974385))) (node (node (lf 84626873552489231146975240) (lf 3539327) (lf 801722104780570644) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 117653516156952) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553853078) (lf 14630469696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 1004400584578973734) (lf 16712130803) (lf 16712130803))) (node (node (lf 6509830173) (lf 1080963977066709046) (lf 936849882931986468) (lf 6509830173)) (node (lf 12685099164) (lf 116558702215196) (lf 12685099164) (lf 12685099164)) (node (lf 139103053717661) (lf 131956025983066) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 1004410480989077554) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 1099000918181838922) (lf 13356032135)) (node (lf 1053937981793255562) (lf 6862945479326081286160) (lf 891813885987192880) (lf 1053937981793255562)) (node (lf 61028331806795) (lf 927837185984954414) (lf 61028331806795) (lf 61028331806795)) (node (lf 13282196222757368004648) (lf 860280996443275272) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14026940553) (lf 3178845) (lf 74774038839304) (lf 14026940553)) (node (lf 31339638579237) (lf 1080956277062172696) (lf 8117504242315940200504) (lf 31339638579237)) (node (lf 1744981) (lf 1008919572671742004) (lf 1744981) (lf 1744981)) (node (lf 132507124957392) (lf 1044916484390510612) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1286173) (lf 102265520603160) (lf 7748542319452104507412) (lf 1286173)) (node (lf 12416630952) (lf 1135023662652096536) (lf 12416630952) (lf 12416630952)) (node (lf 1549304248956256280) (lf 1117005965339246656) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 113643749955258445950943288) (lf 860285396771553322) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1466531) (lf 123156241842240) (lf 1044942872669356068) (lf 1466531)) (node (lf 96718788228421268288241696) (lf 8855446047466539712540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 1008922871206674508) (lf 1843297) (lf 1843297)) (node (lf 1126035162746568894) (lf 1004417078461595704) (lf 1126035162746568894) (lf 1126035162746568894))))) (node (node (node (node (lf 155655) (lf 3260681) (lf 103361341546556) (lf 155655)) (node (lf 8486322024707295297670) (lf 16107724912) (lf 846767993437683750) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 837761893963087912) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 8855401038958056620110) (lf 1925351) (lf 1925351))) (node (node (lf 9814001136677396004875) (lf 3375425) (lf 127556167499880) (lf 9814001136677396004875)) (node (lf 91276186993368266130636814) (lf 1080943082922835984) (lf 990899676335603760) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 8265096203806836424750) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 1004413776705437704) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 3260777) (lf 846758097832935444) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 100059853537304) (lf 1044938474891575356) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 1135007169977516086) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 107764957872164) (lf 2007157) (lf 2007157))) (node (node (lf 270363) (lf 963877533110681628) (lf 882798990016725028) (lf 270363)) (node (lf 138001260044443) (lf 95667980976156) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 1135043453861691456) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 107764957872176) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 107759388057668) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1135020366734786638) (lf 846770192460939306) (lf 57728185999397)) (node (lf 50033081294923) (lf 119858042454056) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693637) (lf 9150666042126304673878) (lf 7315693637) (lf 7315693637))) (node (node (lf 10470113412) (lf 3260743) (lf 828737101985251336) (lf 10470113412)) (node (lf 35737416622097) (lf 7822347307946563190800) (lf 115455969345584) (lf 35737416622097)) (node (lf 132506252353743) (lf 1135007169977434164) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210991) (lf 747678908379611156) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691192343) (lf 3424633) (lf 909808493555744788) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 138546787123224) (lf 945866979670638666) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 1008908577555349562) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028053) (lf 122610311200804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1564827) (lf 10939367476) (lf 7248150564) (lf 1564827)) (node (lf 68723570860061) (lf 7822239228152575868956) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983244) (lf 117661971955796) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067245789) (lf 127558314950704) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1099000917913403462) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1135043456478969976) (lf 1044928579286925354) (lf 1044936279962468488)) (node (lf 51132727140427) (lf 9298167911833444024360) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577798375) (lf 105015977697340) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892968591) (lf 3195219) (lf 765686706665242632) (lf 13892968591)) (node (lf 63225610002451) (lf 1116978477548142616) (lf 1098976173398786098) (lf 63225610002451)) (node (lf 102158438020456222074355730) (lf 14362001460) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722499121) (lf 891817739512496148) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3959644179) (lf 10939924496) (lf 828743702544842772) (lf 3959644179)) (node (lf 35737953542169) (lf 136347495530520) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167513) (lf 16912449600) (lf 5839167513) (lf 5839167513)) (node (lf 16577880279) (lf 1004411579695415334) (lf 16577880279) (lf 16577880279))) (node (node (lf 4362346513) (lf 927843788759089210) (lf 1098979471933243428) (lf 4362346513)) (node (lf 138551150198940) (lf 131951865233436) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232520860) (lf 136354475212896) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 1004417078058942514) (lf 909407) (lf 909407)))) (node (node (node (lf 22541666230281) (lf 3522863) (lf 1044949469739343952) (lf 22541666230281)) (node (lf 4094042155) (lf 783705504295010320) (lf 990893079265738800) (lf 4094042155)) (node (lf 100949364644900102929465358) (lf 1080959575597252654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789404841) (lf 122604673695752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422724115) (lf 3318163) (lf 7674674271766769500168) (lf 3422724115)) (node (lf 33538661834773) (lf 11677319192) (lf 990893080339775544) (lf 33538661834773)) (node (lf 5704933397) (lf 1080980466318344244) (lf 5704933397) (lf 5704933397)) (node (lf 7852679219) (lf 1098983322371915796) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478164998020239958042) (lf 286744) (lf 8117513229723985657876) (lf 10478164998020239958042)) (node (lf 136351858475176) (lf 1117010363385823256) (lf 136351858475176) (lf 136351858475176)) (node (lf 67626072694859) (lf 1080980466318344256) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 882810541734133802) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 136350381572160) (lf 1098987168514752548) (lf 30239724216359)) (node (lf 581699) (lf 95668786282536) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 1008923970718318668) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 1044936275599810616) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3440907) (lf 891820484734795844) (lf 1138821)) (node (lf 22542605918217) (lf 16912769148) (lf 936839987327270950) (lf 22542605918217)) (node (lf 12027736550504854511682) (lf 11274813480) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990891) (lf 8265105231896812109908) (lf 1990891) (lf 1990891))) (node (node (lf 1663115) (lf 3506497) (lf 134153237332076) (lf 1663115)) (node (lf 131403384971431) (lf 113259361976336) (lf 936857579513495600) (lf 131403384971431)) (node (lf 62128917192783) (lf 9150548926545760272430) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 990866691188293640) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 1044916484390027284) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 1008906378532012056) (lf 891820485607211076) (lf 65424633258023)) (node (lf 134704470319301) (lf 131953610063926) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867061) (lf 108858027065380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 221199) (lf 954855490918711336) (lf 93465736462372) (lf 221199)) (node (lf 9224227824150619963546) (lf 8043564128240474112028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398229021) (lf 14630469708) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 122608834625584) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 909835989198389318) (lf 4630585349)) (node (lf 57727649128457) (lf 1008922877850550356) (lf 936842186350526506) (lf 57727649128457)) (node (lf 99739700883462732043010058) (lf 138549740404776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6778560549) (lf 9298239996915272777818) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301739535) (lf 3195211) (lf 909801896485879816) (lf 5301739535)) (node (lf 3288670225) (lf 8855401004873196158992) (lf 1098999263142838320) (lf 3288670225)) (node (lf 131956429430990) (lf 1135009369000722484) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194319) (lf 81370236190740) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 3219847) (lf 1044916484390125588) (lf 12282159239)) (node (lf 1515577) (lf 14362001432) (lf 9003002015344788996178) (lf 1515577)) (node (lf 5839052823) (lf 116560715481146) (lf 5839052823) (lf 5839052823)) (node (lf 1135043461982863588) (lf 12818677796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1826967) (lf 123158389325876) (lf 882803388063301668) (lf 1826967)) (node (lf 4362575901) (lf 10469507100) (lf 4362575901) (lf 4362575901)) (node (lf 139103322218715) (lf 136353669906516) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105000128732) (lf 134148203995184) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 1004418179181199434) (lf 9597689991)) (node (lf 32438747488267) (lf 9663873040) (lf 882803388063301680) (lf 32438747488267)) (node (lf 59929625469003) (lf 11677368366) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911015) (lf 860268901815189512) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035244966473436872712) (lf 3342675) (lf 801715503818473480) (lf 10035244966473436872712)) (node (lf 102816619585683) (lf 92363272028184) (lf 9002857885863061717048) (lf 102816619585683)) (node (lf 133605361361107) (lf 16643981364) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225344864161882050265136) (lf 1004413777510744084) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550643867) (lf 954870333050617872) (lf 846758101054357524) (lf 12550643867)) (node (lf 66524279119897) (lf 1008919572671741976) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967253) (lf 119852807848000) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 990883183862710310) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15100813469) (lf 1008913531397734458) (lf 936852081955274788) (lf 15100813469)) (node (lf 516151) (lf 963856087936237596) (lf 516151) (lf 516151)) (node (lf 794719) (lf 138555109113976) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 1044932977064927282) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740061028098481635332) (lf 3195187) (lf 1004423677276291154) (lf 9740061028098481635332)) (node (lf 7315365931) (lf 8855220860888101011472) (lf 882808885621522480) (lf 7315365931)) (node (lf 114912858300559) (lf 113261375242286) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904835899561) (lf 860288693024784392) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3490145) (lf 8560136001704948105224) (lf 10134659219)) (node (lf 64324987412501) (lf 1116988373152940056) (lf 8117450201319434911804) (lf 64324987412501)) (node (lf 64327135158341) (lf 1008926169741606964) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 105014769303588) (lf 8255332403) (lf 8255332403))) (node (node (lf 12684861595) (lf 116561319460888) (lf 9003056024455457079316) (lf 12684861595)) (node (lf 32439015923739) (lf 1135026961187029016) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825607806998102042) (lf 1080981565829988416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905708339384) (lf 909820589593149482) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88859811120685952352403462) (lf 1597516) (lf 114356457701412) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 819747494782468136) (lf 1630403) (lf 1630403)) (node (lf 123709957996704) (lf 1080987063388209228) (lf 123709957996704) (lf 123709957996704)) (node (lf 8657969249) (lf 1098983324787834936) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 945863686705791044) (lf 1138823)) (node (lf 57727649128487) (lf 123156241842252) (lf 6936804525309719674918) (lf 57727649128487)) (node (lf 98531217821735768159698950) (lf 1008898681950699560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 9298239993616737894484) (lf 1990819) (lf 1990819))) (node (node (lf 13624369291) (lf 3195205) (lf 666607514862911496) (lf 13624369291)) (node (lf 1071961176664260774) (lf 123154966773776) (lf 990902974870536240) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 9298167915131978907694) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792478797) (lf 105012488142856) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670533) (lf 3506545) (lf 6936723450620822208532) (lf 117108525670533)) (node (lf 101717107957911) (lf 5100797976) (lf 9003002007648207601732) (lf 101717107957911)) (node (lf 121510330671253) (lf 8265096208204882935862) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582258228) (lf 122609103093796) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 778255) (lf 11678277678) (lf 103358119936036) (lf 778255)) (node (lf 4362575931) (lf 85766202359836) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 16912449612) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 114355585286192) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1122437) (lf 3522845) (lf 945864779774967878) (lf 1122437)) (node (lf 101716168335497) (lf 1080981569252753494) (lf 6936777505910978658346) (lf 101716168335497)) (node (lf 129206509461643) (lf 8855364989270316662824) (lf 129206509461643) (lf 129206509461643)) (node (lf 134155989721284) (lf 9298276029010826690656) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 9731956875) (lf 3359055) (lf 1098953083654012936) (lf 9731956875)) (node (lf 7583703057) (lf 85765396856856) (lf 6936804531906789441586) (lf 7583703057)) (node (lf 1080987069898670224) (lf 117653516058676) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 1004400583371014164) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 3539325) (lf 6936777493816350752788) (lf 31337759285257)) (node (lf 66524279136309) (lf 16643981336) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 622656) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982748884) (lf 134148203995172) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1318945) (lf 100066497396790) (lf 1098976173398310948) (lf 1318945)) (node (lf 8389107765) (lf 1116978477548437532) (lf 8389107765) (lf 8389107765)) (node (lf 139103053766813) (lf 131955757547606) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104597278908) (lf 860290894866645042) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 111063493083210) (lf 11208351879)) (node (lf 129204361715851) (lf 1116971880478343184) (lf 97863783039024) (lf 129204361715851)) (node (lf 59929625468997) (lf 1135002771930906670) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908841) (lf 74773166325768) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090458612408328) (lf 3342681) (lf 909801896485978120) (lf 10035389090458612408328)) (node (lf 1089971177395601554) (lf 954855485616750616) (lf 882806689282687032) (lf 1089971177395601554)) (node (lf 8043744303020015894674) (lf 119852807847988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 1004418175557320724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627467) (lf 13086654488) (lf 8117450179329202356244) (lf 12550627467)) (node (lf 66524279021593) (lf 981901273039798296) (lf 66524279021593) (lf 66524279021593)) (node (lf 1549304248956272724) (lf 138546787221568) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 66528306077753) (lf 91266713640998) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 1335360) (lf 103361341259812) (lf 352291)) (node (lf 1564847) (lf 9298086840443081441308) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 1117005965339246668) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 1099000916571226162) (lf 2023615) (lf 2023615)))) (node (node (node (lf 92918464454789) (lf 3408183) (lf 115455969452114) (lf 92918464454789)) (node (lf 7315365925) (lf 954842291477315600) (lf 945859281344233520) (lf 7315365925)) (node (lf 113813078204559) (lf 123156980039726) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080992019110461608) (lf 882810539452432392) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013723795) (lf 3195235) (lf 936823496532164616) (lf 12013723795)) (node (lf 31339638464533) (lf 426008) (lf 891816087560699964) (lf 31339638464533)) (node (lf 7852499029) (lf 1135039055815114804) (lf 7852499029) (lf 7852499029)) (node (lf 16443662547) (lf 14965669924) (lf 16443662547) (lf 16443662547))) (node (node (lf 12684894365) (lf 123158389325848) (lf 846767993437601828) (lf 12684894365)) (node (lf 103916399648939) (lf 1117024657037197336) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 1080983764853276736) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 105014769844266) (lf 8389615675) (lf 8389615675))) (node (node (lf 100616656707719) (lf 14362001443) (lf 1098999263142838308) (lf 100616656707719)) (node (lf 11953940565911115702338) (lf 963862685005807656) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942183) (lf 1135039055815114828) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1004410481660166204) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1004418178241675324) (lf 155653)) (node (lf 8486322024707362447522) (lf 15033720928) (lf 6789167522324991524902) (lf 8486322024707362447522)) (node (lf 125358554259650) (lf 819747495453573160) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990885) (lf 8855392031758801862734) (lf 1990885) (lf 1990885))) (node (node (lf 92368641532038) (lf 3359035) (lf 120953527591004) (lf 92368641532038)) (node (lf 26941189349415) (lf 954842291477413904) (lf 891820483057057840) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 1080959575597350958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742795) (lf 1004411577682149384) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 3178857) (lf 81367081975828) (lf 1220629)) (node (lf 64325524299797) (lf 131948911951896) (lf 9002947960054632546364) (lf 64325524299797)) (node (lf 64327672045637) (lf 954863182198341686) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 122607894986788) (lf 16846315699) (lf 16846315699))) (node (node (lf 121508719730837) (lf 89620667170844) (lf 93461709930532) (lf 121508719730837)) (node (lf 102816351084699) (lf 9297915703657241051164) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1135030259721961536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 105015708942384) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 3490067) (lf 1044942878508122180) (lf 1597579)) (node (lf 26940786647049) (lf 981897979403911246) (lf 846767996659007526) (lf 26940786647049)) (node (lf 1035945575395639430) (lf 113260972589096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 8855446079352376918102) (lf 7047258181) (lf 7047258181))) (node (node (lf 85771571773572) (lf 3162439) (lf 765686706262540296) (lf 85771571773572)) (node (lf 4362477615) (lf 954842291477512208) (lf 114356457701424) (lf 4362477615)) (node (lf 12396716465226540220432) (lf 954863182198259764) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110016824881924623630630988) (lf 105013292859412) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954848892909928580) (lf 3309941) (lf 828743699055116308) (lf 954848892909928580)) (node (lf 100617327796375) (lf 123151745286168) (lf 936857581392625734) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 12482773050) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 122609640030244) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1564833) (lf 1080971124630487086) (lf 115454224236580) (lf 1564833)) (node (lf 68723570860085) (lf 1008892084880834588) (lf 68723570860085) (lf 68723570860085)) (node (lf 51132995575837) (lf 131955220676686) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672121417788) (lf 122610311200816) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 108858899685446) (lf 13221666949)) (node (lf 127555698237606) (lf 1135030262339436640) (lf 891806191956049962) (lf 127555698237606)) (node (lf 1053962173196812426) (lf 9298122875837170237480) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 6912794663) (lf 122606687084582) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706443) (lf 3244369) (lf 7674593206973476683784) (lf 13892706443)) (node (lf 1466419) (lf 981870486713761816) (lf 9002893911361545863218) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 622644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 882810540257738772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 837759150552727568) (lf 9002812830075578630164) (lf 1269787)) (node (lf 66524279136297) (lf 119852807847960) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 15033172032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 1004403883113906214) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797329) (lf 1116999922186387510) (lf 945857082320945188) (lf 2214797329)) (node (lf 16912982202) (lf 117658213859356) (lf 16912982202) (lf 16912982202)) (node (lf 1135030266232520916) (lf 136354072559706) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007727) (lf 891817741525762098) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7305658333200028598407) (lf 3408175) (lf 945870277333106768) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 756683906530738192) (lf 909828284765110320) (lf 1053944578863022218)) (node (lf 61028331806791) (lf 963865983540789294) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282196226605860044840) (lf 74771018940424) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 14027071633) (lf 3244381) (lf 1098953083654111240) (lf 14027071633)) (node (lf 31339638579221) (lf 1116985074618007576) (lf 8560226100085774745656) (lf 31339638579221)) (node (lf 6241820755) (lf 1080977167783411764) (lf 6241820755) (lf 6241820755)) (node (lf 16175136976) (lf 105013293449236) (lf 16175136976) (lf 16175136976))) (node (node (lf 10478020867438799962132) (lf 102259078152216) (lf 8117477200926966628372) (lf 10478020867438799962132)) (node (lf 136351858475176) (lf 981902372551442456) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398278219) (lf 963886874261880896) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 860288695306485802) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3557105701) (lf 123158389325888) (lf 107759387836452) (lf 3557105701)) (node (lf 96718788228421268288176160) (lf 9298239962830412316700) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6510321745) (lf 1080980466318344268) (lf 6510321745) (lf 6510321745)) (node (lf 8658067577) (lf 945860937456959544) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 122608163848252) (lf 155659)) (node (lf 1384489) (lf 16643981347) (lf 882796790993518630) (lf 1384489)) (node (lf 1026937276495052932) (lf 102265856147496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 9150548944137946316878) (lf 1990887) (lf 1990887))) (node (node (lf 1171595) (lf 3408193) (lf 127550597431391) (lf 1171595)) (node (lf 91277957943850287122169870) (lf 1116971880478670864) (lf 1044942872669356080) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 8855392014166615818286) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943787) (lf 936823495659749384) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 3309929) (lf 882786895388770324) (lf 46732801187861)) (node (lf 1499191) (lf 12214255640) (lf 9003056046445689634876) (lf 1499191)) (node (lf 121510330785989) (lf 12214435894) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306159701) (lf 107758515421220) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 270351) (lf 1134996726765027356) (lf 891806189405683748) (lf 270351)) (node (lf 7010609527555859234970) (lf 783712102170083356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 13825065036) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 107758515421232) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3293461) (lf 122608700719172) (lf 1089541)) (node (lf 57727112224777) (lf 963886881576763476) (lf 882798990016774186) (lf 57727112224777)) (node (lf 58829174317131) (lf 123156577386536) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315693605) (lf 9298239994716249522262) (lf 7315693605) (lf 7315693605))) (node (node (lf 10470162564) (lf 3293511) (lf 846751500763168776) (lf 10470162564)) (node (lf 62126769446959) (lf 8265096187314162008080) (lf 1098993765584617520) (lf 62126769446959)) (node (lf 123709085573265) (lf 102258876825652) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449731119) (lf 1004393986301149204) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 3449251) (lf 936830091722620948) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 622616) (lf 990902975944425546) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1116994970222854202) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 127556167467044) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1826971) (lf 113260637044788) (lf 134148203610148) (lf 1826971)) (node (lf 4362575925) (lf 837755296893321244) (lf 4362575925) (lf 4362575925)) (node (lf 105180088500219139439820828) (lf 119860995244116) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139105067245757) (lf 12818677808) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 936859779543466058) (lf 4764852231)) (node (lf 127555698237576) (lf 702640708586242064) (lf 1098971775352274986) (lf 127555698237576)) (node (lf 59928820162635) (lf 9298239969427482083368) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257863) (lf 107764958093380) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842263877932630150) (lf 3227987) (lf 6789167505832317108232) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 1134992876326060056) (lf 7674692312553558081592) (lf 63225878437907)) (node (lf 120410953392339) (lf 14630469684) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129454063665) (lf 891794096455729172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6107389979) (lf 13087408144) (lf 7231970434992514236436) (lf 6107389979)) (node (lf 66524816023605) (lf 138546787221528) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967255) (lf 113254932774976) (lf 8120967255) (lf 8120967255)) (node (lf 16577781975) (lf 1004413778718703654) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830161) (lf 954865386523361338) (lf 882808885621522468) (lf 6509830161)) (node (lf 16912982172) (lf 136349911810076) (lf 16912982172) (lf 16912982172)) (node (lf 1135028616763703452) (lf 138553498501216) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 1004418177570586674) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 79790579942186610048679940) (lf 3244337) (lf 114356457824336) (lf 79790579942186610048679940)) (node (lf 7315267627) (lf 95667175669776) (lf 1044936275599491120) (lf 7315267627)) (node (lf 100949364644900102929432590) (lf 1116988373153087534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835915945) (lf 860285394489851912) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570207763) (lf 3375457) (lf 8560117987306438590472) (lf 5570207763)) (node (lf 64325524299827) (lf 927837185984806936) (lf 1044936275868319800) (lf 64325524299827)) (node (lf 51132995625029) (lf 1135023662652096564) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896979) (lf 1099000914557960212) (lf 7986896979) (lf 7986896979))) (node (node (lf 10478164998020038606868) (lf 1335320) (lf 9002956945263654748180) (lf 10478164998020038606868)) (node (lf 16644513960) (lf 1135024762163740696) (lf 16644513960) (lf 16644513960)) (node (lf 104575551798932480008470554) (lf 1117009263874179136) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905708437736) (lf 882798991828877354) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88858040197222780681601030) (lf 136352529055808) (lf 990902974870536228) (lf 88858040197222780681601030)) (node (lf 614467) (lf 7600842277067709333544) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 1117010363385823308) (lf 123709958095056) (lf 123709958095056)) (node (lf 8658034801) (lf 105015709368376) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3490059) (lf 909834883244310596) (lf 1204357)) (node (lf 57727112241189) (lf 16913031292) (lf 1044926379994775590) (lf 57727112241189)) (node (lf 12027664488512300269574) (lf 92364077531176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925315) (lf 8855401042256591503444) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3522881) (lf 134148204101727) (lf 11476787339)) (node (lf 131403384971407) (lf 116557896908816) (lf 1044943972181000240) (lf 131403384971407)) (node (lf 53331750412305) (lf 8265123225404600696878) (lf 53331750412305) (lf 53331750412305)) (node (lf 1126030764498567338) (lf 1004423672310235144) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 83418980840616371454885892) (lf 3408241) (lf 81371108507668) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 1116992771199516696) (lf 7748542345840383574084) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 136351656640566) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528305913909) (lf 122608834625572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 778267) (lf 1080956280485314600) (lf 1098971775351734308) (lf 778267)) (node (lf 9224227823600260169882) (lf 8264925057125391384604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 15033172044) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 111063492804656) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 909835982755938374) (lf 2483200005)) (node (lf 57728185999369) (lf 1117009268907638868) (lf 990885382684278826) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 963862685006004264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443580645) (lf 9298276025712291807322) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301723147) (lf 3244363) (lf 936823494652755976) (lf 5301723147)) (node (lf 7583703081) (lf 9150548910053085855760) (lf 127550597431344) (lf 7583703081)) (node (lf 123159329751184) (lf 524340) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175194287) (lf 122605479002132) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642887) (lf 3391869) (lf 81371108605972) (lf 14429642887)) (node (lf 35737953558581) (lf 14630469656) (lf 1044956067077619804) (lf 35737953558581)) (node (lf 135804116164807) (lf 131953878499386) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863572) (lf 7248535588) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1564815) (lf 131952334995508) (lf 891810587452260388) (lf 1564815)) (node (lf 8389140541) (lf 954848888547180572) (lf 8389140541) (lf 8389140541)) (node (lf 123709890977949) (lf 138552693194836) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105000128700) (lf 134155384815664) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 10134560903) (lf 3375401) (lf 990902975072010314) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 79169937670160) (lf 936846584397054000) (lf 90068884532267569981440010)) (node (lf 51132727140421) (lf 954858784151732270) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577781959) (lf 666607518017028104) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605750792) (lf 3178841) (lf 828737101985349640) (lf 10035389090457605750792)) (node (lf 133603213598867) (lf 11274616856) (lf 7453367412465659838520) (lf 133603213598867)) (node (lf 133605361377491) (lf 16912449588) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991998988336) (lf 936830092729516052) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14698127515) (lf 1008895936393117712) (lf 9002857866071852417044) (lf 14698127515)) (node (lf 35737953443865) (lf 1080977167783411736) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510256153) (lf 123151745384512) (lf 6510256153) (lf 6510256153)) (node (lf 2039929) (lf 1004423674323501094) (lf 2039929) (lf 2039929))) (node (node (lf 15100813457) (lf 1080966176089964602) (lf 945859281344233508) (lf 15100813457)) (node (lf 516143) (lf 981870486714155036) (lf 516143) (lf 516143)) (node (lf 778331) (lf 954876376337989708) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 105015306715186) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740061028098951421958) (lf 3391797) (lf 1044950575089516626) (lf 9740061028098951421958)) (node (lf 4094042149) (lf 9150368766067990708240) (lf 891816085010481200) (lf 4094042149)) (node (lf 131405666967751) (lf 116559910174766) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803241) (lf 828737104602660872) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3514795) (lf 846751503984590856) (lf 10403094675)) (node (lf 33538930286629) (lf 1135002771930857496) (lf 882808888305942588) (lf 33538930286629)) (node (lf 46734814781461) (lf 1135026961187029044) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 122606955348004) (lf 7718199347) (lf 7718199347))) (node (node (lf 14832345243) (lf 117658683621400) (lf 1098959680724369428) (lf 14832345243)) (node (lf 67623924949035) (lf 1080987063388209176) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 1117010363385823296) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905574121656) (lf 936842187357421610) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 100617059377319) (lf 13826023502) (lf 1098992666072973348) (lf 100617059377319)) (node (lf 1663171) (lf 837761893560385576) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1117015860944044108) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 1099000916973879352) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 945863680263340100) (lf 1204359)) (node (lf 31338833174537) (lf 131952334995532) (lf 8560118003799113007142) (lf 31338833174537)) (node (lf 127008023109831) (lf 1080956277062369320) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 8265123247394833252438) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3227973) (lf 6567707497755597504520) (lf 13624500363)) (node (lf 1071961176664260750) (lf 131951059927056) (lf 111057922768944) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 9150666020136072118318) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930637) (lf 74774039224328) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771907383428) (lf 3539313) (lf 9002758786880050085908) (lf 85771907383428)) (node (lf 135802102669491) (lf 113254932676632) (lf 1044942872938086468) (lf 135802102669491)) (node (lf 134705007206549) (lf 8855392018564662329398) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434528969722038816768052) (lf 114355585286180) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86441664369572614215221262) (lf 13087653934) (lf 107756703318052) (lf 86441664369572614215221262)) (node (lf 35738222026781) (lf 10469408796) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057741) (lf 116562057658446) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 115455096930352) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 990900776048754758) (lf 10000343173)) (node (lf 128105521160359) (lf 1080983768276009050) (lf 6936804527508742930474) (lf 128105521160359)) (node (lf 129207314768011) (lf 7896161319033439420456) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892455) (lf 9298276037806919712880) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3408207) (lf 747672308155727880) (lf 9731956871)) (node (lf 35737416572945) (lf 85766202163224) (lf 7674674294856513683506) (lf 35737416572945)) (node (lf 131956429430928) (lf 123151745286196) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040911023) (lf 860288693830090772) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677893641) (lf 3359103) (lf 7231925398996240449556) (lf 1677893641)) (node (lf 35737953558569) (lf 16912449560) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 13825065024) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 134155384815652) (lf 2023543) (lf 2023543))) (node (node (lf 2214830105) (lf 927841589735833654) (lf 846777889042399268) (lf 2214830105)) (node (lf 68723570810909) (lf 1134992876326354972) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218709) (lf 136353804124246) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056891) (lf 1004406082942500914) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355835527) (lf 3375405) (lf 111057922941002) (lf 13355835527)) (node (lf 129205167022219) (lf 702640711002193936) (lf 1098976173398310960) (lf 129205167022219)) (node (lf 12249124504285802504266) (lf 8264979110216524578862) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66528037642281) (lf 122604673597448) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956873) (lf 3359067) (lf 936823494652854280) (lf 9731956873)) (node (lf 1089973376418857106) (lf 963862685005709336) (lf 8117477220718175928376) (lf 1089973376418857106)) (node (lf 8929188018558074372242) (lf 123151745384500) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124957392) (lf 990896931314827284) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14698111115) (lf 100066497314840) (lf 882786898073387028) (lf 14698111115)) (node (lf 94298575369917379513745432) (lf 1008922871206674456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1549291054145634328) (lf 954876376337989696) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8121131065) (lf 122606687453222) (lf 8121131065) (lf 8121131065))) (node (node (lf 417827) (lf 1597504) (lf 1098981670956531748) (lf 417827)) (node (lf 35738222010417) (lf 8265096193911231774748) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827035) (lf 1135020364117164108) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 1004406083345154104) (lf 1958111) (lf 1958111)))) (node (node (node (lf 756683911430455428) (lf 3424567) (lf 1098993770618060882) (lf 756683911430455428)) (node (lf 1351112876781551652) (lf 1008885487811067920) (lf 990895278289027120) (lf 1351112876781551652)) (node (lf 131405532717199) (lf 131953073193006) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117020816129425576) (lf 882780300131205128) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161207443) (lf 3309923) (lf 990866692060708872) (lf 14161207443)) (node (lf 64325255864357) (lf 5100699672) (lf 8117477222917199183932) (lf 64325255864357)) (node (lf 6241820693) (lf 837769591349788726) (lf 6241820693) (lf 6241820693)) (node (lf 16443662515) (lf 105015306240036) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832378013) (lf 131952334995480) (lf 882796790993436708) (lf 14832378013)) (node (lf 103916399648923) (lf 1135039055815114776) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 1117012562409111616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 93465736896554) (lf 8255332443) (lf 8255332443))) (node (node (lf 100617059360903) (lf 14362632278) (lf 127550597431332) (lf 100617059360903)) (node (lf 11953868503918561476612) (lf 981877083783725096) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 942187) (lf 1135043453861691468) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 891817742196850748) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 990895278490615868) (lf 286725)) (node (lf 8486285992611741450374) (lf 15033983072) (lf 6936741474914936373286) (lf 8486285992611741450374)) (node (lf 116561454579844) (lf 100066832859176) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876163) (lf 9298113889528636407886) (lf 1876163) (lf 1876163))) (node (node (lf 92368641532036) (lf 3391803) (lf 122610311331932) (lf 92368641532036)) (node (lf 25841409253391) (lf 963849490866372624) (lf 909834881834975280) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 8265069182209072152622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742763) (lf 909832137216704520) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004497941) (lf 3211625) (lf 801722100888141844) (lf 29139004497941)) (node (lf 64324987297813) (lf 136347495333912) (lf 945859283089244220) (lf 64324987297813)) (node (lf 51132995510293) (lf 1008906378532094006) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 105015977410596) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832607389) (lf 13087506460) (lf 828755793682972708) (lf 14832607389)) (node (lf 138001260109995) (lf 783712100559470620) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1117024657037197376) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 105015977410608) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 3522835) (lf 1044942872669577284) (lf 1335443)) (node (lf 57727649128485) (lf 1008919577168183374) (lf 8560226090190170095654) (lf 57727649128485)) (node (lf 8486466157489704943750) (lf 116559507521576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258149) (lf 9150593984532266614870) (lf 7047258149) (lf 7047258149))) (node (node (lf 9664807044) (lf 3211591) (lf 74770012209160) (lf 9664807044)) (node (lf 3288719377) (lf 963849490866470928) (lf 1098992666072973360) (lf 3288719377)) (node (lf 12396716473473078771728) (lf 1008906378532012084) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 81370236092436) (lf 1957999) (lf 1957999))) (node (node (lf 116558702747780) (lf 3342709) (lf 846758097833033748) (lf 116558702747780)) (node (lf 135801968418983) (lf 131948912050200) (lf 990900776921169990) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 102259682181178) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 120959097602084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269911) (lf 102265520603188) (lf 120952453464100) (lf 1269911)) (node (lf 4094124061) (lf 1080949679992504348) (lf 4094124061) (lf 4094124061)) (node (lf 68725718556701) (lf 136353267253326) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852565098911132447113276) (lf 127556167467056) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3260709) (lf 122608834936902) (lf 1105927)) (node (lf 127554691580040) (lf 1135030264486920288) (lf 909820590465564714) (lf 127554691580040)) (node (lf 8634058124478159274122) (lf 8855419032465845207080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108203214782563847118569510) (lf 14965792816) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11745222791) (lf 3293521) (lf 8560036922513145774088) (lf 11745222791)) (node (lf 32439284441139) (lf 1008892084880637976) (lf 9002902918560800620594) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 13825065012) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 882786897200971796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959660571) (lf 89619861864464) (lf 6936804515414115024916) (lf 3959660571)) (node (lf 66524279136281) (lf 123151745384472) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510272597) (lf 16107044928) (lf 6510272597) (lf 6510272597)) (node (lf 16712130775) (lf 882796792805621798) (lf 16712130775) (lf 16712130775))) (node (node (lf 4362346521) (lf 1135007172595253302) (lf 1044936275599491108) (lf 4362346521)) (node (lf 138551150198940) (lf 119857237147676) (lf 138551150198940) (lf 138551150198940)) (node (lf 1008927827197329564) (lf 138553095848026) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007711) (lf 1004411580500721714) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1122313) (lf 3440943) (lf 1004418179583852624) (lf 1122313)) (node (lf 8633913991695749628042) (lf 92368640737296) (lf 936849882931986480) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 981880382318706734) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860028456) (lf 105012487651336) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 936836693155233928) (lf 3277149) (lf 9002812823478508863496) (lf 936836693155233928)) (node (lf 64325255864371) (lf 1134999473395925016) (lf 936849884811231288) (lf 64325255864371)) (node (lf 5704933445) (lf 981901273039798324) (lf 5704933445) (lf 5704933445)) (node (lf 1990771) (lf 81371108990996) (lf 1990771) (lf 1990771))) (node (node (lf 10478164982626875818004) (lf 107214866432024) (lf 909808495837659156) (lf 10478164982626875818004)) (node (lf 16644513974) (lf 1008923970718318616) (lf 16644513974) (lf 16644513974)) (node (lf 67626206978123) (lf 981901273039798336) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 1004403883382341674) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88255274414891845003001860) (lf 131952334995520) (lf 1098986069003108388) (lf 88255274414891845003001860)) (node (lf 96718788228421268019740704) (lf 783718697629237288) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8657838173) (lf 1117009263874179148) (lf 8657838173) (lf 8657838173)) (node (lf 8658067569) (lf 1004418177973239864) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 1099000917242314812) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 16644333688) (lf 891803990382477350) (lf 26940786663461)) (node (lf 1630279) (lf 8264979106917989695528) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 9298122896727891165262) (lf 1892547) (lf 1892547))) (node (node (lf 1269899) (lf 3440961) (lf 127558314983528) (lf 1269899)) (node (lf 91277957943850287122137102) (lf 1134986279256588304) (lf 107759387836464) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 8265105211006091182126) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250187) (lf 945830694914506760) (lf 16846250187) (lf 16846250187))) (node (node (lf 83418980732527781374738436) (lf 3342697) (lf 891794094777729044) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 100060658843672) (lf 1098981670956924988) (lf 31339772796967)) (node (lf 134705007206611) (lf 116560447045686) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159669) (lf 122608700391460) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 778273) (lf 92369916002344) (lf 936842186350477348) (lf 778273)) (node (lf 9224227824150620029098) (lf 7600842270470639566876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 14227767372) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 122608700391472) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 1098986074036666436) (lf 1409359877)) (node (lf 31339370061833) (lf 981901277938794580) (lf 891806189405732906) (lf 31339370061833)) (node (lf 50033081278475) (lf 131952670539816) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852564549) (lf 9298276023513268551766) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3342663) (lf 882780298319003656) (lf 1171471)) (node (lf 62125695688721) (lf 8855391997673941401616) (lf 1044956066809086000) (lf 62125695688721)) (node (lf 132505178595473) (lf 12482723892) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 860280997248581652) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 3473785) (lf 945837291111579668) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 13825064984) (lf 1044949470007853136) (lf 9076653869361651826838)) (node (lf 5839151175) (lf 1135009369000771642) (lf 5839151175) (lf 5839151175)) (node (lf 139104664461525) (lf 127550328922148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237135) (lf 116559171977268) (lf 828760191729549348) (lf 1237135)) (node (lf 35738221977629) (lf 102265050841116) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726983196) (lf 123159530176596) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067049149) (lf 7248535600) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 1004417079669555274) (lf 4764917767)) (node (lf 1400875) (lf 783705503086870544) (lf 828760191729549360) (lf 1400875)) (node (lf 51132458688581) (lf 837765192095268910) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257831) (lf 122609640030271) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3277139) (lf 7231889363602151653384) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 92362466721816) (lf 8560136028093227171896) (lf 92487031301390908245950482)) (node (lf 133605092925651) (lf 15033172020) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 1004411578487455764) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537361555) (lf 927831143100301328) (lf 7674692292762348781588) (lf 10537361555)) (node (lf 31339638497305) (lf 954876376337989656) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510272537) (lf 116553870311488) (lf 6510272537) (lf 6510272537)) (node (lf 16577781943) (lf 1004417077253636134) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092321) (lf 963872585778118714) (lf 891816085010481188) (lf 6510092321)) (node (lf 532543) (lf 138548935098396) (lf 532543) (lf 532543)) (node (lf 1135030266232471708) (lf 136355548954736) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056439) (lf 1004423675128807474) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9739988966106397196292) (lf 3326257) (lf 122609506025552) (lf 9739988966106397196292)) (node (lf 4093992997) (lf 7895990169053459496976) (lf 101162317971504) (lf 4093992997)) (node (lf 114912858300615) (lf 1135002771931004974) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803301) (lf 801715506838388744) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570453523) (lf 3408225) (lf 828737105475076104) (lf 5570453523)) (node (lf 29140480991253) (lf 1008901980485435416) (lf 7453367414664683094076) (lf 29140480991253)) (node (lf 64327672045651) (lf 1008923970718318644) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 105014500835364) (lf 7986896947) (lf 7986896947))) (node (node (lf 10478164998020239958036) (lf 1597464) (lf 990873289130475540) (lf 10478164998020239958036)) (node (lf 1531963) (lf 1008926169741606936) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 1135023662652096576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 891817740988891178) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811084653856798556166) (lf 138549404860480) (lf 111057922768932) (lf 88859811084653856798556166)) (node (lf 680003) (lf 8043564134837543878696) (lf 680003) (lf 680003)) (node (lf 123709958095008) (lf 1135024762163740748) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034785) (lf 101162318291000) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1004413780731969604) (lf 1335429)) (node (lf 31339370061863) (lf 116559171977292) (lf 91266713255974) (lf 31339370061863)) (node (lf 12027736546106338197510) (lf 927833887450071080) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925283) (lf 8855446078252865290324) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3547567) (lf 134155384815724) (lf 13624270987)) (node (lf 131403384938639) (lf 117657408552976) (lf 108858899480624) (lf 131403384938639)) (node (lf 62127843434513) (lf 8855446057362144362542) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722712141) (lf 1044940126038065160) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 1098959680723779604) (lf 83418980840616371656237060)) (node (lf 93696104730989123407757334) (lf 1135007169977434136) (lf 8117513256112264724548) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 1116992771199696950) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329169461) (lf 111063492804644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188431) (lf 1080956277062393896) (lf 97859890708516) (lf 188431)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 53332555767885) (lf 16107044940) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072701) (lf 111057050353712) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 936857580520210502) (lf 4630683653)) (node (lf 89464347826477860678582308) (lf 1008923975214694486) (lf 1044928579018031146) (lf 89464347826477860678582308)) (node (lf 99740291233317385788735498) (lf 1080956277062467624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241477) (lf 9150666047623862812768) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723143) (lf 3457357) (lf 1044909887320260616) (lf 5301723143)) (node (lf 4362477585) (lf 9150593946049359642640) (lf 1099005860212703280) (lf 4362477585)) (node (lf 131955422773392) (lf 5100798004) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040943823) (lf 860285395295158292) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 3416479) (lf 1098959680723877908) (lf 14429905047)) (node (lf 31339772813353) (lf 15033171992) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 136351925076026) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498644) (lf 14966161444) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1826959) (lf 138549404860468) (lf 936846584397053988) (lf 1826959)) (node (lf 68723839311901) (lf 1008892084880932892) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 119861129461846) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054572732) (lf 860288695843356722) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 1004423676739420234) (lf 11208302727)) (node (lf 102816082649227) (lf 963849490866044944) (lf 990889780730806320) (lf 102816082649227)) (node (lf 59928820162629) (lf 1008901980485484590) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1004384089891045384) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090458612408334) (lf 3211609) (lf 846751500763267080) (lf 10035389090458612408334)) (node (lf 837769598262853778) (lf 92364077334552) (lf 7674728341350577111096) (lf 837769598262853778)) (node (lf 120410953375891) (lf 116553870311476) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991730552880) (lf 945860935041040404) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12550627475) (lf 1080953530431176720) (lf 7453367392674450538516) (lf 12550627475)) (node (lf 66524816023593) (lf 1117005965339246616) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120868889) (lf 131948912148544) (lf 8120868889) (lf 8120868889)) (node (lf 8121147497) (lf 1044926379995160614) (lf 8121147497) (lf 8121147497))) (node (node (lf 303139) (lf 1116999922454822970) (lf 990895278289027108) (lf 303139)) (node (lf 1564859) (lf 7896134290838605381660) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 963883575726948428) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 122607492759602) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740061028098951421956) (lf 3424565) (lf 1044950569250971730) (lf 9740061028098951421956)) (node (lf 7315267621) (lf 79169132593168) (lf 909830483788398640) (lf 7315267621)) (node (lf 114912858267791) (lf 117659421818926) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621465828) (lf 1004403881100640264) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013707411) (lf 3539297) (lf 882780301003620360) (lf 12013707411)) (node (lf 33538930286613) (lf 100059182432280) (lf 9002893916859104002108) (lf 33538930286613)) (node (lf 64327135158293) (lf 1080987063388209204) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 12818186276) (lf 16577896691) (lf 16577896691))) (node (node (lf 121508719730843) (lf 117660831105048) (lf 91262686642212) (lf 121508719730843)) (node (lf 94905178124558541550665754) (lf 1117015860944044056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 1135024762163740736) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 945860936517435434) (lf 2056315) (lf 2056315))) (node (node (lf 96218610196615) (lf 14228414548) (lf 115455969345572) (lf 96218610196615)) (node (lf 1728707) (lf 92363272126504) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 1135030259721961548) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 882810542942093372) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 1004418178778546244) (lf 1335431)) (node (lf 57728185999399) (lf 138549404860492) (lf 828753598149492774) (lf 57728185999399)) (node (lf 1035945575865442498) (lf 1116985074618204200) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 8855419057754612645974) (lf 1876069) (lf 1876069))) (node (node (lf 10537279627) (lf 3260741) (lf 666607518889443336) (lf 10537279627)) (node (lf 1071961176664227982) (lf 136349106503696) (lf 945870276460675120) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 9298239972726016966702) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389533805) (lf 122604674187272) (lf 8389533805) (lf 8389533805))) (node (node (lf 954848892909928580) (lf 3178869) (lf 7453250299084138692628) (lf 954848892909928580)) (node (lf 101717107859607) (lf 116553870213144) (lf 9003056050843736145988) (lf 101717107859607)) (node (lf 134704470204565) (lf 9150539923744552026166) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 122609505796132) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1319067) (lf 1008901984982138926) (lf 108856349163556) (lf 1319067)) (node (lf 68723839311931) (lf 85767007666204) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555702301) (lf 117661569302606) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 122609640030256) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 1044943978019749958) (lf 13221568645)) (node (lf 128104447402121) (lf 1135026963804553306) (lf 828755797172748330) (lf 128104447402121)) (node (lf 1053962173398212802) (lf 8265096200508301541416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986815079) (lf 122604673818632) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745239183) (lf 3490127) (lf 6789149491433807593480) (lf 11745239183)) (node (lf 62126769446953) (lf 10469212184) (lf 828760195219259442) (lf 62126769446953)) (node (lf 1728595) (lf 131948912050228) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 828743701672427540) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410069) (lf 3383707) (lf 7305712375291212873748) (lf 3825410069)) (node (lf 35737953558553) (lf 113254932774936) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 14227767360) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 105014500917286) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214830097) (lf 1008906383028650038) (lf 882806686598234148) (lf 2214830097)) (node (lf 8389107741) (lf 10469605404) (lf 8389107741) (lf 8389107741)) (node (lf 123709890928797) (lf 138552827412566) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056879) (lf 882810542271004722) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 122609103372362) (lf 11208417415)) (node (lf 837765199679471754) (lf 85771570872336) (lf 846777889042399280) (lf 837765199679471754)) (node (lf 1695823) (lf 11677466670) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044900) (lf 747672311309844488) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14026940559) (lf 3391835) (lf 990866690986606600) (lf 14026940559)) (node (lf 8929061901273685835922) (lf 981877083783626776) (lf 909828287046959160) (lf 8929061901273685835922)) (node (lf 8929206032956583854226) (lf 138546787221556) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175186152) (lf 990873288258060308) (lf 16175186152) (lf 16175186152))) (node (node (lf 14698373275) (lf 100060054863896) (lf 9002893894868871446548) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 1080980466318344216) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1549304248285167640) (lf 963883575726948416) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658034793) (lf 1099000915765919782) (lf 8658034793) (lf 8658034793))) (node (node (lf 1368227) (lf 113260637044800) (lf 909834881834975268) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 8855392004271011168284) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1827031) (lf 963886874261880908) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 1004410481391730744) (lf 1958079) (lf 1958079)))) (node (node (node (lf 79174032212100) (lf 3506487) (lf 1099000918718709842) (lf 79174032212100)) (node (lf 1351139265865973802) (lf 1080943082922737680) (lf 1044938474622779440) (lf 1351139265865973802)) (node (lf 131405532684431) (lf 136351119769646) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117024664621465768) (lf 1004410478170505224) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 12013756563) (lf 3342691) (lf 1044909887589253128) (lf 12013756563)) (node (lf 64325255864341) (lf 116553870114840) (lf 909830486070214716) (lf 64325255864341)) (node (lf 7852433477) (lf 12214337590) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 97862910623780) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719763613) (lf 136352529055768) (lf 936839987327189028) (lf 121508719763613)) (node (lf 138001394393267) (lf 1135043453861691416) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 1135026961187029056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 1098983323848310826) (lf 8255332411) (lf 8255332411))) (node (node (lf 127005875364007) (lf 14362894422) (lf 1099005860212703268) (lf 127005875364007)) (node (lf 11953940561512599404548) (lf 1008898681950601256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 106994141370981130044981282) (lf 7896161339924160348238) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 891816086688284732) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24b4418429d84060824329829ca91303e40925487806e1002a42d4270801520e31a8679290318343994857925a215a43ec92d10f951fe02d81b8a6ef4ddc167547d8d6a1b7aa3dc06b21a951e638e947788022284492547581d63022a39c82d124951c60ae8126852f1f8c14b81b8a8df018c32c8426a8db031c061802a88030fa4200546b8b7a17ba551c499154551a615982b515155116274850309fe45621a1c343288a2b5419f8c06a88b0d54a224343963233fc1a18c1289bb0fdc26e546787b602fc9c4546589ee4c5aa31c1c311ee05a441dc897107551863c4838ea8bf09641c7440b807e102a602c64f0cf92c2e2ab85530a922d9a568c6b10d5e1872495c92d12550d161a28b0b15a60d045684b0b86b20d1c602434586b60d141ab8b0aa8bb193c33c545ba2be13ac98c5459a2e24c6c27a9332a8af1f3c3d94c0987d200dc08994270801137638384dc867b302419e5455a52244dc27a92ac89bb040c26e5453967601ac54f4d0987ea1a4c30e439187ae0e4260fc05700f9302660f8355067e302260fcc1f0686342219ecb1515ca0cf4594545181f2137aa27c057041113662ee85df09b1513632b86530fc50b3e0ee82cea8970fdc07c84dca8931e241c8544787ee1372a22cb0d067a2c62a21c641009651063318073287f2434406c8eb101950f60ef864f04090e4e1eb8392a8770f5c3c48392a8731a4c04e8264a86f170425e429f87b60a7aa1ac6250cc550ce14d94318d7a1ae430e4cc18a5e157a1fec3e907f932a62a8854f1b9532863128400960f449409e90d495ef4d7457b8b0719420d646544b07867e0d1c6604af7a6ba2c1c57b834115f150be3e78772a85b0f5c37c86fd072950ae39a86fb0a4550a63158402914323ac450482d91d620b2a13c8a3105f22244175425821a05a2a11c6ab07aa0abc058828ca8431f9c3bc869d0b221e9436a941f926a24dc48a541d8fd60f8aa0dc3e908ae18ac1ff54198dd6140c0758113059e20a64388828a82f4fec3f1541583aa4fe2a09c7690fc521c649888709bef1a7c3508df6a82304f48945321a82218c43169320a823479431491e6a2fb089410c917ca41b4674109920ca81f040c270431587a60c52a06c03307fe01bc403c8071135502e2a3854f16814f8e1e793e2a81300cc1ff536186324d82a03c093088150160aa81510881500e2ef93670056053c0dc4aa3893e124c55154019116218e49f8862a7ff04f488cd105042644620b3c5d30bd6059c9fec8ef106b24dc41a53fb8f0a1e0c30e53f9817e039a9fbd1a32426084c86e40ad8d161b02054c0a9002602b2103c1df040d4fd60498442a6c3077c9b053f3a54a114494c53f18c6a1dac33c53ef8326035a9f6c7870b761ee29f5c1490ae112162f080cb09094fa60498444a7cf174c0e793e30bd64f9644988f391ea23ca9f1c1cf07cd4f86020938100554f7e3c0814d06ed4f761eb879127b71abc3f153d98bb616fc2f753d78bba0f5c3c987e28813011420453d58e0e040c16d53d385e6142c0758114a7a3189c0f353cf8c8a014420c53cd80e24f2e42288079266201a9e4c0e301014f1e35a86e0a78b010408e53c381c602929e0c0f7277f01049dec18102394eee0eb8843113224140f384010e2a198a9dcc7890fc54ede0c380aaa76b033c05353b38ff622629d8c79b0a121c7a9d7c0a302e205e40dc53ad80aa014c00893a927570e040dc4911925224429d4c17b01c2028a9d3c79d0e3d1ffe3ff89230e3d4e963a88137065922c6458893111314e8e00d801300fd4e8600d8013273f038c03f539d8c5e00dc2858402a7371c143c982dca73313dc0768114a72f1d4409b8540a72b0fbc37480ed09914e4e08a9391908e20ae489882a907f067446f8937107d4e3e3b287e2a71b010c204538b8d661b829c4c6b5053d049e3c385808243049c00a8120810f02440514085810e004404245f38bb617ca9c1c3f527054e1e327823d063e017c1045385a70204729c1c693013a110a9bcc61d0d821be43f14007800e00149bc538181ea03cc0dc537f8c6e47f29bbc8711262247a426d3771099121635f8484a6fb0f6c14e537b8bc21afc244535583c64d529bcc6eb059d214e2f084849007200c42948ad91d622b2452c93111611fee3fd88a4a6ef24c448248b7906e246445b536f87e24dba42dc93110b54dd643988b2a6e7114c94548cf8ffe233a483c641082d1ff63fe8906914f198c2fd871890e71ff4453484f909e24cc439536f8c724dba9b8c3f10c6e10229b7c51f08150a661ed8298a6db0fc4204536b926221329b4c0db11e2207648c881ca6cf04c409a802aa6cb04cc097802aa6c71e1c0aa8580a6c3018c10443e5879e0f9239dc07900f600aa39ac73b0c0a1cd29afd35f069a0cd41a48c08a6bf4d7c6848337183d4d7e19d835118094d769ad935d06a60cec585535da6b6342419c8b28a6b70d3419a834b16294d662aa85530a8e2daa694c3a11a514d5e36686cb25d94d5607b86fd05b54d4e5a58df50a9e37b29a8c15102aa11129a7c31906cd4d369a686cb0d8e49fa9a6d2810d9a4c2a9a4d349268a4d2e6ca849f15214d266cb93479b92126c54e53458932123c6d1534380b6017c0dc53418086103299fc04102494cf627384f922d54cee1f4850107f94ce6139827904f6461299bc1cf07c5) (ReplayFast.packedGroup 6 0xe4aa73c6b5017e1b8ca7380e6a9e718e420654f18fd653be1f294ed8f4a53ae47f888ca9d3072c15b94d0a9cf08fc9c454e58086101aa66c7f52999538e0f48246a9c30a6414f86b904c9537e42588a2a9bb4d9419754db891617b2410c82101ad53663c98584a9af16142c184cd0b9d53560fa8af6a9a7010405254d187ca52c406b42d58f1a0b52a67c0bd01cd0b560ab82d507295336a5a94cb923a1b5249cc69d0fce16a40a4877908561e9449c857092771e9441dc83b1275532602b8206a98f09c490154c58fd216743519419a83217aa9f7d3ef02d5530e0c58378a983193c10354bf83a617042f854bd83a617caa5dc1550b0552e632c84249273222449c54b782be1e4c2c146d9821205a2369c6d90f7e1b4aa5ac1c129671fd41f254b1903e224aa57c1cf0fee0f94446885f04f952b62ef84cd26c552ae05f937ca9531704a4b54a787ca0a044308890a94b1fdc1f2546b817e51aaa51c7f707ca4f969f285eaa943240436b549f812602aa9fed3fd0bd552763c38582923b225448e549b83aa17baa4cc1d50be5525e0e985eea92b4f9c04054938bd623cc48d54799176205aa35c6b526f951a635f937ca8bf1ab4147545b8c9a19f2a2ad44528a950ce31b8404906f036c40e8836a853233c44f541da83e1e92a0cc7a5281b23fc4775409844246a29f5c8a110494da60e6849b26d217aa9f3c05300aa06e29edc19d11f54f4e06b86d51043208448e53d18d66121a9e4c62f28f14eee35986dc922f1de448b53b1816603629d7d19d0c5e46b29d6c6b505354ea6081870705b94cee31793ba852f0f6c14b533780824eba906c01b2759229e31188a6853b077c14e517d87b650ca650c1dd2831059e0e1816692870fa4a064941a88a516a49fd17d241924f631493b0926f0f3c9f349358bb651aa499c2b128d124c61ed945e925b00cc65043458f0a4f6a19ec345067924a61e7941c92470fa4a14491987d2502248bc5d527d5241e1f589069227075c9e8490380764ea247ac03727a523ae01d93c887cf0f3c1f3428d87aa0a3212ac1db04a910de1f684368bd7174c2f5441387d6104a20cc3eb08310c5e1e9831683e307640f841ef83b207ba0f6c1d903d907ce0ec81f2851f0f54147428b87aa0a2a21ac3ed0869079e0eb81e685a3077416848e1879e4cda1f1c3cf07c50f861e783e087bf0f3c1ef43ff87d20ffa44bc03726750fee1f483fa88070fa420144c787de131a20ac3eb0829105e1f5841688370fac20d44c387de130a265c3ef099513161f784c48adb17542b645718baa15c2235c5d908d5204e44b8812912b225c44a486b912e21aa410c8971041067647a819c81e323d4078408b91ea022a41cc8f5107122e647a88b8917f23d445f488991ea238240fc8f5103d003e444800e90df2224437484b9112212a407c889101d23a647588e8918f23ac46348d191d62342480c919122d218648c886090b3246442c4815925a205243bc92d10ed200649b880091ff24dc49a48df926e237a443c937110d21d649b887490bf24dc42f48f9927e23e2411c93f1045237649f88dc917724fc45d4885927e221243cc93f10f123f6489892291cf244c47348d992262362440c9131101239649488e4918b24a446248b5925222d2436c92910d9235e49988d6918724cc461483d926220f23fcc9310ff1232649888c88f9b250c3e648fb92821f3247cc93d0f99191e48186469083240432345ff91f617fa41ec8f90bfd209e47f85fe904b23f42ff419d90820672411c83d033903c641280f0902b208c0784813904e03c2045c81501152046409808a90032044045400f9002003a3fcc7f9001d0f46022851b08190dde1e8837686f30f441bc45738baa15ca2b7c5d50add11b62ec846c88670fb4219443187da10c2264c3ef09914cf6280933ca8e31774a38546187ae5182205c3f10815049e2ee8126a89f077ca274d0983c23422a24c3d7289151461fb9450a92318dc8f253618cb24d829f1c7f727c550161fa9404a80f0fd4a03540f8e0e503a9f4c3f527d14e761f4939ca7b3074c9ec539b83c64e6a9efc3d127bd4fd61fa93f4a79f0fac9e7440987e210229c6c3f127194e261ed9388a6c716ec9b1429b87b60a6a150c3db054112262f0848884bf078412f426383c2098a130c1e104c14d061fa93408afb17742be440787e2101a206c3f1081910161f88404888f0fd4223444187ea110221fc3f5087d120e2f084828903178424044878bc2121a195c3d906550cbe1ec832e86630f64198439587ae0e521c7c3d7071d0e361eb838c8413077c104420583be0812105c1df041509960f0826485af078c16b42db83c60b6a270c3f709c1136e1fb84da8407077c101442587e610922a2c5df0a89150e2ef85428a83177c2a0432d87b20cb216fc1e305bd0b660f182d885bb078c16e426783c2099a213c3f3084d108e1f98422883f0fcc20f442187e61082221c3f5088511161fa844489bf0fdc26f453d8bbe14f229fc5df0a7d17be2ed85ee8b0b17742c245818bba16022bfc5dd0afd160e2ee8582a6a30fd49a845ed8bb617b22f8c5db0be151be1f9946e89b30fdc26c543983c250e29cbc5df272d4f560f193d4a74b0f649d2537180864dc29c3c1df270d4dbe022936ea91f18d4399548d81d60b3c4148114a917039c02d82069063)) (q (ReplayFast.packedGroup 6 0x3662080d3531bd604045a155078c4e08ac17d9506aca31a2421a564f96965926b248d169f6f0d9c7db564d834a14bc596854f027a365476b850d0bdd4d4e29693530a9a15445a3564b8c16110ab24c33f068e3562b23c60d05bd59162ac8e1cac870f5c1ec8f3eac6f188c1799636ac8310642fd84c6ac7f189ca83d50712252ade31882f103cd2ac62a8855915612ad655a8a5b0a9e2ada4b2c5d9017206724afc0eb03ba0f5c1ec8073100a202c3fc882b12be25941638112ac7b097c7b1563b84c23d8ab1cc13d00e53d6607582ef1eb158de375961caaef55dc6d18491153558d61ec83db2c671964031820aac6300d417d813b1eb158be1ec83db087e1104b16c60b0036082ab15c637081158a603f962780360292b12c14100e5588e3208412ac4315d49f4561f80b21092b0ec7590a061c72b0dc6390a321012b0cc3d707b2040c38382deac2f18dcaf25615895e039ab09c3d707b64e42b08c11328e61c72b07c18107853cfe37e82d89ddf3cfc7774cb3873a32cab06c51d2c17060c09056098042048ab03c69304cd581637d96038c6a1cdab00c183267d2e665cd8b99073e2ea29c8c09104bd3d66089939112253cfe79f82771eb157fe320804b083157f601a95fb82264e440f355f98c8250d2afbc64d084957d637a80ef098d57ce62982ad19a157c601e95ef8a2e57b607c8122abd714040894ca399462bec19f8cb4abd31f6c3b855e791fa211aaecd5d906c9579601f936cabc718e420555e18dd61c72aefc6370815577637d9450abb70f641b155d98fb61db2aebc3d907b6015c10153d1895e4f4243cc879111557563fa81cb05825342ae9c1e103be0a6aae8c6750dbd1c063828700ab9f452497483072385573631c938cab97075425885f0ab931c9c3979430ab8f12b42f955c583aa12c42f955c3834e1612a86c0b92a1953de3eb86dea81b162c3bc87e9038653dc1de940ca79701cc9e581e6ab83057c3c98580ab7f1cac3b855bd817602f401555bba9620f9aadcc4b70be556de3a0812d062d56d68ed90f5044a4a0287fd2b521fe08948fe55b3845246a2ad8c63308011dee1d5877aab5f56bc118822323f956be8d5822b256943b687695af238e089493655af846608b48cc50eda1aa43b411390aa9c5f15642a78e2eab5b4d9c2a153e1812207849f055ab812202aaad4c73f068e1d8aad3d0ef027a452aad2c5590a9a14f459955a3868e04ac39f83169bef37dc71c86a31be5384e2a885571c25568659b959f995236e2ac4d58916755676aca8c28ab371a7c3d45599826e1512566c58b159950663bc9418ab2f56546de8559166556562a6854f167504062ac935281fb040407e81b8ab2700fc041558dab1a1a845be5591899a14f2ac7c48909655636351869f1691562e2aa8db2ab13154c59855878022006c0555583838e560aac2c1d30b7e17c2ac1c3b10fd60d2c1f154ef8fd61de42c894eeab030f5c0a981b8aaff054c1c9553984c61adca9c557d8d7e032c243557586f255d41f254a584a20e6c3c0814d294a0de4abac88711195516aa283fe9bb7376c24594bf2ae955e6355839b04a209fc42e886110c62244146818d296555d66e595751b9d376e245938b1bb5546ea00828ca9cf02441314ddbaaf2074424594e70dca1b8433586710fa21abc6ed8d370782054ca248df50f6a078c37e8263004a18726fac3c12a35376e24594bf2af20744a7386e518fe352415286e10d5e1a9c338836f04c209441cd8ddb245648e49c6845908ae061c9454ddb9bb60a94128828d10c6222c6fa957b839e52926edc0b91bb555e624594bf1b96366424d8a9eaaef123424d8a929c2355d46fc848d1c2155d624c8d98a9ff054ca2454258dfa1cda2c7c1490b1e509249dc78112751a060df87e729fd19fe33f86010d014fbe0df881f10724fbaa94c7f3039a54a2ab9c03b014555c62668540906f20dc0b2556f809207c2a11c6bf284555b614c81af066155ae3488264aad3041c0de81688f4b1de43d25567807a01faab2c29904ae4d92ab1d3e700fd5586169946caabf0b1c927555d81ee0b5aaadc1370a855036a0687a2a8331fa4a0c555987ee0fd42bf542381960a7a49dc251284624ec1bc5557890a50e4a34555591da17aaaa9c01d023955460d488529277221c432477b828e1dec49d816aaa9f0104043554d90761e8aaa5c7fd0bfd551e0fa829b05321f5caa3554983ea0a7caa3c1af065d0dde26693968297052c1bb5469819651a2aa2c6632a871ff444d424b83d2196c125554183a617c2a85c3d72a1554fe01e93e7005554f60d480e6aa7700fc20355398d26214aa9bc83502d5528e0e794a2aa6b03dc09153f3a7e64a22a99c6030c261cdaa7dd4fb08d5237e46f88eeaa630f940b5952f9072224aa96c0b301ad54aea6f8400aa531aa405993d2aa4f4a9413d91a2a9ff1a74a7f552583fa0b4c015552391e617aa0a8c14f02a21ceaa90c0a12805547e0a781510055547646f88bcaa37054ca1d5519829e04640c455178f9e1ee2a8ac7eb076a53a2a89c251245554463a587e2aa1f10aca86c6ad08d5542e3c683910e031c043f155098d5a0a32a83c6630ffa2112a82c05900fd540e3488266aa031e1c2d987b8a9ff02c435593d2a9fb0edc3f583e4a9f751e406b54f981620aac06b54f78b421fa42f554f58fa2) (q (ReplayFast.packedGroup 6 0x17fe7d3870b2c6a0f642ff8f111e663bf437582e70d363c0c72c870d041a57622ffcfa705e23f5413b8f80885b3c2c1788fbe83b7076c165c9071e15076e362963503b61bac41382cb1e22410c216822d1fb22834819884908a2228448c442dac6a410c2ff8ff70d0e3de47b742cb904e0b2c7998039085a3a6caeb823b041a3fb40f3875b0d2f21143fe95f8885b00e432086eb03ba0fa4025822d1f6e3b943fd883d08020ffc20b850509e6117c216908320f2416c2ba962e8597209c32086eb03ba0fa41eb83d907b61a5c34d8e59009600cc386820d0406081400d860b04ce3bcc34382cb104a3c5c4568cfd08851c3632081dd07d234dc78b8f791de61a1c74b88248d371c2c3ef87db2bae08ec36f8ef71e061dbc364875b1b9d1a5e37583d707b20f6c34b820d045a080c10295d70bfe006c305868704ce398a0edc6c503b63cb47e880392c321c3483a820d2021076e1f4963503b63c447e2904303ae00e4b0c870d2072083437484f303ce210c4248847114223f449689230e3e3ff434d883c83b73d8cb0c870d041a076c79990790072404627982c9aa56079a0edc70d041a586432083e907ae0f641ed86971e421ba427982c90416182c30682df004203dc1338ea51de600dc0ed868727d61002164c3e907ae0f641ed80470036007402b82df1cb2184c496826711323bcc0ed82c88e1b0f5c1ec83db0406081400e96468d2f00e40eb864107d2079c99d8849108a22843fe840107fe57e4330870d0d2e20f2362c6c520213d8eb1a83d907b63efc7e28efd1faa00e47b18203041a40bc489501187ae0f6c7d38efd1faa404430582712c7540be1068641108a1ff433086c91f013d8e808860b07ae0f6c00d826704e23d8a808c3d707b20f6c105801b04e258f27d3c3d707b20f6c76ec2d905ae1834743c01d04153a061eb83d9205e3cfc7df46c58d8a209e4138f2c99fb117c20b4827a11609dc7d346c58d8a33f44138907a05209dc7c54827ac6a00e44138e9b2086575c11d820d1fda0b8c48988450ffa1d84afc48279fee3de441382711cc5209e1ec83db00ae082c3058edc8bff404401c83e91ffa07741eb85ff104e21cc4258907041a244c17182711fee50e47b2823b1cc5241eb1a83d907b6080c10295d7008e006c3058e811d0e110c22f8906a02310a47fb4ffdac6a0f641ed863d0c82082c02b8e809fef1f541eb87df07b20f6c76e860b0d2a082c00d825e9ed3212445083fe9dbb0f5c1ed827704e209847b04cfd8fbe0f6c7858f330dbe3bdc3648cfd1e2e11446ab82a5190933f67bc826d1de51b160ee963507ae0f641ed86c5041a08b410182051e163c4479c8f33008e006c305860d0c7a0fa401982671de61a1c1658f170886117c48387fb10e622642ff89190dea3da479042cb8d0e0fa40ee83d707b2114404483ff113220f43fc82cd059633f2362d63507ae3b7436290111e22410c01c8fd9206611441ff88a31096244c17782e91d96583c7fe4fd9ac6a3de41388f6e8d8b1b147858f331a6e3f6478b4d3780661904025845107fe2264451889b0ff6203c69b4fd98066190402583eb03ba3de477986871d2e243441286630dce1bd47908f6907fe226445187fb101e10642a880729ed30f641ed845b1e4e143c2ba809309be111400e860b04153a5e0198641009622b440688a1083201cc2a584008d8b190402580310d8a3a5c1eb891305de0ba4762960f1fed1b1677286c512313b96018864100960f64451889b101e212c3fe80711226198433182e305761d541b38f848d8b00c4320804b07d61b1449688991146226c3fd880f0ffa241c03980710cc2198c0e2849101661fb435086a905764f4a362c03107ae584c772845708a21b1448982ef05d209c4757960f1ed11b16320804b1086212442287fb101a1ff4483807300e219840e280b30d921b14a7d4ee5806219040258ee51092211440687fd00e6155c3314ee587ae244c17782e91dca583c8044fb78062190402583d9100a210c48280731226198c1a9875506ce3fb27bcc3d707b63de27bfc6c90cc13b761eb83db205e412479c90930072012c32082711efe3b7448c845120c23de604996069dbb0f64451889b101e212c3fe80731226198c1a9875506ce3fca74bc843109221143fd880d1a6f1ff420c80730aa2198a506c03105e2244a164c64107d60b22129ceef271a187c31b863907b60f6430082050416015c1eb86030036181400e82df008e0044129840685931fec41e89070d121a1c22f844320b5094e1eb83db04ce0834b1a82531d423a6c7408e971cb2398c736868707d619043ac81d70dd6552c3314253ac6a59343ed81b10a86138c1eb83db04ce083481f825305921d6479c895f9efe09a47d842c99e5a422c1388f7884a71f6c3b684e307ae0f6c13383d91b7a283463f8d371a2a14bc1648f2d20ea3de47e880310a2a094c770813d12bd0b261f583d707b6099c3208663120a1fec483845f08863b747ec90931efe0b24343883c9dbb1904331890b11fa3edc7908f171e663bf428a850d08a658dc76e4fb78c82198c487884b07b200c4a21891302820bc47db503fa07e3c447e2904900621bac17887590e3a579c489564d8fb61db40d885432caa593481f9653209159360d28d911b3259342a6851b0bde3652b2ac7db0eda3a8474b96538eb2) (ReplayFast.packedGroup 6 0x40e63aa85db0bbe1564acf5033861a0da2817c55119dd136e2ef85dd09b540a637d84d889b703e426d502587ee503a80dc30703cd3af63308ebd00e1404602c84209ffb1e4c0af83929fef077c1224acd80c652e2562cac5159a2b1a205c51308152ad63b0821f0cc52ac65588ab49e4f188cb0e48d1905a234479381129fe701440f74fed8c9e3de27f2cfe505e20bcc84c4fe5a13a0c1c8544fd98a9e333a7eac64d08453f463b687d70db93f16263800b08313efe3ac855a9bc315946f04fbb968215646f14fb784c6182c1034fa78d2611127c5c5c50b9e05542c24f7b8c82012c20b4eb78c823ada7bcc31904113dde321956e9edf19043314f6b86320b6a7b4c69d1b61234e469882f0225026e04d809d07253cfe3a895989e73180c300846f0846006c2214f21804202aa785d42908053bf62ba94509de700e4ad84ed79d4a3bccb098ed71ef53bceb098efc9dd718c437581e7059e21c44214ee1838254c276bc2691f593b1607786f509913af615781ee9d4b584c7798f3304da3bda740c45b1245313e23780930aea1102142c5fb059d094e129961907ae0f6416b955d05b2008437e8285078a1f541eb83c3073f061c3d9428587ae184c1ed82671de63ce47908f0b1d4a13d40368f07060a0e7c1428ef6873f0f5c1ed8c55189e3144294839f073a316c2e18b8692bf4dac0f74253858a094c31986311d01094e129895e9d63006c0534eaf807658a2750c01500420292729c401141b50a4263495f87ae0f6416b82c9802a008405342539d6200e4757961900da257c199821105923b5cb218eeb04a613cc37481e7108e23f450642c992be3ac4280806d0072084417d82c8941b1c743aa8a0c92bf3ac4757895f1d8a00e47298ebd1d42142c18382c89d43590c067961900da41f475084f51ed13af672980392c320f5c1ec80e31d7a3f947708f3f1fe53af601c96192c863af483a8ee121213af60d881a50fb609042a085270be63af2770c3071ed6079a75ec501187a30fc2a78ada9ca758647708ed71d7a590c77584f31ede394c1208527184d3dbeb0c8ed72c863bac27980cf00da3da60248f169d8b01b4107820d07b20d8c7c24eb19d5e5864162806d20363b1401a8f691d623dac0f3820f1f153dae37484f701da210c4248847119220b447e84c70226154438e4f69860e3a027b2c4f70dd24e9a793c551098d3ac61628e809d5f0f5c1ec955c92bf0f5c1ec955d12be0f5c1ec83db05ae0b64010861304ce3abc1348eb09cf754ac489495f9e4e00e4036821512be244c42488a11cf600e40368215122621244508f651ed20f5c1ec83db0122099c30982d89ed358647bb84f508013d9601c806d042a244c036864307ae0f6416c86e70dfa3d924afc3d707b20f6c18382d705b2008430986fd04ce257a7b2c3e900da0764421883d0d0e424a793c2c507ae0f64793955d1d020c1c7624f27ac32406c1f7806d0c8608540ec83d707b20f6c16b955d05b2008476286e70c2600d413389131ed6210c41e868720513ade0258eb69e231b1c3304efd84ee09c47b04eef80e250fc3304ecb8d9a198275bc461082d34de09f81129a4f0a94a52482b920a1982405c2a7056e31aa2ffc6410cc110d69ba843484a70bf41838ebc83b73da40f3406d9dde0f641ed825303b650f411f8d3700da202c41585ff007200cc72c45ff87b20f6c327820b003a00442ff8ef71e724ef478383dd07b20f6c327820b002200749de8f0726aa3bf41eb8eb71a4e0dc44838ef29d6f0f641ed864f041600740088ecb1d6e147408f4ecb83063ade793845b1e6517fe1ec83db0c9e082c00e80110bfe0bd41718fa7277a3eea2ffc63307b20f6ca1e820d0bfe079a74dc181015517fe42488a107b20f6c327820b003a00442ff81229cc733fc1a38d48901701b469b880b10573c2c7c58269120e3daa405c3d907b650f411f864f04160074023820d2c6a202c31980391056394c7658e6303ce21244068e6d82822092731c2e31f4e3ada415c0390c660bec0f38849105a2034280813f022603ac076882b00e639b2415c3d707b2586416f86fd20f9202e1ec83db287a08fc10696351e223964752803302762094405882b1cc657ac1728fa71df9398e07580ed1dfa5864790406d9a6e0f641ed864f0416006c0238011287a083411f96351cc601b43178e9b1e22396475280330276142c4128f63900e100274dce9b028204fc7294e9b8c5e00e417e81e71092228440680731ca639ee285840080db3c2c73d8ec50c620bf4018813b03ce2124406806c9cc734dc1ec83db0c9e082ca1e820d047e398c74d8f0a9e5b060c0524e9b8c6239ec01882fd03ce2124406801b008e00440a0806da76a01b2731c3d907b6193c105801d0036011c008943d041a08fc731862f1d364ed478b4e9b8c5e3a6c72c4f178066100440380709dcb18bc74dc2fd1d2f00e41644e6389c6048a69bc3d907b650f411e8f031f0a09a44838f6499fb203c0394a0d87b22bda483c3d707b20f6c130962d04bd2116406882483b7094c0ed88450c4e18947854845a04a18cc79641db84a6076c77748278a1651d234bc0390d2e079a412c04b00e51d6eaf98cb48e1b00d409d822927951b1630987328d371bec07c8517288d17fe2718400885b004400e812283b71b140ed8fa7085a17fc79682f11fa1)))) (q (q (ReplayFast.packedGroup 6 0x14bc727883f0ad92fee2ed8b370bc22cbc2ee8b351662177c59980370802228c407882f0e1657cc37d84e11d2a03a4aca806f1812043c3958495281a2cf2298c1050bbe17742c3858d0a46043c37d80e909c10a767a085db0bbe177470a84d9053a39fc09e8b3316622cd459b852f2b2a407c39595f3167a162c811429d9c2a177c2ee8531203e1bec2708f0f01d2005426c8627006a0a7470f846700ae04fc7ef823b010514c670a84d91e82119c2ef852f1e1e0a74722813f1fbe08ec2988bfa9c8b189c07680351c3f14c4afd4e159e821f742ef85dd0cb63ba4b0e902d203e14bc70a851d204653ec80b85651f1e1b7c3648e1e9c2b40b43ee85db0bbe196c7c786df0d9238945b485551c29381637e8732995300d49c981e693f73cdc1168e9e91f73c941138f9e8efb0bec0f345698ad23c041808fbc8ad30bbc1758f0889b7381470b8495155d119e7a085db0bbe1f6432d84db1e9215a426c84671cc204f459b8b31166614bcaca8f510a261db22b4c5df0bba1784774933b29f63d447a6852f1b3e159e6db842b1b21136e7a085e90fb2196c31293eb0efa3ba477881d70ace3d4426d85170eda3e4c2b4456787d6177c29784e713fa27fc20088990ff623242b38419107a011c37486f51ebe4ef47a1477da7d618947a08e4507d617a42ed85df0ba2178426c84011132228c44f889b0ff6232441788fd11b21ff4b1b8f551e9e40a47a8852f098e13144fd8d9f1b721064376877d016a013c6548465821e33043af81490386067441188fb11da11942f550298bbe17741fb940f2be640a27a7c5df0bba03b40758f51204a3d0a654cf410bd2176c2ef85e10cb640e432f86c31952367c6dc849309663d3a654c5db0fb214bc6548f512be61db2b1bc5db0bbe1774b1b8db71b7216246c85637a7d63d0431284d90802228c41785db0bbe17742978f5107ee503c7a180eb2ca65954b1b8c08acab153c0838cceaca703ac08a963785de3bc29f5c0391de14dde0008400a0533d0cb1b8f5e88cf00fc26c902908ce53ec7a650299e82177c3ec865b20521db47c98db31b7a14342978f50a05318e428c840c88cf3d047228f5508ce40a47af44678fb2196c38587590eda119a814d4fb1e9a177c2ee961b0c723d542058f510a5e40a2844c0eb0dd64ddcb1b4f938eb23d7a7bcc23b06320d9214ec7e1036e0c1c18082fb05de3e4c7af900f1fea3f6c02b823b06323de4306829c9f270bbc17d8301294a3d247fd8fdf1f8608ec37e87dd036e015c7c950298aca36da7c9c31904060b641bd937c89b313647c985010a0640c27c9c4eb09b2138c8148501203d136684484e30c0a136431c93eb1f25422627184049f273e4c84484f720e53e4e28484f120fd3d7645688489e833d042f3c5df0bc2179a7a0cf4104ee177c2f08f5c9e83177c2f08f9328de3d02b18c6390809567e116862705f658c4005870c853b0b641bd829c9e970604a694d3781da13ac69b471d89ee1c722f4c6410c8618f47a586410bbe1784a3785e92b3e09dc7c9564d845a079ab23d5e703cd58f639583cc9e9758f47a55645806a044ab21c1830b8d39ee01c8e7aac7b177c2f0841eac77177c2f08e8528de3982b1ac23b289d58be9b588048bd3177c2f085e89cd7089c1168e6aa77b01043e981ad01ee546c0158091277a0e4ab16d62d05c60bd47de562d9fba0ba47dc53cb901e22ba6f0c4ed089e3782817c04927952c06580902f16052c062a685591601587628b84da9dd35874774562986320b62765c627044e3b2ab0ecea904ee3ad2b0cc4611b4952e63ee85db0bc21b7c25941678fba176c2ef85dd0bc236f45e28d9f1b6e36e43f7814902ce122c36e94b88e331d6438c560785b60e5271ac5891c6957ce2879028abd7550ca1a55d980420492aebc6e90e39567e2ef85e10c8619047ae559980420472aaec0f70239105e2308416aa97550c20050478c86012411081ee9ebb411ca378f5c8b9306142ed85dd0a3a17227e2c51109b517a632186410bcf3bc4a378f148ad3176c2ef8dcb2b2a36f22b3c5fd0bf23f12298c2271f1d11a62b4856727b5119e2ed85df0ba217742f08da71b9637146de846908ce17a42f385690ace14cc29893daaa6308b4412552b807a08ec710c057010538362ef85e11ebe51bc8254ded8bbe17742f08e211c1a10ac6f64ec58aca3b12a8dc6fd01ee0b72a84d3551fad53ee2ee85e1280d52e62ed85df1b72124c6dd54a58c725792709c5591c25105e0288645082d528637a84c6a8eb36ac2a78daea7331ba48459398a8e7156470654518bb6177c2ee85512c894fae3e985db0bba17142e393b5830e1ed29d3c51320514dd666e8b9f0b1a336a99dc51509b542a63cb8732888f17742f0809d0d26111a2e4c7b10b91423e37e82dc96e3176c2ee908f08562dc2847c5db0bc2423a5aac48d09262d2205bcb3f09322d5205ac0b5016e1fe2847cb530a9a2d5a7d5d4eb0f413cc67d5908f04ee3cc25adc5db0bba2d6a84ec5df0bba4092849c37b07854246198836696e32dbc2a68b70a11751cc38f4ac5958a422c5b785a116e5422e2c6859516f12d6e5ad8b5d0b1a2b0a841c0b92a1137be2ef85dd1bd2162c6f7507da84e043a83cc55d11ae226a83ac0b90d5a546a830c7dd0dbd416e82183e6a0931fd41f05043a942224281fd4eb0f45) (ReplayFast.packedGroup 6 0x3049e84f9f8bba4d8a7c9c03907fd263e15282a3131d3e3e1e28f83879a054c1ca4f7f8c4a24627bcc043293d119627b84649eab43b41118231216d3d4630486070c0200ec02c80ab014e109c07080dd28053d3e28084009e9b18bc2004f438122014c02b920d1d3f538412f4125a702049274ac7512ab53a46324864b0fc5394e2dc8e529d171cfc18a4e6b8b6a5502733c0911cc302349be4e53899a391a727c021002a03940be80a49c9311441fd4e4782aa1602722c7d70fa21c245684e4380c2108271fc6510845389e3ef87d70bbe04d42a18e2380ba06e270fc1fb065d385624d849f1b2d384611782352b6537b60e880bd037137a60758ca89bb337641778307259137668b482f122812fee5fd82f105de45825fdd13f060e4b1a5b8c06d0426083c7334b5b835a06ac58fc70105b925de2f080c1037125d64ba89770c3929360e081cb038e2932562c7552b412836506845b08a24bf2506d2f308a64bba4fdc5d30bae389a4b5c96b13f632e40838b1e93f704340848af892d72af45cd810b176924de9ac8b7726b2152c71348fb858e0c22476c693013a16ec222483f8d6e1872411c7d110a51d7e3fb89368eaf1a7c3f386d48cbf1bf4398456d812209922b5c7d10f65157e0a4855e8ac7070c0b4455f838605aa233c44d08c23762232c035060e4e6214ec6eb059d059e18382f31e01013602686392bca013431c93a71e82586c9b78167053a11947748043081a176c2ee8e91027a119c5a29353168e1cac2c58b4c88cf01347a093a72c364dbc774829d1d2200bc09e863902ce1194a7d905316e21d5479288fb0c4e510a232cee90bb6177c2ee95e508ca3a4214ec639274e586c9b781671dd2010c20694fb0a5e57942ed85df0bba0a747458465827a2d0c5b2858916cd0a762ed85df0bba159470e8de916ca1674a288e230e5637b20b3cee929f6177c2ee85e120e6415c29795e51d2a04f45a18b6508562d4205ac0391ca50136232804d1dd2587414e8ee90ad63d0423383eb016a54ac0b38f011e4a158c29786f501de139c50641678cb63ba431280390ada2264451889b1192203c3fe855f02ce54c47488e710a6714bcafa41678eaa3ba427c85330a92060c0b3456d8bb6177420084e32c8614ca2b5c6251e82119c1f585db0bbe40e405a952b0abe24344508563007210042aa854b1b71158e72e8f2509ce24b22afc6250bd257e432f89fb0d9239ac77d453389ce13e483944d98302553a232cf41009a3ba4b0e846726aa0c6405ac7d90cb61dcc32d94b90fba176c2ef85e10cb61b7405a87611b7a372c708852f20cd02d63ee865b0dba177c7f38ff11fc614bc3638dba809b0a74299804d213a136431280370802226c3fe889f11b23d04207856b213a176c3ec856c809b0134299829d09b2189401b840111361ff42328c09016a17a41778fcb1d963e0a232c0e912d6119205acf41009a14cc23380b500ae0a7426c8625006e100444d88c3113e236444c88c90bb63c7c78080eb05ca157c78295f312d608ec79580150bca11540408563185a033c32e84a88adb569459b456babf2330447d455f85de3c9429794a088cb03b40758fcc809f03ac1778c08809b122c299829d09b23d0431280370802227c46c88a3105e226446487fb0bd217442b685872be620fc20c855f0aba002c027804d0ebe043c0e185eb11da119447d84c50292208c72182271c8d11962c3829d09b23d0431280370802227c46c85330abe1d7c2ae88a3105e17a444c87fb0832002c08781c30bd623b445d8c090ec21d5c3aa804d009e104caf980b511361ff423385df0ba2177433086a908d62b147f38e4916ca15ac2324ac58e16177c2ee823b1ef231042b4940d0f62311241fc56d2be614cc05a829d09b23d0431280370802226c3fe84670bd2176c29788fb286a1d842a68fe704762b822b6c533053a13647a08625006e100444d87fd020a176c2ef883f12d6148c5ac8b5d0a5e15342b6496b8bbe177437d84e0907f14cc14e84d91e82189401b8401113a244444d87fd114620bc08285df01d200a4604810f02c620fc4b5909d0a462d645ad852f20e525ae4b58fcf05de3caa4b5c1630c4a176c2ee8ac50f2e25ac79b94fb08b61b2478d86850d4925ae2f482ef044e3dfc7eb483f820a177c2ee8fa51df62d6c1778523281e3e0a299c467016a015c14e84d91e82189401b840111361ff42ef85dd0a661bec27080152072020c10695f88ddb015c03f4533853a13647a08625006e100444d87fd0a661544297856d91f657e2299c467016a015c14e84d91e82176c2ef8db90c4a00dc200889b0ffa1564afc820d082300ec04140b5853a136431280370802228c41781050bb6177c05a84110b0e14cc29194748a67177437d85df09c203a41fb940f0bb604f47388e5d05de0454b2a8cca882302d420895f3027a3a52208c0b51e820a7426c8625006e100444d87fd113223243fd85db0bbe04f4748852f01da10446dc45318dfa3daa208c1c9081e17a42e887d92b4a04f42a7865f1d2238fc20984c70d52124c3f986ed0de223e4aaa40b59e82196c14e84d90c4a00dc20088a3105e226423385db0bbe1f642ee85e116662cc459a8b2f166e25ac208853117f602d407480ed01d63f34aca86fd1ed61dca05ac41107d6043c05a87f90386052421785d10a66)) (q (ReplayFast.packedGroup 6 0x4fd43e88d3d1a7610ac6a196890b6656cab45c15f07295a266ae85832d0f010cac556839ba21a8c6cb567dacfa5a0a6aecd5d23de479422791f894d329a460e82a517e15a160318206a16f428c10d90b6ad0730bc1588d46ad03201c03b55f580be57d2b3ec2b50572304ab3ac04301554dfeb3e967526fd59fe2ac8dc8acfb59d454e567181a259c4149966e926759d4499567ba3c259e6a4b80a8acef0124977567585760ae454151918d9209b48c8519584da4652a87c0c32a1d59ce3219047109b2134330567181a2539cb37d0b9214b09b485250bb9fca42eab36d66b0526539a43cc7f1038e21e2b35d1f304da463ab34c6a125dd599e6c08b270a9e35caa28c7d128a154ae0d4952b053155961be82dcaac355840d79564aac31f7c3ee87d7037255841985665967256262ac8dcea03f407cac44c979a8e0a9463e4a8b9b020a9464b4a73997e0a9462c480b90162a2c1528a72acc7373c6e4855916714dfe15b8d4694d30ac41518c6a92674dfc4998a68acc331ec575965f8ab231fab2ec6bf096538665628e18acb7333c2ac8afa9c4f1afc7135659895a53e2b2bc1d10966039a185c10b0e2a0c2ab2ac6730ee5594e3eb8772ac9b004c00d8082ac4f0044b13563786f615b2b0ec173014558662288918ac0f0044ac54e279c7e107c00d80c71c4e53841c08298abf7214445693ceaaff020c3ef87dd00364f9cabf92f2abeb0c7c104555babea1b2caad55f5a3fa1b348f955dd912620e42c755b38c0a47b2ad2c7d70eda0d9aacdc47500c6108aac5c08f02e602aaabfc38129c14bf602192fcaaf34fd48f7555b8d9247c2aaac04b1e2d553e2289392aa8b15449e74879ab4621e41f155318ff61062a7cc1d50c061804a0a94f8aa570e0404c94e0aa530e041325525830a0482a87c091053153f63218660a9f3039c06086c0a12302fc97980e70ada0dec0d09090a9a350fc03854518b7a1eca97ec7d103ea0a4c8f687b3030e0f0c97e80aaa727012c977532d8d7e12e297ec021011e581a8f6c2930fa21f743eb83c5079a054c0bd829726b20e528f0c1870151313607e84e0982b10ac99644678fae1db204dc6030fa2119c60a8c4d04f209b48ec91bd231218d404887b523ba098c149917b042e47848f6809b0ce6514204dc27904da4624301809104c60a4c8bd8217013547b660e867327d5478613c86cb05720aec34f92fd23a62a3c0718242989b313431a827923b1477e2389382989b09e46264d5d9aba478422991de9abb114422d91ec989b1f443da86030c3e476431b91cd04da46240488263052645ec626820d048242b40248d5d1ba21a8c6ab82b725df00cc9774c4da5fa4e4c62682b11b114e4e97e86a31aae0ac49c954b980b23f529bfc2b70566307297ec2b90d3e0ad461052ef80e2359e40389189abb0ae434f86a11ab5305623391db1aba30548e4920107ba0be465a4d5d8c6a47f260ac46723b61f443da8c152402357415c92fc9abb476c97e91db04d6464c301937f23ca47f412082bb1a96024413186bf0fa20efc3cf91f915062ecc2b680a103064e0c97784b3222a47bc2df85b50a16359c6a7842b1ab952862718f16a5e702fc14c4c158fa21ed48ed86070c0609ac9009193012215b413186bf052a4bf4135919301221f7c3e887dd05720aec15a92f302a630549c18a651842305c1c891ef014207443cf842b037247e460c93670b0a16e426e5419a8325146a28834d06962deaa28ccd306b22c12a0ccd87197e0d4c59353eb9b12361c3898cbe9ea30eec6a5482b85261b02233c65b0c061f7c41593eb0d9209e413691890122098c35f82932706091c8e893b91ea2474c23391cea5df4bbc04880a70156098ca07c0bf281b074407353eb9056196c30187df23b609ac8c9809104c61afc1499383048e47bc9dc8f5123e647a43669618a7a30244053535981f60b6a977c3932afe056c055482b90561b2404d821b04f209b48bd92ef2311026e30187d1272630dc3da827904da18e48e6918908a2115c2b691d10136474a415c6030fa2476c9e8882b0d9a30dc135935923261ed4048863904c6479435f8449270647ba9e8d1db0436460c977826b232520ae8f991db0c06187c3e8826b23264bbc048918304c6190c14193590f6a18e48f293b92172411c9de936b057620aa9dec0330092411cb178070a6b34d648ed53b981c64e9e01d80a681371f44238809b08854e662dd80a8a72730dc3518c4ca6c711c49fa5359a5fa0ae461083bb17ed4d4e02c8422a67721c416852fda5fa0eec1da8cbea5fb33ec1d68d88a5df180c30092eea5e70ae45c0cc21077e2e0275ec0491132228c44d936b101e1ff475e52ef8526081c00d8262a5931894aa252c78fa21b82906c1e32a4945860e594d09cf7189473d4f118c423c427b2c3051ec93bae1788eeaa27f162ca0c4f59806a3d6234bc6250d2d1c3617d870ca1131f9cacd5073892e54a2833c2ad2af11a0624e868099430bcc650505789fe3d32724c62b1c912d6e07f8b5a926f2c2c49b455f8b1a157a829c6272c991df601a877ca0731894a43502985e64222811c3d7277125961ea8964a03f1564ac54fe38172543a7c9c1cb29f1387e3198f92826704cc70f4f7784423dda205c63908153f5e0e094fc92631e44498492d87d224b2470c7f711c13f3e28b95dc9f97) (q (ReplayFast.packedGroup 6 0x41c1dc87e50e2620ee35185a902da20ec3d456c38fde0eec35187130b3a1ea2b60c1370661518ea8794e097bf518c5ef8ba6a8c7041c0848cea97bf042c5ef53cba8c617aa6eccdd923ea444417991b6a177012caff93cb00e13d0e7a190baad7f067c2c056bd8ab23602b5dcdcf2d73155c6d85589ab123722b5bc1d112ed5ad62de852aad6720d40b656b18262137a87cd0f90466089c85a56af834e0cc2b56c12b1d155aae2c1857d02b2511a87cd1f1044a43e2887c59f221d5a9e3fb910fa7ca23825fdcbfb221d5a8e15c8cb4acdb10ac6a154f9848e07d41b3824ca9d724a4a7587a4a7fb0ee45dc52fd820e05b2925c1350415026e04d9245a36a2ce2578caf105520ae45744af1964e0a9457851b585722c62848d52b037138ae320963e917300e4201409b8c124dfc64b80bf1c56424404d826904ee09d4b3e88b904764bcc03d86090c0e180c3ef87dd01c60384048856d0e76055c8da81b891731afc067820d0c3e22e412381e903ee0a4c9fe8e3f249600c4922923f809617fea6885fe917319cc35f8333247e122c0728d471b4a373c0e385590fe237241f188931b2e22e42ab85ef1b62161c2d8845d0856370a91fc67329f2598a715c60926fe424404d826904ee59f464b8e2b048a0a4c0fa923f1a8e0cfc6894e2ba5fa08fc979863500f202fc30486070c061f7c3e887dd01c2543c2b693e10e76055c0dc80fb072238ac66852fd849a090c339829303ea48fc8f6cd131a8e0d046e75091ad464244304967d26fe026c15482b92cda5a9c339826904ee09d4302824723da0a4c39492fd248159669c08138a19f331449c8ccca1235a8c86782b90552182404d826904ee09d4b3e937f2122596464b836725e602fc123807b0c12181c30180e12a1e15b49b296a8acb30ae4154937f2cfa08ecb4e9658a12318d4120823d2cb25aac1b380bf25e6182430386030fa21f5ca87856d21220394b5481a726ca0c6c02083911c5632d2b55c48b29f23512b54c7df0fba1f5c1988385037142468489302ad470ae4b3e87d72caa19cc2aa876d0e5a34fab2ac2b92d49433eb3e87d72caa433a8f6c26904ee09d414981f523da4902867c60926fe0ae4154809b04d209dcb3e96a5219e0914b51829303ea398c91f50cfad4a18dc86796a781c603842f98d44ad4b15646a456a385720aa4b36c6030c021b04ae38c68a19f033c106861f048607a4b2c86bf03ee0a4c0fa93fd1c7e48fc867935d248a59b40f356598c061804360965918d15a862d187a8ab8f0754ae3569f81fe06e2b4ec1f506cd5a6e322841aad3311444915671861a0d9ab37c15f02ae137ab36c04b279955e609b832eaacb00e40f35561803a01fa9fed0d105264322926c7d123230f043dc50cf806200e48674ff38c8a3fca8c6c1a10be5461e0c3856aa28703fcab250e78e5a1db2850c0fd09bd3f9609e91529e873f9485082ef21cd38de0e1858d27fa157a0b6c16d031605ba715ce2b060e0bbc9269637259538ae8ba912105e215b41bd91429c4f108c063829899cb00041ff4b7b9c6e2dec2a78e2a94ff339453f849519ed07be32280512bf607ba535cd490572373a04dd18d14d6389c04d803b2ac2038c06e80e1230e18d431b8673047e3d0c64b952b23222bda8c3ca6b2ac2038c8c68e272ab6325c12281f50526461cab1cd471a260cfc59c55618136558c535549185720aec542533b85720aec5465187a39209b48c351bf82ae1cea8cac1870799464630386032ac2551a8c6ca6b013600ec4998a6901ba03848c84f438076181c30187df0fba47248e191cb237e09b422b91870ada02447a1836f06f600ac9f091af01d24424375939d05e64cec44c518b8462085c8c04a6b9c4e59f41068243049a29ac64b86012b3618dc31a861f052659bc8c5918d00964dfc0678f17292213fc8ca4a6b8c6e180cb369671192e0834301861f0c021afc0fb8293084659bc8c5918d00964bbc22b84492af1202e40582b905760aa45355357a6ae4b9c36492e4a3d7017c10450a3845e085c8514e279c4e47ac120967caac355842b651eb8136389cb4c80e32ab60374070967d00f608ec64b86070fbe1f74a9592f3037202448dad3670be656ca887d1eb221e0bcc8da518ba31647928c6d18d04da47a2b0ec08f2c395a66713956301355a5e04980a695732ae415b8d86ad2b4ea41985563a74600ecb0e93a30fbe1f7401d89032ac55a4e2a88dbaad232b540838b82aaff00ecac551919c4255fa713c6030c024dfc8c8967d0ce6389c36096592cc20aa4b31518b84da462a64bcc972d1f0ae41548c5eaccb1a7c6ad4e2781364dfc8c8968f2cfa08f4339820d0666389aaeec69f0d42366a713c635019e0e5c30096911b9e351c3f896651b9207542f78e271b2e061ca4886a3179637440e094510b660f8c6d88dc32bba3342b48c0cf0c020ae4b2e81d51c4e34ec3509490ad1f59f411e86730c061f5c84856899c7a15645be54918c6a187ca4890b9240247a427f955494d329a415482b517d556ce6dd8dc90a9e2ce28c8d37f013659f48c88c97048e07d435f96890c0a039425985ef2b664bf697e863aab671ec4ad95689a322091c301966d2d12325ab46c54f1b755a26a7c86bf1b4a37242468d96a3230aa415c8c5f2ab6091c15c86030d7e07d4149919109664fd48f786bf0c06) (ReplayFast.packedGroup 6 0x322c35196a0958b318c6348c61171212c4ae586a31cd6539c21f8c670856491c135818725fd2a5e45e82b50ab257140de8c6919360ecc49488931072320c2d48a4fa5fa315a45eca4f117a0a9c5294a4f856a22f4575494b949e0a9c15b8ae8917b0ad404d880b14ea22f4153894a951b058c0544a75951a29d415b8c6c951b0a9c1528a8c92971ac435987d70aae15444a6894b152a391454b44cf8ab21ac435987d70aae2b14b758a071b5e28142678ad0957316742c58cda951f1234a62496b92d6440a53bc4430af925ae136911492b3155c64548b7856a5a3a22ec68d04c10ad615a845d0d6a2ce222ed1b5056b0ad435a8dcf01360ad422e96cf116e1ad435e86bf0fae282ca1896ed2d2522de35a82b52d71117622e86b5056a2ae445b82b70aae252455748b788ba22dc4a4d3d9015122de35a82b515721fb62ab8d6a88bb0ad435a9588856b0ad43f6845d03aa24d4696445d8fda5b3c15a82b92b2a1afc04d89e51ac250c44a495c92e065be42b58bb7072e161c2db81bd1af235540a4842b0d42123c0b588b708b9252615c959514ed1fb615a82bb0572565435a894912b22a24a2887ec856b0ae4aca809b056a25ac54793d91a5b0ae46a482b90aae34fa547d6cf0d6a1ae435f87d113ca35846c294310d3e29dc6aa848f13da35e4215843f09664ca253bcd8313d3155c6b4496b856a0aec15c959515124f643f6c2b905765b5c99d42b585720ad4aca86b50d7e026c53b96cf12d62a3c3f689e91ac6362c5dd8d5928621a7c3f381bd077e16a449c877b1afa5c4c69647ed8572352c15c8bb3077e1fb465a96551a752a3e3eb8bb713ca306c6c283bf28621a7c6c18cbd079a0d4c2a892d11ae25bbc1b3496b8572352415c896b0aae35ba4b5c69f0572026c1e6896b02421cd48a9917307761c4465c4a7781361ad415d82b90fae4cec499894912b22a3c52e94310d3e0efc53b83cd06a64b442a883672dde2a1a8bac27722e95c5634f86a119bd5c4e2d884d32b8120ee388883aade3005c01180a6acab1c4cb63559581365954b7896cf0d7a1afc3eb896f2862407caca96ed16655bc635a96551672595415d8a52acab1ad42f196552b11597635a965c96d315345b4512184da4622524c27704d244824f6c5b92de127a64f682b9149125664ac8957056e279a4acc2b90576251a4a4c94913d20adc4ac494985720aec4a4556d83c2077c0f1956c8b1f0ebc2c7517fadaa1512862d0c5044a45faacdc6512b355c46324867aae1f007c211570d83820ebc1f1570b83be090ab84c60d0c261b02722d6ed15a11e060d085408ae710ac0a6878127be15cc25f82c51c895c1e0d780e6ae0b069c09357038fa2170cb80c7270f655bfe2d885eea2e71b0c8ba86c92dea45cab7ec1df03c60caab7dc68d29cd5be63e887b4adef4ea49cb56f58c9219da41fc6bb107d5bce00c802501555bc62698e46a8a35724a2856ef83ea04dc9cb870706615bb626796eb8a8214f409a8422adcf0fdc1f9853cadab078c1fb87070c395b460ba80aaad9f07840ef92f2acd71bec39b553786f60b5a7aacf55045e43b2887cc5f054e2a0a47bc8f72cd5439eb6782a718d123be62882a714ed22f662f82b714d922560e783af221d026e44a90e701361ad45758895adaa026c35987d1112a5b9c33886e5091612c447782a52da21cbc3da87b3072e161c2db85c32dd635546b08d79176e3f8c0de81492a6e22f2b75c72f0fae1db4b5256d191de0a9404d96d52dce19c437284b11a7e15546a24b8b8696334a477c09b2daa2254b7386710dca12c424586b50fa2317c63d81c70fee5b4439787b50f660e5c2c385b70b8617ac63c8b8b11de20d42af56d1adaa026cb7386712da21b92b58c5432d6214f2b74c09504c55b9e04d86b52db9225644a809b0d6a32041528d4aadcb374c6da871519a95476a8e8fe2adbf407c6d785571b955b4635a84b118f6155463a4895adaa026cae28894acbf1c5c6695249965a12345974895acbe026c44a9248acbf026cb2f86b52dbd597e44a809b2da2597ab70c01100365b0e0e880aaacbf026c35a965f2d8631eab2fc09b2dc2597ab71c48d1a79597e35a965e92530ed41ac8928ada319bc37252498ce21b9247bc26904ee492244ac89511ee439e1528b1891ef225404d86b515d5225604d86db09161ad444a88f72d861f5c6348c8318ae1fac1da86a32b06223447f93e521ce322a9f2c5a30e2e1ea247bc09b11ee0a9469d8cb50fd207242ce85eb11de23fc35187d707765b443d448f78d6a317c63893e518a5225644a88f72d870a946a248f7912a026c35a8c7a912b22541528d49112a0a9424587e903925b8c2ce85eb11de23fcb618cb4912b122c3f481c92dc616742f588f7112a026c35a855918da560c66956e381361ad463896e1854a5a92b6fcad505462baab6ed6dd05620a8c62f56dd97d60a9460950c7844e083c8635227adba47c41079226a9175324a4556dd844e086c8bf56d9846608641129180adab026c35a96d52db25b6e1528a6cadb35b5454150d184d24342b50c7e50e225a82b6bc557150920ee1df810910755b5604d82b7054e1ad462f56d38e5e5142b68c70b0ed95b3e5448a71854a29c2527ca4f054a29429f2c7f7038e16749f29582ad9b04240b656cb8b7652eab64c48b0dc95b1e083883aad8b))))) (q (q (q (ReplayFast.packedGroup 6 0x5bd46ca572793e2281424c8a08ae4b30c4616854d1851327635b93e919395c8e2468da4ad1f5a3c6cc5721986230b42ac8ad4ae3f16f42f853938c564e4ab8ec04927995c6e14988bcae3304f4b4053cd80624f340f340ad88f202b2b40c91900665a02923c1e3248d483e0258049241d45ce3839172ae2f18b40f357138c564c82b86d0f52616476c97a80331efe537c82950cda19a09c485557039b1e2cb42ab8d98ad73373cb5c8b38972f2e5cb8157079a761a846a35237a35248dc13892b4a673113422b9286a45f48b4138919c975f467c138922e874f2ebc5d983a71a492e5e99c923904de46aa563cac7172d5c0e915928104e2466aa5acd471a76419e24c8d44a0871fd482194b49917218c8414baf87660e6c5d74b9799162e5a6dec6a120cd008e00b80230155321e1289082990b32146438db30a9636f2b80c1cf038e2cdab7ad3451b915bbe0e38978a1431f7c3ee90a0adc7071c0e08abeadaf45ac279915a8ac705242c68562a03f407cb6f8b36ada31fd41f356c79ae2154459256c589263632b5ec34106b22c3ab4dc0eb1dd55a4e3fa86d49c270ecc1ef4b0b8fea1b4448e94b28617384c585830b16b95a3e2ac8b2cacab156455f4ac79916071c0e08ac69c331f440ab8e19072956b60719498ab430fdc00c83f10052565e08e8522ab2b55c42e5553d8d1611c421f547f8b6e1ecaa38c5b5292d51462ac8d54a7d74ea479f405180a207c25dec31904991b662d386d8874b0e8c1d28bbca75715446a0416f820e05ba9bcc24d063e091a99dc30122d129760e381bd14b94ca6972875925d14926924824c95db0d645765249848a015c03f52479c3200aa646c7df0fba3234a3f820a912b1fdc44a51bf81ee4f128dacea1278943468688b18a2e7040c26f4d738b661eca648d57715213196028969a80ff00ec03f4ab3833e17c2543d627084529be5598a8714dd2ace55982af055635ca559cc6505823242543ca87055a2aca8a3ce9506cd324e6478c990a9e324a647c5590aa2323a88fc0f90a41440e00b8023014943461a98cb4a1231f44b804e45a4922cda70cc7df0fba03ecb4f4d7d82b646fa6b0c7f507c534b6196823b066134ae507896d0ab228125bdc1e301fe1cea5b4cb7b1a562da45ba4d2b8ab215447124cdba6061b249804c9f8dfa0b6a64ec0c10905323602f883a9917073c0e181c915792ae666a8ab9199d321e2ab85511b5532165988b330a922cea641c6352de931de31b96f498db3a545c84c6ba93612ca633c651083d2a2e3008a8a80cb007c00d801103f64d940324c61a5a6451c17992ba98bb2e4462cd6e72b592ec61cc83af07622ec260ac1a12e0d2e5e59281bd176d2e4e2a18b91ab2e56825c7cb191a9215646a24937926e407c70c4b8d86b20d3457d45738dfa15ca5c4c7f10fea373a5c3c54d18ed05be1d7970d2a5e05ba5accd471a8a124c24c8d4c958b1f7c3e887dd1d225bd4545c6030d8129de397856a94e71144527c62b25dd20ee3ef87d10fba20ea4f6c68b088527a63ef87dd13cb023c04681b8934b1f7c3ee8293052a42424d1c7df0fba1174b7493aa9343004400980cc933f01742114959811e5b42494d0d1217122f63468262916f02640dc483ba89a082a3f6c17101550c2e2a68b58856b0ad41858b19054a2baa3f2cac7021a2c0a3dbc19f2a79133e34593f48617133c18582a5116e1fb43db87e5126a22f23f6d6bd1b0d1f96267830b054a22dc15a8d8714e61f943f693d92d791fb63f68d868fcb36241dd8d870fca4fac5dc96c71aad1ede26788b72d751dee291852b0df61cca267c4cf06160a946a44573adaa149a269cd452dc634ea267c09b117a134c3bd8a77099d134e18582a509a62ecc45e877b0ae6026c26747a583520e523bdc8bd2b8a0c2c152855913d1134e45e95c5037a058c35786b306160a9404d87d10f4a15646c289e313ca35543f285a915a21a8c3bd8d2b0f6e134c0af858527060f341c947b79aaa35842e58d79087e30523d2c30b054a15646c28d690f4a35522e0c3b9077e330a185c8b7117a0ad404d87df0fba1f5c1858c9d134626943db8b971076156454594bf0b8212b42b593d90e6e1834309937890770ad418588b7190a1edc5cb8c9d193e1a8c63581c7076a24a444688ff2d4232342ac93d915151ede45b82b50616327445e87b7193e20ec2ac8a8b126b075449a483b861622dc15a8c9d0aae32323dbc8b7056a0c2c64e8c852d8a31623d2c7e5107515ce2df95ca86170ad463f87a50d6622f415a809b0fa2293c56287f1038e0d642ac8b8912b20f8c1858893111629dc4448885133e321c4d08b9515a2170c4f68727192a1edc2b983c118b925661d68b87152e315a185c359038e1fc41f1888f10ee0c2c54b895886172e2435786b3171e2e545c895cb29ce16cc21f8b9308562e1c085830b024209a488f4b89971a2a5c6414ac5949e2e242ac8c69152f1704ae54a4f813606f454b87f106b20ecc1f18893107215645628a77133e26845278ad094ef16f4ae54a4f87661abc35987d1149e320c2c38593192a134ca388a76958b57144ac4a978ab2571463447a5856a31fc15a8c810d5e026c54b86b3117a0ad43f28559158a071c1da8929111a23fc63095c50fa2320c5ca899f13421a8c56889ed192a16443d24c61876a22f415a95c51906) (ReplayFast.packedGroup 6 0x227c47388fd105e4dac033861f0f9617540ca818f0336174c069881b102e206442b887d10c620d4138828d0d3e5fcc0ed8eb30a1651dc2d5871f02d617ec375811502225ab4005835b03e608e2bf9c3071d651b46033861f0f96063c0cd87c11e6a00e4bf897ef2f8a5ec415d86d11236207c06957ef88aa5fbabf8c4f32fe150a6a148400afd713fcbf557ef88925fbabf5c0cf0c3e5fa422a845708925facbf797f1880250a4bf657ef8c06421482e962120f55fb62ea85d70dd2130abf5c0391e695fa62ec85d3094622741fd57e7812600aabf1c0910055248e2ea85d709e61ba4bf18922afcb1e6c2d557e3a852130abf0c5d70ba604f4275855d2faa5f7e46488d4afbb236445557db811a024c42950958bb2175434284309f6704f42ae4f3b9f663cec13b9094ac4717642eb9622afb323642ae57d789c6101abeac5d50bae03b426257d3914a238abe8c05901055f3e6cb93bb1b195f360258414af97146cac157c9918a2422be3c181293d5f162ec85d31c3e227425157b18bb2174cbd857c38dea0b3ab53c7f30bd521a605c886899c7127c24b8ce2aaef073cb534c91992255dc6ca84951b195f063918729107d5efe1ec87490fc55ef639e87d7062e07a414f4fa7813a3e9abddc53712ed5ee625780bf27125ed603197b4a68719bc334861ca27b4d0c105510da21a0c1c178913caf6f2bec0358a78af6b1964211556b8e9a150a8d9c3832ad5443688682f323655ecebd9829aadcb182c301867cacbf1c0416c4711adca1c4466487131b65459e8b7915d089e459a388c7112cbd1bfe38186ff0fc55ece0618264af63387c44e84a0af5f3f54326899f00c64e22bd6c64f04115eae5488c2300d62cb244ec8c511395ea637c86f70fc55e9e11e8c04af4b1e241ca57a3a7d25e863c8869307255e7e1da83e4a8bf02e4a2f47458e8a1d0c30e579d8f8a1e82bcdc4bd2aad56ee0e595baad2b1d44b4a57998b7a17b2bcbc7470ed90af60e5806b057a56eeadd80d8af2b12ac9dd5793895e4e2abc8c0c128195e3e391876c85030794140578d8a6e018421240778e8e150a03ac077000201d2bb7c6010c0a5bacb5884df003a108abb4d7692ede08ac10f9176af171aa444457898caa1f8abc3ce910ced5e16a48867e98cf2b3414f86bf18cd51b6ae9802b28da015c14f521d841e088c90e578383be0a82434c6ad2a1a21a41475781ab76035aa48c2430c9e19da557c60d0ced2a1654282b729212a165578a849a5334a41d6839b196134a66948cb8955f0ae45575491a92235aab87c6112e1d5dfe7a88cb5076a33527a8c3ad1ea15df6306899eaeab5d5494592b30a1644c2040c08100a60164243577b892e5752bb4d26d2ed24662bbcc0590101560e0228406a07f0ec43f5903f2b055dde2e187baaeeb1f4436f57738fa2532c36f56f7adee4e92b4ac1371d2a4e5cb429694aee31f3c3b65575a69a49e21bcc66f0cd24fea0c5c2a5073609443fa86ab03160a340c681932ae9062e4328863110e222c1bc818b296521a645f8868a99719ac33893faa0eb41d4abd404d809a3cc2444c7f529960f8208bc63309ea03b4afe4111822e001408845ff80961b2431082330bfd1b3e21586a90fce1a742c887790d9e246c44488bf0ae2064c235576787e65d9a7a7c02f1e9d119631884649ecb18a47b24d27839e349a340c2af0d0120ae346882aae8f18ccba3573783065cda52ec1c514b95ab61a396aca0af00cc82b50538062414ab65c7872d9555e63a89578ad0b1964b4253638d164d8aa7fc3c129fd11a62ea846891a303b4468576fa42a08448d4576d88ea38fabb5cdc91b8616345e55769842a4822bb3c6510c3917c60ea85f0aecb1d743b092b6aec7038c3725761802a0074041575f88aa112c943575d8c9218dc33d575ba98e485ab9cd73909fe140489b57598d1610faba9cc2f185a12646115227a44e5d4aa22c017003e020a957c0591c7d25064a094450a02139c8b65029a55e4acc92b902922615d5e328847926a52396472889c83b718cc01c81daa8ef18bc01b850b28ee1c82baad755226e141489457558a12141c9485753a3464a8c10a9212aea32f045e5848f177d5b1e3298204a9275b1c6c152238fe6524c36a50b7a16e488a48ec91d2da15d3e2a58c429057194c415521f8c4e012c9e650c9a1924724ba790b8a193487cba782112191487e8778213243d5d3e114821d23055d3687f974ba1c608b48d55749923a52cab62d6c51b2d247648e9692aca30224b28516b89d613f499950c78a0613ec274916aa16f5b6486390b6a3ff18bc8ff4e0b8a9e382a8c0c2292179302607684f5181108d6ba48235043a08a48c05749ae9245e411091c6ae9308b4109921cae8f18ac31291fcae8b189c316863326395d0e3298206ae830854b1f573f80664f229d7d3af0c6218cc94853bd84424ef2b8ec2132e395cf6375871eae77115c5275739a522140c894573780821444a445223a812438491190a6a8135cdca049176ae6f08b41099214ae6b438411590a6ae67467caaa919c9e4300547905223845a085485e50f38dd21c7a860d22321e642b410a90c0a447488c8ec822122f5488e109822d24452fb61528becae63438c853827121955cbe6d88d9d092636bab96d2a504e248cab95cc150f6e039c4bb899eae5336e42a58b36adeb)) (q (ReplayFast.packedGroup 6 0x409c36384a081e303c484a90591e321b1cbd840f1914a226445988c301e2387c79741998a7601a431a905d211a3cd40cc8fae8a7701a431c84f39b3e4174224902a89ab1f5c8c6854108f2208a1e8c48b2aa25264a5e910280d3122c79d8069140214ec53785ed0be616c40d081a309e62544409840510a6120c3eb86bb0d6e0fcc2a083d109aa27c430e495189e614ec24585f3034a068c0d08a010bda16c4a4c8a6f00d217444a88fa31432285c6a8495192a625446a8cd512a5e1f5c41f84d50a8154be3c587e310a61d2c21c861c9f4713cc29d848b140217b42d88f69893a4e2c6d844f38a76280424585ed0b6217646ce853b091628042f685b100d217642028d8d07a33cec0348a010a76122c2f684f30aea0f44aec4d9f889a115c80a4d518c1a184420e94ec97a736d47b48d8e94df17642eb8d9f0a76280424585ed0b62175c6d5853b091617cc0d18a010bda16c4a5e949900d23cec2eb97d1080a576424288530d6629bc5e984f389e63e8c80a4bd3832a063c2eb8d5117a62d0c1db8fd72a5e1b62be8c53b091628042f685b30bae36fa409c8132bb15f3e6ff97c98b6217b2be3d6cb02415f162818ee29027138c206804509f6204c2ba850309d23b620acc1590055576627f84fb09d240842ba901cab33004cacc453b8bb2174c29d8da2ab8713543a596ea8a77280403485d10ba6122c29d83f7118a1354502883f29da14d420e878b0c3a10e442981b50fc553b641f8481090e10e40d7956b0c3914ee2eb85d30a7636e2411c1a7035e208c2c2453b9402122c8c6853b0fae1f4423c95c30a8114ee245918d083a0fcc50080690ba614ec502878a8a77122c8c694ed0a7617440d887e2aaa3174c50254ed8916463420e83f3140201a42e985410f9e1d2ca3b88530872281430e5477835211ec2c24a018baa174c5008dc0a31b14fc29e81af0fae121a500ca0118f11e062f987470f0128062458a0128ee46342a054d9a9da0f8aa3bc48b29321f5c2ea86e1273931e62ea85d71b6d280650090532776122c2ea85ed293252f4bcc858705574e742ec85d5032a1f046d08d431b8e2f1c54c86b3076e214c7708fa7055651a463c4a01a0a6122ca5e8a010b9a17b2500c5d50916414ca4c939d0be606941fb85d90ba2175c6db8da1140251dc3a397970d660de43f154778baa36b46e2855716694e766e1939d1b254eee24581a30be54e7624e8a98a0a717542e98dc08aff15f42bf87d12aa13efe0af94d89f47113481544f388aa13cc224850b20aa3b443c7d73720a11e2e3c5878f0c393dce35988529dfb03042434ef9808a1032765c62f2fe123162eb85d31b7123063eb84790a8921fe00b8027023d219e00995d89083192c3a5861c87a3140c27483d11db1000e2ec85d50005205627d90209027140c76f4811918a22a2400c5d90baa022434484368e1f4254be981f2894317642e9844d212a1284219c8c3116501a6034863709161b9421944a78bb2175c2e993bb1c1110ce2198f3b00d21c3c36386370916128c79d861f0c0601a4219870f0c6e129c3638459089a3e5c7d193e9100216c4a7248018ba63722253c48b0dca09dc36380430bb2174c3ac88011cb6204425084a708b211340678f291e32024c9f49621014a16e479185b509d2385a408c8c1118e1fec48696230cce3c4c10697d0900317642e980d10466129cbe486668e1f187c79a8faf0d9a089c3ac870f0cce1fe646c890a8e1f17e427d84e90a06421434cd07b0c8f5cdc77345f98bae174c7df44a38bb25f3a219c0690c6e10c6797908d04ee3ea21f4c27b1ff101a6034828da0563c3413b8f8c83db0104be341998bb217542e986cd0942230446388a5121a10c42fc8eca82d7115484240f18bb2174c22b86c70941022e1839052800722a43fd88b5113210cc00183fe80d301a432d863a80d33cec301816b273a226477e88a500d23a7472d8457212a00e44918e892c423a3a034c89b1186226445286030c3e17642e980332fe23be422b90950946128406880691e46588478c4069819e226445290950c3e00ccbf88603011601a40ed8271060e066476896211db1022e44f88d90bae174c045850b060e076c035855c8117226430f889f11b2228c04580f128ed0666b56809301223dca078c8670bae1fec2ec841503ae229484a80332fe24dac1f487cb0f9206540cc819b0ba601ac0ed82710d320bf41788811051a1fe4078881310fe0c540f684ff0ab6191c387883c8117175c3fd85d9082a075c45290950c3e00ccbf8936b07d21f2c3e481950332066c2e9887d28ee01ac0ed82710d320bf41788815062a13fc2ad800f0e1e2004045883d10ca210414681ecad5b060ca69547789fe175c2e9855ca73b187c9ce803312325fc4a0d97eea73b3a7472d803928353bf644f88e71dfa3a7474984570a0a07ca77ec4ff113e239c30f8efd08ae07ccbf480d11f453bf630f80332fe23be679a97ef2f8a03447d746d1913e23647d9416b9e761b4422b86050c3e17642eb8ef9008e016427f83fb1132227c3fd88a51192239c20a90952fda07cc81d9035207a14440b54ef98da2115c30f8ef9113213fc1fd4ef9afd6559c0b545118a223bf20b5c6d108ae17642e9816b1d4e4e7444d88c309421b2c77c41f38baa174cbf2416b8da2115cbe297b10d9600e470f88a304f6) (q (ReplayFast.packedGroup 6 0x2c6c6808339196d29be33686730c392986b2c81b8946f184430486769447443496282ef22bd288631291fe94331a843518e3c8cf3182c3018678942f18042124a018c16180c33b49fb83c25e0a4efce952d0a55e24b8c67506c21dca097c3d9025e5a7c4a9c749065925463e88390918b18dca2d48c195a21b7a459c46f2971204e01e81228f8f071c0e58a5889e713cc79540f18bbe178407847818a5e57fa36cc09127711746318964721e515fe048853b80823a6a279d08704ee3e9226ac4992d4d13263f582b90d3e5e7444444a781da13dc37484c8894353fc0a98189008254d221cc7470a79066639687250c3905761ed86bd0fc503c6326841e80d303c4034961b033103c607885d90baa05746d04199891617b421c415d891610e4279815d033217b421c80f100d21c2c3e385d9032a063c3e085b109aa180c07893f50a75066624584391cd603c42ec8bc082bb122c21c8e6b01e201a43e385d9032a063c3e085d7033218340ae8bc1091610e427980f100d21c2c3e385d9032a063c3e084a1099a36746d48d3d10262cba250c48b087213cc07880690e161f1c2ec8195031e1f042eb8d5f1c1e2d4440997ce8333122c21c8e6b09e603c403487c70bb206540c787c10bae128437c86fb094e357c5eb857f0b6206622bfce0f1bfe1c2c2bf44a781e2570a250c48b087213cc07880690e161f1c2ec8195031e1f042eb85f303a605742508a23145626244b889df099a204c51044a18916175c3e0818f032a17643e3806901e210e40ae83f709e61e2c30e84a70b6213342508dd689e716cc2f644a78916175c3e0818f032a17643e3806901e210e40ae85f30e161cc42f68575094e13cc26a457f90262d4226acd4d1bba2cfc4098dd4894f10e40e981d5034a03c42ec85d10bae2f5c5308bd10e8e12743f186af17b105762f981d3033e1c2c0ae85ed0b621cc43c08dff1abe383c5a8881317ad05762d9812682b305740ac447b80765f9a21cc5d30bb203c46d142ab8c6a19da0cccab30b0105ae0838ce881e301a40b582ab033203c42e98daf1b2a14742dc8951083b2f246678107166d0aae0cc90530556066407885d3091610742bf84cd1b5d1076155819901e201a42e885d3087206a40da847d08f65ea420e87cf0b02133451886d91bc510e621c82ab033201a42e9848b07a2129c3e787d10df222cc00b860914364db426a48b387ea01a42e9861d0c7213546ca44a78ba201a415588b309160f4421c83f51182187431c84a69183005c304936d094d22ce37d8581034e06ac46097a8894f06642e984a11b290aae46281998332033ca6d85870baa122c2f994bd0346129c2d897990555129e245819901e23da46c74199a9b6175424581990b62526454c419981e2122ca4c8a9481e3066424580f1094e22cc2ea85d70aae17b42d98b64894f129c459c1990eaa138c39a8068894f175c2e980f10baa387427184a7116637ac2dd8be119de0434090895180d23b9c22b961b1d8d22ce2ea85d30bae38743c387b8894f17542e985d71c3a1e1c034848b0f62129c6f584a10c724d02253d6ab0df615fa251c15f0f260e420ccc19901e2175c2e98b6701e206644fd85d50ba6175c70e806909462f84677810b094e38a47cf869b1c8222ca253c5d70332174c0788cef094e0ec46b844a78f2e175c0cc85d301e201a44fd8cef0216128c5f085d51c3a138c25387390df21bec4a88e470d6637ac712869d1dce061480544a780d2175c2e9848b0c7218d42538e2512a640ac773900b0d36061483d84ed2109254e36586c71f5125462e886f90df65ea47238e41030a392a251c5d70ba6128c6b848b38bae174c51b8a390baa38742e887872f825efc3f18d230ece0ce475f44a38212058c2eb85d3146e28e42ea8e1d09c61f1c2e88195031e1f042518e290f0e5f0467781210696390475f87670fc505be1a5816e89471c2c25183bd076e32ea0ccc0f10332122c73580690e161f1c0ca818f0f82175c2f685b31a822f145998dbf10270edc251447f8c9a587a0cccc7901e306642ea85d31b824eec078419981e2068c24585f301e206d42e8806908fe5ea42e9848b083a204c24083f5140a0664a7646d987ea01a424586d929d9204e3e7853528ed10760da81af0ba2122c3f1881307e6107423d85d3140a1e2c29d8d94902715142bd848088ff03c40d787d708fe150a36cc6390943128436c44d58ba2128426a87e30af21b6681084572109135672684571ca1128e2d3954d0db1128622a845920550f4635d841d090d03c6078816b8baa122c829949927164e72078c4e3091603c44298199080a05ac078848b10a60664250806908ae0f42250c48b090e1074429843907ea01a42e885d3094227c430e952f0dee06c42a044a187ea1bec2ba861d0bda286a1e8c853090e138c20285d11c9a0f4480e85350af61f8a1e8c5d11c9a5ea427184e5204215e43f187470e6d066627180690ba6122c31c86350dba05ac0cc90270d8e37242f6857516721e04b5d419980d218e40b586350ba6122c22b84a31b2a1b1c2f6857509ce41da0b5d02b09ce13e483d8575210903c603485d309161acc26a81990c7218d407885750bda37246ca83d102d640aa1e8c4570d8e409a0ccc0690916135437d87d72dce1adc35d83d10c3903c603486390c6a14ec0cc80f1202a) (ReplayFast.packedGroup 6 0x1124945497ba5324a84227928892eb00643c68791268525ce27f84e9262d25be27d84f909ca4c621d5c3ab1985259e0f181e10f260e524b0ca4d07bd256e3fa905a929b165c3af48fba19a43ba34bd1a30d2e4a2243dcbd717a121d60198d668e7b4ac4691929a8c3305242c983b31dc1185650692ff25ea113c984460f816653a22b1c1070ac5181e35986de87ef170c29443f387724bf21f8d229233209c49374315869e0d6c669411f817e3932014c1e928bd009625886e0803300a41f8801907ee009430383f312e6148c082811d07ee00941f88607023e0fcc4b985232b860c54b0843f38c0e047cae1897e862b047cae183f307ee3cfc012861900520fc400c812305b61484a7f870b15ee0fcc1fb811f0a7e5b9c094873d2b863cfc30a89c519a6275c163860f0629185630383f307ee047c29f81291e7e15644b0895b0c2a259a303c3f307ee047c29f81a1004a17bc09495c31e7e00a41f8801912f6290c4e08557068e28cc29085230e1604149aa8607148e04744d994ff13a618561638e8b0c1f21ec43a88fb07322772303c02507ee0fc408f83f30a7e06842f7897b2b86290c2ab8a330a42186430390a889834cf48ad84eb262d047e012969f098228e4a4b802500520fc400c83f72b2e5a7c260898b0c2a183c303861912ea009401483f100320fdc516811f02124cf48ad868189ca4562260c0250982568499144c1804a525c503402592de27fcb498025140d0fd65ec891a804b1304ae28e9b12de27fc01280191e5a02940b19559140627cc4c383f513e913064b7868113fd0fd61fa83f7098210ac4a6850122c525beb79816313f2570c508896e94175f7c263497f8aaa25fa4cec7eb2b7525361f883f307ea0fdc9884681a646138c2de85b113e6280c50a8a0b130e1a7498a842b13ea583cae3899d0d022532508ca070ab22842519ca35146525fe2a9897e93f3596c4c3c98713f14cae3559222a6474c8c4b7531587e60fd41fb9314a647152c4fc5315a65614bc9914973946a25ca988d3150a5e4c42b4fc9ff2d27153c4b749878b7e261a48bc42b122d596e4b795c30aae28420b4c1c1029205a23d1c7790fd61e8a785c2291d2d06b60d687e29d8b00e4319844f1e163b12ab2c6332ac959663a4832aa787054c1c64cb3830e4f0a265c5d70baa132a5d8ccb317613cb601280191e5925c63a48970ac3318acb0c53c985e24f22b23d3b30801359e6b380728c8b1f3c3b840518c8a0142b17c7cf0f69086e10d97689d370fcc1fa86b309561202728ce9b1ca158960b185caac23186430383f107ee1ccc29055598b6a5562b07c6bf07e60fd40658488abb3069c0d08188ab871d1cb73555982aa556251ac5590a9e570c51a87471459570e2a796e714594dee065937aab2b18043068669118132ce1db8b9897632e645d88cb2a5d34ba48fa82f5260946ee8a991db060e4c3a88bd1170606394288bd1bb222e0bb488351bb85d60c148dd4e3fa84638fc14f457b8fc615ecaa055518a56407aaa6d65b19a5173eaca85ce913b227425255418dfe137aa9ac4af0dc94f2e0e1858d279548763488262a31719543a3961e84cf1a441c18266843748748c5821aa21b0164ac94a23a21a288aa97c6fb0e712b265ef8ac9021a2c12a91d51f03a206e404f9364aa23060caa054eda84627b4a7646c58c061b1212dc25b0d7252aaa76d3830535536e17d94bd8a023a5aa58c4d1290b04c4965534d8df6137a21dc0c508754bdeba2974723ca18848f1514d8e461ca430e4e2d9c5a453427f91549c5b140428192f69a5f38b471c854f16f90ef61de8d2e99b74d3466d547784c6097ca2dc691072150ae2bc8390a38f078402c83f300765f8a409c0f910250ffe01b83fe85a31bac168421ba43a45e410d91c6a43b089c90e53eb9cce02aa468c4eb11a110ee21d88529d2f18cc74b53bba7aa49529cec7470ee54dce05f829ea683030435984af10a54b2e3a38540a58b1a8424c859f24451b3e24786ce8223521408852098ea25b028ffd25d05de44da8bad1ff05de45d489b51ffa4ba09dc9654a239446479a55ac64315694636024821d2c493cae2878f2aa30350fc33145798d1e15e4222514588de5ed2881c66f0e89421e7d394690881414ebec88aaa067006c2204097812e11cc2204fa98c1a181433b4fa5807a38827d1c057047e020a79ccf3908de4db400880132c96108a7b4c46f0845211642288489e571bec2ba84de9d370bc418183072275394672882ef06024b0a728d15505d24512726c1f5053d166e2cd875e9c9752c406a4e41867e0ab448e4e25a7d64e9270ed42b0e65383e28f8120975b586c0c44b9997322ec41d28bac9bff0f5cb074deb8bbe54426eec60d0c0a19f216fc70105bd375e27181212ea9368e0fa836c9b431ba407696109b3f0df416f4b558d425a4a0c6c1d10311036e02582190c8a01c4b17956e81ab03540c680da96a713f427d9136816f02dc5ba8b47091e2d4a05bcb55016d357e0368e5904323bda6a8c1a7072116563f581490b2a3b826a6c0b32ef5237e1b6832e8ae317ac46f85709a4711449b94cef85e646b265dc6251e2d31e6300860d0e712f863aa903297b31fcca9148b784be025445b4bd78422084c86a4bd1a30248225b2c7490ee52d2e5b28b8b16952d961a6835915f92cfe07797c29567)))) (q (q (ReplayFast.packedGroup 6 0x5f024fdc019248d27be00c8d7c82a300640a840658032019241fc019107d27ae00c95c893c30064ade49db80324f824ecc0192861275600c920c93a30064a9f49cf80322b424e6c01922f9272e00c941693930064a0149c780324fea4e1c01926c926fe00c93668e77006439d402b803200aa30ec0190c3926f69c190872eb239824ddcb0119a5250e381857709c10f5600c938f0d220662160ccef232d02e610681df288a42da041c62b1285007ebdd8fd4802f083400b801f010602e2140c94107aa27320d6c1ab035902e605c82c1050115ce3028572857f0d5c15f497389f625ca4dcc4ed1d89245e2c88916936f00ec65949ad872e445a2cac3b70b29269e1078bd6934b1e1ca3f47a5934a1e923a0c7430e81268e0ab8a0293372dc46af49998d6a39324c7c0ff1b3d26363198a208f8f073c3e349898e865e3a4c2c98f0259260604891b288771adc21d497d80d23b524b6c0691f35259e034901892c701a4746495780d241aa4aac06920d1253e0348fc8928f01a47ba494580d23c7249dc06920d9221e034904c90f301a4832486580d240da2b9c60d0ae5218664e8efc82df071c0b747a58d1a268a3a0c60d2dd91ab6116921e8b1f140c8b543a5adb250221ccc399074911ae3298c8c88d307042c742c7867e21e2160c19d0302061c4f88a1312da167435190fd027a45ba140c0b9033a061cae58a1b148a1a8c14088611122278c0ce83970fd60b02140c19d072e0a044d8428790f645dc8cc821d214d09ce0f08251ae5a468a05cc12d04e60944b789793152e078ca7f819d072e04b40ef89c913a2272c35680b9050e07ac4dc9209139e153c4b14273841a007c0ef81e1002e09cc8c29203042601f4865427383c653fc54b979304e611a40f282c688d306741cb812d13a2278c513834921062194431888711160b041ef87bd29850b1e4ed819d072e52ba139c19d072e04b44d889a920ea26b20cec19d03c204b41398251058e46221eac12d145e27846938a30829b053449d43d38d425d221dfc0c110a50e8603580d286eb127435093d2833b0dd40f181e1033a51841d083ad134d0e861cd837583c607840ce946113920e844d443738c12184433d431193d60dc44dd4287aaf65004147419d825a09cc128819d03c20a1c920427384e604b40f089c9054a2e5a143c1e1033a04b4128828723110b1e920828784ee2e5a139c1e303c20e340a98022833b06740f181e1076a0efc69693c3130906760f181e113de06741cd83b313b24f0c4c6419d825a27bc15281e1033a266414381eb138e09cca8989d8850f04b44f782a514210676096861b03c618240f089b7033a2764128923b23120b1c17889c724860dc4399419d825a27bc15281e124560c4419989ef025a0a940f181e1071a054c4c681c107be224c4b38a3f0baa09cc4e3814513de26340e089b7025a0f5401381df002e260408e812b020e0674143911a862304b44f782a503c607841b9825113b2259c1c6827302a628fc0a289c7131a17540e089b7066a0c4444983de86e727bc0f181df03c2481c91d923d061e271c1b88a4b06b22602188c12d07aa078c0ef81e1066a4aec90d923d06220a1c0ce437183c6077c1b09658862701a480142c187ca55ecb77427383c6077c0f0838f071a1f3cb57412d9336077c0f092f3025a266c5e88b7b1e7e12e2096c99b06e604b4b67894f06ea125479f8956825b0dcc4cd812d03c6077c0f096cf2ba64eb414c86a70fa2255c0d48395128a07844a381cf05720e6c91991a304e25d22096c9db06e6174c4cd8bd103be0784139812d05823534ae982990fae1a9c057956d062626f2160c99b06e609cc09682c103c6078492a8371246504b61b783751e7e2f6405981cd03be0784ae982990fae1a9c3e881a9035e55b44e1812d067e25f2096c7f7079e2384abb88930b0e22fc236846b081e10a42a18583147628f43a0812d08d109ce4cd837304e6078c0ef81e12ba64eb414c87d10f4a27521bacbd103be07849d68a2884e72f440f182c104e6528c6a689cb12ce28942c6858b131253fc515427397a20e5c4fd89cb03c241cc139827b231d0dce5bd899b17a2289c79f8a410d5217640f181df03c25b3cae9829912aa253c3eb87d1015e06a4ab68395137e27444f1831387a6078c0ef81e105821fd40e592552466484c1b9837506220c4c9ed4f3f83be07849d64f2daf4a0f0a74dc0b32b75253e5bd899b17a23a6c4a789549d372dec4cd8bd1093e125c5134e8ba36e470c17291109acf1aa448e494f8926253a696c9ef075227225ecc9e7073627524fdc1e303c20e341c781a90fa227ea15ec35505792f4606586bf13f52dee4cd96cf03be508c0f093ad0532068cadc4a478fee02cc8b04a43827a3d6251cd12123b528d641a888d07bd28ce24c9576945b126450ac59f294528460ef920a941b1f9c34f87a0940f0714035814292cf057c4b3465d80320f6409b87511a5a25dc0478b7a857f0afc32e895a8f531d241b147a78f521ef43d34a0385a60e524ffc64f047e513a4fcc391071a27d634894e692b7073c24986a912b527ce060961493bb060c4ebc09329a508563218627042a198a4e9c6330c4a46a24c3c037130d2716674849f14f527065a99130936708547ac498b806e03b44c3d07d080125fe667875f196925ee4bd975f2536) (q (ReplayFast.packedGroup 6 0x50a429941dd83ba0bc422584f30b923ed43ec876d1e621f742ed85df212e1b7c3648b6883bb112c2798fc503ba3c9437a844b09e617243ec876d00823cf4798904f030a1f742ed85df1df60fbc72e811d004226dc78f86e30d9a2da21f7c233089613cc7e28f2507de17a43ac8663120a20f42238f36951f0b8483f8f0885c33b0c22584f30a3a176c2ee9642843f112c2798c392be62a3c19981b30bbe1f642f08c41043e2dac62182f505c21724802832f0a5e51bc8004c43889613cc61c95f318822a3c10f8b6b05f6177c2f0916b28de3b6c2978ece843f178410f821d04223cc47928e5d0a5e52e478a4c41951e0d241a785df164130e61998a8f069e0d241a887d90ee22ca25b5cf250a5e179a547ca8f22de112c2798c411e7a0be4784818522c6179c7e28f2518720ccc2ef87d90ee214bc3ae8c431cba05045b54c41951e45bc61c844b09e6458c19987d905fa0bd4706900f030a1dc462084e30a3640c431980390802228c4078e6d1d46310e01e955c9883176c2ef89369873448489c8fda951f458c22584f32be6177c54782fb1e4a179c09f918e951f0ccc3ec81b323620cb422584f3151e3aa461ac51d01ee5802547c5df0bc20ccc3ec81b323620cbca37832d0dfa112c27995f30bb6177417a8eb5193a45f428e8edb1d9e14bc6218c451872310456e81c90ef22a3c61a4c9d889613ccaf985df0f62458480090050a3a14bc64e81209d6b0bd42ef85e106661f640d991b1065e51bc1969163009a112c27995f3047e07d475a87b11cf240048db90049d6b1bf431a844b09e638148be86750a3a325c75a51b1a2c6013422584f32be6177c2f082e122d651bc4ff91b11db63b3c72b91b78a5e050459951b1a2c60134170916b13fe112c27983332be6177c17d8f250bce39dc8c7c52f166545ae75682fb1de1458e8b5916305f63ba28b1c3330fb206cc0f4832f22d6458422584f322de1ec4af98f251d5213ac09f82e51e021bf416d801d231e18d48a68e051e2a1d548b1518f86661f640d981e9065e1dcc9ae517d8fb21cd46cf8772a2df45bc79e82ff1d5145be17d82fd1dd945ae19987d9036607a419782e10ee20ccc3ec81b303d20cbc9ae5163a10e5f7466042e18666112c27993550b9258b478082e11e11209e1798826a2c345848b18ec105ea3b0a8b1c2fb06023f728b0cf051d520bdc784514d8bbe178488d513985fa3c02890c2e705c63cf288dc64d084d341e19c8d06a22f445c1a783491631445e56a834b182541fe83f900f05d23f6a881c64f0cf542a66e690731679044601b8110a13b00dc08a942707f9421e29793cea0ff0bc41818fbca0fb17742ef8167204a3aec76d50758a5e36e277ac63105e25cf2342c6e90dd641d479244478d0a1a1c78d84471de941d684e8f00a0e7153c6df506faaca18cca6f88b89cef04f409f8e76892f125c701506d806a5d02830cfcd0a5e3f1a82fc2ad2e9137be2108f149bbf41fc1788fcc8897112c6ef85db1b29377e22585870bb6177c2ee8101168637bc3e9902c9aa7354c2c58d5a9687502c5a185551bbd40b639587b29bdf37bc2a78b45969a162c5a24ebba0fe0c1c792416782ce3bb475482f11d75185e0e78d2c82cf059c7ed82ef1e79112ea7d86170bb61784259844a8c2f1f7430b86de918301240258f408c2f40b42f085dd0c2e10fc9b888c120bd40b6229844f20c24dc48164eb180223ac281bc04b206d413e31186271e79405e63d859d1901185ea7d86171182417c227902c9183116c22990168897112c22c8453209d112e82f844b20dd185e30186170c264dc4460506b8b3a1d7a834c58909a9385e247978a892f125424b8e16a0cb13d427b92f52c364c3a82dd48b2dc2081a826d6851d292d5e8268b570a9a2d42826c54f28e540de297813d01da157446a87fb1192590280cc2ff02763682801c0ed09ea131a089c113026214fa7e4c6350ed63812507c8432e2d27f6507855113f90c461a9833906960c4224dc49b1f371674a514f75860e44e24aec969066a257278ec7470ee13b5692a92a705e2468a762d27123320bc49274e8d89564e2a730c1df048e1dac1214e4d839a035a712c69d1239388e89b912305e2441248bd51d122d367e31a87389afb332c66785471991357e0308e229a5b0ae4ba44cef8b3a135204ec09d0d26098a659c153078206321e9c6a905720f4a64ecc9d2952310a64ed59d0e5630f42aa8adc991b07a4a26864f00992f668ee82f323612f5e064802a97a3126444a4b7b8fd61a8c1da94ea96e31ec437d966f289115c626695710b6e5c120e1c149038615c2580c6350a2e1bec3b587368e97145cb0241138a7a3a543a582da80030004005811295a31844304867c8fdb023c3f64a97a7ea3efa537ce252f6a55e2525c1c3258929163eb876e948316c42f781a12ae1011602280f90a2a048a028d5fb00a128fe32781df0c6a4e3cbd486910c39199e01995ff009622bc3fd880f120a01cc2ab95f88ccb199c2fa8664947b00bcb1c4a3b8ca25e2200cc0192a4528c600c914c945f0064aca4a2b8032440a514c01914dd066600c819888f7006423d478b80321e2a420c0191081230600c88c082b300640ac4a27803251b2512c0192ee5288600c952094370064a8f4a138032532a1bcc01906f11d1600c874494230064a6e4a038032) (ReplayFast.packedGroup 6 0x24ac046858012276a07ec00901f918f600489d08bd30024a8545e780124f9a14bc009052d17860049336868b00241a245df801251322eec0092825176e00489ca8b9300249c7456980124f722b3c0092709151e004938089e700243f141b9801206e2263c3331c223d54b9a446983820ebc51a84688897002437f8c4c885f2c942a38b20883310642178c3f0a9e30f2217c5552e9d106656d8add0a8e2b821f7c7450ee10fae004817127090c2e0048d5f08450b86004868d07a9095604e94b683bb00ec71041c380ae08fca6041b78c1a181433d41b382924f2a0c2d729021f151c2aa8b32801300240878afa82cf35042a78b18821f00242ed85df1fb2332a078c031042640ba05ac62f104d01364078a3c801f03ac84e400984aa02d4004800f009a011c0878f3d1e2a39742f38ea9005e04f40788f310bd2413c11087592881043e0078009061603c412a810e809b003c0048255009a0c2c8a6810f9d9e0c1c825404d8bbe17846f7400f809a077400793c11e01003e05a8009009a112c27995250a36138c0c2853304aa003c7518e7f05c218c401c954a801f0024026844b09e6061429981dd001e45349e08fc6801f02d400482550bb6177c3ec8f310eda08b47a094e32e4900260d98255009a07740048fcd278241f2004c0b5036e003c0d981c307d614bc12a804d089613cc2ef85dd210e00240c28167021e0fbc025856708290fbe12a8ea3060e395a1f5c255089613cc2ed85df0fb23cc43b68781126e3a8c73f83070a36395a004c00f210e06cc05a81b70386013400481dd089613cc1f595250a66146c7e1821f1e910fae0079087036602d40db81c30a5e09540b383eb07dd043e00485dd0bc2043c1838ead1da640cc10f410f84aa17742f0810f2066418a1f7c25520620c1c76443eb8c6e00242ef8b33178a4db40838011043e3ab20e1c52f04aa177c1fc84e70386149c6d541c389ce00e4ad888991192421c297804d089613cc0c28533021e1ba426380e92789043e12a800903ba3f6c7518f5f0f02087c798400f836e013422584f30ff62264007952507de138c779400f9156236446788af101e20bc29781b703ae0fac05a82550896176c2ef85e108323bb475180ed09d604f4017810f0096003c26384c516ce2d440378cc1085e1bc424a87ef038510661838ee887df01340ee844b09e6549428d93c11f8506de0d98255009a112c2798f3d0d0a3c9429784e907de3c3c0db88ab119e131c0768ea90a3654920dbc0b51cba012c0d98f250a5e0774780804d00121f740db90870f0210647788f310c7a0c6411e821f040a0074a9b937c87df02d472e81b31e4a14bc0ee8f0104aa3cf4342804d0012112c279905711321fec46490870f02400c7788f311d52087c0c2853285c358ec742914d1e621d6410a411d80620b84ad840b58ad20fbc77481b304aa01340ee844b09e6061401e9525023a5574271851b01d23f6c7808fcd1f861ba431880b48ad306cc02681dd089613cc2ef85e10ad2061401e955d0a66108483045699dd20fbe0d982550bc2041475d830b2972585c29383ef0a5e412c1838f1487df09540d98ebb09d6177c6d5430b84aa1f643b687d285c3201c3f0425587de013622584f304aa013417083010ad10b86026900d04ee3e22026c25505c2216c2e481b3009a1b8c79284eb0bbe17848088f251e2a3cdc78790870c5600dcb2342e184aa077422584f305c239e472e8e71060230d472b42e190b63cc412a804d0442262c17085c9020a23043108f3685c3216c4c58f3104aa013411085e903ba189c460810505c20c2c331890526d63ddc186827b2a110c2e2ed85df0615230679888c10bd2176c2ef8ee9147a0c2c8c0498b9e62095402682211182112c27984e30a3a14647748a3d101e228c4968f0f06023fea42dc00904aa1dac3e9c5db0bbe2e4212ac2551e7a403c13a8fb484ab1f4c12a47e180620124109807284ab07747de8f09060e3b0c07b844b04aa13ca3e9c1dd089613cc18183051e023aa407b825583064f1210fc23d1fd906ce22584f3097e57cc7e2907c8013087c0048ff503663f741818f048367087c78281dd1f7200247fa830727823b02004c21f03ba3ee40d987d90dfa002402681e9065e4d5416c91611e0a0dec7b382711fe1002610f81dd1f72112c2798635136e002452b8e048013087c2ee85df03ba3ee48128fe7136e3b0427580ed089613cc3f087d30fb2178452c85192b7e3f7c01b91611e0a262ca5c8fe10a5e56c444c885b0ff6232484384c71e8a17f42fd8c8d047e1064a64800905060954bb0908e84ab0dbc1bd82551ecd262e31984eb089613cc2ed85dd1cee58944c54a59843e07747dc89b70c6a1bf422584f30e72295e3d89160936f087c0ee8fb9089630d427942ed8a3a58020eec1dd05da0bac1748f3d0b93112c27985698bb61774774851d2c85077616281dd0ad217240ee46e38896586c27945c9820a0b141f78166888f296452b854d14b50fbe22584f30f62176c2ee81870b9507761628a8f1dd2112c27985c903ba0fbc2238f3c8a670044aa94447889613cc7e28f2509d2112c27981851e6e3f1479285dd0bc254949e2851b003a3c3c8a68f150a66233c44f8e49280e3c6a1f7c44b09e606142e48fc5058a0bc46ef952509c6146c818863300724f1400e914d2096))) (q (ReplayFast.packedGroup 6 0x4bc136826b04f2464c799809d2df6539c048825f23de1a442ee88ef26823b4c30586030cfa090485c8033019e5e9c8c18049041a184c7998071100a1fec1fe80e50ad23b0c8f480db279e0c3429687529d873f54761830a87fb42e41fe91f29da74dc48f2426d9a06296c0978f0723b609b48c4809d2df6539c8e8860b0c061a442ee867d2f4e0834120917b215a012447780cf14e64dc48e64ecf94b6340c0978ed304d609e48c98f331d9d3b4e6818a5b025e3c1c8ed826d23123b3eb7d94e70c16180c34885dd0ced0ff606883fc9d93010c9e843fd8066112403892ef101e18bc451920107fa138cb014a5b9a06296c135827923265bec36f8c9694b7340c8ed826d2312539c301809d23a247643108ec9215a23bc067938d239a11440198f7f0bfe296c64b91cf22f654d4bda4ec99a063b24135827923263b3c60b4ec99d923b3ebb18c969d93340c8ed826d182e4622761c1532b0d3b061238c369d7b09ac13c91929d6b2a7c2ac8a52854f01243218233006618941534d03825e09d413482771a0623bc067924120120274b7d94e725fe182c30186130d221774bd3867d244a083412090f500924dc497a8633279a3c5c97784e3089e580c984960b237539de9b892f49a0709d413b930b1a0623bc07190f50062189cada80cf192e5b7436184af048e5ed491f92fa9a071b9464b4bedabea081c578c6e32b0d0a9eb398661054e53421dfc3192c65085e02486431ddd04be10b8eb515e2027447780cf025e47441df90ad23b62fb4b6e824326e247342288c9726825ed49c991ce97db340c1dfcaf1013a085c09791d111de3ad473b819d2df6539c04880e101c603748ed83bf0c16474c9a986cb239e11845f68ec10e76574475e412f91de033c578809d042e3ad473b8277025e43d497f8ec32dba090c9b892f50c66325c9a097b525f6012c9778f170e1a113c27191532c164c22761c12f1a070934b6e412f84ee23bc578809d042e3ad473b819d2c265beca73809101c2038c06e92ff077e182c12f930326a64bec2308bed00f23b0439d89ef025e03f44fc81b9290a39fa60bc03b27a12fb65f68c1695e32bc410b8a3895e3085c1348277248123be88782b72db5085e13a826b04f2085c8c94883a1a235221aec5df0415085eb6e809104be539c348860b2df639dc13a8279042e02741ee8af111de033c76082432172340c00880410416445418682f702760d74441880d00e9340e13c827523de0f7476180bd03f6018c02f848923d2340c6b1c6e30155340e07291f308c2358c681834716393b0e0ce802b0416055c16989f89d83024412f94e7033a00ec03c89ef1d8227e2477c091274e23ba760c25d15ed23be048825f29ce182c13c82751e6639dc0ce8243217223bc4a5813b222a534c020817113f22b6c12e87dc91df024413c82751e660f740d081a30bc2445417b88ee95e3574440595d104f209d47998e771d82172490082f91d8642e40a08af09d87038407180dd0be6214c68b91f29d83067412680e101c6037439d955b1d7b04bcab14217842e08bcad79183038642e273bce7704ea09e48e44ebb81ee00aa75ace770446085c117823122f642b40e191d89cef46f413b92d0858339dc1604ead8c72144ca974ea9938e1eca751c2fb05fe46b2748c2fb23450976169825d005515f63c5857c9d0b1f5c3704e7f81f604e273cc2fb05fe47d273bc30723fd2ebe5d792969ce3469c91a827125612576318803520350c46188895c9cbb5f742ad4e5791b2156a728c7472dd50fbe0cc83ee9c93098c45e860b0dc219ea708cc29185a153c56a425191ee0942706c307229d37be37882da9bdb0f5c4ba84f285472fe41518c529bbf112c2924d5f86020c0c89b4d419a820bec17191409a83452417792bc9a2f33446638493199d32760ad8c8d82ae00aa626d3c70385311609d822f2d01310e289963098830cfc1ac8d16987f1e04ac34c3da6e21b9261cd3f317e74ce494e8449251d2f6633a947c96d73e0c1c74b6783a21b8a5a8ce5117b2442a040cefd01012c7e12b815b29ea4df256ec37b275122e631988b895b7017c02d81b8955f06a4a0293510d6e121a547c1030e0e3daa4ffc22d1d2d01f68ed89ff05de4b0418c807c93ff00dc200889910e201f41868319167e4b02329c3850371013e319804e870f4c3c8dd850b1d2d01f68ed96350ca6183402b823b040640244ff82ef258226dc2ef8f6b070e0054a55807c93ff27fc985823b00ae2a3cac992f4951f476c2808e97044e4a02530c62f290d296e11986431d7923d628588f5284e3d3252cc1250acf05c40dc403d807a159a276ca5909da45b4282915889db13b4277915e94b35b5c8b84a57abba5a0a51fc44308821a3c2c04a3b81ca1a1251ac15f07260e449c196d51f7d27964f28141027a44224f2d0ab027e4262398c73113ca1bdc37c86db09e5279655787308a331464a1949dba6be2fcc669834117ed00260048d5e93a3002451f49cb801228ea1eac00907a926de004965e8af700242bd498b8012550200cc009003123060048a60916f002445b42df80120b7a0aec00902b904be004812e90b7002458f482f80125e1a413c00913c91f8e00497a88fbb002489e47d9801252523e9c0092f7d049600481248f0300246f6470180123a4237fc00920451bc600487008dc7) (q (ReplayFast.packedGroup 6 0x203c228845b114647448eb84010d26588427a91d48e0f0ff402b8279070e039406d80bf10de0f6cb3e81f7047a1a148e486d90d970f7417b8cb4870f0ff407280e301b602fc067886f0122015c1ed819d070e42b48ed91d904661b2461781f70d0a1b6401785ff239e451456691d1144202ac6cb804308a247321c3c3fd01ca036c437967d0d961c1c05083868e0f0f6c05f81f70d0a07d41498091033a02ac50d8a21037206245668e7f091250aca1c46cb87fa038c02b8279217221bc06d83db01ca02fcb3e81f70d0a1b6401791fd0466033cbda91e9009642ec0388805101e1fec4518f7b09661b2c9c18043014247bc97b91e50b8209d448c9501057259b2365c86f01b60f6c1fe80e5017e024402b819d005603f429791f687fb21bc04883fd0076029c06d86cb07fa21bc04880bf28ce518c14f80d12cf91b2e1fe86cb0dca077611f81dc8d970ff401d80570d963e8caad46cb8d96015c06d967d1a8e07d411d8b391a260cfc8de46cb80ae09e4b3e8d4704760f748e443fd81b60ff49e3937e87fb036c1fe942310de067405f94670f6e5054a079463053e09643e8809b13b20e4437e87070f6a2a5c02b85c123b6474c3658b591a2e5dac6e48b391796261e3fb816e87fb21bc06d82930dc20ff244ec62b08ae227448c43fda6fe036ca07898710de015c06d819d2cfa07d411e83fd23b6474c8de86cb2ac50ff6b3e823d03ea09e413a85c1074e472415c825916320ff43398e62930f21bc06d829101ce06eca079415182a015caad83e383d259f46e482751a8e2ce45e581f5049a1fdc689833307c604ac44788930aaa21f441c8db12b6e5ef42af8dbb2ae2370a4afc1a903460622456c7cf0edd170645685c1176522b61da83b3179d225e733881082fb05f40ba81b890df015c75e8a389023029ca0780aa814700cc02480a2900f03946d1470d817e0f6c050815329fe1b8c4ea8adb137e39fa026c501027a3d3c4c388a30016013236cc057222a09e488545e181221784a6946cd827a225c40380748cbf271467545799cf244421c3c27505722ecc1dc8cb48567365c15c8d3a854f0cfc69d427597960ecc6a3426997020ecc1da8b84814701c497788050bea257a03ec8110949015e06d827504d209dc92082a70146015c912820f00f903463e8819d0076038403c89ef13f60e4203ece77017e0a7c35e80911d3e4894a1180cf07b60a0c319803900fa43d402492ef00e22014a76936b25fe3fcc22492fb26060394761407d81c652e498192fb1fe62144456841701a1015e06d80a3054e09dc13a8269248239dc14980bf019e0f6c319805721ea56d403e80e505664bec0258f1709c60e1c0208a3b00be29621c3c63322a60e1c38685788567193c14980bf07b65ee40318a3b070e2744155407d80ae56d487a80bf0f6e039c0e893030c660a4c05f809100fa555c429848704b2018c05593e900821e4c8a9839129b6087c96840d1a7064bfa03ec0cf012202ac9c1804125fe454c224971880af18cc14980bf01220f6c01d805701c2289c34280fd22a64c1c77484f5044601f496840a3854e09dc13a82692482036c14180a328464894107937125ea00e460b90f526fe5ebc97d8ff303de214440688a10fc2152cad840a387b60a4414982b32b6a03449b892f501463a5c27180a9059217848a983870a0e13d44e886350e624c2498385bb1315028e04880a30bc2454c1c382fb0af3274431a97a725a103461488293056656d487a83db2606034476492f481a3034436680910892115405492ff2612178434993e928724d442bc88ed070e16e41c889d10c6a197a366c6330122076cb4080a30bc23f92159c03b047e307a153c27704ea036c141930b044e0acca119225054e02fc14f82b50eaa1b349b5890504291b368238ff321ea4abc97d42a784ee09d4159922501b64c2c134924105063b2497a86cd21ea0a9c15d93bc8d9b09dc13a82692482036c14182b3244a1b6413a82772616189c113826924824c0c3669673182e43d2159cedb04ee09d4134924101b60a449858627044e02441ed819d175a0acc97a804310de03940558163271a5394ae6860309c615b40a98adb147600ac8a991bb01d232a2437c0432d86039a159c2912616089c1ed82b310dd368e0208eec8567039404882b30142368c776ca3b0fda2b6a6d1d153070e52f417d82ef25a24b0418c86fd05b20b6c07d86e2856702ac7908041056521be5d690f5019e0a44985822701224c0c3db80e70d9a0744437844908aa02ac79092ff2612010434994390af258848a9838707224c1c37e84f52b3e3dac968486f87f243d498582832e1a3dfc451889b10de1ff41618665069a1d549688da306cd2eb614982912616189c113809107b6067401d8057144e0384074868501fa454c9838ee925ea02ac0b18a1b175a06248dd906519513ba627a8e9700fa0bec9684edb84ee09d413492411d924bd406d82912616089c1ed80a905921784159d153070e0acca5e4387870e454a2f0c0910bc205e402f86848147028ca69801522a646ec159c2fb05de4b4429892c085630ac41598a829d9f142c7674ed39952002c9e64ecf860e3a5a706cc13056e299a681cdb1057234fa1fec3db0526193c1fe4a5b9c1a4c121fec67704db1d142ed426b93a21dc2097c043014d036e7678a5b1a06) (ReplayFast.packedGroup 6 0x1b477881d10142027c0b989f315b63f545c881d103d201b474a89c9017e082a778c00f07863876ae281bb26e219d4338866b1c3a008cac38ef104865e4c1b38efb9faa31b270ec00f030e06041e08e1d2aa13bc615a81bb001e561c1e686ff17223ba6420875104160964a3549a38f1a0e52481c8bd0dbd06ee0dd800f1dd2268c2b2803b2c3a4e8c481807e9ab357145c849a383765d8c77442a993462782152c12d05520a92510c09f14410e0e348838294eb2dd40838be294e3270c1b349039206179a4f7c0fb1bdd279e4f789bf03710a9609682a513cd25ae3c9968a91df209c05542a382ae06e407d839483770a8c0dd88ee9297252c4b54a39803628e21c1c38304c1252e53a8559129525ae87382b714e124a62ac8d58874b352c65a87131a910a8e0dd8ee90546074400781730dca159473196dd048e4de423586de85473bc477486df03765becac389292e860e941518d6b2d2225aa778c00f2b0e0f0c77481bb001e091c1268ef106420d841e682b50dfd3bc641d86de9ddf0024212420395b6080a776c98107023af20b0ce63104e0582774c1bb192d3b6e3e7837f06613af62ef87dc925324a413b90a49cef1ebc2794e0d920e068c7064e6381ca037c0dc4e0dadd2182c3ee4deb8f9e0dfc1964b439686378a6d1d1cb235e0bcc8844d7181420f720ddd47d03752e068e48b81229506ee0dd967c9ad73c849e24d658bbe0822089d3d50225141e283850b23f5357628384ec9a3b13b428594589a0f32f46838b249a131e3430e474d9bd61d3430e4b9f8b422e7a680c61304c910be2178d651ad2153c598442f885e15542a58d7099ff3ad454d4c45963651446ac41bba8fa06ea620c1c914a1307e5188a4485ab0b541ca8aad8f221872555caab09262ab25efc141027e427a5e7c0fd288d0d1e62083471a012eb61c0817307912d7e6b58b5f067e3472558c9cb0845111e558844694931e2c0ac858292d729244b54b85850604b435e86b916b306642334387850604b43b3815d14610ace34784f283774dfc15981bb070e2d64ae6877496b308ec9b9809b2bc92b26518876c856706ec1c382b3050604b400792f3295607e40fa96350fa2026c4ec8a450dfa1c8c7c742b3837603841c38079017e0a0c09683db001e02444c086850e7603f45648173030e06e41598e4701f63e9c6ae827722ce2d6445082fb17030bbc95f4b59a48a0a0c096823b26e622843eb809b13b2042c38487251a052b2604888f6870f0ad49b981f5037607e4b1a81e901c60e1a47bc07b01550e1e0078397070e491453593571591225e02195aa8e8b2e7466a8cd1219e331a1f1ccd305732bfc2ac8ce88377091c3a282b5050604b404d89d90d7e0a4c3e881f7017e003c0dd80e513120f141e68b6b0142027c4fd41bb817e23dc0738c15282a503c5ac81bb05720f8a3a2c745001e52ac4c0824d048e07dc0fa83db06ce2754141812d1cce010c015800f295602fc1ed889701ca28ec05580fd030e1494a7249d58ece13ca44bc043112d1d1600794ab048e07d412689d506ce2604141812d07b613cca4d8767030e18ec1e182590e89275612381f5049a003ca55898107b627541b34ac99a260b1c6a34aa3a1ee1ab49894a97a936407a52ccd450572372251cc021027107be0f7911c94572a8c53e4a2787020f0a4eac4f30e8e27160b382b92b65059e0b38d4491435a8c668486f97be2b24598486d99fe0ce458c48519cfe06e2383ca130f711b6606f80e509e602ac3a989bf0dc51b2e0d281b501cd17fe07381b52e55178604a80cc85bf0b7c3b0875d261915963ef86de822b422c08a43fd937e390a1c3d1ed0572398c58c42dfa5a61d6496742b1812251da13cca452ba1036e36f809b056a273c3918a448107024c22180ab0c16501402bc1e900da06e44e187dc801f036c041942307fa21bc0078ec90122015c141937f0562028c9dc82472f5e0b7c13c917b239a42b48e78ff310a22284b0c938323a10b7e00783fd01b6020ca11937f014621bc04893b9048e5ebc35a95d105623b2402b82832306479485c8033009247a40f78ff310a220344128071056e15446a442c38aca1312041c0570586036c437800f05260e1c041864f23b63b248e680a30ce202a416f845123a21a4ca1c93510bd234221c3c08301b621bc14986de85bf2a4415b8d3a858709e402b80db10de0a4400783db0bc21b64041947d014608f436591c881470ac47064083a6fe003e1fe80db017e003c14f809b271a4d8c15a87d128ce038c0678057050659f4106824704861dac3da977f215a476c8bd91d1239a1144051400f81b60f6c1fe80bf10de0e1c40386d9095e4e0cbdc80e3019e015c00790ad23b6473c8e8802f009617fc8ec9371239a114409e8082801f036c1ed83fd017e21bc1c388070db212bc9c197b90d860a4c07280e3019e024402b8283033a09e485c91e9005e012c383864f26e20b0c00780a10b820e9c37f82590f1228ac3da86351809003e8f283db0156058c1ee801d00be07f456d86e302ea0b7c8fc8d5d2372141c175800e87bb082450d89c303710b0e106823d00e2472440483dd10da0b0a383d1fd046648fc30f938d25ed0e1e1fe80e501c6036c05f80cf10de015c1ed838726e259f410681f7047a1a1436c8707237a42b48ed91cd027600bc3158075188a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c4ed46d9a33249bc86a926324da43b431686d895e3009425784b115e20cf4537ca73001e2e5c5c8836d026e4e94537837d1cc52bc601296e501be039425883fd29ce15b4a338c6d0c9e5eb48f58af096372c6c9474423801e5cc21fec09103c2037c07284af2f720ff413180110c16108a539c00f1ec23eb41388ef69287250c293433d867a201e1b583f087fb02449c883fd1ac50ea64038d4b07523492403c3b5073634e2041d3cf0a5a2e42012c0250cea020a012c02501050c8e89383072505020e19182470106003c5cb80910ea75c6c36f46f7a33649fc86b92750c4e1b66018923e804b1bdc11e94670106003c5cb96fb0dc21bdc11e94670106003c5cb809d2682539c34886132df600949c880912c2619ac19180cf041a03949b88ec30ad2201c78a819d0ea61b6400a80a10b821ee43da82db13f2069c0af85c70a1e14fa403d20b2502435c9399277009229ca37bc3230486020c0078b9701225c6c37083230486020c0078b9701225c6c01284af2f6a31b4191824d26e2090c257800f041a033c0418b97270607a403680df100e3424048971b0cd619c40ce977f14261ee427987b50dee1cdc3a985c32b0e3ba41d34d09a336497c940927721ae49cc893862d02761144b404323864619d4bb1432381c60c8c3724c99801e3d841378ef68af3003c8d1826f24650c8e11f946701ba038403d8083033a003c5cb961301224e44ae285788107020c33a97630dca5dd4a3e824d048e03941b08322987b1d1c09c4ab19462119a269d775064707a4036835d2c0e3af2041c0830dca134c0418247095e5ed407284b1064651ac5c886df1d2a20ecb03846a908325ec6c7408389a6020c19186cb982a1edc3658c3f187a4b1c128800f2f261b8455886af175e4fd461c8d8d08c248c494e82712341020e04184b110822e4260bd65517992d6e5ce859f199d2c6e007922e9083039406f884106ce0f341e281370dc5210636d823d06ce0f6409b87512412398c37f8b5a8107134c0418c150f6e090c0f4806d187e134c121866b064651ac1058083182a07a4036970b258e356433586710ea24e9442083cd274a027c050802b05a60f12420c3452f262ac48bf408389a6090cb85866b0ce20c8ca3584af0962037c07286db1722020c787809f02e6028402b408383d201b427988410ea21a541ae80110105134ebb18241064651ac0e180e32b8a0fc41288b912af25e4c26943f1801e0fc2269c4d31c8a0cfc1ac8d14955b1894310928e933318c4654432386461ad4a338999047a1b7a4ccc32328ce2ab4126832328ce02fc4cc8671155a08340078af724de466431693c721aa033c257938d2f724e0c93092632a9e4992556c23f2ec529d66698afd0ab233721c0cde30ebe353a194c34507890c8e9c883812df6584c19483830dc2398c279832306cd279e5c8875106cd0ca6194976304990d1eb2783472d7a2c6a1a3c3472c91241e0708aac86530784b0996fb01224e44012832900f6038406e857993ce2e42194c66b0ce2090c48381e12df64e441c086e11a12039473183291dd9028e09f81412135026e2bc8e7905fa45a2007c00f0136028a007c00f01364dfa4a5c37b05b2184c2b641bb94ea33da007c94b0376003c11f93ad0136305a13bd4a90789003e04d827701523264007499f966a1fbc71b42778376252c13b823d284619ac9c4899f0cea0ade636836684ef06ec33a894b001e026c15a8e671e9609dc04d8b19056e294a78ac75117213c3e338866b0f9e284c68483c89297026c007967b037619d44a54c99a3c2525a408c8110485252e04d894a991f270c1b149858e024fc21eecaef191e32620f7c6690cde008c78a409b9e1e02fc1ed81ef130a06ec0078f1b03a2027c0b980a107ba0a7ca33809a87bb193c56d83dc9e373c3c0f781bb001e3c6cb3e409b81365c4278dc3db28d6519c35a89810122193cac38209278e13cc3e983292dca54a47314f159bda176c1e44f0f83de5b72728d4e70c063922681d57f0f6d2feeb478d9497bf06046b54aad81ba151c39d4a598c5e18ccb89920093e718d43d6882e872b0e543c68aac938b2804a7348c181261222450cbfb144655547a148118c9e1f7212dc0410fd9045e09d811683df27cc15281bb001e07bc11f807b01c2038c06e8f0f07b6543ca3180ab13ce061c2f889c483df06ec52c93711e1e02fc1ed828313e60834007825b03aa5054a4d95c7030e3c84ac38fd5248a204411e876b06c24bcca9594631ad60f344508e6306f616f45fd8a231e8604e4681813d0a5a13fc0f74811801e06ec0c395870cda0f6c121827703ea01043f688c12e6e394212dc1bb1e1e02fc1ed89f304b612cca349423100e08f45ef425b83762964339866d1e1e02fc4f982a5281e3054ac3924504b608f43b48e3f0a86271212dd40f04ee0104090881104b60fba52ccf0f017e0f6c4f981bb056a4dcca55823d03ee29640ea868517bf491413bc9e504ee2f7cad34f0f93e6325a784d4e704a13c1e14982429e0b4dcc780c7d70ee13bc676b80fc8f231e343c88a2894d715ac2ed4a5993e629ac52c855924893876326956a9a130f5c27985691a1127ce0dd8675056a27cc07186e093e757140dd86750cd6003c70e8ef117220f0c0e8817313e63b5c18591469de357140dd866b0cea003cb85824303d2) (ReplayFast.packedGroup 6 0x346e6c28d550b4635a268ac32d2dfa270a684cb19020e2eca683c4f11aba4c62568cad124cd340e875822523852bc6578845508b24b6a656c22725c90d5e1ab8c4da22e2fe25f6d20917212e2e9cb8b9096cf15447144a11adfa28425b0c3531ad92c6e1a6834b16c12c4e1a58b3a961b4dc41264af1a5ce4b5c22d92e295a349bc22b92609563341c5588b03066a2c4a558c33f0696329a53bcca3066a0d2c5864a6f867e346a527c45125b9288e97592d908ae4b8a4f6c0ff0371276e2249720877b1faca6c43ab875632b21ccc399077926e64df8540934f16646ad46af945e1b7c3578ab09327516468e946509d926462f189369287250c295498f81fa262a2b2c59d0b2e35ba0f7c1ef165909e633a8ff70aca53dc5178279068a28c24bacfd52972533a481c35917151d363a684f291bf0de42ee42c1820a0b02461c87b233242ac10c917890f721ec4d38225044642fa45ec37f05b122760088adb12b2562c3dd48699872040242cc09f014200aa42ac0a1143521461e68b6707890aa6b7482a8909b04d451047a9879a497a3a9c1c107cd1d063f196028e2b1f443dc46f79f560f92371c7f107c11b6679683cc843b01b436c821d0422396236cc06d1ce6084c78146cb94ee1b2a2efc06d0bbd1b2e84889ce8d130f646ef85cda09a4822263c3d9138600ac0dc80ff066102e605c899289631ea43b644af931e2142252c5930b1a3652224c4c721d90d6e1e493d70b990d5e18a835706920d44594435799a60d6c1ab8af886d74984932926b249e49a44dc919884370dac10d4435a79a4672219c3d70371009649f90d8802f005c01286e487fb067451887b4867b190c4268f768657151c07e852684c33eec6f34237801e531c8bb41c38c4e00c40e142178442085a0e1c22d247d009600b93c7004a070c35996fb255e1b2a012c025001e46ac7e58237012627b40e14237804a005c9e3800f0d86033c0e196fb233e46848c282510107113411b407d805e4062012c0250126070c35989ec804b4dc404193412972005c9e380252d0a01f400780cf187209820e1c0170dc1020e03e81c301060cac00b86ca86573f2c00b800f189a585c91c9297251e485c37083fd099e4a72041c01701064f1c3378025012239220e1c07d002e003c952407d802e020c9e38025019e01f49c58fd50036011c008970f0cd2107ca5c968504e219bc00786e11ca2432c0e186af2ece480c3a08213081a293c916407d84e201f400b86e1278e5bec365407d9f96005c00786c3019e00ec62686e1278e5bec5d792030386094403e84cf2461098694790e3242e18cc1099676846f118425284332ca1070e0078251172e116422692352462061ca4f407d882e118403e4083a6e2003c04191ab04c208d4195845704c251ac012833d2982011c602861f03d2020c32d800f0d86033c21a833303862274b9d8919046e226c42a88591186218c44884a928be4f8c62f41c3a8d6070c00790a6886b0cac22b833d04c251ac01294c100360044b428fcb180a187c0e1808315a25b9400b86c3019e10d448c889b118612a42f18e8518b910d685890cd27ea42cc2308d3d184a0d5c6d343fd88920226344808908c210d420b433d804a098400b8e8507fa305446f833c8107020c130946b004a193c00b905a810712bc0418261004a033c6ee800f046a485c319971d0092084c6188f1709c61c54b0192b8895f0984211801704c20094539800f172e03842088d030bcd0ff600b8e85004a00ec56883fd2c9a270c46f43fd84c2009419e408384c251ac01280170106193c82d40838d860984a35832b01060ff40678271001e480c11a845f8092084cb9d43fd84c2108a041c271001e033c0e19203046a00e422b941b1132226c3fd88c3095212942f1845f2972020c5d7432b84c2005c1284261804a5b94a738017278d08d60078b1a83df153c6c841eb8d22098203ac69109e5005e01284af096208d403a801703d651ac36f86af0d62037c07280e307b2003c5cb832b001e2e5c23396531d2a384485b80b917da28c41e241eb802e0244a3e8902802f08d403a874907b2009400786db03d62e5c0f7809f014205cc73189c3002e26420f5c075046a1b6c3e981e10dc501d611a8755096212bc012800f0d86033c07180e503d61594a3e86df0d625becb638423246e2e5c85b832b175e30b43328905121a1fec40695ff0a9e01d20f5c3fd004a4dc42578235001e2e5c539946b0db6122c36c876b0ed207bc0c08173030e5ce47318e710a5633244f78c751a1e36746c78c27144607ac22788688db30ff4012834307e10ff636d8025046a0784b0983fd0db21774371c69112ea15b236cc00f0686134e92f919904f649ba1fec6db2c264dc401280e30eaa003c4c0894b0b9217741a1924f233249c486a92610dd60bc427f973e86570cacbb643659faa0caeb03830a86532fe46098335180d09a66ca94a31a7508d60718269084651ac57880e5096212bc0128a6f001e2e5c1b284d307e208d44ed426995e2038c012800f0d86033c1fe8d0906da53dc1fe809103c2159406f80e5004a003c36180cf0db2131c19486f706561d4c13480a113861b8a3a9d4f70dfe51f445e432b8122078401293910ada3a7c0ff81fd068a35c4134432981221594a7b832906f61d4c1954329865215b2684c3650db2)) (q (ReplayFast.packedGroup 6 0x4f440c18011014609ac1438ae315be2b9c56b86cf15b109aebd6882b0e9209aa5c0cb0715a92b960078b811c422b940488e2106ae14ec583844915a93886087867f1b57005cb3d4ae5889237742118ae507e1367e227929c9aaf1a7c6da4939986624e461545398a722f3a683c18301510cbebda832e981b03ec16d4ae58ec205045724c07816654525c0c35709a50f560f083d496cf005c25a4b518c9a3bba461cf010c6a5c421eac3d50439032624380c9298121ee8d190dd0452499a143c287118621ec8514b4d8e02187232ac63728b90cbeabc841f1c86195419742a18d7e0a825a4c01701510a8606582a08b9f149c29585350b9d2c8674b90a6962b341c930406f806601ba18ac31516912abe34686910b9127beb328d5693bf227c3ac8e5693b72d9c71d48fba3d6150a390c6a102011c6e39085f70e351b4e007979e8d37071cb68468f83ca01322b4c303259910e6007926687eb1a84937435187ea1b4a19bcadb29810c5634f8b4c843b1d942ed87e31b3d043e0879721021e553408781e5001e0d5c8cc410f852e043c70887470ee2043c56a8c2d0aaa309c00783150a3a2c1a087c10f1c423c7a087c449001e043c00b821c862b0d444ed8351062a18d433e864d0cfe5c84aa6833718da1a3a1a8c35108724e74708443988920d460078297062a1d9408780170cd25bc419b8e1117f22b546168555184e0664a588569211e30349d2955f180d0cde00b800f043b46640f28afb28f629e2087c7650c6a5c440db867b0c9e19341a8821d066e1c0447d8439166e2ce434f8b3d0e561e1c59896b1021d10e632691c113ca10e434d89df20ea471221cc64d0eca18d470e84390262145c7e787390af65f1a4efc5550a9e36ec6d5869f0e5641ca47dc8fb04e209ec10992051302486a47dcb21130223ea1a8c6350cf6193432797111c222fe456a8c2d185e3874abc84390aaa27bc613872b0a2e30cc34f8b80866f18d433d864f21910c565a883152e423884aa6431596a22abc5c897212a9a277c18a833706a22c5463693a5272e55e4bda8add28d12d465a88f1f9e3a3c7a710c00f03ca4662646c2e7232d2d4632287b3001e2abc1e681811e352ca605f96e8964342ac874827b21dd2b0607d82dc955f0a5c269c00f09a5277e5c897212a9a277c347c31506a21a3a340c38f0722095c64644c1a67a130427e8680878f57041e344939b5e36c469f84931b390146297805082b7056c2634a6986064cea52dca5b23a5124e249875e935b1a8413f497b821a042c56045f386360df40dc415b8042056c0dc448d935a2d42208c50109ce454210dcfa7090902de590854d16510206042808107b6005c534808107b202dc1a18f84816f576c040c08501c652642088059091a585c10d8055010a038c00b803b1c4201dcae684671c2207bc04080b7244d123604280e3293217ca05bc0b7268a1234b7a45f38822016402a821b00ee021400780e301c2179cac38175155e25ec0f7421b810a0384208805901c600ec71085f3002e19fc636821b2e410b560ce818110fd08de11b921682af055c16a4f2d815628e44774f2582f605cc0dc4e379e3638dc6694a7f8c0252024f6ca7f220903ee07d89ec9a0f3a5c8cc49938a8e048a276c99309da1424683415b8662056c847443f856610fa78fcccf15f6153c6654433993e1bf407fc0ff01f610cc16c4f1b99c64664892830724e11a3e19b8b148d170c0434543c79c8e0f1a345c2ef24a119e6345868f0bba19e278acb311992041c5e14f0fa3324494177924e9e075c243f142b38d160aca5acc68b0d762d62692cd252ea9135e26b92ca9def51d45984ea3ae72363a748c7490ed934962ba945499c73a8c88282fd226d29fe18291ac945729fc6718a2a846308c411191f0989b3a448964297989a445c6928cb482bb0574afa82969ddb3bd49274ee98f5a5dc26b2c7d31ac93b0e395877486470c8c8cd41ef83de3652742c7290bb532b665691c29c4744b418392a69c171a4434689d485830b04711448d891a382a73cc7c529e139ce237964b26a539c67ae93ce9cb351a4a1c937a9ca3182c301867a9c934e0ca55426789e64dcc1334e45a25a14249534e41ad8a36526f2c5a11585250e4a185dc96a7378c552849f1bc927065a989c10a064aca71bd76524da1d649384aa9907e121a553c9d9053d23d647a919694ab29545548551154d38a629585270b621382706c7eb1d35379e89991a905de496212ec1e104b9377e0078e70975f003c5d74a3b81be28ea03ec4f700f90f4e24783d296f716445bd4d71838e35c26eec00f246d2e5e007936893df06c44f74b718522383247ac03711e92c7e2878b709497003c5254273801e09ca30cc00f0c31289679f8a24939b003c5cb45738c2615ca3abc00f0ead22f662e89cc84ff003c13f427d801e09f2382c7051179030e0618b1e98bb5b3cb7845df83d2177a1bacd2b18b90aee15d83749b4313dc6d04d718d563902264c3b5099112861e084a09ac7005cb2b4d5d8c8641b2578c0cd037112566f18dd5092a2a92511caf1144502268cf91a122ee468c04491849ab3149c29585b909c134e6948919d060e44a204dc09b2b9d051e0a39568869f34e45928cbd069e306a1a4c349069e2caa69ccd3906960d245704d3996060d545ff4d2586aa2bea68ec45b2541) (q (ReplayFast.packedGroup 6 0x269e9078f168acb346c2b289a71a9d354e6a9859d1afd269e4d38d1a9883073462043bd876a0ef26f7c2c91ebd1a2e893868b233516162c28dee9da74674769912896432c8486c4de991ea46748948de924a523d674b88f523593d9e69490c09c130eb469648f59d2e23d48824d03801e0b02678ccf10a9e33e2526ca4d157932b69448501225921ee2e985d70bb23822111c87b0446340a118cf67046232b27b3d2a3234608ac9334f618ed6520a7afc04102453d768d19279060244b26bfcd530b1235fa5b6cb6d17fd3d562ce85a917493aee65b957719b9324e7aa8cd28bc317846748cf90b4633722f0c5e119ae166466f45e18b2e1674676429185221782644c6271951318e406800b00e530fe61f8eb087d706ac1f542e18c160b825b8c4eb206d2aaeb138c92954f31745534157804e055a369c7eb0da5135e09884d6945f06a45b846118c2228ba14ac68d052928d60f18eba936b5bc400b89b4943b5bc400b8a1c94135bc400b8a08932b5bc400b899486cb19341b2416181ca0582386c09f0e19007e00f95f680330f6400c405783be015a068c0dd01a11e4e3c98a348e6318d439843eb833e0faa170c1e105c1136e00794a6892f136c555849f092d2bb66318aed1911046e08d81190055128e77784a31cb1086e10d82a08af315e493c4b738fea186214ac2952dd10ca619483e28ad316245b942f98ad24ba417c82fd23a5318663093288ad34ba42b491c298c31d743b09330860b4e944dd42f785ee0c1216fc2df19a630c66188c6085ef3d7489b82f725053d7617c82ff224d3d565cd835915750c1692f9271060a449279ec0fb05ad214e8a790f1027a3cf23efc1b50fbe214a79ec6071e792e8e5d193749e7b474c87893051e7a48825d1c5890b3e2e8a7a5c85309061aec212446588ca4a7a722ce4525413d26062883f10a5328665092549e8b44b495391a3060e44b495390dd2346484c318813d01e13d06017969a9e7f4aa489884f725653cf631880f09e6f2e2c1b34f3384820202750d49b1721263600a956092df25bc4c691e70c46478a2c2c3d705ad05660ac858490cf219ca4489b89c4f031423d848299275bc4750847a98cf13fc16548bd84760202290c05900fd1086210963289c3148478f84e0884351a445e40c798ce031c0658420917b22f4bda86011c4d2e1ea0890d895e746b490c821321c92b960bc8ae487bb0f746498b8715e53cc610c820f21693cb606f958e9e3f447c2954a33873a28ca77bc559179937163558c56893b37149a3849d09322a6a6acc8bd2d090cae1958d58896f508c9b984b69ddf51a47d3937a9caf07840fc829304d9391e12383612c653906b7a8e4109325c8a5adc3191db90bae175868b232d28ce6628cd1196a333c5ad8a32995f4f1407ad1b501e603d4731439d995e32d41ce8b9c9c772b349cb9632978f16242cf8bc69c430c841b34af195b60c7c57848bda8d25ed445e977d053137b60fa82469763091c1b087dc9733091c1b643b7a1f2468c951822d21b90e2618d831d071206b40dc43ab9a8e37441db8bca87330eac5cc8bb107310eae5d883ab1731148e9aa93d50a452f5e3898dca818b03145eb4dc5a696365a6c1c7590e3531ae63584b69ae31aac4444d6d802658226adccbd194e315c5818d7119ed0e260dc83891581347e4e1833092df26343188627263d0e3e4b7838e9a0b4e6c72349739662309c0358a948e074e5c49b438d9ffa45cc1c6438f92e64c6c2739332871b0e3c1c687032cdd269e2cb89a694b70b64b8489b68e9b1f3c3eb87db0e9903fe07f82da8c0f181c52d4a6988ce37bc246460794d247d41829110896b12d437245858f1616121a0c60706820d3419a8d1e994734fc54a8db5180e3672303c3411a0a0cec6b644b58c0e12d21a0ccd319720d046524c3198620bfc173913a9863455417292c28e3f1a8c38f4c29a9ce27325c6c9c70f692e0600481b906160314015485b81ee216a383c0172de21c1a5bbca130f6529de4e786e090db328c53b886c96db306c1d88c4a8def1fac37b42a7854e3432589c0172de237b442d4ae385664fa2441c883171a2c4c66948c1811a23024ffd0dd23464a8c4ff928880eb584c03a856c949f2b8c5b68a4f16492db61a9834b1b052c1e3c483c28ca739fc3294ae399a632f41ac8b02949f0d345bb455395c6154c22d8a4e95cb04640b8800900552b8e96d92eb089e4b7a56fc5591b892b66121810e95af2db45bc854d16fd23ee54f8f9318fd230e1dd83ad1ab51b3e393872f0c39173e29385370b9d154e96c845325a908be6188ad50aa230a2111c223045e42d2257ce9511f506160c28ef686b718dc77c432999a6154c2ab8b0284d70a5c86a410f95ca043c5b28343001e112419483f10afe2e02087d37115ae2b94087835b0ee21d243a386452bd209ac0db88c30d9e003cb3d81d501be526c0c395871e5a35942578041050e0b040518ace86b72b5c572876504d6230c0878ae52cf6526c0c387b12c7a0d6a135cae509a62b6456b86350cf6193c56b8e5115ca230c4e6809104c6508c9b9826a95af043c6d58ae50d9e1b6c2698ad715b31dc43a4834295af19a433789cd2c260f52367c10f001e526414b90d515a25eaa194c4490652134a051c0a3160d09ae08784d30cb62b9400780a9139a52a4a4b85b52c26) (ReplayFast.packedGroup 6 0xe521cec1d5018212b4073435dae723efa16dccdd19ee32f45d28b7319e50ade00b8b3909322cda09cc13905b60adc05081d1041a005c12387b7182a503c07381df12ee2784074839d06ba27321ced4bf02c6061c1e08b5b001e0b0468b92a71c8a44b44cc91a287273cf407f81530f1a0e2c1c94391942e4db215bc2db03a204e412380e7056e252c15b813905b60744073940f0f6e02847e242b782721edc16d81d1182a25dca078247002e08341998397030e0e441b08e4709464e3415b8d03151e13b4294800f1f7d0e4616d8187048e04e40e8940f182a0d9c1e2934f064217c400786511a3625ac55c8dde86bb27d43da42db82720e441ce836105b6561c303835c929728bc4e6435d848e0d7412381f91f55181e7909587182a1edc1238017019e010c05588ef01220754a1d82d7091a3eec4a5963310763bf4303494b80865be49f5439d85b60e4409c839c8c0f345c303439d802e091c3db934f06ce5124246839d14d10b6e1c88a3307861e241b082470bbe2a244a5898908ce0b6ca558e86951328cc1c883c302721edcbd2824706c23f745448259008618ec72b4a89ab162a22551c0912a712a2605580912f4928ce12381390f6e0e441b3831906420f0c36c878901225c6c2794391879a0e4409c8247151e170400b8a8919b6149c4a08db087230f3409c85c1091a0ccc00b87b714d20d9ca4c97710722005c5194a89808602ac04889cc94d30c34246820d1bda1d6c92890d7224e4a0c7a0919a944f351450cc3b3179125be69f87a587662f0a056c0ad296d19461c187a509e502b632880ac8a0f351c5e58dc30b2a37421c2c6a11b110ade00b80cf14ae3ed415b8fb908aa076c1c28507222921560e481cf15f11d3e2e080170e9e295c8dd474f973e215220fc367143225bc3a7841e94330d9c4b780991c860cc242ac0171fb65c5442a4099863602624b7d209026e026604c81b891eb005c65a8cc515f6334466381c707a5215600b8d5b0ebe2be462881c92655095612a896a8fbb15646fb46ad943237f434f8df8862b005cac680170629194e0898e7e8b9f3dec59097331d2e1ab49424581981a08d2251c6010c765a1c3ee4385a3fa47a485c804b19750ade98e8aa323c904e607280df048e077c10680cf056e12b4bda838506c204e405093d9080e25bc25181f710b203f407d894111423322251c0a1080e25bc0b184ad01ca037c00b80cf0b0a128c64b848d2e722c8447a8ed28947061ca4d4139895a5ed4ac38f21094604e4bb88a690f6a3f0a09cc3cd08ce04e4a5544a3ab0e0d76bb8835c870b039412381df06ce4de40fd8e63104e2154123820d002e02ac021800f1a365ce46628cd10d423e1215bc0e501be091c0ef8017056e16041b0977108ce1ed41c280631c8e031c7338a210b8202ac0218e2d0b9e295c8dd8cc8870b119c07280df048e005c2598f2d0ca651a41c284a28ca702744e64581856e091c9a7848d2a990e166a08f3d02262b6c32942b7848e0adc566979701ca0adc123959b159a018c06f81df14420f341e18367269e0c349bc8321001e398c73b8d1b2052057c54442b781ca037c12381df056e0d84bb88467070a07dca558139079a46545d68d6310b23bbc07e858082735dc43b687b30e8e061c5138f210272398a1c2c36101ca037c1238385079a21440b98ebc913b1f444c094aa870b03947ee809f113a005c105883b06ba182c1c28f2c9d7b4de475e82469fbb0f0cac383cd0f120d727edccbf2aee33da7ecc0172ccd0cae295817d137e0caa7e6c00f18722fea77bcabf1dee2f2234eccd519a21a746624f319e6243127e1c017019e295c2e08fc323b522deb74945b116d336e66d95749f97295c9404425939610927dfcdb11a7e34047df8d8e97d72fac3af8d3e9f57067431d8b8c8c0f181c7d54fc7a2924b5c27a92e0902320441264fc5833a27344f082b105a64e426f0d27b24fa49cc6f092769f8743d498586ad25f50e2ea7382b10c2603fa0d6c1ad071601d27dfce171b39296652c932091a7234c9ca42bf9a7e36bc6d98db1057e36727ddc5c1091a3eea7dec1df00c600aa5d5c5a117553eeea30839c9f7343f48fc93270d5a4cd27dad32521f647cc356932e9f57474c98090f10d5a4be2545ca8b2e213d8e35494cc9a03363c3508db0870b1e1c222409981320e146808ac08b0b03ec2c247d5830e3c9442887d50f653d5641584f29d172f2c5e48499177d35061c28f3c97470eb41dc8bb2973f2e7c7aa8ba2973f337c5cf8cdc981b55545d7406f80de00cc7b149c5848e508c4e24585981a5c242c24c419a823a2a5f5cc411b9112962528c22975356bc93792ed044e4722252cbeb170630bc7d58c2c84d309a45df84a51b25250e3b589428e33188c38c4ba39752167c67c4a8997462a227d6cbc91a8a18646e04fab8d56292a49ccc25185e2e0c49c8c229f47249441696449f13340c4dd4c41979231ec6a286ab20852a265d28cf30b2633720adc3d902b51f1e3e38c40927f1f1c49f81c515113e169478e9723553e0e5fb94a317fd24fe3e38c411649083e22a928e804b009449f90af041e430a7bfc45b08a245924e9c9d3233a189c94644d1804213444dc4f7ba3523a5c94641139d2a044a34bd2a30d2e4a4a64ccc991f0d0ba617491229bd307d4a114d7f858237a268dd34f0581)))) (q (q (ReplayFast.packedGroup 6 0x1a341ed85da8e9f22b43d94745833a213239cd1b3052a13ca224c20d0102112229cc53903711be60df88368d2f25bc7df46518eea38da1c4ceb100fd03fe1c480fe8af3093408745778fc62d32276cf3127ed01b60f4806d03be3a12259c23124ce313434b44a38fa630f223fc577131d107e9ec839396ce12ca08ac6eb01d604521c5c6a9091e38921a3c081021d0c4604080e685c3060c65742a581be0fac7314131a43a13ca00fc08100f604c4339936d003d026e67b834b16e900f66aa8b470696337200fc0e3010204c4ad68241054a00f400f83710621007e040823f2b5a04c4152809b0eca3b5c00f94b90ce619b403c807b05c208741a3872314620acc55789cd0f622924b588184868f3b5c06e8081002e1ce4781950f079a0344a7042e1810204c4152809b1dae19b40cc82e12c7a273201ec0e101ba3b5c01e409b854a007c04095ad0482026a17cc0171c81026e00b8e4105f2026c47b808081370e5cacc809b11e90be600b82f901223904007857885f306740408f210e750a9607080dd003e0204ad6823f00f201ec1208017013e39041528347033a0be439d815100320e2c1ed875b1f310e2e07d8393071609421a3c0171c82027c29d818702e609cc06e809f01c2020439d8ef109da14a451f800f10810a960988765003e56b4040823f0482005c06e809f010201ec5088e4101c210cc15283970a76310447a42a5813e02040ce8151072651dc128401f810204c4339823f00f6508c06080e1068e1d9400f8021004e3bc44dc847f1552121c39186f90dfa5bec7c789cc803f04c41a380e1010219cc33695ad00f201ec152873b08f6389c42c808f2fb627a4048843b0fbe3d2400f87d11406003c411942d03321bf47c5839909463782152c19d277e04c40408371033a0904152818713e221b451142a5810204c41b881e32b5a0904152431183c60a9600b841f06220a94787441f833a0e5c09689a9135626c44da8983055a28b21a3c081048204c47808efd23161dc2098d617002e56b4040823f00f2090410680e302620a0ca1180bf26e638fc720800f19064a4c95291a32426499c94492a71fe600e417e936b141d04c607180171402585c51b95ad010208fc03c807b0482003c7848e410182107c1f889cd14e60384ac581b9172204c41a3847b17e50d1eabc83468c0f1b6c2e487408bff021408745818c9a3da2204c04b29410e162d884cd148217bc3e796be864313cc18e89b685030164ab34267a26608b484d41ad93de1a8c1c2415786423d5209cc13902ae1edc60a804117be35ac0e8940f0f02027c13380e682af04e40d681570ce608f41b0820d0b0206742048a59002e033c02080df01ca32bc04f818302e2398c2a38c6b137e3d7ca118b5109c60e2c1404581827210d60c08cae82af04e42c08157086a16160c187ba886b055c2c081d1086a04e400b8171182a25dca888e41001e5dfc93c45819ad604e22b9c071287e3dba21ac43503a204e402080df07d6027c0c08547033a00ac56d8246886b32bc09c4393817e4dcc4a8946286bb215458181c719790aa60ea971e84b716f43dd41ad82ae067409c81ad1ad6096c04f81830be2305461f811b203d099e51a88b7139906b60ab819d0272010406f80e5195e0fac0dc809f14e1055e5ef813982720aa43b4836102ae08f4199819d0ce619b45c6801704ce06b43db8c1506ba07444bb8e412efe214a1aec0170b820d7452b91bb0eb64a021aec0bf284610d20d6c01701be0394259942306ba0e4c4e682b12df606b21aec0170966508c245800f0e9d099e9b8819d0ce619b45c68017073a099c9ec800f2efe0d72133d49901be07542f7839d26e20674339866d171a083400b85c12b0e3f5421a8585091a099c3ad835c886b005ca3192f304b2003c3c992812bba141a20fc0c128462a8a154c139002e055c11e841f06ce0aa43db8c15187e15cc77d441f8272005c500937102ae08f410680cf03aa0e7452c8367139a539c05f841f0132003c2469739086915ce4e289cc8553039406f8139002e28040ab823d06ce0aa44e694e701324dcc3e88d512d510aa62b689cc850316042114267873a296400b80cf09c616c4450874482af04e41cb823d041a0ccc00b860702ae099c336867306c21da414087b7182a0aa40e883c1281e25dc52d8e411bb223d2154c1390666083411e860702ae099c33686730ed20a0460a87b706c24dc400b80230bb61a9c00797391e8a390474580c128462a8c41f86d927aa15cc2a08b431b5e292c6d84281a6e20e5c32d80df01ca0aa41e081870a561ecc535856b0f0e263c14042a9802e12cca11848b019e008c2ed800f08ea15ac41f9739275e10d42c382c10ae62faa133c13904ce005c500860726e2407c29585272c423f32133c367002e04e451b860701be099c050809f13861f52133c23d01ca037c1b383c30be62fb20abc139047a005c1e283cd0142027c0ab8361146e28044e188511db602fc1544157879a074409c9371047a4654295860706ce19b4339876902ae30542ff80770309055e1e6809f01424dc48ca852b078a054c00b84b31cc6508c133815703c626fc0c2415782ae0e544b589a309be25044fb4267adf6099a303d371072e0ccc00b839d0c0e003c1ae4607ad6a465429544359642483c4d3843489470f2401180ab0122) (ReplayFast.packedGroup 6 0x496406793cd2e76379c178928d0302048428f92b681073b5c46487fb006200b459486130c06182c34180bf013a078400780bd01ba030406f81a30352033c1168071279a202440789111146243c041804313c203a4044929d1d6e4a5c213852d022e085490b81b5145e269c5208acd272d045e30187550eb24ae4b0d8acd2a664ac495584e30585022611680311652184c3018683017e027400780bd01ba02ec067827b0d8e085c33280890d4a116422680ab2536061c93b40899dae1d5400787970e261ccc4d38fb72431020e61c8e1f251e1b1c35286650f2e1c4c3aa8733252100b600780dd018202fc06f81a3019e0944211802d0112377408b81b52d0a182c5d7804b010600c411681c300e21b1c40287fb1d6e4fd494e4083805a02fc08b9685175e037c0d181b50c1609440448ddd001e030405d80cf2356461436380830886468208bc0dd0846037c12880891bba00b44e6800f002e033c85b823703b2190c024811723564614b9d86c70c423c443438235132e265410b8905008620f44f0802f220a4f0407c91970dea469208bc0490c86033c018862700e25c74402880f26d6243c7bb8663061a1d5419d880681133b5c01680dd0846037c128800f018202fc05d81a30352005c0678337046e01244ba8baf022e0224018821300e220143fd8417246209c494e4089a35646842268088846f003c11b41179dae110c33c810e805b037421180df04a2273400780c10176033c106853b005a2d1c11a86cd1872115c22a8441235644d46ef86330aea4aac27a81171e2e0fc4024823d242d1b36106800f168601243668b4522092d1e9b8802d9dae273410680dd0182037c0678247134e00b40c38ddf2f6a108c1288baf0096573400789d3046a1154977402d9dae273406e84231bba083400780bf035e068c0d480cf11de0efc0168043175e42ec4e9823500963c5c2a48572877f093412383bf0db12d16106800f0c665a040a083f1047a5d6a5a1d73b25de0a5631991aa82633b5c14a81309643097c03a82931d3d0abe15780b11c992c6e35a932c95e3288c25e4a5d8c6229561838a50949b084c70840f18c5a03c20dfc1bf14ba29322f8c1010be229523a9c7f50ea52b960628482959b144cb354ab7a2ba04f487b4aa988de4fd2469c0ed11a52a26375948c94fb04f486b4a7394ce12446124573809615ca538c44d186d08860248221006659a410b4a699c8252a4ba84a618eae1a7c3f3941c851f1aac14743d987b21d441a249078c5a232448f890681eb060c07a82ec94b702449db4a51806a2574afe8c631091292607a933e94770bec11495fc920f1a8c879471f8b8616ec8b944f781c60facab344a7860e18a437484f7094e232448f871e91a31434a72471d908e23f44248035060e1ba4468871c834b0694483470d83a21c320dac9b1291502560da809485c3069417043eb834a0faa1ebc03323190a8e1eb82a289a30054268493f834a28ea342c1a50d091f1e1b08080852324fc2f187c680b7016c148456782f206942b34a419762093243fc3d915e1087631a821c90cf21fc4334a3f80822b92510c1d114411c360ef870c946f069465742eb872e0baa340c19d0d010f5631a83d4946b0754b7f4a338f0e35ca511c6b30725070600b8c90837f06f40df81c114a1285e6f6836c941f04e41b149f7a8460e4a4f8c0bf154d238617a81da8fdf35844708dc881fb03f43f787f11a8903f66e587f71a91025eb1085750c26025c26f8e4f01f90e66071839893df038c01fc03f2a0927b64df968c93d3005c75849c58bba043a4cdc20d01011f8600f80848fb700ecb4b477f85c614ca2b4c03100e114160079136873301fc757805300aa05f2165ccc506962cb2129c041014d07b622d8d9e8363348419f8d6e83572d142ce8568834b37fc00781ab1f6206c40d28c6683633a940d58fb1034a094c7c081ed03060694165803907ae06c47c38ab7108e23f477a8797073107b60d28253059606ac0d88ea50072003c7d88f811f4214141788ab720de211c22788fd1f2a3bd40f6879f1f0d06c61068081133506960d281ab0fb64dc43b641a5ab0606c40d287db0a2a146c2a085ef17210b3610a943f0fc106ae007961307b24d5464c96130356060436c414b8efe0b340a549b999ee005c53e49b5990618d437d89ce88ff075423f949a89bb044c26e49b1817e0c4239cca030971025604a87389357025414a921d0bb912062408295090526a609c836c934f04e412649a3827a368207fc6f101fd17a60ce8c9d0bd1260e39585c30a491c76374871c92ef2a546c78d9d0922328a208c41109d64bc24b7c50b14c1045e11482fb022d2546186835e929718c401882fd0452079a290c0e30a4123de3198f4e91cb1d243b748b78aea3e9a088c13d0a020442299c00f24b90fae299805300220fac0bc85e686470c8c6af89ec915b2cc44568b1b16c122b666983591971215637e94fe90a75be436f484d8e060d9a420c19d0cda19cc5c645778f5615da1bcc3792ee9154e2a98d8e906f0b2416e48238f1246423efc63722051f6630586032a663aa23ead1671efe456c22991568f275d546bf406586ce01941b647838076038c3ec474f8f661d3c3c2878314511e3616094690f0329ec62a8ce719d60534658476591ca100a3adc24501010f6e132825f0c16)) (q (ReplayFast.packedGroup 6 0x27c0e880bf1286261412b88bd003e07d40fc81e90e1a1cec07d8ef10ede52ac8d982590c76187400787091e361d0c4bd498580f6101a3b7d71b1c31095e0e880bf26e60a643eb82570f4a007c03c807b098e117cad2876f19091e9609c82428e1b0e5c386898513151c3669487a50e1a262e1d683b519d92616b7c937284db307c136425f817e4dcc12f8298898f01e403d84c692f72bfc66982c7194925d619f8d0e836325d419f8bab036125d66f28b6292a729bc5ae4943808221aa488c017003e04e433f43a39496353a0a3c3a3028d243e007869f244513c679f84f1225e13bc282490d8f762c1c3d9458f8b1e431c28249099b4645d41788f748ba343548cc9271006218c42e881e724d2211c9ea88fd1dd9241666489731e8513c679f84f10a124ab2477ca7b19d632e46a68ce080fb4374953912d23464a7c318807c81eb3b5c07a40979dae025a1ccced70731237e76b8a0e88ff3b5c23f48c79dae5ada435ced71325049676b812490d33b5c4d3485d9dae26a229cced70a7115de76b85768f073b5c3c142a59dae0a923a2ced70e8904e676b8138886b3b5c21a43219dae0c82212ced70849026676b809881ff3b5c07f45f39dae17ca303ced70c0d216e76b8a6a90233b5c408432b9dae0caa41eced71e7920be76b8942904f3b5c51f48099dae2612403ced716251f8e76b885a8f9b3b5c57147419dae1d020beced702f91cce76b8b80866f3b5c19b421d9dae0872398ced715810f5676b83d48e033b5c55740fb9dae03ea379ced7144119e676b86788de33b5c70546ef9dae2f3a366ced71e490ace76b82b2887f3b5c21f46c99dae3592352ced7131d1a1e76b88de86cb3b5c1b246839dae39da332ced713e5058676b81608cc73b5c477463d9dae398a309ced713a9080e76b820284db3b5c13645f19dae2b6a2f5ced70e61112e76b844a86173b5c18540099dae00222f3ced713a1177676b89ca8bb73b5c4db457b9dae15ea2e4ced71315151e76b882e8a7f3b5c413453b9dae1f8a296ced70e0113ce76b86f089533b5c31e44819dae179a1a2ced70689118e76b85dc88c33b5c2ed445f9dae2722226ced70b91110e76b854688833b5c27941b99dae06e2215ced7002e5bc43d983450d9d109e1268ed7021e078439a8aaf14521f8c78394e685273b5c14989d0882f5ecc55343efa1c604ec89a40cd9dae10b4066899287db180c614439d9dae27120e0c1c11c810cee76b8a4885873b5c4c287ad1ec109f6207807684bf005c35f882b1e0e007c122425d95fa0cd458742218ee619cc1f74217a7b22fea0ecc3330ee1075e0b181d7168225ec57e41d7820e042466b41cd8d66574200ac01505a6345203ac78900e9070e0e190e31b6a1a8c6c741c3838652a40e690df0b66075c1ce80a883af36b46c78d9d280e10ac86d41cd9b1e539411090d88387363c0e194e521b2122c6d781d7152a03540e6881d11e2076410b822188b6438a10bd39921bd07666d78d8f1b5a16242f587f71a7d075e00b8d0121c5070e86e94e51b1e436422b90e2836b005c6d841a98dca4d220abc20d010242da098c4e71d2d045eabe809d09010326359957d019102f6007912681772e8c65a83b31739022688a91050d92444a041c76b190500b676b800f017a037405f80df0176005c067802d1652097c04e86030106394408b8089048626ac09c813106f650947e4979906ce09740218c39188a29d41d69281241649e486b845f24e504c676b8017010600b459480bf01ba02ec7288089048626ac09c86130c06027412f800f01be1cdca47979929fe0d9c904967510d1022600b802d1652020c72881af145e08f404489531401022605f802d0176022412f4117802e02fc060802d165202ec0418e51013a097c127800f017a037c0d781a9015e468c8d591a1022e07a4517823d026202261bd80888263003c8cc89f912a64e941cb911b04fa467c42e846110c60a2c5764117802e2ca47288ed7001e037485391770092037c8d180bf013a46842268b290c2603040d781a3019e0834121973b135604e48ce96032c36144c4ba853f0be1022605f81a9005a02eca3b8a2f064e04c2041c02d1652182c05f809d001e02f406e80df0176068c0d481170106468c8d591a123521b1c226808928ee055c0da8bbd145d055e06e80171d81022605d80bf017a045c127800f0182005c1cb815704fa091c42e8bf1191630ea041c00f0112075c05d80bf01ba02f4016811716521a0c04e825f049e037c4b680c1002e033c0418e6521c6438486e90db04f61b1c1f6844d21ae0dec0ab90d3048e42f45f88c3b0c8653f48418463120a2434484886b107a231c48886f30dde12a435287e90f99022631686272569020e016800f01ba037c04481c3010601240ab92168107037c007802d0112070c9528031017602fc06e80bd022e033c03880831009070e05f80bb04be003c06e80df019e09ec0e1927906f6055c92a92132e3a08841778ed5251244b40c08e0e838700c406786c7042e02ec05f80bd022e0274007801702ae091c538921082af3b5c594860b017e02ec90e80c10346005c0da8a2f02ae0932044ced7017602fc06e80bd005a045c594860b243a097c00780c101be005c95a92a304f649fc1bd80890096012494a9215084e28bc0ab93a4822f08347db90b68113) (q (ReplayFast.packedGroup 6 0x1d940f942d181260244168448f860e3c3218bc31705190f1e72a8ee71da209642288002862f0f1c0ca848f05c2131c79d84d5062e3a241898ed089ab00cc01b8e54862f005c79d84ff0bae174c14b8ecb1e9a227c46c855b0eba135418983171db23afcb1081390cf1123e1e384c7091e3a244ee84d59caa3cec27f8037052e3a640ca85d70ba625bc7658899113e3a3c3fd88d90aea58842ad94070c061d543ae846f1cea3a0c1e997a71cbd123e0ca8f3b0066415c18988991d961fec12c848f09aa3b446278ed889ab27743c744c79e7613fc2598033062609c476586988967003c73444a789fe175c2e9907920ad123e81a89dd1d990b1e2ec85d70ba6157446a88d90ff6227c16343c787320652189c50b0bae174c368905684e3095c4589698832b3cec0ca850312fa06541e38f3b09d25cdc43c4195878e24ec79d819512ce010c13888792fda233446488b5123e539428d897d1eca0c4c52d8187128e20047bc888684e30f1c0ca88d112cd06561e385871e7624ec31485d5032a1f044a28039091e21e413884031132229412b827b110e0c4c2ba8187001e2f547708d3a84e3123c43c8451110e22dc1388946891f00e42ea97ed1246129c483897d05e20c0c4a793c106250f1e79d893b12aa0f1c247896708b607cc473889f11722512247c955078e24ec79d8043096625f4203879b0baa4e3430086030c6e255c4a28307098e114c253888710f24fa426683a9091e2194b0f8962898f1e6c0f988e9124a360a259c955078e24ec79d879b0966145443c86e92fda232448f871926e2255a259c79b080a18dc4ab8945091e54ec4b1448f8eb2175c2e9822d0ab6236446b890b1242229a222c5d90ba621ec2668e0287a717642eb8c64878f13ec79d43a98bae174c3ac8e5d2c450e6e28a8ef885bf3cec16f908d09fe175c2e98f4d1132227c3fd88d904b2156c74e875d1e663fba1a0c2331f190c5e2eb85d31dc65f147d942f389fe3cea16fc4ff052d0b467b6880120290b1e9bb8414852f175c2e98296857f003c75942b58c463c8c1168307027a2942151cf4d05334eccb11429793be3d3213bc8e90b5d097e007896c84b317642eb97cc84af114484a424b81c61f6a0fcc2c9015251c42e441b5967a0d546a541b1841a0a5a0b5c3a91bc104b60e5978081a30ad437040c396ba05ac5ee40bf817e030c61340c7805a039a061c0171b6234fc063812501a2030a092c1cf038e2d72061cb31002e34fc05f800f2da2224448080c7025a31d46d781252e5e0afc6ce86a912b606143ab865b0e8e36d43b68081018504966d7800f2da2224c47986bf024a36d46c784d520d2161c2cf8dad2dbe06145e1815509ae527409387470af504966778d8e818f34fc05f8c75018e03461aa8b30818f031c0da80d1038e2cc2068c7f5002e003cb688891120236743548d011b1e123c36a40c7895a07544d840c38e461ca44ec810f0ed61d9c309836308c23ba43c481ff1ecd02fe69f812d18ea030c00780d1018e1c2c05f80171b622cc434d888f111a21f447f81251a1e04acbde81b106ce1dac66483ad048e07a40fc83170f8628346da89890e52276403641b1818e03440928d0f002e36c4598869b111e24ac43e87f50e1606c46d995a3049656a20d8c0c7017e005c6d88b310d36223c43e81251a1e04acbde81b1002e36c49b981f924de01b46ab41b19b621af435c8a311aae49ba092c0171bd233241d68fbe81a3031c00b81251bd207d49b980d11f7d04960638125117a4dcc0d880d1872e0ecc1cd8bc31a66027c06841b1917a508c12b4125abc6007c063820d002e49b49308625024a097c8cc81e9007236c46878b310802412409582c71136223c3fe887d286a18fc18b4125875a3322063c333053207d412f40c3825a34fc63a8125001e030c0638259036207d409c8277002e0a64b97926684ef0a642428f7915a2363a0d8c13904bd04960968d3f18ea096406380c3017e083403c807b01c204940d8942326e6003c71f94632a1e0be44fd836f0e76484c9539255252644b407482f305a2213c7f941b181c206c405f80c300f6049412c88bd04ee1cec07d82991212332213bc01f1cce291480f4259818e52620d8c0bf03ea4dcca8787d7098d031e061870d002e122c0d884ad04b209dc0638b5f001e1a8415181c7067e0f4c68c42a395863d8c5a7429992ea2c4419a8afe818f0ccc063427796820d2c66b425983621c34256800f04af005c7df41b18e1a030c0d88139117a27da0d8c1b1017e083480f8f01001e52ac9b981f723325394072868524c23c6c74b41b18916031c1a089530c8a003ca5185870f6606c2063c1f51e0a22b2061c0c3017e518c12b80c302c6005c0fc80c7281e555ca9d801f117a06049a983c514d2003c63084b2818f07dc12b80c3017e038c37980c71cb209dc6b14257818602fc12b937305321ae42b6425783a202fc4a180c30e1a07d441e825901c604e412b425983a202fc0fa883d1286503c45e825798623322061c1d10e1a02fc12b81f903ea07dc12c80c312860284015845f01f61dbc49886810bd21f3c30e8407018e187c151940f003e18ea151c0cf01c604e4450877105bd096612b81f703a202fc1e08709013e061c44e885905463bc412c83c7088a04e40fa8b0d10da154a450c1e9041a28a4450897a8e13) (ReplayFast.packedGroup 6 0x1c42018967204e588c45488b505a208449dc8e7c8423100c03890272c46001480e82112e6e3b1c457880f00960d0451e421188060114002901d2042084473e82991d8e095e02095ee8423100c03890272c4622a445a82d12772259a038c21112760bcc108807105be095c74e4071880640ac0228635019e005c0718faf1d3a00cc12c804b115e203c038820d0432440c7ad42df880640ac12c87fb113222a445a82c905be41744008f7d27a2010479a88f71dcd0b7e20780452d2e3cac02082df1dcd0bce108800520f50846108840305e6259c0018887003e1f6a179c21104af007c9d193b8812f3b4404b8ede8423196c2018005008a0bcc12b84e30422407473e8517056a3b1a108c2f30c560c4c22d82108627138c00280450626135420088990ff60964747850f1d250c4e022851d0a2e41c2179c403000a01144b3887912c618ac00186fb04b2221c3fd889912323d3c22d897d0a22255212bc65b000a0114108825708a2116c31583c704b21fec44c82f320e23d3c07a8ed885e700141e3803304b21fec44c8401115e203c18980451e9e0ea476f8f5316020f5c17943c79d1e3a4c04b8e888627011431a803304b2012c457880f0626033c00b8071041a440a189c2590ff62264002831320a241c47a789dd1db10c4e12c87fb11323d3c1d4905506263b7a1d4c0972e6e0f1a12bc0450c6a100c2eb85d31cfa012c12c88af115622a440788d9116a0b4412b83a904a63b1c51e813d041a15843aa8c048753011431a80cf002e440c10685691e19095e2018e7d04b222bc407804b000a40747a38e7d008a2b647c68b01043228f4763421180d21f2c2ec818f03361f042e98d951b1a003c25584ad1b2e2a4441086d6800717642eb862b08a2095c00188a5082a22646724005800a01141fd84e309ca13ac1d4821101de0fa49b780f520410fee00283fb119621cc1e982110806259c7638f47056a39f401d80e30dd9100eae680448423232c4398005008a4dbcb118211204d0fee00285d90baa175cbea80ef098a130c00580e90bf61b9c20d88af1156200c46c80450bae174c2ad83fb08063b1c75c863926e23b8caf287611caa3afc64f8f6b061a3ddc7554403808a147c7e0935504ee546a1fdcf5f07530114b188ec6800b17642ea85d709ce0fec26284c3000a0ea21fdc5d90bae232c4678873113e104c20a85f526ed0fa6022894f186a25521d4c00b0bee591c20a43998a0213e476f4317a92e0482179c4f91fd109de02285d50bae147428b827685bf4114842829989fa0ad213bd5c1272e36da125d36f202508461e982591e8e077473e41f3a6de01120cad62304b23a62077c6f501de132a08cc6250801015614c9038808b015402197d700aa010c2038055023214341258045032a3cec1d4827704223b7c7738ecd03e63ce476842119e7617e446d884b11aa229402a819501160b7c79c8f191e6a084479442df9e7617e446d884b01160ea478942779e76015408c850d04960ea43ac804505be09dc76642df80aa046428681951e763ce416f8e931d1207cc74e42df80aa27bc0ca4277832a3cec2ea85d31d0640f482280e30f3607cc7899035060e2aac38d816304ee2492125c045032a01549b88f3b211a3b8c84081f320b23ce482082b504963a6215ac5d70ba604f482982588233011402a93711e76175408c82b51dc641dc017813d11a60c1c79742b5808a3cec2fc88d511925fb415a8ed882330114292819502320e647474119832a3cecbf688c9123e0e6479d86e9008a01549b88e991caa3c9c1838e5a808b046427180448233539402a40458232015479d85f911aa1fec46497ed0089046602a9371086101160228118852f5cdc81e4119832a015427b93711e76175c747907b20ee57fc81d8f392f96560c828907109c607ca02acf3b062e015408c88148423114c84a411985e6015602a84a71e760464019821105be131c189905d089e0a5a189c0412d2d0b7e18b811900aa00cc25382110082421413882a3ad2e415214bcf3b0c5e100c44f88e7113222942ea85d3098e16ac82e879f1002402c26c8f7c84230c5c08c805500663cec1898f3b1dbe131c7734119894e0c5c79d85d50ba640ac810879b0232238c10841199e7640ac18b90210f36129c2ea85d30232084654685ae82333cec8158317204207cc80a84a711d2249408c89d703020fa208ccf3b0ff606548158317204207cc80a879b00aa17642ea85d31d8e0464809846f0a56380c7008a331c0d04662ec85d70096106c2fd848f1279015625383171e76015481590211cfa04640f987db202907ce229870e8233015418b84e880ab3cec27f811880a7015402985668233129cb7883171e7607cc8428e9304223b7c794803904e2415404989d7030205c40bc87bb200e12a43ce8303023233b2108c317210a065479d803704e241540498e73207a0a8c84081dd1ea60f4c3fd889912dd07ce0ca8f3b03e63a7479a8039052e42340ee8f3305be3d6c7f7904504220bf4459906f089e41720f9cf3b0c5e116c0f988e7113e0fea253c4a709ae0652253c317094e0a321f4c3e91e1913a640a8f3a894f129c27444c78c5e131a253cf3b09fe00cc79d85d70ba6415c2538297113e050446c88e70ab61d540f98fe9122242020f9c45b03e513a60078fae89af038c25944c788b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a44e181b90d9a053c50d87152a2e423c68f8d151f7a0804036806480d301740e884a1008a037c04f94a9203e01a40b9951716422732034c7230e52011406f81d100ba250c07194a903121eb40388393107e11342bc405d808a037c04f80a12952061c2e1817d033a26fc49b94a9008a038c0c385c30142067404f80df02fa26fc4e181d102ea01743d587290e4601a4038c76b06c6184c12389d908d501a60ba810f0af22044b2e844c80bb237cb178771126d01660c0858480a703741234045805a016404f805303a20c44073804504e61cec77880fb29fe01e4050801902a206942b693911d3e180c11d95e5188201741cb88f480bb0a0c0c685c3017e21b47e34059808a0942029c04503a2030418880e704e6014a022c1d1002e52a402280c10622039cb93805380aa05cc0c380790182027c05081d10e76117c7788f4b024e014a02ac0790182027c05081d1033a06940a8845f031a3d2c2dd8053a7d22184305961e808f1c7ca2a4045a9520be2006c17d0b95001631a853b0c39000e02c805d1e5e0114034876b0006193431a805d00aa00140068501006e175c2e98e5b027a19f4029855d041a011c67e88da80d3017402a8005001a140408285d50bae279472d97e1166a2cc459984cd1e45017602a84b3000a0034280813d0329016602a800500b204f42594059800a003428080370bae174c83c811880ab097c290800280a7000c002800d0a0200dc4a28f350b0209c478c4003800601c2006c403051900160228005001a5734763400d800a00340bc8053008900360028045001a0244acc818126de3c347b6826f1ff10036022800d00a74dbc51b8966801b003402080450bb2174c0c08183033a209caf7886b03e640744b3902108ee139418b8e02801b000c1258044800b000c02280050df60afc02085172896014c02a800d0a7e016429b8fff03025222006c041008a145c37d944b001a5bc407c842d0055016602285170df6512c00180910a7e14dc789826f1ee101560e9948880a7011428b80f900aa014c0bc933e80ab011428b86fb28960034b7880f91f9e0104001808d018a00ac222805d09f20a5a029c0450a2e1beca25800d0082014c04781710149014e02285170df6512c0208003037214e409a853710ce1a1478981811ee209bc7ff400d81f20104a4482d502e205e442c89e1026a06e2002c2bf0006011438587c90f82175c2e98055012e063c0298141033618d40028ef31132227c45288c911b2156c3b1892f00b21d54480801701de0034074903a801b000c03487cb0bb217543e085d7098a130c00685fd001e10dc7c88f970dae11bc6d240ef802e011431a800310ca03a6326867680b3025c0028ef3113223244528045033618d402080030bb217542eb96f100b221e443284c5098603bc326800d01d217f4373894f0fda4efc21b861d2a365e844434059ade201140cd8635012e010400185d50bae174c7798899113e229446488d911ce156c3aa82112076193402c86770b023f540ac84ab1b8108462ec85d50bae1314261800d01d217f43738437008201142ea85d32c1a4f14a4781630f2e16bc151419b812e015402080450bb217542eb907709ce583477987ed1132229446484c5098603bc00680e90bfa3f4c9df93c5086e546c68297a320b1014e02a80970422066c02942118422007c07189568423005c0208003008a3a644b18e830c6a039406f864d088619dc33d876b0486566c71d8e671f79014e01c800300a63a644b18e830c9a01642c08e8904e23a7202cc01b0421014e001956700b2014c4324211ade2534c030c061003a01040b881790e65014e9d0957300a6559a0cdc4e709f221e4747907720e2007c9d096ac831f025c01c818f10f2065427184f920e2060c19d41958bae174c83c8ef2831f175c2e984e7032a157204bc945008a3c8c273818f1cb600cc04b88cf2c1a3cd444f8e811e5106562ea85d711aa2364464889f098617dc200418f8006038c1408f1280ab015402083eb273e097a038c00f1f21015602285d50bae015474784e71cb63bcc44c88c9098a03bc07480711cdd01563128033000a100444c88c900aa025e02285d50bae3c8c26280ef01d23bfc038cf5f2a3609dc64f40558c4a00cc200889b0ffa227c47388991192011403487cb0baa063c0cd87c10bae174c116800f1f3a1314261800b01d217ec78b93bf278a0bb4330816305764f4c2d6827b200d001602284e7012d000e2eb800500e2084400181950ff6226402a8e8f20ee24b4333822d1e4501560388003032a1fec44c8211008a095c4ab896300aa24b44be84f901f20bb44aa425780aa095c14c825900e2000c1088ee30c4a0ea202ac003042201c428082b500aa3a6212cc0030422135403881950ff6226412c86250732100212cc00300e2096214cc0030422135403881950ff6226402284e30a1e100431282599dc63a6414c908084af095c022400380e210c412c8005008a000c43c95f112f9000e10896230ff6226412c8005008a000c76c8f231de6025e27c960d20e1000e10896230ff6226412c80450006138c28b8ef31d4d000e12c8003007657b475340038422588c3fd889904b23bcc27c8813012e000c323908484b30844038850100aa3cbc108850100aa01c43198ef3058e226409f87fb1fd60f4c45e8f568423) (ReplayFast.packedGroup 6 0x280c35994a9107e1bec7cf80b9072e061c0c080e72c621302073c6fd0df6003c06dc8ad0f02213478740b98d7e02e203fc07f008a4922052c48b035101fe199800f0fae001c02294a900fe161c2dd85c30f625834b0d82c9087e4d3405280b9adf62732052c6b516364d24944929f187244b427a838080ff1f443eb8007008a5bc4a54924d00fe1ae44f5838706ce53e40fa803b2a1e347c9d4870280ff1c540bd8173008a01fc12380a508d501fe022871502e605ec240807e814b091c9bc853f10fd0256226874080e31a2c17582e9220901a603492a5041e4ac2034c06925121164945406988ae347202cc5c32a65011e894912b08a244d2003c059030601640c38045014a01c440580690ca252a4022800700d2029402c85c300e2202c1f682f71082334c4e68175080a0ac402382b880e301a4003827900b2170c02296f1295201c4a1980db0ca101c60078f1b2e720f8a02cc059014a01a400380452de252a43dd94570ad61d3c1e0809510163c6c03880b927520c1205cd457000e01a402c8045014a5bc42b587bb012a202c78d83c1072e3e7c27885250f0101c602280a52de2001c2b587bb28ae02541e080690e9e01c476e82d91f520912038c05900d2011405296f1000e15ac3dd9457012a202c78d874f0f2e058c57b926b24e24664892924f0c62142403840a5814a15ac052800701ce02e451287b281cf0294034800728ae552205cc069008a52a405c83c101ce2bdcbcd84bb269210e2073c069014a001c02296f10e9d02e63dd80a5814a4f1c05280b9090a061c02294a92692003c065d52724f102e62dd88ed28d226f2052c187000e0114a1b8a250f69025e0d1969d053d02563418b770dbd011e023975480d301640228097014a0f040c380e7011a02e49d48069012a163c5424095825e14a2034c0a5078202e49d480e7030e515c04b809500b20114a54879702c603a41fb806909724ea40d784770a8a24da034d3a909e201a432f84971a72032c9c88ddf08aa2d4a074c08d025d02e6073808d008a04bc02c800f014a061c003820d02c602e2073c0a5012a0164a5486cd06ce04dc18d8f88817329643c940a58f765ddc04a805929520d9c194848d0e3e1c0a04bc007008a5bc404b8b7714264ed204bc853230e1b7a04ac059000e0114b7894a9012a090411e86730cea19b43b4885b286e003c24e8f44812b1db4b17818728ad01b62f88246800f01641a3800f06c6001c04b80a506da01b402296f1073e1ebc1bc87df0a56025204bc00706da0d8c03683c10ed2025c19893a9272e260ca548184812f003c1b1831b058204dc0d781a1012e170c4d285250ad6112a04bd4a91af9025600781872eaa3322003c06d07820114a54817b030e05cc04b8007017202542798836817317c43eb87d12e8605742244095a9520114007806d030e02541e0817b012e02944e083970f661b7c3c3898101721e3447740b9801e1944295831f0a7e04ba003c00f012a52a4022806d078205ec0c38097014a0c341cb879702c62fdc5ff8bf5039e1fdcabd888b110a02e407389c1001e001c07580e9234e266495940078a0a44148998ef5123e249c438884b000e244a074c00f01d603a495b8c89235903a607586eb053a2a244388035123e24f426d40e78a66448c8cb92570c6214244ae8ca9108e052c3ff40b987822fd41cb82c527524f7c7cf8bfc814b0b0418c8f1a812f003c1cb81570ad61ecc36f87770f0e260414d809705823c6c67182c501fe02bc0528a651816307460c814d17d102960528c47189230446938bf0814b003c824888b110a02946078a63093e5752052c18b27be2fba04bcbf717ea30040c58be6812b02548c3806c812b003c03683c12952176c36f80970f0e1e140528157012a0a6c1608bf717fe2fd45fe8d2717cd02563e78383012a0a7a052c06d0782003c1608045295205ec0b9856d040651a451584b904a1025ea54806d0782003c2ed86df0f6611042c3817f02ee025c32b85f10411025e1cb81572ea60b047c1407586f21f4a036d62f2df2273403a87b480d3468c8968465254d01764e985ce808b011406f809f01c60744034806d0e5601740c081710886067442c88270be2019456c405d80d201b4393872b00ba011406f809f014207446598731012e0d9c1b680a503721b340a7819d2a2e21640fd8d1e814b01a4036872b012e0db41b3805d008a038c00b95d90cca4de204bc04500d201b4397872b01c6043c071801729220932036c06900ba011406f809f014207443dd80590d9a01b42b580df01c604e446f885d0636270c3e98c5d0f0e1a22036c05d28ae01b430686050c36216a036c04501c601b40874071806a0452036c09f0142011406f81d100b201a407188692e164dc4195406980ba0744250804501be250c04f80a101c61e5c03487bb0ad605cc366806d137e270c41e88df00e2180430186050ada1bbca5580570f4a003c1a18287058213c42e8407180d2011404f80a101be01743dd86cd03a2250c03689c3094220f4206800f002e0b04baa80bf19ae33ac65c8dbd196101b630481e3001e10341609755135d01a60e8804501be250c02e80a101c6005ca79806903c2182430d87371cc201b41a1836307e101b60ce861b03c6077c90496590dde0b0c26080b880d301740e884a1008a037c04f80a101c6)) (q (ReplayFast.packedGroup 6 0x184185847700771a1407f400d8c2204bc00b800d27b212ac543400d8c2204bc00b96f115e20e4c25a95d108ee19bc9b8803b00c61dac34384630a56149c3c5978d0019018e56c812700c61f3c364412f825e005c164412fa9ca005cb7889e9029a004c334866f0db63f5410e88eb025e1104746880708c21e2c2e485c5071e24120a6c9e92eda1b7a01dc03b2ef1052e1598aa8825f1f3c3a38424824f19bc0098ad90ee2179c6ac40d1972231b49258b92812b31ec04a8a9a8027004c33a97030cea004c00b894917f5004e0688675203e19d4338938d1692004c093867501a2005c75886711692004c00796f1139a024408d954d064638140384127830e06043bd40d18ce24e3474680d10dc2049c33a80171a0e02a41648013083e51c42e485eb128225da093c0172cf102de00b80b681a319d436d86b301a21b842678c3881f30bec57d40dba2e62c7a04cc22504324402029c1e3013218d4394872f06ce4d3c1b68103063a0c6c03c807b00a6056c0ea901e813302b404c86fd0f1258a44f882dd0042540c4e64099815a1ee404c80f901b6273204cc0e1013103e62c380f901320754003801706661bf40f181032c3646fc3958613107e003c24981c11959040e9a78b9881b7005c37e81e30ed62024b01852d06ce036c367868d088103e604c819f034218f204cc0ad139a00b404c843281b70c741938242815b1ec43d680db205a049c3e986fd0e52078c4e789d901f2040c9d484dd015a137a07cc7b10f5a036c8168127272e03e2093c0db0f621eb481686fd27aa4d6496580f9816e526c0c240db81b61bf43d880f90e6e4e3429140f98f621cbc54b80b681b702dc06d87b11d41036e3d887ad0dfa078c3a893971d2a02e408193a9136a177406d87d909be52dc23c9757065e02dc00b8a170d81036e9cb86fd0f5a3a542ee87510172078c4da80db15ba450c39789eb107e4d4c19783bf06d903be5658abd069a2aea073d0d524d244945b89262816f001c05440a58c6a14b433d4097875a0c2204ac0b10259011600b96f1139d001ea5480452de2001c0098081021e0d8c1b687670ed61cac3948723012a029404b844108c21e1405b969503fe105a05bc41902ae27340ff9390812f025c0098081021e0db4003876b008a5bc435794a90e71029604b80130102043c1b680070ed60114b7886af29521e2439c8612812f004c040810f06da02549f680070ed61c8c39583632952025ca7f82d322e63dac9cb81570831025e04a8013008a0204087836d000e1dacb7886af1266032c0098081021e0db404a8045000e1d9ca54809708820294aab81eb13990296087876b2de21abc9a4409780260204087836d000e1dac02296f12952280c052409580260114040810f06da001c3b596f10d5e1c8c394876729520f0405c8a0313b2117425d934904a101fe882913504f602f2009c007295201fc009872b012e003c04a80b901ce26ec5b480b7075a1c8494040e7800e01fc04a80b9139a025c009872b0e5e0114b7884d101ce134c57b8e952af2471c32c86770af1039e0098095008a5bc426894ad000e01fc05c89cd012e1cac393872f01ce0d9c9cb81371d2a3f3c8e3895f01de53fc7b582471c3a19da077c091272207d474f4095801e025c00380130e561c9c27180e700fe083402294a92a2e208c07c80ef0ea22bdc16c83f11d920252077d4a9008a001c03f80e700261cac04b800f2a2e208c07c839705222da422380b72966224c40f8127149e03bc57b8d4d055e2d5c6f483dc824f1c8493740f98f9e0d9c190875113762da407c8100816f524c05b854f0ab235d208ad25b23560bbc89a40f98d42496c8d582ef030244d2077cddb093e0d641a68b048007000c47c40b98f5a110204bc00f000e004c03f86df0cd60114b78800501ce208c383872b295255345c88b8f07b24d6c1b385db03023c3a04ad26b24de4664930818108b63c3c837401380fe001c00995d10e821b7a009c09701ce01fc04a80910042006c009800f000e52a44e68ddf02f6024c04687ad0a7e53ccb6586a5088208d426084a303da098204ac07f000e011407789cd0f5a025422093a7017103be077807f000e0114b7882650c1654cc378821d249103be0738822812f039c03f80071ada03bc07c953301fe09941318097094103fe0c089cc81f3001c02296f10e521d9c309882307b61eb44e640ef800e011403f842d2de2559c12682430c9e087415540e9801e549a073c07f000e1eac22087b10b86011404a80b900764f444e640b9849a091c3098e2080ff039c03f8649000e18d43e887d701721cac21585468173001c07380b900fe1f4402294a901f203a407740f98c6a1012077c71503020e5c0078007008a52a403482c9099e5b2c9a684c1092a37546a78de3148e2a92074c6070971039e003807f0c6a1ec44e68007008a5bc4b7d868d0ada21544ec40db8e3e49349d4407f80fe02e600380e70c0a18e407480b901de060406d40ef817205ec0b980452de2001c35d86b70d9e280c35f80ef0d9a428477886ef2d9604dc09a847b06ce2042077c007008a5bc435d86b70d9e11f4b6582c9269903a635f96fb1bea011441b40db9f3e0114b7880070d7e5bec6fa86bb0d6e1b3c50186b3001e52a405c8397030e130406d40e7808a5bc400386bf2df637d435d86b70d9e) (q (ReplayFast.packedGroup 6 0x4a243198cad2bf901ce412929280930ccc12686370092484c32780132346437409d802f24aa0b94075820d00e60c34070877d2bfa2124281880d254e39b494981a92f0903868d180dd8c5a4a92039d1a3027600bc172820d00e65c5c95240738c6e004c106884711020d7c3aa86768093495417280eb041a0c3c06e90dd005e04ec0248195100a01ca06ed255061e07a4172833301d6083412291a3006a3bac95380dd2bbe144c94f8b3f105234da06ec30f05ca03ac08292892aca210c424936b10e220b416785fb03e232b409f800081772ad4aa1811881472e546348b73192901ee0688f14804717043d44019801e56b400c8023002e52d407192a48047005cb834019801e008cad6801f0032220c937926d00f61b1c00b8dcf2cfe079a03dc0191106003c01180e324cd00660078023002e028c00380dd0146001c0118055001e020400f8ff72b5a01e403d801701761a7407081c10182006443640e195f60cfc1ae8081002e4a941c980e1194e33dc6f48dc52e91038657d94a30a9e2ae42f0886d06ee332a05dc34b01c6001c18a800f03ce4a92051c055001e008c00b80a3079a497c940831506961a72051c055001e008c00f801701c6028c92f8cdb16ca558a051c0e3004656b41e187890102007c7fb807b0eb605ac2ef81c1014609b421d80aa81471ca43ba4055814602ea011c0232b5a020403c807b00aa07040f380c106ce03840e880190cba27f2070d5ad00aa079c00b802301fa2fec80f8f371722562424c84cd1f59028e003977e80ab020403d801701c6003c02a4023810201ec00b80e3001e008c02ad2a502d6001c52b402380ce56b400b8081296a5c040f387c703d604ac19980e3038201543f7888f1062050c00f80c1117a508c0ee875500f6038455189cd046e028c01180ab01f60f3421d874707a22b22051c9cd01c204140078081002e001c04f818714ae377c8d585e51aba2814051811480ab02041cb977f00aa02ea0f5cd0d1a26126468841e7856e2cb20eecaa31bb905aead58250826346ac178925a81f702ac51c866281bb295c93740a38e76037407d40779e362c5201dd38702d500c60189387007607ac106823f001e017e0c5919921aa49c4051850314b900ee9c38031031600ec0ee810f041a07cc00780a3233243549379263006a2114b8b4031a70e00c47d2810e8063003c11f820d00764e1c32790d5233200c402f863726de0d6c1cd819924e2146c93487550c6249ac0f395e700ed017e8cc92611d2e13e402f973724d5017e8cc92690262498201dc03b270e0684192805f035e03ec32982d708420dec26941f38c6a004c02f864f0cee57dcbc69397035100ee9c3803b01e607ca01dc05f270e06bc0d081f300764f120f9c00f1e1d07ae0409387021d079604090dc83c3182c301819883b3048405e41cd8fe21fac71e41a9ac660a4c21041a59a7a124454141a3800e04820cfc2fd0efd066e505855a833319f40098676832b4dac43882852add063e00693c682d7004c0b541358a8214f409a8fd4831b02c406c94792a19062e007912483131c5c282417f8dd600e49e4412f8ece02e4391872913b10346068812f157d05de36689cc82eb004c199816b802e17fa0aec1d12a32067442c415b80261b920acc7570776507c8444151a51e348c943412f8212043457d40d18212042c5ce40a58c4608b452a40838eb200d4183895d2c7e211c2fd88fd1e4d01de27795d680df18d453b4063801e01843eb801f002e020c1c98475014a0dcc03180070142027c52b8c5921c6485c52691aa80c70184031808307261afc052847500ee28dcb7d93af003e005c0679739094a009421193ff241e01ba052c08300c60542041c08300c603940308649003e0e4c35f96fb014a04e41f840a5840e0cdc008958b1399020e03187d703b2018c03b8017275e566c030801f122219fc106808315ee07d4acd80610c921f5c0684083819e407c93190d508124982031c06100c61adc1c94063803e005c3e880a51906398431a80610c920664518861d0df6020c0318f8a8107192400f80170fa202946418e610c6a187437d86fd14620664041807726c6109c2be800f1f1e2dac0b5407780c2007c00b8c772eba04bc0418e612eba0e4c35b8076825f007c00b975d18ee1f5c0974151803e1e920a6c4e30dde2502097c1390ee101860ea84ad0fa2007c00b8061010602942f7812f002e20ac121412f939a049e3d8919480c3005c256801f00c2049c33f8ac504863c1ca6a83f0824f3c04030c061002e003c256801f019e296409389cd2df220ac52b921721c64a048d58f512e39049e00f8649095a075400b81390bde018454582832e2206dc52c800f0fae033c1cb8365030e10d47909739017e5b4c51a8e2914ae24e425790e32356485c0f2971c80c3005c0ea801f18ee5d74030876b027101de32487d718ee0884a19406388e20e4a030c5ef0a323c02006c00d002e01841c9400d839a003400b96f11d620b240318127025e19a4337937111d60e743c58393021e1f3c3e688c10912029c0d7804100ee20bc0c2412f8dbe049e5118063802e018616480a927b212aca548dab28e2018c36d8467269a0182031c01701524f646d594a9095607e4030c0171bde53944bb977f082202f2006c017001a46d40a68017001a19a4b78817902e2) (ReplayFast.packedGroup 6 0x2842065c9cd0196539c0c7801306d9032e4e680cb03c103fe790816081e7005c5938bb9020e32fa071c6ab20bd031e00b9662818b16a49f740a78b221e8a046c66d00e501e6484813f05fa05aa036c06d000e01e42d18c3280f3309c03c8c330b3a30b203cd3d900db2e0c03685a9186501b65c185a5184e2e0c2c98c2b00f2008403640798b3e2e0a036c119185901961a287890dfe1ac41fe404994fe192c32480b8808b5d2c1198227217100ae020802b01fe029a015c049008a06040ce817102f2010404f863d01c604e407989c3005617c4123876b06cd01260228181033a05c4020804900ca323c31e406584a601260c1804506da027ca4b800d0979011601b8049010207c409180c500920db4022951109390126062818102f2060c09195192a2206740b88041009201949d184a880cb01040bc817103060604a888123018a01240ce806d023602340498185093901167e886dd0e4a1cb40224049aa3206740ae89e100f200240328049038103160bc8f33018e031400980370302048ca88819d01fe209c9a48117139903167998181024606740f880c5104e03fe04880fe83e305e406340c5808205e40b88181033a060c091951906c6031401b951103e24d22062cae5018a024c4e181b883e300dca888253011a024c0c2cf730381048e0f880412bda048ca429511030907c602095ed2a2221320f5c00d0dc9021e043810e81b7143c06d41af8456536a0d0c1a1035d07363fa81cc80431cac4d2401580420052013c02709a1079e007826883cb128c22041df801e1be20eec6350aed075e0078b54835f06bc3a2419f855a35c204cc0992231065602082a482d70b9c17f9106827f141429982e51211047673c9748823308bc1c28c2a820b5edc5fc404f809e2efa078c7470ae103b65df812101d9007625e801c809f048402740ed83ae062a073d37101ce1dcc3a381ee81cf1dd431c936d002257949b78c43285e003c2f1939d16ca109407080e681d7003c64340e992062dfc1a68b088177189405d40e195660a9c12e40dd95960d2c5dd40cb8d1a1a4423140c99d8a067c64691ac810f004c126407d967215546e440738e9219cc230406f8f9e37ac3f1832c80b724341e6404f83ae02f2026c13d226901262418b59090d00de007801c806318d40cc401d803a00c40ca807d254e00dc31c804d03ce013c7ae80ad1c0a1d540248513253e138c01892a32346189c02d801d00de4374886929319821fe47b7406f80fa4a9c01b8639009a079c0278f5d015a38143aa8c4d24ce00c495191a30c4e44b401a805b003a510c9499361059a484a027c1e7225a01f495380370092144c94f80ed09c600c495191a30c4e016c02795fc80b700740f3912d027a0792027c03103b9013603e92a7006e18e492a8405003a138c04091a300624a8c0f3912d21ba0edc521401d803a012603e92a72c6200da00ec20d00624a8c03e92a7006e18e40f3912d09c6144c94f80ed0092437409e804d234609343138f592bfa49547ae86fd06323dac0568705003a38143098b85107501360248031048d012603e92a7294a00da018c0370062585c86e4031809a079c896803124ce01f495380370c72019cb8580490dfa090c327861d009e4a7c2898639159a3ab49d48701015a0e32027c03124ce079c8d1912d027e13ac07680dd1475013601b9617021e00c601b807d254e0ccc3b5804f118a013432a8031002e032401b80e904a249e402d80430d9a021a026c0372c2e43740f3912d027a468c082804c809f079c89680372c2e437409e91a3020a08f4026d21301e24a9201bc1e7225a013401b804f027e02041209266809f079c6569289009e499c626804d00de468a027d1a3006e01f495381e7195a4a24896804f24aa05ac0654037809a079c6569289225a468c01b925505de01be4cd8e96806f079c07091a3251232b489680372546046444d87fd1146212c026807d254e22f49098157042a244c3aa8f5d015a09443629636809b079c8969289006e32b403e92a721ba04f403792a3125a18948d189ff076e0384451804d023a013c7ae880f02c6484c92a80ad00e60c641e5837b084101be0f3912d21ba04f4656928900fa4a9c8d1811d009e484c92a806f24ce3134785406f8dfa077c31a876b047a01bca2e407d83ce44b48d183070c6201f494480eb03d607cc86e84ed027a07c20f9c99b03d507c605a8c0924aa2a3c94f41eb80fa4a240f3912d1d9e468a075c07d2512468c0f3912d0a06499c77281e7225a499c8d1850300fa4a241838f0b1336437203ec07d01d6585c95187590102079c89691a3060e334c3188503041a0d844ae88470e3a23f494f95e1277503ae03e81e70e16585c328407da34618c40f3912d060e1c2c86e813d01d6499c111877d0eba2b3c423807d009222044a893d481d7079c86e870b1e8a079c89691a3014a4a8c09e80350c9e08f407587550caa07ac1868319194107ae9e3820481d7079c896813d234618c418380350a06268c94f8a8f24aa03ac7d195e0814b04f428180a483cf03a4128857f24f10776106819581020eda082d1a3020a0654711407380e64372070c23101c244b20d4c1190eb257aa0cad1a3020a3d74177925502d702b47e440fb8c9a0662070d2672346536c9444049a4aa0b940758105041a437409d91a30092)))) (q (q (ReplayFast.packedGroup 6 0x56018801480db017c1a583bb0d46004424580170b3a07242aa94c5227e020c3e2890f2ac635ec1bb8fd880bf0044245801700be049c593896903622b4c03686a70d521aac58e8ae901820a7c0fb86f302cd01b6592859d077650840ac8a6116461c5c3bb8b311ca6059a02fc3bb0d4600c4008848b002e1fac7cd834f1562293c4bc874902662dd402f8757284234b448a8b6f158e23fc9f28b5d002b16e40ae83c5002a216202fc6a70d56047c5774031802e00440448df7001e017c3aa80570032438c94791ab0062012408492b911be01b427f817f0426496c18c92168063003c00b8011011237dc02f8057251e46ac319801921c6039406f8755019e4ad4022803100da0d8409c84330ece496c0a58119232a0b8403f813d0a023d62036c0110916005c5b68c1b15c2312c036811d185d02260448017035a003c00880a70aca4ac404480a7002210bc0818126821f35bc2aa8b2a814f022409380a70b72043a093c017035a003c1e685c12501043e05380890022059c00885cb0207037c8ca80a1013e05f40ce89be814f005c04481ad001e352c2ce92b08113003c02f83330022122c3af906b129a161c2c48089014e0eb42e0898b19ea018410240a78666122c4a68017014e02fc0cf8db0814f0ccc245875f0b3e1624081858720d6017c0398e17014e371c3a380612b2211bc5ed40a7802242a2039c0110916005c0394089801e0044245801717a61a84039c073011238cc030c7472ae213340d095c10789017e0088061001e006442e87350e160d9c1b683330022122c00b805f021e049c1da81cd07c2223447f84c90f4e1e840538e310b521ddc5f18e5316d1049e199801910ba0db41b3873500be043c0088d44821f122c007906b00222e3a02fc00f0022122c093810f1b161d7c02f8e34824f003c008848b002e38e46c28cf9075a067c4448c9b02271a9c08f410f8022122c2ac800f16561d7c0d5805f86ee017a084c0490271040e02b8587023103fe00786a106a1034600b9688811302241da94a30b4216745df4089802e2f940ff8a151bf5020e00b8db1265602fa03cc48b039e038c0ee8af480ef001c93783150032435492f8181022500c695a90e3252e00c4947406380c62912039c0171a5d01c68d592b9256a020c89a4061802e0c543ee86ac80bf2b5c71789da80bb4a0405e8a7d0629015eae6805d00ae4dc400c81390961017602b801910ba01746218011171501761b38056808b011487f4057a6e200ce00c8578806300cc2b94011801e004402b80610062005c33f846303aa17bc9b881b71ca2012402e805f0eaa005c2718935146a295c2e0879523564ae4947928106fe05fc92d405f802e00c4008805700924dc40ea85ef00ba19fc0db80610666037c25681350676053434b405da95200ac9ec81872e7236d47e583b51a7d015e01883330032005c02e807100ae2f2c6a38d97167206f4ba6827514ae0f7c49a88931b6220e408485a502d9015e00c803100ba01c40ab81e9066612b402f8b2d16322cbc55f96e30ea60e2c4458b3d10c624d4a2f94e506762cc4575805701a2011a038c0172952295cba6405f80620ccc256848b00be2efc5e08bb30d52071c350891c80bf017400c80172e9a295c49a833b1a0204241338088809b0134871405d80620ccc00884ad0916005c6178c230d42304c56a8c25038e359a02bc4ad26c63922018c0110032043a008c0df03aa006400b820d00ba2c3403880610022003c08f84b72956193c0fb868500ae00c4b9c8af700ed015e10683d510da017a008c01900ba090c038806100320174b85864f00ae0044050820b00f201cc3e989f5020501e6038805d0032005cbc283ed00e20784a73864f0062015c008820b0142010402e84ad072e0f3451981270c7a03fc1be807911e9049e0d383250db1015e038864f03aa049c30194e700ae561c331820b034e0c9436c83ec80af049c30194e700e2193c06f81d5013e015c0d38176824f01c4327806100320174b8580df03aa005cbc28127013e015c4ac85ee824f193c79095870cc602ac0f28091138e040e3c883c9139901c600c824d00bb01c425680190272012412397b52b9a083406f800f06ce040c18f819500ba21443d8949a80e312b400c81390092091cbda95cd041a037c0ea83610bde10cc07a800f024e0176067807100ba2bec03f8501170d08265be8e1b0aaa38e2103c7fb2a8908166788b08823b071c08e42038f6e4fe4408401f803e1e94024824284031244a9641ff802e2f941d98d8883fb32f44dc80e318ad07ee5db810719790626007926081df042c0c440c99e364f0406440dd992603bc1a980dc83bb167459641998fca04240858ba4822704f40c540498ed618d40cc864903c201240ce81fb14fe0774089949b0151044e3b5863503325e9c3268b91022648241b340498ed618d4024819883f71dac31a8199000e29fa0cbc1c5032d07e611488e080eb1b6c00b96f1002601d40c786870fc250f456c41f3866617fa0f8c59d172d07b6090886f0315065e05883a0826b1d1c09a847f08810616a5b94bb078505e632192c882e312f401b416b9846304c5338c33184a29cc6034161874e1e242e04151801e1a7c1f740fb8c6e03ea09fc5e5130d048e0cb82bc8233046439e411b803e0e2208cc1ed02a1045e008801b03fa) (q (ReplayFast.packedGroup 6 0x370c00793d9179601cc2de8dd10b2a351a039d3d91672351c03980771ba101ce395949b153a351c2f6848b27b22f2c0368dc3001e365c2c980730666096c1cb93ef11262582039c72b1d8656fc78e93710e861382036c0730b6201e46e88787205a01cc59c838500da36ea03cc07327b22ce403b8d4680e701cc6e48e15019e05c2039ca9d0022351c0398dd1055201e2039ca9d167201840398155002239ac03fcb3900c228246e481c1118e028404f89ec80f32ce46e480c70a9e03c46dd4077801e2f2c03981c70fd61e5c1d583e51126018454e80c51b2d01ce0e387eb001e1e5c1d583e5112620e45e580771b6201cc6e4813f19a101de2d396cc80e7003c3cb850709165f22036c5511b9d018e0e08061802200da02ec6330d1e044202bc00f24fd014e0e08393006d013e5e68bc50a9a2f22023c01328f900f669e800f034a3f8ca3c8200806335b40664021816202cc6394015a93200460088015009e011c5fd4015809e00f4018800f002a122c01080530ebd008600a803d0042014e2c3806080430054003804f001e00c40238b2d002e00446f9869b112620e466e83ad002a00f402b8bbf020e05a46f8802102423a8a027c03d0062003c00a801109160ccc0038083121a161c02794a315620d3c1b888e500c60232027c39702c21ed2023c03d001e005402b8011009e014c036805d000e375c03c85c71a4a011a02ec053009e00c4008848b002e04946748db100ba02fa036c07300a7013c01e801500ae004400b807700da14ac29385b705b6014c00c803d11be003c06f80e505820c8c2f993a880a7013c0078011002e062c1fa81ba809f00f4018800f002a015c245875f27c625342c388910f7624040278f1f277e14aa027c0310916005c6d880bf0d56075a01ec031001e0054008848b002e02243958007158e00f402780530ebe25342cf8db1017e2e8402ec6a10d563822029c04f007a005404480070e5604840188057002201e450c807f017a014c3b387b1078602e43ea809b2a79013e01e8011002a02240038ac70e560484018800f0916013c5588079143201743a480bd0d4202e43539748809f00f400a8089000e1cac018800f0916013c1d6834b294628542cb8ac2809f00f400a8089000e1cac0908031001e006400b804f174e2aec35083ee809f122c1d98a14807b0054044872b00222cb46c7804f0aaa00f2027c0150112001c5df872b1b1e00c40078011091603b42cd80530ece337450c8469009e37c43d687b1078602e40c2809ba3be25aa041c031001e00540088017000e293c5a580dd2832020c5164089811200441c98031001e005402b8bfb018e553435083ad01364d6c937409ba03e1c9c3978d2b107e2e44b7b8c6d06ee1d449cb846f01b602e430a408980220e4c018801509160ccc1b3836d00ee02245fd901f018e55345c889e71dee1a845e88571075a067c05140898d7e047a041c3b301b901fe090818b00f306640614061800e2432018c01100622c9403b81fb002e36040078d550d4201b489a403180620184596407383460052030c06100db00540038d6a80c300c457c806100ee3422030c017164e1a840079134806300c465b803100ee2e6c00b8cbf001e004400c848b0d42167c6b583ef12fd00c600a8007002a5a940308587121a155401840618916072403696a711e224043f980612d4a005400780110aaa00c4748865b01fe1b5c35387d30f0e05840f3406d80c2004400b80731af601dc9fe8bb900da158c2c681490f7a20cc46e856f097e4e5c7ec4077800e0052039c0172d4a005401085551b6101b6245801727fa2ee407981b280c3005c030836726ba01b4494800f07e901b62ac8d8680c3005400880190aaa00c446f8f1d02cd00c600b872b000e36c405f8bb50d560e8a00ac00f002a34ec0188015059501760088017013500c601880151186017403b802280bb00c400a806100ba0f140a9805f0c7a01b40f18a1d143e1a7c08a406d813e028400889bf03dd017600c802b00b9018600a8b2d00620f345df81071ad602f202fc02b1ad500c600a801109162cb466e8031173e2ae42f085590b0e334c2a7806119b100c675d8cb7076a337a00ac01700620054007869d24de005c00a869d00220d7400780310916017c6618cf919f62c240748355067e300c6558749026601b462d80e30aaa08141cb85c11316040c0ae406d8032551c49f83ee80bf005c00a869d001e00c400880190916017c03683b51f360d3c5588a4f160633dc3a49547022e24fc0a8406d802a003c00b869d0022006465e8cbf15f2049c2ce815103064ac202fc01106ba122c00b80cf00be32f465f8c510b3a1aac487405f876a3e6c0fe4015801e00c400a805f0d4649ba02fc0150062005c02f81ad24dd017e00a80110916005c02f8e390ebe034410485870b1201ca02fc01500620fd200ac0110916005c00a834900be0d2c19a83ad062a2b9c5bc8b7d162e528c30b811300f1017e1a480110916005c0d68d851842362459581c90672342c02f854f244635dc08783771aa5017e00b8d890d4e1aac08f8c6e802b004400b805f069601b41a78ab11b02005435386ab023e31a200ac05f0696005c008806d1b021f9c5278ab10e920d3c018813313c60eec351848b28421b546bc891b122a20e447f93e51ad200545db85a907e5) (ReplayFast.packedGroup 6 0x218c54c836d0e9229e40a38a8127ae1b6c014403d800600c401e8c2d00c22a6c59b806b008e0ccc007836d000e37344ce80b1031e31ea01ec04700060db40238333007a015a02cc00f00c25eac6c68e0d1b3500f601b94a90956016459e8afb0fd60ec401e4059a7b2072ca5480370956000c00780590f7e1fac6198da919aa36d403580b302164ec440d8817106222ec0a1854b08da04a413e8dbe80b3072ca5480370956000c007806107ce223c418805900b6042c0b58123140d016e0078061020a3a6c6634059801e01844b98e9b1b39015ea5480470666003c0308a5315222a840e387eb07ce223447f93d914f22a541d8807f27c900a60018a67001e51f40ab802914d9015600780d4809f003c1008b2f00d63092023c061000617fa01ec60f165d00c6018803700c2011c007804f0ebe161c018800300c25bc401e800700aa1ad42b586cb0e2a02b42e6899080ab178c37f8441074e1e1c02c403d809e00c42f187511376040444a803c809f00c4001803706660d5c03a8b64806301843fb80310bc6000c007804f06ae41ac5fd404f8e92013c19981750ee5013e03087f70062003c3af906b0b16364c00780610fee00c43af859920d6178c6c7837703dd00c60188aa0808f5bc403a86ae807b001c02740318396003c0018c33036a0f9c449881f167a00c40cb93c7190100c60018c330396003c2458b3d036a01ac72583e680432b7c59a4003808e01dc02b8031007a1b0c041802100062cea010c01300b65e5401e8055072e015c2f1807900421fc4a74408380ae022402d40798062005c54f8a530aae01e202dc031002e33fc0189661002e00c401e888300aa0e5c04b8893103e3e4a02bc05502b6122c1cb8031007a220c00b800f079a0f0c02b80fd01061d7c2c3805b015a095402ccbc703cd015e01e83cd07861e2400b803111060e5c04b8893117e004cbca808d153e29b452f8a9115261fc430c950d153210a42d9818480ab01544e68017006200f44418097111a217c0098057049e27d4a73809b04fe188404a80a900b201fa04ac24f002e00c401e8883012e222c4318893103e004c02b820d0d86003c0e5809d0162034c04a828a813b539c4fa8031007a220c0098017001e027405780212f2a2a8c63d848b015231c43af8059202d027601e803118fe1fc40098883001e5b24096409b8062220c2694097801e1b8c1ef81cb153d01663dc80590f690256b38833c811b003c0e58021025a035c3f8881d179a22447094089808e004cbca8031007a220c00b800f29522a846e98da91b3600843f884910259020e0078094807b005c541803d00fb071458c403d806202dc04487351a7e004c04197951a7a0e9465a8d4b002e2a0c0078d3b0b4600f46a1808d1766170403e8200811b16d4959403d810634ec0238c5f00265e5400b803d1505022605b8083008e317c00997951a7a00c46a48d4b02b6122c69d80891a86245c9ec8bb281130e149d58b18810700c45c7407f95221a8c550407d90320434b59407780265b22018c00d02b5000e0368013002e12d4036800317b200c400981c70da6222c43188930f2e005c504800f2f2a4f644bb80771a1a31c46c6833f0256420c4b280eb049e051469893d9038e1b4c44788770f2e33142a5810b0e2e364404b87472f2e0b14a38976f18f20e5203bc06d002e1e5c009979527b225dc5ec86d3111a23fc449881f076a1fac00786a329de4f94666807d091639aa001c06d0026071c3698893103e0ed400b800f00ee000c54f849b0402372cbca8da680070ed40e386d3111a00c403b86a300da004c47f8797002e5a84001979527b225da001c5591a221cfc0014079802e2a549ec8a9a800701dc0e386d30ab2223447f86a3076a5a844418b7b10be223c43e888b0fd61e5c1e780531b5e370468885512b4636e413f81e91ca6093c3bb82a100060ef4144901680ef36642ab82171b1d00c60e3806d00ee00c41b786d31116218c1da8797001e0f1403c86a3250101e60098bfb2f2a011c6c680eb18e100c6036807700261e5c00b80790d4634c46cc855102a6364409b8cc517f65e540e993d9008e06e44bb8735134200c4077407980da071c03b888300261b4c449881f076a003c03c86f7077a51f43cb80170e2201fc24585e52b0a2f5c667407f80fa1c4c47d407d94f23e4c62940798ef201b40e380771106004c369888d11fe0ed43cb800f24de01e42c3879925721cd4a4b80530dca3cdc6368bfb0a2611bc08c40798f2e003c3d38711256216fc2dc8adf1b8101de4b8806d967201dc039806d1b6233440858d47069607b40c58183292d01ce039807780da01f46d840738666351c03994a9167237440e394711b2e2dec6e14073979601cc03b8d47066601b46d88a09001e33441e683c308d2370c2d98a3302be52dc056812f013a1b6203bc06d2d7101ce0368db119a22ce408580731796001c6e88d47076200ac05e407399a201cc1d78d4680e701b46d88cd1021a058c0ec406d801e01cc036801d893a0072036cd47167201b403b8bcb00e65dac6e4898719a101de030801100e637240368dc303822184050809f00ee053c0a98fbd1a6a086c6938c7c80ef01fc039cd9700e6351c5c4806d1b8601dc30c8bca80ef365c6a38b3900da370ca548dd10ef201cc6e7859119a21c4c81f407380da))) (q (ReplayFast.packedGroup 6 0x12005c52f0336156c005953111a9004e008928f001254ec871400d8022003494740118012438c00080132572004427395f12555004600490e30236004493791ab00024ad45d48e7b05ea2f7c9404013a35600e400490e309fe005490b801324de0204799820d256a190c0d44013802a485c27f91ab0072002400990e2802b13fc8d5800921c622f493780231dc9004e05d8018801b4dbc00040098012019c000805f0af10026006800900290036001801124de0024947865b00ce00048d5822903f2076c006928105c60bf494b925b257200749aa86fd0c6a00dcbda83250026005c226401180be0002004d62b0003006c00492b523560044871913500024a3c02492b91d9e084c90b830714b204f408880b502c6496cac3821e8013000400890e3002a00045568011251e44d487183ff1146212c00492b9011646aa004c0110cb65d348d58001155a0044947913507fe228c425801b21c600bc4898115001214c4790816300b9002689a801121c600bc0008aad251e0ffc44c936b0cb6006c90b824702f22f847bb4001a35644d400083012502002400d4001803e00448d59371008a4ad489a90e3005e244c424882d101a008495c8a3d000213f4b0d92b0804346ac00890e3226a4dc405292b4803f0044026401ba4de44d400890e3027603e48d54011a26a020401092b5002200f494b8641003649bc00f91aa803744d40408021256a004401e9297041a22f48d59217006a006c08a8025122638ac2a48e70803722f490b9135010200841068011007a4a5c038801b0816327c955830d00a1009689a91ab006a22f490b808100424ad4008803d252e083408a925b122638ac4d982071085004689a928f0a020042010c2412c2e49bc8d58021251d008e08d8ba8804306bc00c401f806a1d84a83401982364ad2008d13501020834008926f29b646aa008c081041a44d41fc91ab1f0a0c040089280802b4a3c8d58019226a01740b180148033007c95c8019187203d408c40198082006200fd28f2356415c451884b1296017c937400da56a4a3c00692b90c5e012c43a813d09fe44d48d58f8502620c0c07b93bf25010036025804924de050414a8874800700340018080801b021c008808701961b94043800d00060db200ec04915b1004e3e8806e800f001c00a4011801e004400986e5091607ac361802100620da2008c011002700540c394970009004600a802b0012012400981872eaa2964003817302f6058c29594971b1e014c08c806908e61e0c00686cd0076309c0e18db31b6a009457980990e260442004d371008600540b98187005605eca72938d2b9a14943008009002200140f594f700a61acc0148374802300540c39496801300241c885350a6e009c0084005800a007200dc00513190046008873280330014b4b4017802220fa00ac00501510046b7880058022005c039800480230044a4c80610382030400c8011281a018400b94b5002a36543f98061165a17940238bbe802b003c002833300c2006400b8499056e419c34d87f5112620e400d8015008601040508e8b0d4200fc22a8ab6803703040308011002e006c0478093013e5f6c7a58e8b144e3eb43e8858329ae161c2db807b02d90056055801100325e42002c01500c2004400c81c1018250341a38031000a0054563801700c252d40e0800f068e006424c86a10fea289c5e483e51126222c446883910c6217c4d6824f28d231ec3558b0b0cb609240f4828f032610740b2400580462cb4002834700320044126801f03ea00b40608aa30282108a016c01500c5008e0708005800a039c00c8347049a001431b80112e16305400a80fb0202150c74a87cf0fae1d3410181d11ef2225c34a4005831200cc016800f068e083400c8011182a007c1f884d323325c2c366864f01225c6c0ed80c90046424c1ea87b1000a3c3c3a5869306d5011e0b78cc4807f05bc667403d803200fa01bc6352f0900c6001806c805314fca72938d00a61494300978d118100860018061006e00a401080850956003c6098a83163234ec69e807d00d602cc06c881b102e215c4318031007a011c9b890e321b211440c690db18be501c9fa843d29d9011e0308029004200dc00184ab1a7a304c5418b1900d602cc007807d01b2206c42b881710c600c40ab803d8666000c609800f03d2517c11c8c5f0cb651f2018c06100522a0c007800318262c64035808504d500860308021000607ca010c0210052000c0308c131506351458c806b000e352c3f481f11a750086010800d006d00860108061166e000c6168a9b00d6015440d883100c22a6c59b806b179210746678a07077206440ef4021982e018475a8003001e2e4480f972106ee55341dc803101aa206441a855f004100c6030806b133e514a014c003001e01840188047066600f40df8029185a2a6c59b8bc900d6015440e889107be0ebc667402980c200f40df80470666000c0078037095600a402b8059009e207444885c107bd013e007804f01a9015e01480370956018401e81bf008e0ccc001800f00ae1d2402d83df1126207c02a804f2f55016e1cb8065074d015e001836d008d00a601b84ab00c200f40df80470006297c549805706da0ccc007807514f20ebc1ef888b10c600a202bc4ab15262a445298a5f0006003c5508fd70b52224c44585951072) (q (ReplayFast.packedGroup 1 0x4003800314ad000600490e300224a3c000803d252d0006001800921c600449479617256a003495c87590002190400984e30a2a4aac374800b0bc6) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36183 : (runProg 6 (evenMask 217) (s36183,get4 s36183 0) p36183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h44 h70 h76 h82 h86 h88 h90 h96 h100 h102 h108 h118 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z6500,(R u1 Z3 1)⟩,⟨Z963,(R (R Z4570 u36 36) u100 100),(R (R Z7292 u82 82) u118 118),Z963⟩,⟨(R Z1736 u36 36),(R Z5232 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2525 113),Z5818,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3585,Z6691,(R Z190 u100 100)⟩,⟨(R u22 (R Z1102 u6 6) 22),(R (R Z4839 u36 36) u100 100),(R (R Z7520 u88 88) u118 118),(R u22 (R Z1102 u6 6) 22)⟩,⟨Z2024,(R (R Z5472 u36 36) u100 100),Z2024,Z2024⟩,⟨(R Z2699 u100 100),Z5994,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3791,(R Z7037 u82 82),(R u65 Z450 65)⟩,⟨Z1305,(R (R Z4973 u76 76) u90 90),Z7715,Z1305⟩,⟨(R u44 Z2151 44),(R (R Z5599 u96 96) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2953 113),(R Z6184 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4118 u76 76),(R Z7185 u82 82),(R u70 Z714 70)⟩,⟨Z1481,(R Z5062 u96 96),Z1481,Z1481⟩,⟨Z2344,(R Z5747 u96 96),Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z6350 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,Z6555,(R u65 Z28 65)⟩,⟨Z980,Z4622,Z7346,Z980⟩,⟨(R Z1813 u100 100),(R Z5267 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2542 49),Z5855,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3639,Z6747,(R u70 Z284 70)⟩,⟨Z1181,(R (R Z4867 u36 36) u100 100),(R Z7548 u88 88),Z1181⟩,⟨(R Z2051 u36 36),(R (R Z5510 u90 90) u96 96),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u22 Z2769 22),Z6026,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3843,(R Z7080 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5006 u76 76) u96 96),(R Z7768 u118 118),Z1376⟩,⟨(R Z2183 u108 108),Z5637,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2991,(R Z6210 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R (R Z7207 u82 82) u88 88),(R u79 Z743 79)⟩,⟨(R u22 Z1505 22),(R Z5108 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2364,(R (R Z5763 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3199,(R Z6386 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3465,Z6591,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1016,Z4710,(R Z7442 u118 118),Z1016⟩,⟨(R Z1919 u102 102),Z5298,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2597 49),Z5883,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3689,Z6768,(R u79 Z335 79)⟩,⟨Z1202,(R (R Z4912 u76 76) u102 102),(R Z7586 u118 118),Z1202⟩,⟨Z2084,(R (R Z5540 u90 90) u96 96),Z2084,Z2084⟩,⟨Z2855,Z6124,Z2855,Z2855⟩⟩,⟨⟨(R u44 Z585 44),Z3885,Z7100,(R u44 Z585 44)⟩,⟨Z1401,(R (R Z5022 u76 76) u102 102),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R (R (R Z5711 u36 36) u96 96) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6240 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4456,(R Z7229 u82 82),(R u15 Z761 15)⟩,⟨Z1536,(R (R Z5149 u36 36) u100 100),Z1536,Z1536⟩,⟨Z2390,(R (R Z5779 u36 36) u100 100),Z2390,Z2390⟩,⟨(R u63 Z3235 63),Z6411,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z6626,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),Z4760,(R Z7502 u88 88),(R Z1071 u86 86)⟩,⟨Z1978,(R (R Z5455 u96 96) u102 102),Z1978,Z1978⟩,⟨(R Z2670 u36 36),Z5968,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u70 Z390 70),Z3739,(R Z6803 u88 88),(R u70 Z390 70)⟩,⟨Z1289,(R Z4933 u76 76),Z7667,Z1289⟩,⟨Z2135,(R Z5559 u90 90),Z2135,Z2135⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),Z6158,(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z669,(R Z4072 u76 76),Z7144,Z669⟩,⟨Z1429,(R Z5040 u76 76),Z1429,Z1429⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5728 u96 96),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u44 Z3091 44),(R Z6294 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4526 u96 96),(R Z7253 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1628,Z5179,Z1628,Z1628⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5797 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3262 127),Z6460,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z6526 u118 118),(R u1 Z8 1)⟩,⟨Z967,(R (R Z4578 u36 36) u100 100),(R Z7308 u88 88),Z967⟩,⟨(R (R Z1761 u100 100) u102 102),Z5245,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z5824,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3613,Z6700,(R u1 Z213 1)⟩,⟨Z1142,(R Z4855 u96 96),(R Z7524 u88 88),Z1142⟩,⟨Z2029,Z5486,Z2029,Z2029⟩,⟨(R u49 Z2719 49),Z5999,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z472,Z3795,(R Z7041 u82 82),Z472⟩,⟨Z1311,(R (R Z4978 u76 76) u90 90),(R Z7728 u118 118),Z1311⟩,⟨Z2155,(R Z5606 u96 96),Z2155,Z2155⟩,⟨Z2961,(R Z6192 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z720,Z4158,(R Z7191 u82 82),Z720⟩,⟨Z1492,(R Z5091 u96 96),Z1492,Z1492⟩,⟨Z2350,(R Z5751 u96 96),Z2350,Z2350⟩,⟨(R u127 Z3154 127),(R Z6360 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R Z6562 u118 118),(R u65 Z32 65)⟩,⟨Z984,Z4638,(R Z7399 u88 88),Z984⟩,⟨Z1871,(R (R Z5271 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2546 49),Z5859,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z3645,(R Z6751 u82 82),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨(R u22 Z1186 22),(R Z4874 u102 102),(R Z7553 u88 88),(R u22 Z1186 22)⟩,⟨(R Z2056 u36 36),(R Z5519 u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6104 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z512,Z3854,(R Z7085 u88 88),Z512⟩,⟨Z1387,(R (R Z5010 u76 76) u96 96),(R Z7801 u118 118),Z1387⟩,⟨Z2187,(R Z5656 u96 96),Z2187,Z2187⟩,⟨Z3002,(R Z6219 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4378 u90 90) u96 96),(R (R Z7212 u82 82) u88 88),(R u79 Z748 79)⟩,⟨(R u22 Z1509 22),(R Z5114 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2368,(R (R Z5767 u36 36) u100 100),Z2368,Z2368⟩,⟨Z3203,(R Z6391 u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z6598,(R u1 Z91 1)⟩,⟨(R Z1020 u82 82),Z4724,(R Z7472 u118 118),(R Z1020 u82 82)⟩,⟨Z1925,Z5307,Z1925,Z1925⟩,⟨(R u113 Z2621 113),Z5906,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3697,(R Z6777 u118 118),(R u79 Z344 79)⟩,⟨Z1248,(R Z4918 u76 76),Z7617,Z1248⟩,⟨Z2108,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2108,Z2108⟩,⟨Z2872,Z6132,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z622 15),(R Z4008 u96 96),Z7111,(R u15 Z622 15)⟩,⟨Z1405,(R (R Z5026 u76 76) u102 102),Z1405,Z1405⟩,⟨(R u44 Z2245 44),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3051 127),Z6256,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4470 u96 96),(R (R Z7236 u82 82) u118 118),(R u15 Z765 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5153 u36 36) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2397,(R (R Z5783 u36 36) u100 100),Z2397,Z2397⟩,⟨(R u63 Z3242 63),Z6423,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z147,Z3542,Z6639,Z147⟩,⟨(R u22 Z1077 22),Z4781,(R Z7506 u88 88),(R u22 Z1077 22)⟩,⟨Z1990,(R Z5460 u96 96),Z1990,Z1990⟩,⟨Z2678,(R Z5975 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z406,Z3747,Z6818,Z406⟩,⟨Z1293,(R (R Z4955 u76 76) u96 96),Z7672,Z1293⟩,⟨(R u44 Z2139 44),(R Z5568 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2920 49),(R Z6164 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z694,(R (R Z4078 u76 76) u96 96),Z7157,Z694⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5044 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2304,(R Z5734 u96 96),Z2304,Z2304⟩,⟨Z3106,Z6306,Z3106,Z3106⟩⟩,⟨⟨Z917,(R Z4544 u96 96),(R (R Z7263 u82 82) u118 118),Z917⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5211 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u44 Z2467 44),(R Z5802 u102 102),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3267 63),Z6479,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3363,Z6534,(R u65 Z19 65)⟩,⟨Z972,(R (R Z4584 u36 36) u100 100),(R Z7312 u88 88),Z972⟩,⟨Z1783,Z5255,Z1783,Z1783⟩,⟨(R u113 Z2533 113),Z5835,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3617,Z6706,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1167,(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z7530 u88 88),Z1167⟩,⟨Z2034,Z5496,Z2034,Z2034⟩,⟨(R u113 Z2744 113),Z6008,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z482,Z3813,(R Z7046 u82 82),Z482⟩,⟨Z1355,(R Z4984 u76 76),Z7733,Z1355⟩,⟨Z2169,(R (R Z5613 u36 36) u100 100),Z2169,Z2169⟩,⟨Z2977,(R Z6198 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4214 u36 36) u100 100),(R Z7199 u82 82),(R u15 Z731 15)⟩,⟨Z1496,Z5095,Z1496,Z1496⟩,⟨Z2356,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2356,Z2356⟩,⟨(R u127 Z3165 127),(R Z6367 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,Z6568,(R u1 Z38 1)⟩,⟨Z988,Z4658,(R Z7403 u88 88),Z988⟩,⟨Z1892,(R (R Z5275 u36 36) u100 100),Z1892,Z1892⟩,⟨(R u49 Z2550 49),Z5863,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3661,(R Z6755 u82 82),(R u15 Z308 15)⟩,⟨(R u22 Z1193 22),Z4890,(R (R Z7562 u88 88) u118 118),(R u22 Z1193 22)⟩,⟨Z2076,(R Z5525 u90 90),Z2076,Z2076⟩,⟨(R u127 Z2837 127),(R Z6114 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R Z7091 u88 88),(R u79 Z551 79)⟩,⟨Z1393,(R (R (R Z5014 u36 36) u76 76) u100 100),Z7831,Z1393⟩,⟨(R u44 Z2197 44),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3012,(R Z6224 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z752 79),(R Z4406 u90 90),(R Z7216 u82 82),(R u79 Z752 79)⟩,⟨Z1513,Z5137,Z1513,Z1513⟩,⟨Z2375,(R (R Z5771 u36 36) u100 100),Z2375,Z2375⟩,⟨Z3222,(R Z6398 u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z6607,(R u1 Z104 1)⟩,⟨(R u22 Z1025 22),(R (R Z4740 u76 76) u96 96),(R Z7490 u88 88),(R u22 Z1025 22)⟩,⟨Z1930,(R (R Z5420 u90 90) u96 96),Z1930,Z1930⟩,⟨(R u113 Z2632 113),(R Z5947 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z372,Z3704,(R Z6791 u118 118),Z372⟩,⟨Z1260,(R Z4924 u76 76),(R Z7641 u118 118),Z1260⟩,⟨Z2113,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2113,Z2113⟩,⟨Z2881,Z6139,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z646 79),Z4022,Z7122,(R u79 Z646 79)⟩,⟨Z1409,(R Z5030 u76 76),Z1409,Z1409⟩,⟨(R u44 Z2252 44),(R (R Z5719 u96 96) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3063 127),Z6272,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4498,(R Z7240 u82 82),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,(R (R Z5787 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z6438,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3553,Z6659,(R Z164 u36 36)⟩,⟨(R u22 Z1083 22),Z4809,(R Z7511 u88 88),(R u22 Z1083 22)⟩,⟨Z2006,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2006,Z2006⟩,⟨Z2686,Z5980,Z2686,Z2686⟩⟩,⟨⟨Z429,Z3761,Z6832,Z429⟩,⟨Z1297,(R Z4963 u76 76),Z7691,Z1297⟩,⟨Z2143,(R Z5576 u90 90),Z2143,Z2143⟩,⟨(R u49 Z2929 49),(R Z6172 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4090 u76 76),Z7169,(R u70 Z702 70)⟩,⟨Z1452,(R Z5049 u76 76),Z1452,Z1452⟩,⟨Z2319,(R Z5739 u96 96),Z2319,Z2319⟩,⟨(R (R Z3120 u108 108) u128 128),Z6315,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z941,(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7275 u82 82),Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5219,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2504 u128 128),(R Z5807 u102 102),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u63 Z3271 63),(R Z6488 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,Z6543,(R u65 Z23 65)⟩,⟨Z976,(R Z4596 u102 102),(R Z7319 u88 88),Z976⟩,⟨(R Z1789 u36 36),(R Z5263 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2537 113),Z5848,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,(R Z6731 u82 82),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z4863 u36 36) u100 100),(R Z7539 u88 88),(R Z1176 u88 88)⟩,⟨Z2044,Z5504,Z2044,Z2044⟩,⟨(R u22 Z2757 22),Z6019,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z492,Z3830,(R Z7054 u88 88),Z492⟩,⟨Z1369,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z7758,Z1369⟩,⟨Z2179,Z5625,Z2179,Z2179⟩,⟨Z2986,(R Z6203 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z737 15),Z4250,(R (R Z7203 u82 82) u88 88),(R u15 Z737 15)⟩,⟨Z1501,(R Z5103 u90 90),Z1501,Z1501⟩,⟨Z2360,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2360,Z2360⟩,⟨Z3183,(R Z6374 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z6578,(R u1 Z45 1)⟩,⟨Z995,Z4680,(R (R Z7409 u88 88) u118 118),Z995⟩,⟨Z1911,Z5286,Z1911,Z1911⟩,⟨(R u113 Z2575 113),Z5870,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3677,(R (R Z6762 u82 82) u118 118),(R u15 Z320 15)⟩,⟨(R u22 Z1197 22),Z4901,(R (R Z7566 u88 88) u118 118),(R u22 Z1197 22)⟩,⟨(R Z2080 u102 102),(R (R Z5535 u90 90) u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2847 127),Z6119,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z562 u76 76),Z3878,Z7095,(R Z562 u76 76)⟩,⟨Z1397,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1397,Z1397⟩,⟨Z2231,(R (R Z5671 u36 36) u100 100),Z2231,Z2231⟩,⟨(R Z3016 u90 90),(R Z6230 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z757 79),Z4422,(R (R Z7225 u82 82) u118 118),(R u79 Z757 79)⟩,⟨(R u22 Z1517 22),(R Z5145 u96 96),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2381,(R (R Z5775 u36 36) u100 100),Z2381,Z2381⟩,⟨(R (R Z3227 u118 118) u128 128),Z6404,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,Z6619,(R u65 Z118 65)⟩,⟨Z1064,(R Z4747 u76 76),(R Z7498 u88 88),Z1064⟩,⟨Z1938,(R Z5428 u90 90),Z1938,Z1938⟩,⟨(R u113 Z2636 113),(R Z5962 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z378,Z3729,(R Z6796 u88 88),Z378⟩,⟨(R Z1283 u90 90),(R Z4929 u76 76),Z7648,(R Z1283 u90 90)⟩,⟨Z2130,(R (R Z5553 u90 90) u102 102),Z2130,Z2130⟩,⟨Z2885,Z6147,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z657 79),Z4040,Z7131,(R u79 Z657 79)⟩,⟨Z1413,(R Z5036 u76 76),Z1413,Z1413⟩,⟨(R u44 Z2261 44),(R (R Z5723 u96 96) u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3085 44),(R Z6286 u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4510,(R Z7245 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5169,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5793 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6446,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z173,Z3572,(R Z6666 u118 118),Z173⟩,⟨(R u22 Z1091 22),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z7515 u88 88),(R u22 Z1091 22)⟩,⟨Z2015,(R (R Z5468 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2695,Z5988,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z441 65),Z3765,Z6866,(R u65 Z441 65)⟩,⟨Z1301,(R (R (R Z4968 u76 76) u90 90) u96 96),Z7698,Z1301⟩,⟨(R u44 Z2147 44),(R Z5583 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2943 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4106 u76 76),(R Z7176 u82 82),(R u70 Z708 70)⟩,⟨Z1471,(R Z5053 u76 76),Z1471,Z1471⟩,⟨Z2329,(R Z5743 u96 96),Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z6338,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z950,(R (R Z4564 u36 36) u100 100),(R (R Z7288 u82 82) u118 118),Z950⟩,⟨Z1712,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2514 49),(R Z5814 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z6495,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,Z6507,(R u1 Z4 1)⟩,⟨Z964,(R (R Z4572 u36 36) u100 100),(R Z7293 u88 88),Z964⟩,⟨Z1737,(R Z5234 u90 90),Z1737,Z1737⟩,⟨(R u113 Z2526 113),Z5819,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3586,(R Z6694 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1129,(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z7521 u88 88),Z1129⟩,⟨Z2025,(R Z5477 u102 102),Z2025,Z2025⟩,⟨Z2700,Z5995,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z452 65),Z3792,(R Z7038 u82 82),(R u65 Z452 65)⟩,⟨Z1306,(R (R Z4975 u76 76) u90 90),(R Z7716 u118 118),Z1306⟩,⟨(R u44 Z2152 44),(R Z5600 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2955 113),(R Z6186 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4134 u90 90),(R (R Z7186 u82 82) u118 118),(R u70 Z715 70)⟩,⟨Z1482,(R (R Z5063 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2345,(R Z5748 u96 96),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R Z6352 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3405,Z6556,(R u65 Z29 65)⟩,⟨Z981,Z4626,Z7350,Z981⟩,⟨(R Z1814 u100 100),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2543 49),Z5856,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3641,(R Z6748 u82 82),(R (R u70 Z294 70) u86 86)⟩,⟨(R u22 Z1183 22),(R Z4868 u102 102),(R Z7549 u88 88),(R u22 Z1183 22)⟩,⟨(R Z2052 u36 36),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u22 Z2773 22),Z6028,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3847,(R Z7082 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1377,(R (R Z5007 u76 76) u96 96),(R Z7774 u118 118),Z1377⟩,⟨(R Z2184 u108 108),Z5639,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2992,(R Z6211 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z744 79),Z4358,(R (R Z7208 u82 82) u88 88),(R u79 Z744 79)⟩,⟨Z1506,(R Z5110 u90 90),Z1506,Z1506⟩,⟨Z2365,(R (R Z5764 u36 36) u100 100),Z2365,Z2365⟩,⟨Z3200,(R Z6387 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3488,(R Z6594 u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4716,Z7443,(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1920 u102 102),Z5299,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2598 49),(R Z5886 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3690,Z6769,(R u79 Z340 79)⟩,⟨Z1207,(R Z4914 u76 76),Z7587,Z1207⟩,⟨Z2104,(R (R Z5541 u90 90) u96 96),Z2104,Z2104⟩,⟨Z2859,Z6128,Z2859,Z2859⟩⟩,⟨⟨Z586,Z3886,(R Z7105 u118 118),Z586⟩,⟨Z1402,(R (R Z5023 u76 76) u102 102),Z1402,Z1402⟩,⟨(R Z2240 u108 108),(R (R (R Z5712 u36 36) u96 96) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),Z6244,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4458,(R Z7231 u82 82),(R u15 Z762 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5150 u36 36) u100 100),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2393,(R (R Z5780 u36 36) u100 100),Z2393,Z2393⟩,⟨(R u63 Z3237 63),Z6412,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z6628,(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),Z4772,(R Z7503 u88 88),(R Z1072 u86 86)⟩,⟨Z1980,(R Z5456 u96 96),Z1980,Z1980⟩,⟨(R Z2671 u36 36),Z5970,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u70 Z392 70),Z3742,(R (R Z6804 u88 88) u118 118),(R u70 Z392 70)⟩,⟨Z1290,(R Z4934 u76 76),Z7669,Z1290⟩,⟨Z2136,(R Z5562 u90 90),Z2136,Z2136⟩,⟨(R (R Z2910 u88 88) u128 128),Z6159,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z671,(R Z4074 u76 76),Z7146,Z671⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5041 u76 76),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5730 u96 96),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3093,Z6298,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4538 u96 96),(R Z7254 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1629,Z5187,Z1629,Z1629⟩,⟨Z2454,(R Z5798 u102 102),Z2454,Z2454⟩,⟨(R (R u127 Z3263 127) u128 128),Z6468,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R Z6527 u118 118),(R u1 Z9 1)⟩,⟨Z969,(R (R Z4580 u36 36) u100 100),(R Z7309 u88 88),Z969⟩,⟨(R Z1762 u100 100),(R Z5247 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2530 113),Z5825,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z218 u6 6),Z3614,(R Z6702 u118 118),(R Z218 u6 6)⟩,⟨Z1150,(R Z4856 u96 96),(R Z7527 u88 88),Z1150⟩,⟨Z2030,Z5490,Z2030,Z2030⟩,⟨(R u113 Z2738 113),Z6000,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z475,Z3797,(R Z7042 u82 82),Z475⟩,⟨Z1314,(R (R Z4980 u76 76) u96 96),(R Z7730 u118 118),Z1314⟩,⟨Z2156,(R Z5607 u96 96),Z2156,Z2156⟩,⟨Z2965,(R Z6194 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z726 15),Z4168,(R Z7192 u82 82),(R u15 Z726 15)⟩,⟨Z1493,(R (R Z5092 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2351,(R Z5752 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z6362 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z6563 u118 118),(R u65 Z34 65)⟩,⟨Z985,Z4646,(R Z7400 u88 88),Z985⟩,⟨Z1873,(R (R Z5272 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u49 Z2547 49),Z5860,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z3647,(R Z6752 u82 82),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1190,Z4876,(R (R Z7555 u88 88) u118 118),Z1190⟩,⟨Z2064,(R Z5520 u90 90),Z2064,Z2064⟩,⟨(R u63 Z2815 63),Z6107,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3860,(R Z7087 u88 88),(R u15 Z518 15)⟩,⟨Z1389,(R (R Z5011 u76 76) u96 96),(R Z7806 u118 118),Z1389⟩,⟨(R Z2188 u108 108),(R Z5659 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3003,(R Z6220 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4386 u90 90) u102 102),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u79 Z749 79)⟩,⟨Z1510,Z5120,Z1510,Z1510⟩,⟨Z2369,(R (R Z5768 u36 36) u100 100),Z2369,Z2369⟩,⟨Z3209,(R Z6392 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z6600,(R u1 Z92 1)⟩,⟨(R Z1021 u88 88),Z4730,(R Z7486 u118 118),(R Z1021 u88 88)⟩,⟨Z1926,Z5309,Z1926,Z1926⟩,⟨(R u113 Z2622 113),Z5911,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3699,(R Z6779 u88 88),(R u79 Z346 79)⟩,⟨Z1251,(R Z4919 u76 76),(R Z7632 u118 118),Z1251⟩,⟨Z2109,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2109,Z2109⟩,⟨Z2875,Z6134,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4010 u36 36) u100 100),(R Z7116 u118 118),(R u15 Z630 15)⟩,⟨Z1406,(R (R Z5027 u76 76) u102 102),Z1406,Z1406⟩,⟨(R u44 Z2246 44),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3056 127),Z6260,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4482,(R Z7237 u82 82),(R u15 Z766 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5154 u36 36) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2398 u102 102),(R (R Z5784 u36 36) u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3244 63),Z6424,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z158,Z3543,Z6643,Z158⟩,⟨(R u22 Z1078 22),(R Z4802 u96 96),(R Z7508 u88 88),(R u22 Z1078 22)⟩,⟨Z2001,(R Z5461 u96 96),Z2001,Z2001⟩,⟨Z2680,(R Z5976 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z414 1),Z3756,Z6822,(R u1 Z414 1)⟩,⟨Z1294,(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z7683 u118 118),Z1294⟩,⟨(R u44 Z2140 44),(R Z5569 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2921 49),Z6166,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z4081 u36 36) u76 76) u100 100),Z7159,(R Z695 u6 6)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5045 u76 76),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2312,(R Z5735 u96 96),Z2312,Z2312⟩,⟨Z3112,Z6310,Z3112,Z3112⟩⟩,⟨⟨Z922,(R Z4546 u96 96),(R Z7264 u82 82),Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5212 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R Z5803 u102 102),Z2478,Z2478⟩,⟨(R u63 Z3268 63),Z6483,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3365,Z6535,(R u65 Z20 65)⟩,⟨Z973,(R (R Z4586 u36 36) u100 100),(R Z7313 u88 88),Z973⟩,⟨(R Z1786 u36 36),(R (R (R Z5258 u36 36) u96 96) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2534 113),Z5839,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3618,(R Z6710 u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1168,(R (R Z4860 u36 36) u100 100),(R Z7532 u88 88),Z1168⟩,⟨Z2038,Z5497,Z2038,Z2038⟩,⟨(R u113 Z2745 113),Z6015,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z483,Z3823,(R Z7050 u82 82),Z483⟩,⟨Z1356,(R Z4987 u76 76),(R Z7739 u118 118),Z1356⟩,⟨Z2170,(R (R Z5614 u36 36) u100 100),Z2170,Z2170⟩,⟨Z2978,(R Z6199 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z732 15),Z4226,(R (R Z7200 u82 82) u118 118),(R u15 Z732 15)⟩,⟨Z1497,Z5097,Z1497,Z1497⟩,⟨Z2357,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2357,Z2357⟩,⟨(R u127 Z3166 127),(R Z6368 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z6570,(R u1 Z39 1)⟩,⟨Z989,Z4660,(R Z7404 u88 88),Z989⟩,⟨Z1893,(R (R Z5276 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u49 Z2551 49),Z5867,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3663,(R Z6756 u82 82),(R u15 Z309 15)⟩,⟨(R u22 Z1194 22),Z4891,(R Z7563 u88 88),(R u22 Z1194 22)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5531 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),(R Z6115 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3868,(R Z7092 u88 88),(R u79 Z555 79)⟩,⟨Z1394,(R (R (R Z5015 u36 36) u76 76) u100 100),Z7839,Z1394⟩,⟨(R u44 Z2198 44),(R (R Z5665 u36 36) u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3013 u90 90),(R (R Z6226 u82 82) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4408 u90 90),(R Z7217 u82 82),(R u79 Z753 79)⟩,⟨(R u22 Z1514 22),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2377,(R (R Z5772 u36 36) u100 100),Z2377,Z2377⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z6399 u88 88),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,Z6608,(R u65 Z115 65)⟩,⟨Z1037,(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7491 u88 88),Z1037⟩,⟨Z1932,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1932,Z1932⟩,⟨(R u113 Z2633 113),Z5958,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z374 u6 6),Z3706,(R Z6793 u88 88),(R Z374 u6 6)⟩,⟨Z1273,(R (R Z4926 u76 76) u96 96),Z7642,Z1273⟩,⟨Z2115,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2115,Z2115⟩,⟨Z2882,Z6140,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z647 79),Z4024,(R Z7126 u118 118),(R u79 Z647 79)⟩,⟨Z1410,(R Z5032 u76 76),Z1410,Z1410⟩,⟨(R u44 Z2254 44),(R (R Z5720 u96 96) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3068,Z6279,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z788 79),Z4500,(R Z7241 u82 82),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5159 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5788 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6439,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3555,Z6660,(R Z165 u36 36)⟩,⟨(R u22 Z1085 22),Z4810,(R Z7512 u88 88),(R u22 Z1085 22)⟩,⟨Z2007,(R (R Z5465 u36 36) u100 100),Z2007,Z2007⟩,⟨Z2688,Z5982,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z6836,(R u65 Z434 65)⟩,⟨Z1298,(R Z4964 u76 76),Z7693,Z1298⟩,⟨Z2144,(R Z5577 u90 90),Z2144,Z2144⟩,⟨(R u49 Z2930 49),(R Z6174 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4096 u76 76),Z7171,(R u70 Z705 70)⟩,⟨Z1464,(R Z5050 u76 76),Z1464,Z1464⟩,⟨Z2321,(R Z5740 u96 96),Z2321,Z2321⟩,⟨(R (R Z3122 u108 108) u128 128),Z6319,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨Z943,(R (R (R Z4556 u36 36) u100 100) u102 102),(R (R Z7276 u82 82) u118 118),Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5222 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5811 u102 102),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u63 Z3272 63),Z6490,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z6546,(R u65 Z24 65)⟩,⟨Z977,(R Z4606 u102 102),Z7332,Z977⟩,⟨Z1791,(R Z5264 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2538 113),Z5851,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3633,(R Z6734 u88 88),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z4864 u36 36) u100 100),(R Z7542 u88 88),(R Z1177 u88 88)⟩,⟨Z2045,Z5505,Z2045,Z2045⟩,⟨Z2761,(R Z6022 u118 118),Z2761,Z2761⟩⟩,⟨⟨Z503,Z3831,Z7057,Z503⟩,⟨Z1370,(R (R (R Z5003 u76 76) u96 96) u102 102),Z7765,Z1370⟩,⟨Z2180,Z5634,Z2180,Z2180⟩,⟨Z2988,(R Z6204 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4330 u36 36) u100 100),(R (R Z7204 u82 82) u88 88),(R u15 Z739 15)⟩,⟨(R u22 Z1502 22),(R (R Z5104 u90 90) u96 96),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2361,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2361,Z2361⟩,⟨Z3194,(R Z6375 u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3458,Z6579,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4682,Z7412,Z1004⟩,⟨Z1913,Z5289,Z1913,Z1913⟩,⟨(R (R Z2593 u82 82) u118 118),Z5871,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3680,(R Z6763 u82 82),(R u79 Z328 79)⟩,⟨(R u22 Z1198 22),(R (R Z4907 u76 76) u90 90),Z7567,(R u22 Z1198 22)⟩,⟨(R Z2081 u100 100),(R (R Z5536 u90 90) u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2849 127),Z6120,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z579,Z3879,Z7096,Z579⟩,⟨Z1398,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1398,Z1398⟩,⟨Z2235,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),Z2235,Z2235⟩,⟨(R Z3017 u90 90),(R Z6231 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z758,(R Z4426 u96 96),(R Z7226 u82 82),Z758⟩,⟨(R u22 Z1518 22),(R Z5146 u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2384,(R (R Z5776 u36 36) u100 100),Z2384,Z2384⟩,⟨(R (R Z3229 u118 118) u128 128),Z6406,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R Z6622 u118 118),(R u65 Z126 65)⟩,⟨Z1065,(R Z4749 u76 76),(R (R Z7499 u88 88) u118 118),Z1065⟩,⟨Z1941,(R Z5430 u90 90),Z1941,Z1941⟩,⟨Z2647,(R Z5963 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R Z379 u6 6),Z3732,(R Z6798 u88 88),(R Z379 u6 6)⟩,⟨(R Z1285 u90 90),(R Z4930 u76 76),(R Z7650 u118 118),(R Z1285 u90 90)⟩,⟨Z2131,(R (R Z5554 u90 90) u102 102),Z2131,Z2131⟩,⟨Z2891,Z6148,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4068 u76 76) u90 90),Z7133,(R u79 Z658 79)⟩,⟨Z1414,(R Z5037 u76 76),Z1414,Z1414⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5724 u96 96) u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3086,(R Z6287 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4514 u36 36) u96 96) u100 100),(R (R Z7246 u82 82) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5171,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5794 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),Z6448,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z179,Z3574,(R Z6667 u118 118),Z179⟩,⟨(R u22 Z1094 22),(R Z4819 u90 90),(R Z7516 u88 88),(R u22 Z1094 22)⟩,⟨Z2016,(R (R Z5469 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2696 u100 100),Z5990,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R Z6867 u118 118),(R u65 Z446 65)⟩,⟨Z1302,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z7703 u118 118),Z1302⟩,⟨(R u44 Z2148 44),(R Z5585 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2946 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4108 u76 76),(R Z7177 u82 82),(R u70 Z711 70)⟩,⟨Z1478,(R Z5054 u76 76),Z1478,Z1478⟩,⟨Z2338,(R Z5744 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z6342 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z951,(R (R Z4565 u36 36) u100 100),(R Z7289 u82 82),Z951⟩,⟨(R Z1733 u36 36),(R Z5229 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2515 49),(R Z5815 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6496,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z6512,(R u1 Z5 1)⟩,⟨Z965,(R (R Z4574 u36 36) u100 100),Z7295,Z965⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5236 u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2527 113),Z5820,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3589,(R Z6695 u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z1130,(R Z4852 u96 96),(R Z7522 u88 88),Z1130⟩,⟨Z2027,(R Z5478 u102 102),Z2027,Z2027⟩,⟨(R u49 Z2706 49),Z5996,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z459,Z3793,(R (R Z7039 u82 82) u88 88),Z459⟩,⟨Z1307,(R (R Z4976 u76 76) u90 90),Z7717,Z1307⟩,⟨Z2153,(R Z5601 u96 96),Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R Z6188 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z716,(R Z4146 u96 96),(R (R Z7188 u82 82) u88 88),Z716⟩,⟨Z1490,Z5072,Z1490,Z1490⟩,⟨Z2347,(R Z5749 u96 96),Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6354 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3408,Z6558,(R u65 Z30 65)⟩,⟨Z982,Z4630,(R Z7351 u118 118),Z982⟩,⟨(R Z1815 u100 100),(R (R Z5269 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2544 49),Z5857,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3642,(R Z6749 u82 82),(R (R u70 Z295 70) u102 102)⟩,⟨(R u22 Z1184 22),(R Z4869 u102 102),(R (R Z7550 u88 88) u118 118),(R u22 Z1184 22)⟩,⟨(R Z2053 u36 36),(R Z5514 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2774,(R Z6102 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R Z510 u90 90),Z3848,(R Z7083 u88 88),(R Z510 u90 90)⟩,⟨Z1381,(R (R Z5008 u76 76) u96 96),(R Z7780 u118 118),Z1381⟩,⟨(R Z2185 u108 108),(R (R (R Z5653 u36 36) u96 96) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,(R Z6212 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z745 79),Z4360,(R (R Z7209 u82 82) u88 88),(R u79 Z745 79)⟩,⟨Z1507,(R Z5111 u90 90),Z1507,Z1507⟩,⟨Z2366,(R (R Z5765 u36 36) u100 100),Z2366,Z2366⟩,⟨Z3201,(R Z6388 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R Z6595 u118 118),(R u65 Z70 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4718,(R Z7459 u118 118),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1922 u102 102),Z5302,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2610 49),Z5890,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3691,Z6772,(R u79 Z341 79)⟩,⟨Z1235,(R Z4916 u76 76),Z7596,Z1235⟩,⟨Z2105,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z2105,Z2105⟩,⟨Z2860,Z6130,Z2860,Z2860⟩⟩,⟨⟨Z618,Z4002,Z7106,Z618⟩,⟨Z1403,(R (R Z5024 u76 76) u102 102),Z1403,Z1403⟩,⟨Z2241,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6248,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4464,(R Z7232 u82 82),(R u15 Z763 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5151 u36 36) u100 100),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2395 u102 102),(R (R Z5781 u36 36) u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3238 63),Z6414,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z139,Z3538,Z6631,Z139⟩,⟨(R Z1074 u86 86),(R Z4773 u96 96),(R Z7504 u88 88),(R Z1074 u86 86)⟩,⟨Z1983,(R Z5458 u96 96),Z1983,Z1983⟩,⟨(R Z2672 u36 36),(R Z5973 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u70 Z394 70),Z3745,(R Z6805 u88 88),(R u70 Z394 70)⟩,⟨Z1291,(R Z4935 u76 76),Z7670,Z1291⟩,⟨(R u44 Z2137 44),(R Z5563 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z6162 u118 118),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4075 u76 76),Z7148,(R Z692 u6 6)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5042 u76 76),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2300,(R Z5732 u96 96),Z2300,Z2300⟩,⟨Z3099,Z6302,Z3099,Z3099⟩⟩,⟨⟨(R u22 Z875 22),(R Z4540 u96 96),(R (R Z7255 u82 82) u118 118),(R u22 Z875 22)⟩,⟨Z1630,Z5191,Z1630,Z1630⟩,⟨(R u44 Z2465 44),(R Z5799 u102 102),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3265 63),Z6470,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z6528 u118 118),(R u1 Z12 1)⟩,⟨Z970,(R (R Z4581 u36 36) u100 100),(R Z7310 u88 88),Z970⟩,⟨(R Z1763 u102 102),(R (R Z5248 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2531 113),Z5826,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3615,(R Z6703 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1153,(R Z4857 u96 96),(R Z7528 u88 88),Z1153⟩,⟨Z2032,Z5491,Z2032,Z2032⟩,⟨(R u113 Z2739 113),Z6003,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z478,Z3799,(R Z7043 u82 82),Z478⟩,⟨Z1341,(R (R (R Z4981 u36 36) u76 76) u100 100),Z7731,Z1341⟩,⟨Z2167,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2167,Z2167⟩,⟨Z2968,(R Z6195 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z728 15),Z4186,(R Z7193 u82 82),(R u15 Z728 15)⟩,⟨Z1494,(R Z5093 u102 102),Z1494,Z1494⟩,⟨Z2352,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z6363 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R Z6564 u118 118),Z35⟩,⟨Z986,Z4652,(R Z7401 u88 88),Z986⟩,⟨Z1874,(R (R Z5273 u36 36) u100 100),Z1874,Z1874⟩,⟨(R u49 Z2548 49),Z5861,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z3649,(R Z6753 u82 82),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨Z1191,Z4885,(R Z7556 u88 88),Z1191⟩,⟨Z2065,(R (R Z5521 u90 90) u96 96),Z2065,Z2065⟩,⟨(R u63 Z2826 63),Z6108,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R Z7088 u88 88),(R u15 Z531 15)⟩,⟨Z1390,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R Z7813 u118 118),Z1390⟩,⟨Z2189,(R Z5661 u96 96),Z2189,Z2189⟩,⟨Z3005,(R Z6222 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z750 79),(R Z4390 u90 90),(R (R Z7214 u82 82) u88 88),(R u79 Z750 79)⟩,⟨(R u22 Z1511 22),(R Z5127 u96 96),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2370,(R (R Z5769 u36 36) u100 100),Z2370,Z2370⟩,⟨Z3210,(R (R Z6394 u88 88) u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,Z6603,(R u1 Z101 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4733 u76 76),(R Z7488 u118 118),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1927,Z5311,Z1927,Z1927⟩,⟨(R u113 Z2623 113),Z5915,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z349,Z3701,Z6781,Z349⟩,⟨Z1254,(R Z4920 u76 76),Z7636,Z1254⟩,⟨Z2110,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2110,Z2110⟩,⟨Z2878,Z6135,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4012 u36 36) u100 100),Z7118,(R u15 Z634 15)⟩,⟨Z1407,(R (R Z5028 u76 76) u102 102),Z1407,Z1407⟩,⟨(R u44 Z2248 44),(R (R Z5717 u96 96) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3061 127),Z6264,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4486,(R Z7238 u82 82),(R u15 Z767 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z5155 u36 36) u100 100),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),(R (R Z5785 u36 36) u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3247 63),Z6428,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z162,Z3547,(R Z6647 u118 118),Z162⟩,⟨(R u22 Z1080 22),(R (R Z4803 u36 36) u100 100),(R Z7509 u88 88),(R u22 Z1080 22)⟩,⟨Z2002,(R Z5462 u96 96),Z2002,Z2002⟩,⟨Z2682,Z5978,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z415 1),Z3758,Z6826,(R u1 Z415 1)⟩,⟨Z1295,(R Z4958 u76 76),(R Z7685 u118 118),Z1295⟩,⟨Z2141,(R Z5571 u90 90),Z2141,Z2141⟩,⟨(R u49 Z2926 49),Z6168,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z696 u6 6),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7162,(R Z696 u6 6)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5046 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2317,(R Z5736 u96 96),Z2317,Z2317⟩,⟨(R (R Z3118 u108 108) u128 128),Z6311,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z938,(R Z4548 u96 96),(R Z7268 u82 82),Z938⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5214,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5805 u102 102),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u63 Z3269 63),(R Z6486 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3368,Z6539,(R u65 Z21 65)⟩,⟨Z974,(R (R Z4588 u36 36) u100 100),(R Z7317 u88 88),Z974⟩,⟨(R Z1787 u36 36),(R (R Z5259 u96 96) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2535 113),Z5840,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R Z6711 u118 118),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z4861 u36 36) u100 100),(R Z7536 u88 88),Z1171⟩,⟨Z2039,Z5499,Z2039,Z2039⟩,⟨(R Z2750 u118 118),Z6016,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z484,Z3827,(R (R Z7051 u82 82) u118 118),Z484⟩,⟨Z1364,(R Z4989 u76 76),Z7742,Z1364⟩,⟨Z2171,(R (R Z5615 u36 36) u100 100),Z2171,Z2171⟩,⟨Z2981,(R Z6200 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z734 15),Z4242,(R Z7201 u82 82),(R u15 Z734 15)⟩,⟨Z1499,Z5098,Z1499,Z1499⟩,⟨Z2358,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2358,Z2358⟩,⟨Z3175,(R Z6370 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z6571,(R u1 Z43 1)⟩,⟨Z990,Z4668,(R Z7407 u88 88),Z990⟩,⟨Z1894,(R Z5279 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2569 113),Z5868,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3665,(R Z6757 u82 82),(R u15 Z315 15)⟩,⟨(R u22 Z1195 22),Z4892,(R (R Z7564 u88 88) u118 118),(R u22 Z1195 22)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),(R Z6116 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3874,(R (R Z7093 u88 88) u118 118),(R u79 Z556 79)⟩,⟨Z1395,(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z7849 u118 118),Z1395⟩,⟨Z2229,(R (R Z5669 u36 36) u100 100),Z2229,Z2229⟩,⟨(R Z3014 u90 90),(R (R Z6227 u82 82) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4410 u90 90),(R Z7218 u82 82),(R u79 Z754 79)⟩,⟨(R u22 Z1515 22),(R Z5141 u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2378,(R (R Z5773 u36 36) u100 100),Z2378,Z2378⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z6400 u88 88),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,Z6615,(R u65 Z116 65)⟩,⟨Z1049,(R (R Z4742 u76 76) u102 102),(R Z7494 u88 88),Z1049⟩,⟨Z1935,(R Z5424 u90 90),Z1935,Z1935⟩,⟨(R u113 Z2634 113),Z5959,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3725,(R Z6794 u88 88),(R Z376 u6 6)⟩,⟨Z1280,(R (R (R Z4927 u36 36) u76 76) u100 100),Z7644,Z1280⟩,⟨Z2121,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2121,Z2121⟩,⟨Z2883,Z6143,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z648 79),Z4034,Z7127,(R u79 Z648 79)⟩,⟨Z1411,(R Z5033 u76 76),Z1411,Z1411⟩,⟨(R u44 Z2255 44),(R (R Z5721 u96 96) u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3071,Z6280,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z793 79),Z4502,(R Z7242 u82 82),(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5160 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6442 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3564,Z6662,(R Z166 u36 36)⟩,⟨(R u22 Z1087 22),Z4811,(R Z7513 u88 88),(R u22 Z1087 22)⟩,⟨Z2009,(R (R Z5466 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2691,Z5983,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R Z6837 u118 118),(R u65 Z437 65)⟩,⟨Z1299,(R Z4965 u76 76),(R Z7695 u118 118),Z1299⟩,⟨Z2145,(R Z5580 u90 90),Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R Z6176 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4098 u76 76),(R Z7172 u118 118),(R u70 Z706 70)⟩,⟨Z1465,(R Z5051 u76 76),Z1465,Z1465⟩,⟨Z2326,(R Z5741 u96 96),Z2326,Z2326⟩,⟨(R (R Z3123 u108 108) u128 128),Z6323,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z948,(R (R Z4560 u36 36) u100 100),(R Z7277 u82 82),Z948⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5223 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),(R Z5812 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z6492,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z6547,(R u65 Z25 65)⟩,⟨Z978,(R Z4610 u102 102),Z7340,Z978⟩,⟨Z1808,(R Z5265 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2540 113),Z5853,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,Z6735,(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R Z4865 u36 36) u100 100),(R (R Z7544 u88 88) u118 118),(R Z1179 u88 88)⟩,⟨Z2046,Z5506,Z2046,Z2046⟩,⟨Z2767,(R Z6023 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3832,Z7067,(R (R Z506 u76 76) u90 90)⟩,⟨Z1371,(R (R Z5004 u76 76) u96 96),(R Z7766 u118 118),Z1371⟩,⟨Z2181,Z5635,Z2181,Z2181⟩,⟨Z2989,(R Z6207 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4332 u36 36) u100 100),(R (R Z7205 u82 82) u88 88),(R u15 Z741 15)⟩,⟨Z1503,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1503,Z1503⟩,⟨Z2362,(R (R Z5761 u36 36) u100 100),Z2362,Z2362⟩,⟨Z3195,(R Z6379 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,Z6587,(R u65 Z63 65)⟩,⟨Z1005,Z4698,Z7423,Z1005⟩,⟨Z1917,Z5292,Z1917,Z1917⟩,⟨Z2594,Z5872,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3682,(R Z6765 u88 88),(R u79 Z331 79)⟩,⟨Z1199,(R (R Z4910 u76 76) u96 96),Z7571,Z1199⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5538 u90 90) u96 96),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z6122,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u44 Z580 44),Z3880,Z7097,(R u44 Z580 44)⟩,⟨Z1399,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1399,Z1399⟩,⟨(R Z2236 u108 108),(R (R (R Z5709 u36 36) u96 96) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R Z6232 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z759 15),Z4438,(R Z7227 u82 82),(R u15 Z759 15)⟩,⟨Z1519,(R Z5147 u96 96),Z1519,Z1519⟩,⟨Z2386,(R (R Z5777 u36 36) u100 100),Z2386,Z2386⟩,⟨(R u63 Z3232 63),Z6408,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,(R Z6623 u118 118),(R u65 Z127 65)⟩,⟨Z1069,(R Z4757 u96 96),(R Z7500 u88 88),Z1069⟩,⟨(R Z1948 u6 6),Z5450,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2665,(R Z5964 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u70 Z380 70),Z3733,(R Z6799 u88 88),(R u70 Z380 70)⟩,⟨(R Z1286 u90 90),(R Z4931 u76 76),Z7663,(R Z1286 u90 90)⟩,⟨Z2133,(R (R Z5555 u90 90) u102 102),Z2133,Z2133⟩,⟨(R (R Z2906 u118 118) u128 128),Z6154,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4070 u76 76),(R Z7135 u118 118),(R u79 Z659 79)⟩,⟨Z1415,(R Z5038 u76 76),Z1415,Z1415⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5725 u96 96),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u44 Z3087 44),(R Z6288 u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7247 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1617,Z5174,Z1617,Z1617⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5795 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z6452,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3575,Z6670,(R Z188 u76 76)⟩,⟨(R u22 (R Z1097 u6 6) 22),(R Z4822 u90 90),(R Z7518 u88 88),(R u22 (R Z1097 u6 6) 22)⟩,⟨Z2019,(R (R Z5470 u36 36) u100 100),Z2019,Z2019⟩,⟨(R Z2697 u100 100),Z5991,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R Z6879 u118 118),(R u65 Z447 65)⟩,⟨Z1303,(R (R (R Z4970 u76 76) u90 90) u102 102),Z7708,Z1303⟩,⟨(R u44 Z2149 44),(R Z5589 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2947 113),(R Z6182 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4110 u76 76),(R Z7178 u82 82),(R u70 Z712 70)⟩,⟨Z1479,(R Z5055 u76 76),Z1479,Z1479⟩,⟨Z2342,(R Z5745 u96 96),Z2342,Z2342⟩,⟨(R u63 Z3136 63),(R Z6343 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z960,(R (R Z4566 u36 36) u100 100),(R (R Z7290 u82 82) u118 118),Z960⟩,⟨(R Z1734 u36 36),(R Z5230 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2518 49),(R Z5816 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z6498,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z6519,(R u1 Z6 1)⟩,⟨Z966,(R (R Z4576 u36 36) u100 100),Z7296,Z966⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5237 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),Z5822,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3591,(R Z6696 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨Z1141,(R Z4853 u96 96),(R Z7523 u88 88),Z1141⟩,⟨Z2028,Z5484,Z2028,Z2028⟩,⟨(R u49 Z2707 49),Z5998,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z471,Z3794,(R Z7040 u82 82),Z471⟩,⟨Z1308,(R (R Z4977 u76 76) u90 90),(R Z7721 u118 118),Z1308⟩,⟨Z2154,(R Z5604 u96 96),Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R Z6190 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4152 u36 36) u100 100),(R Z7190 u82 82),(R u70 Z717 70)⟩,⟨Z1491,(R Z5088 u90 90),Z1491,Z1491⟩,⟨Z2348,(R Z5750 u96 96),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z6358 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3410,Z6559,(R u65 Z31 65)⟩,⟨Z983,Z4634,Z7380,Z983⟩,⟨Z1817,(R (R Z5270 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2545 49),Z5858,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z3644,(R (R Z6750 u82 82) u88 88),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨(R u22 Z1185 22),(R Z4870 u102 102),(R Z7551 u88 88),(R u22 Z1185 22)⟩,⟨(R Z2055 u36 36),(R Z5517 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2806,(R Z6103 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3849,(R Z7084 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1382,(R (R Z5009 u76 76) u96 96),(R Z7792 u118 118),Z1382⟩,⟨(R Z2186 u108 108),(R (R Z5654 u96 96) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R Z6218 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z747 79),(R Z4374 u90 90),(R (R Z7211 u82 82) u88 88),(R u79 Z747 79)⟩,⟨(R u22 Z1508 22),(R Z5112 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2367,(R (R Z5766 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3202,(R Z6390 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R Z6596 u118 118),Z88⟩,⟨(R (R Z1019 u82 82) u88 88),Z4720,(R Z7466 u118 118),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1923,Z5304,Z1923,Z1923⟩,⟨Z2619,(R Z5898 u88 88),Z2619,Z2619⟩⟩,⟨⟨(R u79 Z343 79),Z3694,Z6776,(R u79 Z343 79)⟩,⟨Z1236,(R Z4917 u76 76),Z7604,Z1236⟩,⟨Z2107,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨Z2871,Z6131,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z621 15),(R Z4006 u96 96),Z7107,(R u15 Z621 15)⟩,⟨Z1404,(R (R Z5025 u76 76) u102 102),Z1404,Z1404⟩,⟨(R u44 Z2243 44),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3050 127),Z6255,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4466,(R Z7235 u82 82),(R u15 Z764 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5152 u36 36) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2396 u102 102),(R (R Z5782 u36 36) u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3239 63),Z6416,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z141,Z3539,Z6632,Z141⟩,⟨Z1075,(R (R Z4774 u36 36) u100 100),(R Z7505 u88 88),Z1075⟩,⟨Z1989,(R Z5459 u96 96),Z1989,Z1989⟩,⟨(R Z2673 u36 36),(R Z5974 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z404 u88 88),Z3746,Z6817,(R Z404 u88 88)⟩,⟨Z1292,(R Z4936 u76 76),(R Z7671 u118 118),Z1292⟩,⟨(R u44 Z2138 44),(R Z5567 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2912,(R Z6163 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z693 u6 6),(R Z4076 u76 76),(R Z7150 u118 118),(R Z693 u6 6)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5043 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2303,(R Z5733 u96 96),Z2303,Z2303⟩,⟨Z3101,Z6304,Z3101,Z3101⟩⟩,⟨⟨Z888,(R Z4542 u96 96),(R Z7256 u82 82),Z888⟩,⟨Z1631,(R Z5208 u90 90),Z1631,Z1631⟩,⟨(R u44 Z2466 44),(R Z5800 u102 102),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3266 63),Z6472,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z6532,(R u1 Z18 1)⟩,⟨Z971,(R (R Z4582 u36 36) u100 100),(R Z7311 u88 88),Z971⟩,⟨Z1765,Z5254,Z1765,Z1765⟩,⟨(R u113 Z2532 113),Z5827,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3616,(R Z6704 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1154,(R Z4858 u96 96),(R (R Z7529 u88 88) u118 118),Z1154⟩,⟨Z2033,Z5495,Z2033,Z2033⟩,⟨(R u113 Z2743 113),Z6007,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z481,Z3800,(R Z7044 u82 82),Z481⟩,⟨Z1343,(R (R Z4982 u76 76) u102 102),(R Z7732 u118 118),Z1343⟩,⟨Z2168,(R (R Z5610 u36 36) u100 100),Z2168,Z2168⟩,⟨Z2969,(R Z6196 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z730 15),(R Z4210 u96 96),(R Z7195 u82 82),(R u15 Z730 15)⟩,⟨Z1495,Z5094,Z1495,Z1495⟩,⟨Z2355,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R Z6364 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z6566,(R u1 Z37 1)⟩,⟨Z987,Z4654,(R Z7402 u88 88),Z987⟩,⟨Z1886,(R (R Z5274 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2549 49),Z5862,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z300,Z3651,(R Z6754 u82 82),Z300⟩,⟨Z1192,Z4886,(R Z7561 u88 88),Z1192⟩,⟨Z2066,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2066,Z2066⟩,⟨(R u127 Z2834 127),Z6110,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3862,(R Z7089 u88 88),(R u79 Z550 79)⟩,⟨Z1392,(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z7830 u118 118),Z1392⟩,⟨(R u44 Z2191 44),(R Z5662 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3008,(R Z6223 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z751 79),(R Z4394 u90 90),(R Z7215 u82 82),(R u79 Z751 79)⟩,⟨Z1512,(R (R Z5128 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2371,(R (R Z5770 u36 36) u100 100),Z2371,Z2371⟩,⟨Z3213,(R (R Z6395 u88 88) u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,Z6604,(R u1 Z103 1)⟩,⟨Z1023,(R Z4736 u76 76),(R Z7489 u88 88),Z1023⟩,⟨Z1929,(R Z5419 u90 90),Z1929,Z1929⟩,⟨(R u113 Z2624 113),Z5930,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z353,Z3703,Z6783,Z353⟩,⟨Z1259,(R (R Z4923 u76 76) u90 90),Z7640,Z1259⟩,⟨Z2112,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2112,Z2112⟩,⟨Z2880,Z6136,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z645 79),Z4018,Z7121,(R u79 Z645 79)⟩,⟨Z1408,(R Z5029 u76 76),Z1408,Z1408⟩,⟨(R u44 Z2249 44),(R (R Z5718 u96 96) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3062 127),Z6268,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4490,(R Z7239 u82 82),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5156 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2400 u102 102),(R (R Z5786 u36 36) u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3253 127),Z6436,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3551,(R Z6648 u118 118),(R Z163 u36 36)⟩,⟨(R u22 Z1081 22),Z4807,(R (R Z7510 u88 88) u118 118),(R u22 Z1081 22)⟩,⟨Z2004,(R Z5463 u96 96),Z2004,Z2004⟩,⟨Z2684,Z5979,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z426 1),Z3759,(R Z6827 u118 118),(R u1 Z426 1)⟩,⟨Z1296,(R Z4962 u76 76),Z7689,Z1296⟩,⟨Z2142,(R Z5573 u90 90),Z2142,Z2142⟩,⟨(R u49 Z2927 49),(R Z6170 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z697 u6 6),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7168 u118 118),(R Z697 u6 6)⟩,⟨Z1447,(R Z5047 u76 76),Z1447,Z1447⟩,⟨Z2318,(R Z5737 u96 96),Z2318,Z2318⟩,⟨(R Z3119 u128 128),Z6314,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z940,(R Z4550 u96 96),(R (R Z7270 u82 82) u118 118),Z940⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5217,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5806 u102 102),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u63 Z3270 63),(R Z6487 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,Z6540,(R u65 Z22 65)⟩,⟨Z975,(R Z4594 u102 102),(R (R Z7318 u88 88) u118 118),Z975⟩,⟨(R Z1788 u36 36),(R Z5260 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2536 113),Z5847,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R Z6712 u118 118),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z4862 u36 36) u100 100),(R (R Z7537 u88 88) u118 118),Z1174⟩,⟨Z2040,Z5503,Z2040,Z2040⟩,⟨Z2756,Z6018,Z2756,Z2756⟩⟩,⟨⟨Z485,Z3829,(R Z7052 u82 82),Z485⟩,⟨Z1366,(R Z4990 u76 76),Z7755,Z1366⟩,⟨Z2172,(R Z5623 u102 102),Z2172,Z2172⟩,⟨Z2984,(R Z6202 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z735 15),Z4243,(R (R Z7202 u82 82) u88 88),(R u15 Z735 15)⟩,⟨Z1500,Z5099,Z1500,Z1500⟩,⟨Z2359,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2359,Z2359⟩,⟨Z3177,(R Z6371 u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z6575,(R u1 Z44 1)⟩,⟨Z992,Z4678,(R Z7408 u88 88),Z992⟩,⟨Z1897,(R Z5282 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2570 113),Z5869,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3675,(R Z6761 u82 82),(R u15 Z318 15)⟩,⟨(R u22 Z1196 22),Z4899,(R Z7565 u88 88),(R u22 Z1196 22)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5533 u90 90) u96 96) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z6118,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3875,(R Z7094 u88 88),(R u79 Z557 79)⟩,⟨Z1396,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1396,Z1396⟩,⟨Z2230,(R (R Z5670 u36 36) u100 100),Z2230,Z2230⟩,⟨(R Z3015 u90 90),(R (R Z6228 u82 82) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4418 u90 90),(R Z7220 u82 82),(R u79 Z755 79)⟩,⟨Z1516,(R Z5144 u96 96),Z1516,Z1516⟩,⟨Z2380,(R (R Z5774 u36 36) u100 100),Z2380,Z2380⟩,⟨(R Z3226 u128 128),Z6402,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,Z6616,(R u65 Z117 65)⟩,⟨Z1063,(R Z4745 u76 76),(R Z7497 u88 88),Z1063⟩,⟨Z1936,(R Z5427 u90 90),Z1936,Z1936⟩,⟨(R u113 Z2635 113),Z5960,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z377 u6 6),Z3726,(R Z6795 u88 88),(R Z377 u6 6)⟩,⟨(R Z1282 u90 90),(R (R Z4928 u76 76) u102 102),Z7645,(R Z1282 u90 90)⟩,⟨Z2122,(R (R Z5552 u90 90) u102 102),Z2122,Z2122⟩,⟨Z2884,Z6146,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z656 79),Z4038,Z7129,(R u79 Z656 79)⟩,⟨Z1412,(R Z5034 u76 76),Z1412,Z1412⟩,⟨(R u44 Z2258 44),(R (R Z5722 u96 96) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u44 Z3079 44),Z6283,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4508,(R Z7244 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5166,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6444 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3566,Z6663,(R Z167 u36 36)⟩,⟨(R u22 Z1089 22),(R (R Z4815 u90 90) u96 96),(R Z7514 u88 88),(R u22 Z1089 22)⟩,⟨Z2010,(R (R Z5467 u36 36) u100 100),Z2010,Z2010⟩,⟨(R Z2694 u100 100),Z5984,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R Z6846 u118 118),(R u65 Z440 65)⟩,⟨Z1300,(R (R Z4966 u76 76) u90 90),Z7696,Z1300⟩,⟨Z2146,(R Z5581 u90 90),Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z707,(R Z4100 u76 76),(R (R Z7174 u82 82) u88 88),Z707⟩,⟨Z1470,(R Z5052 u76 76),Z1470,Z1470⟩,⟨Z2327,(R Z5742 u96 96),Z2327,Z2327⟩,⟨Z3124,Z6326,Z3124,Z3124⟩⟩,⟨⟨Z949,(R (R Z4562 u36 36) u100 100),(R (R Z7281 u82 82) u118 118),Z949⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5224 u90 90) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),(R Z5813 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),Z6494,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,Z6548,(R u65 Z26 65)⟩,⟨Z979,(R Z4618 u102 102),(R Z7341 u118 118),Z979⟩,⟨(R Z1812 u100 100),(R Z5266 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2541,Z5854,Z2541,Z2541⟩⟩,⟨⟨(R u70 Z275 70),Z3637,(R Z6746 u118 118),(R u70 Z275 70)⟩,⟨(R Z1180 u88 88),(R (R Z4866 u36 36) u100 100),(R Z7546 u88 88),(R Z1180 u88 88)⟩,⟨Z2050,Z5507,Z2050,Z2050⟩,⟨(R u22 Z2768 22),(R Z6024 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z507 u76 76),Z3842,Z7074,(R Z507 u76 76)⟩,⟨Z1375,(R (R Z5005 u76 76) u96 96),Z7767,Z1375⟩,⟨Z2182,Z5636,Z2182,Z2182⟩,⟨Z2990,(R Z6208 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z742 79),Z4354,(R (R Z7206 u82 82) u88 88),(R u79 Z742 79)⟩,⟨Z1504,(R (R Z5106 u90 90) u102 102),Z1504,Z1504⟩,⟨Z2363,(R (R Z5762 u36 36) u100 100),Z2363,Z2363⟩,⟨Z3196,(R Z6380 u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,Z6590,(R u65 Z65 65)⟩,⟨Z1006,Z4706,(R Z7432 u118 118),Z1006⟩,⟨(R Z1918 u102 102),Z5294,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2596 49),Z5874,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3686,Z6767,(R u79 Z334 79)⟩,⟨Z1200,(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z7576 u118 118),Z1200⟩,⟨Z2083,(R (R Z5539 u90 90) u96 96),Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6123,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u44 Z581 44),Z3881,Z7098,(R u44 Z581 44)⟩,⟨Z1400,(R (R Z5021 u76 76) u102 102),Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R (R (R Z5710 u36 36) u96 96) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6238 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4454,(R Z7228 u82 82),(R u15 Z760 15)⟩,⟨(R u22 Z1520 22),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2387,(R (R Z5778 u36 36) u100 100),Z2387,Z2387⟩,⟨(R u63 Z3234 63),Z6410,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R Z6624 u118 118),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R (R Z4758 u36 36) u100 100),(R Z7501 u88 88),(R Z1070 u86 86)⟩,⟨Z1977,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1977,Z1977⟩,⟨(R Z2668 u36 36),Z5967,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u70 Z383 70),Z3735,(R Z6802 u88 88),(R u70 Z383 70)⟩,⟨Z1287,(R Z4932 u76 76),(R Z7665 u118 118),Z1287⟩,⟨Z2134,(R (R Z5558 u90 90) u102 102),Z2134,Z2134⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),Z6155,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4071 u76 76),Z7136,(R u79 Z660 79)⟩,⟨Z1418,(R Z5039 u76 76),Z1418,Z1418⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5726 u96 96),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u44 Z3088 44),Z6292,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4522 u96 96),(R Z7249 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1627,Z5175,Z1627,Z1627⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5796 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z6456,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3578,Z6672,(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 (R Z1100 u6 6) 22),(R Z4823 u90 90),(R Z7519 u88 88),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z2022,(R (R Z5471 u36 36) u100 100),Z2022,Z2022⟩,⟨(R Z2698 u100 100),Z5992,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z449 65),Z3774,(R Z6881 u118 118),(R u65 Z449 65)⟩,⟨Z1304,(R (R Z4972 u76 76) u90 90),(R Z7710 u118 118),Z1304⟩,⟨(R u44 Z2150 44),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2952 113),(R Z6183 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z713,(R Z4116 u76 76),(R Z7181 u82 82),Z713⟩,⟨Z1480,(R Z5056 u76 76),Z1480,Z1480⟩,⟨Z2343,(R Z5746 u96 96),Z2343,Z2343⟩,⟨(R u63 Z3137 63),Z6346,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z961,(R (R Z4568 u36 36) u100 100),(R Z7291 u82 82),Z961⟩,⟨(R Z1735 u36 36),(R Z5231 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2524 49),Z5817,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z6499,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36183 ok36183)
