import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s16581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109959485259848) (lf 57349) (lf 57349)) (node (lf 11745411214) (lf 1062939679261163556) (lf 11745411214) (lf 11745411214)) (lf 15369543845) (lf 95668451278894)) (node (node (lf 2885787659) (lf 778288) (lf 2885787659) (lf 2885787659)) (node (lf 954873085387358340) (lf 1098976173398310960) (lf 954873085387358340) (lf 954873085387358340)) (lf 16443654356) (lf 79173158895632)) (node (node (lf 14161436819) (lf 107761266884616) (lf 14161436819) (lf 14161436819)) (node (lf 12322920488879339945998) (lf 14093533244) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3309867) (lf 109959484866584)) (node (node (lf 10847144907794593103878) (lf 6567788569145960087572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960977617050) (lf 134156257230956) (lf 120960977617050) (lf 120960977617050)) (lf 3285391) (lf 95665565122606))) (node (node (node (lf 7158066364012550996100) (lf 954876377143345230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094058517) (lf 129753378816036) (lf 4094058517) (lf 4094058517)) (lf 128108541542600) (lf 107214866972730)) (node (node (lf 81000834017446539126980612) (lf 945866978798223434) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486430125394151096454) (lf 114362765885488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727732019293) (lf 79173159141392)) (node (node (lf 10330320810210796666888) (lf 6272640659568023879692) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 102158438020455122562727954) (lf 13960249412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3547567) (lf 783720896786710572)) (node (node (lf 102816082665643) (lf 8707664924895688933396) (lf 102816082665643) (lf 102816082665643)) (lf 794719) (lf 3416479) (lf 95665028595758))) (node (node (node (lf 11074117765) (lf 666607518017028104) (lf 11074117765) (lf 11074117765)) (node (lf 33539064487979) (lf 891803990382575654) (lf 33539064487979) (lf 33539064487979)) (lf 110016824868412175078228012) (lf 113262784905294)) (node (node (lf 9731956871) (lf 630578718649188360) (lf 9731956871) (lf 9731956871)) (node (lf 8560226109437932765320) (lf 114361155158066) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3219847) (lf 783720896249823256)) (node (node (lf 14832328845) (lf 9395732492) (lf 14832328845) (lf 14832328845)) (node (lf 46734814781461) (lf 111063962566726) (lf 46734814781461) (lf 46734814781461)) (lf 3293515) (lf 837764096744439852)) (node (node (lf 24741897609229) (lf 1098992668220751892) (lf 24741897609229) (lf 24741897609229)) (lf 1990885) (lf 10939367448) (lf 8053686326))) (node (node (node (lf 11208417415) (lf 9932890132) (lf 11208417415) (lf 11208417415)) (node (lf 581699) (lf 11408900138) (lf 581699) (lf 581699)) (lf 7852679251) (lf 13087244384)) (node (node (lf 114908697043081) (lf 8707628889501600137224) (lf 114908697043081) (lf 114908697043081)) (node (lf 1053962173196812426) (lf 9003056040948131495986) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3522833) (lf 95665833492504)) (node (node (lf 2214797329) (lf 115458116829196) (lf 2214797329) (lf 2214797329)) (node (lf 990909030104334484) (lf 14094565458) (lf 990909030104334484) (lf 990909030104334484)) (lf 3375457) (lf 954857687324721196)) (node (node (lf 130303739125925) (lf 90163980402724) (lf 130303739125925) (lf 130303739125925)) (lf 7047258149) (lf 94564442800163) (lf 109957605851208)))) (node (node (node (node (lf 155655) (lf 116554675683404) (lf 155655) (lf 155655)) (node (lf 62125695672337) (lf 9002893903664964468772) (lf 62125695672337) (lf 62125695672337)) (lf 15638257863) (lf 107214866432054)) (node (node (lf 9597722763) (lf 111057050353724) (lf 9597722763) (lf 9597722763)) (node (lf 1630279) (lf 120952453562416) (lf 1630279) (lf 1630279)) (lf 8121147479) (lf 8043555114444149587984)) (node (node (lf 5704458261) (lf 111059801817096) (lf 5704458261) (lf 5704458261)) (node (lf 114912858267791) (lf 15838576700) (lf 114912858267791) (lf 114912858267791)) (lf 3178801) (lf 8053686296)) (node (node (lf 1368229) (lf 81367887380500) (lf 1368229) (lf 1368229)) (lf 53332555817037) (lf 3482023) (lf 900815589428756526))) (node (node (node (lf 2483101701) (lf 113257751511118) (lf 2483101701) (lf 2483101701)) (node (lf 7852154901) (lf 9003001990056021557284) (lf 7852154901) (lf 7852154901)) (lf 15906726091) (lf 116561319460940)) (node (node (lf 9731940491) (lf 1704031) (lf 9731940491) (lf 9731940491)) (node (lf 40136939708425) (lf 129756331606064) (lf 40136939708425) (lf 40136939708425)) (lf 14020088513050675347548) (lf 900799098364952592)) (node (node (lf 6107389979) (lf 7231889365801174908940) (lf 6107389979) (lf 6107389979)) (node (lf 118211795902611) (lf 115461874925636) (lf 118211795902611) (lf 118211795902611)) (lf 3260741) (lf 837764092583657516)) (node (node (lf 102816082649227) (lf 1098959680723976212) (lf 102816082649227) (lf 102816082649227)) (lf 193520556818524) (lf 3473791) (lf 95665834098734))) (node (node (node (lf 13221798021) (lf 9127583752) (lf 13221798021) (lf 13221798021)) (node (lf 102816283967642) (lf 1062940778772791334) (lf 102816283967642) (lf 102816283967642)) (lf 15906717868) (lf 116561319690324)) (node (node (lf 13892706443) (lf 666607514862911496) (lf 13892706443) (lf 13892706443)) (node (lf 1663051) (lf 107764085456946) (lf 1663051) (lf 1663051)) (lf 3318163) (lf 94563100622872)) (node (node (lf 14765211796) (lf 7453367388276404027404) (lf 14765211796) (lf 14765211796)) (node (lf 64327672045589) (lf 127556637229126) (lf 64327672045589) (lf 64327672045589)) (lf 3490127) (lf 900814490990870572)) (node (node (lf 59926403964941) (lf 120956211920916) (lf 59926403964941) (lf 59926403964941)) (lf 1990887) (lf 10939760664) (lf 8053981238))) (node (node (node (lf 1122313) (lf 882795693293994020) (lf 1122313) (lf 1122313)) (node (lf 1630403) (lf 11408998442) (lf 1630403) (lf 1630403)) (lf 16309182643) (lf 10939760760)) (node (node (lf 114358941221000) (lf 9127198728) (lf 114358941221000) (lf 114358941221000)) (node (lf 42336231399437) (lf 13153894460) (lf 42336231399437) (lf 42336231399437)) (lf 3359007) (lf 6442893336)) (node (node (lf 319523) (lf 134149814779916) (lf 319523) (lf 319523)) (node (lf 12618104422856248672278) (lf 16376266868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490145) (lf 981879284820557868)) (node (node (lf 129753983303844) (lf 1062939679261065252) (lf 129753983303844) (lf 129753983303844)) (lf 7852564549) (lf 94566053412899) (lf 927851480844189768)))) (node (node (node (node (lf 1204357) (lf 117656066375756) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 9002920925262728740900) (lf 1466419) (lf 1466419)) (lf 1908841) (lf 13087146038)) (node (node (lf 11476787339) (lf 891820484734795844) (lf 11476787339) (lf 11476787339)) (node (lf 98531217821732469624815622) (lf 114362363183152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1693419988264583272) (lf 783705505100316688)) (node (node (lf 1237015) (lf 120955406614536) (lf 1237015) (lf 1237015)) (node (lf 14027440328) (lf 1062977062656868412) (lf 14027440328) (lf 14027440328)) (lf 3359031) (lf 116556286296088)) (node (node (lf 1351817) (lf 9932505108) (lf 1351817) (lf 1351817)) (lf 53332555767885) (lf 3375481) (lf 95665565302830))) (node (node (node (lf 4630618117) (lf 981902372954128470) (lf 4630618117) (lf 4630618117)) (node (lf 7852040213) (lf 765703200144965670) (lf 7852040213) (lf 7852040213)) (lf 1941613) (lf 10939662412)) (node (node (lf 11611021453) (lf 14764728412) (lf 11611021453) (lf 11611021453)) (node (lf 128106595147973) (lf 15838576688) (lf 128106595147973) (lf 128106595147973)) (lf 14020088509751603462204) (lf 79172890886160)) (node (node (lf 1532059) (lf 882782497342357516) (lf 1532059) (lf 1532059)) (node (lf 8929188018558074372242) (lf 127556503011396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3211591) (lf 963864884029079596)) (node (node (lf 8633913990596238000266) (lf 8117450179329202356244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 876645) (lf 107212047581200) (lf 954873077803057206))) (node (node (node (lf 4764803079) (lf 882782499154460684) (lf 4764803079) (lf 4764803079)) (node (lf 4094124077) (lf 13960003622) (lf 4094124077) (lf 4094124077)) (lf 7584211023) (lf 117660831416406)) (node (node (lf 7600842263877932630150) (lf 738665108900970504) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99739700883462732043010058) (lf 13960101938) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326217) (lf 94566053412888)) (node (node (lf 778273) (lf 8707745985290935238668) (lf 778273) (lf 778273)) (node (lf 134704470319301) (lf 1062963874825601098) (lf 134704470319301) (lf 134704470319301)) (lf 3277139) (lf 963864884029259820)) (node (node (lf 33538393350157) (lf 8560280123490093989908) (lf 33538393350157) (lf 33538393350157)) (lf 1925283) (lf 837764099630121004) (lf 900822186498523194))) (node (node (node (lf 9740205143286557491204) (lf 990882084351082532) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 46734412161093) (lf 13960036394) (lf 46734412161093) (lf 46734412161093)) (lf 8389566579) (lf 837748699420622864)) (node (node (lf 10134659219) (lf 9002812823478508863496) (lf 10134659219) (lf 10134659219)) (node (lf 59929625468997) (lf 1098986069003108412) (lf 59929625468997) (lf 59929625468997)) (lf 3227941) (lf 900822184887795736)) (node (node (lf 1400995) (lf 738671705970737172) (lf 1400995) (lf 1400995)) (node (lf 118211594469526) (lf 134154512400466) (lf 118211594469526) (lf 118211594469526)) (lf 3195235) (lf 94566053969964)) (node (node (lf 1433647) (lf 97867541135396) (lf 1433647) (lf 1433647)) (lf 16443580645) (lf 94568939749420) (lf 954873080487510088)))) (node (node (node (node (lf 1597575) (lf 8322285644) (lf 1597575) (lf 1597575)) (node (lf 133053390676130) (lf 1098992669294493732) (lf 133053390676130) (lf 133053390676130)) (lf 13282160193960349040712) (lf 954870335869190202)) (node (node (lf 13624500363) (lf 990899676537126980) (lf 13624500363) (lf 13624500363)) (node (lf 113812943986823) (lf 1098986069003108400) (lf 113812943986823) (lf 113812943986823)) (lf 8389615723) (lf 783705508321542160)) (node (node (lf 5838921751) (lf 6051198665889813790732) (lf 5838921751) (lf 5838921751)) (node (lf 1728595) (lf 936859786321412164) (lf 1728595) (lf 1728595)) (lf 3522871) (lf 8322285592)) (node (node (lf 127554490237064) (lf 7305712375291212873748) (lf 127554490237064) (lf 127554490237064)) (lf 105181121531399715726983244) (lf 3187075) (lf 954858786567913518))) (node (node (node (lf 9463472261) (lf 117656066654294) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 891803990382477350) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 68727060930605) (lf 13087244364)) (node (node (lf 5301739535) (lf 1062970465587028060) (lf 5301739535) (lf 5301739535)) (node (lf 114912455598217) (lf 1099005860212703280) (lf 114912455598217) (lf 114912455598217)) (lf 909407) (lf 981863891926204432)) (node (node (lf 14698111115) (lf 1098955282677366796) (lf 14698111115) (lf 14698111115)) (node (lf 51132995625029) (lf 9003002007648207601732) (lf 51132995625029) (lf 51132995625029)) (lf 3342663) (lf 94566053494828)) (node (node (lf 33538393350187) (lf 108861583835156) (lf 33538393350187) (lf 33538393350187)) (lf 942115) (lf 107212048302096) (lf 109959484866614))) (node (node (node (lf 11208302727) (lf 738671709124853780) (lf 11208302727) (lf 11208302727)) (node (lf 516151) (lf 134151559610406) (lf 516151) (lf 516151)) (lf 1657386792662171752) (lf 10939662432)) (node (node (lf 10035244966473436872712) (lf 9002749773083725561864) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 129207314800843) (lf 134152364916786) (lf 129207314800843) (lf 129207314800843)) (lf 3326221) (lf 954858784151683096)) (node (node (lf 1269911) (lf 8117477196528920117260) (lf 1269911) (lf 1269911)) (node (lf 121510330671253) (lf 129755928952906) (lf 121510330671253) (lf 121510330671253)) (lf 3178845) (lf 927836087681400876)) (node (node (lf 59927477723173) (lf 765702099828031524) (lf 59927477723173) (lf 59927477723173)) (lf 1876069) (lf 94568939356204) (lf 102262635069498))) (node (node (node (lf 13490004101) (lf 11409285162) (lf 13490004101) (lf 13490004101)) (node (lf 97926681115943859833552900) (lf 8707908131370195288106) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8389566565) (lf 981863889643962384)) (node (node (lf 12013723795) (lf 1044909887320457224) (lf 12013723795) (lf 12013723795)) (node (lf 12249052438445024641036) (lf 1098989367538040892) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3227943) (lf 102262098051096)) (node (node (lf 11611185285) (lf 90169885884436) (lf 11611185285) (lf 11611185285)) (node (lf 51133398278219) (lf 129757136912476) (lf 51133398278219) (lf 51133398278219)) (lf 3309929) (lf 954858784151748654)) (node (node (lf 96218744414351) (lf 882795691481989156) (lf 96218744414351) (lf 96218744414351)) (lf 15906676933) (lf 900827139535339566) (lf 109959216627784))))) (node (node (node (node (node (lf 90117) (lf 981897974504865868) (lf 90117) (lf 90117)) (node (lf 26941189365777) (lf 107763145932836) (lf 26941189365777) (lf 26941189365777)) (lf 7047274567) (lf 95668451344430)) (node (node (lf 5033271307) (lf 882803389875388466) (lf 5033271307) (lf 5033271307)) (node (lf 1026930679425286276) (lf 107756703416368) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 134706416615636) (lf 774698304369164304)) (node (node (lf 7748434236364146507923) (lf 936857583271591944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12322920488879339913230) (lf 1098993765584617532) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3359023) (lf 119852807847960)) (node (node (lf 10847144912192639614982) (lf 765693303735009300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120960977551514) (lf 8707908158857985982556) (lf 120960977551514) (lf 120960977551514)) (lf 3375473) (lf 95665833558062))) (node (node (node (lf 1089541) (lf 954876378217087054) (lf 1089541) (lf 1089541)) (node (lf 7852236851) (lf 134151425392676) (lf 7852236851) (lf 7852236851)) (lf 7315742795) (lf 109964249628744)) (node (node (lf 9887797121270329483274) (lf 13556768842) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8486466157489704943750) (lf 13556596784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727329366109) (lf 837748700628860944)) (node (node (lf 1261025489527685140) (lf 747674507984289804) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102158438020456222074355730) (lf 990906280384888900) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3178821) (lf 7379481350381815316524)) (node (node (lf 96218878664843) (lf 882786895388966932) (lf 96218878664843) (lf 96218878664843)) (lf 778331) (lf 3441021) (lf 95665565466670))) (node (node (node (lf 13221601413) (lf 74773166424072) (lf 13221601413) (lf 13221601413)) (node (lf 94905178124558541550665770) (lf 909818389160493094) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15906717924) (lf 963886881576763476)) (node (node (lf 11745239183) (lf 76974940848136) (lf 11745239183) (lf 11745239183)) (node (lf 1044945627757707400) (lf 11945869362) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3227907) (lf 94561624227864)) (node (node (lf 14832279693) (lf 990868890009960460) (lf 14832279693) (lf 14832279693)) (node (lf 64327135158293) (lf 13960265798) (lf 64327135158293) (lf 64327135158293)) (lf 3342667) (lf 900814488574951468)) (node (node (lf 59926403964965) (lf 115458653700116) (lf 59926403964965) (lf 59926403964965)) (lf 1876163) (lf 5100822552) (lf 8322121782))) (node (node (node (lf 13355901063) (lf 990873288258060308) (lf 13355901063) (lf 13355901063)) (node (lf 614467) (lf 1062942977795948586) (lf 614467) (lf 614467)) (lf 7718199347) (lf 10939727984)) (node (node (lf 79724123619464) (lf 801715503818473480) (lf 79724123619464) (lf 79724123619464)) (node (lf 8634058124478159274122) (lf 891820483057057852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3424537) (lf 109955995058200)) (node (node (lf 6509830169) (lf 120955675049996) (lf 6509830169) (lf 6509830169)) (node (lf 1098999269653364884) (lf 14765654108) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3408225) (lf 963864884700430380)) (node (node (lf 130303739125901) (lf 882795691481890852) (lf 130303739125901) (lf 130303739125901)) (lf 7852630117) (lf 94568939520044) (lf 109958679593032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116556286296140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369121227842879504) (lf 108862657576996) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15638257831) (lf 109964249595958)) (node (node (lf 10403029131) (lf 13959422012) (lf 10403029131) (lf 10403029131)) (node (lf 98531217821735768226848834) (lf 127550328635440) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8121147447) (lf 774698307187736592)) (node (node (lf 14295408787) (lf 13959757832) (lf 14295408787) (lf 14295408787)) (node (lf 936862535504150670) (lf 16375513148) (lf 936862535504150670) (lf 936862535504150670)) (lf 3244337) (lf 8322121752)) (node (node (lf 1368201) (lf 882786895388868628) (lf 1368201) (lf 1368201)) (lf 68725987057755) (lf 3506545) (lf 900815591039369262))) (node (node (node (lf 4630585349) (lf 113258019946574) (lf 4630585349) (lf 4630585349)) (node (lf 4093943829) (lf 8707908128071660404772) (lf 4093943829) (lf 4093943829)) (lf 15906726059) (lf 117660831105100)) (node (node (lf 95117487743115) (lf 14093639762) (lf 95117487743115) (lf 95117487743115)) (node (lf 57729259986953) (lf 14093533232) (lf 57729259986953) (lf 57729259986953)) (lf 14020088513050675347516) (lf 954842291477512208)) (node (node (lf 10404369013426299748362) (lf 93467883945996) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 133605361361107) (lf 8117513256112264724548) (lf 133605361361107) (lf 133605361361107)) (lf 3293509) (lf 900814488306368556)) (node (node (lf 129205167055019) (lf 7305793440084505690132) (lf 129205167055019) (lf 129205167055019)) (lf 1585320401457348640) (lf 3506559) (lf 900822184887795766))) (node (node (node (lf 7231862348606289805445) (lf 990866691188293640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550815914) (lf 936856485773213734) (lf 12550815914) (lf 12550815914)) (lf 15906668716) (lf 116561319755860)) (node (node (lf 11745222791) (lf 6567707497755597504520) (lf 11745222791) (lf 11745222791)) (node (lf 50033081294923) (lf 9002893911361545863218) (lf 50033081294923) (lf 50033081294923)) (lf 3178761) (lf 954857684640038936)) (node (node (lf 14765211788) (lf 936856484028383244) (lf 14765211788) (lf 14765211788)) (node (lf 64327135043605) (lf 129755660517446) (lf 64327135043605) (lf 64327135043605)) (lf 3162451) (lf 900814491527741484)) (node (node (lf 33538393350181) (lf 127553281785876) (lf 33538393350181) (lf 33538393350181)) (lf 1892547) (lf 13087244312) (lf 8322416694))) (node (node (node (lf 13745036271623) (lf 909817291058266148) (lf 13745036271623) (lf 13745036271623)) (node (lf 1663171) (lf 1044928579018129450) (lf 1663171) (lf 1663171)) (lf 134156727763122) (lf 13087244408)) (node (node (lf 1812111379) (lf 990866690986606600) (lf 1812111379) (lf 1812111379)) (node (lf 59929625469003) (lf 990899676335603772) (lf 59929625469003) (lf 59929625469003)) (lf 3490079) (lf 7516635160)) (node (node (lf 352291) (lf 8707854071681992327180) (lf 352291) (lf 352291)) (node (lf 12618104422856248573974) (lf 1062970472298020956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3514795) (lf 94565516967980)) (node (node (lf 1062944631225090188) (lf 1098968476816900132) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7852564517) (lf 94568939716652) (lf 7896161336625625464904)))) (node (node (node (node (lf 1597573) (lf 119853210615884) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 13959987236) (lf 3959873587) (lf 3959873587)) (lf 66528037642343) (lf 13087211574)) (node (node (lf 13624270987) (lf 909834883244310596) (lf 13624270987) (lf 13624270987)) (node (lf 98531217821735768159698950) (lf 13153894448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 206716307161204) (lf 783705506442493968)) (node (node (lf 3691192343) (lf 127552476479496) (lf 3691192343) (lf 3691192343)) (node (lf 14027440272) (lf 1099008059235991612) (lf 14027440272) (lf 14027440272)) (lf 3408183) (lf 116556554731544)) (node (node (lf 1908901) (lf 990873288056373268) (lf 1908901) (lf 1908901)) (lf 68725987057749) (lf 3424633) (lf 95665833738286))) (node (node (node (lf 2483200005) (lf 117655261151318) (lf 2483200005) (lf 2483200005)) (node (lf 1387172460931465236) (lf 93469628776486) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 62129722712141) (lf 13087146060)) (node (node (lf 11610988677) (lf 15570108511) (lf 11610988677) (lf 11610988677)) (node (lf 128107132035271) (lf 16375513136) (lf 128107132035271) (lf 128107132035271)) (lf 1007735) (lf 79173159321616)) (node (node (lf 1794203) (lf 9395634188) (lf 1794203) (lf 1794203)) (node (lf 8929206032956583854226) (lf 129755526299716) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3227975) (lf 981879282806997036)) (node (node (lf 8633913991695749628042) (lf 8560172037099036901396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 942181) (lf 107212047826960) (lf 109957605818422))) (node (node (node (lf 4765048839) (lf 9396019212) (lf 4765048839) (lf 4765048839)) (node (lf 8389107771) (lf 1062963872409681958) (lf 8389107771) (lf 8389107771)) (lf 7584210991) (lf 119859854442586)) (node (node (lf 1187857) (lf 6567779555349635563528) (lf 1187857) (lf 1187857)) (node (lf 99740291179273090748661770) (lf 1098992670234017842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3178765) (lf 94566321848344)) (node (node (lf 221207) (lf 108861046964236) (lf 221207) (lf 221207)) (node (lf 117112149942421) (lf 115462277578826) (lf 117112149942421) (lf 117112149942421)) (lf 3342675) (lf 94564443062316)) (node (node (lf 59927477755949) (lf 8707854076080038838292) (lf 59927477755949) (lf 59927477755949)) (lf 1990851) (lf 878304193461829676) (lf 900822188109135930))) (node (node (node (lf 9731907719) (lf 882796792805621798) (lf 9731907719) (lf 9731907719)) (node (lf 97926681115943860034904130) (lf 129753781469226) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 68727597867093) (lf 900799095143333904)) (node (node (lf 10403094675) (lf 882780298319200264) (lf 10403094675) (lf 10403094675)) (node (lf 51132458639373) (lf 13288128572) (lf 51132458639373) (lf 51132458639373)) (lf 3309861) (lf 102259682131992)) (node (node (lf 1466531) (lf 7231862348601457147924) (lf 1466531) (lf 1466531)) (node (lf 14430126230) (lf 9003002015344788996178) (lf 14430126230) (lf 14430126230)) (lf 3309923) (lf 94566322470956)) (node (node (lf 26941189349415) (lf 8117369123332002562084) (lf 26941189349415) (lf 26941189349415)) (lf 15638241477) (lf 107213927448620) (lf 963880277863219272)))) (node (node (node (node (lf 1204363) (lf 8053981260) (lf 1204363) (lf 1204363)) (node (lf 133052920774802) (lf 115459727441956) (lf 133052920774802) (lf 133052920774802)) (lf 13282196222757368004680) (lf 107214866743354)) (node (node (lf 1155085) (lf 1044942872669577284) (lf 1155085) (lf 1155085)) (node (lf 127008023060679) (lf 945864778902454320) (lf 127008023060679) (lf 127008023060679)) (lf 8389615707) (lf 900799095143579664)) (node (node (lf 14429642899) (lf 738667308729532428) (lf 14429642899) (lf 14429642899)) (node (lf 63227757748243) (lf 111063828348996) (lf 63227757748243) (lf 63227757748243)) (lf 3359035) (lf 8053981208)) (node (node (lf 1400875) (lf 936846588960456724) (lf 1400875) (lf 1400875)) (lf 12839366271999406669900) (lf 3219847) (lf 963865985822670894))) (node (node (node (lf 10000343173) (lf 8053981280) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503480342) (lf 11140464678) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 62129722466349) (lf 954876383787122766)) (node (node (lf 5301723147) (lf 5460866824533992112136) (lf 5301723147) (lf 5301723147)) (node (lf 128107132035209) (lf 1099008059235991600) (lf 128107132035209) (lf 128107132035209)) (lf 14093861976347205419070) (lf 79172354179088)) (node (node (lf 14698373275) (lf 801717703512834060) (lf 14698373275) (lf 14698373275)) (node (lf 64327672045651) (lf 8707908145663846449220) (lf 64327672045651) (lf 64327672045651)) (lf 3162443) (lf 94566321930284)) (node (node (lf 26941055131661) (lf 9002902902068126203924) (lf 26941055131661) (lf 26941055131661)) (lf 106994141370981130044981282) (lf 107212048367632) (lf 113254932774966))) (node (node (node (lf 13355786375) (lf 81370236190740) (lf 13355786375) (lf 13355786375)) (node (lf 516143) (lf 93462515286058) (lf 516143) (lf 516143)) (lf 1657386792662171696) (lf 13087146080)) (node (node (lf 79724190736521) (lf 747672308961034248) (lf 79724190736521) (lf 79724190736521)) (node (lf 1053962173398212802) (lf 8560280139982768406578) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3375377) (lf 95663954444312)) (node (node (lf 1269903) (lf 8707773006888699510796) (lf 1269903) (lf 1269903)) (node (lf 134705007206549) (lf 134153975529546) (lf 134705007206549) (lf 134705007206549)) (lf 3244381) (lf 927836089292013612)) (node (node (lf 59926403915789) (lf 765702100633337892) (lf 59926403915789) (lf 59926403915789)) (lf 7315726437) (lf 107213927055404) (lf 981886981401952314))) (node (node (node (lf 13490069641) (lf 107758515421232) (lf 13490069641) (lf 13490069641)) (node (lf 125908377215173) (lf 882803388063301680) (lf 125908377215173) (lf 125908377215173)) (lf 8389566549) (lf 79171279847440)) (node (node (lf 14161207443) (lf 1062924286098374664) (lf 14161207443) (lf 14161207443)) (node (lf 12249124504285601153036) (lf 1703996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3309863) (lf 102262634922008)) (node (node (lf 15369347237) (lf 8560027921910960783380) (lf 15369347237) (lf 15369347237)) (node (lf 121510733439179) (lf 134155183489116) (lf 121510733439179) (lf 121510733439179)) (lf 3244397) (lf 981880382318624814)) (node (node (lf 96218677297294) (lf 909817289648865316) (lf 96218677297294) (lf 96218677297294)) (lf 15906676901) (lf 95668450983982) (lf 109959485063240))))) (node (node (node (node (node (lf 155653) (lf 113256140750924) (lf 155653) (lf 155653)) (node (lf 62125695688749) (lf 8560172045895129923620) (lf 62125695688749) (lf 62125695688749)) (lf 7047274535) (lf 107214061633582)) (node (node (lf 5033385995) (lf 11946156082) (lf 5033385995) (lf 5033385995)) (node (lf 8412670170696942895236) (lf 108856349261872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 134706416615636) (lf 6862963493724590800912)) (node (node (lf 1220629) (lf 108860778528776) (lf 1220629) (lf 1220629)) (node (lf 114912858300615) (lf 14764703804) (lf 114912858300615) (lf 114912858300615)) (lf 3457327) (lf 6443073560)) (node (node (lf 11745419399) (lf 6567806583544469602324) (lf 11745419399) (lf 11745419399)) (node (lf 120410617757850) (lf 9003074078436385194076) (lf 120410617757850) (lf 120410617757850)) (lf 3441009) (lf 837765194645454894))) (node (node (node (lf 872488965) (lf 963883576398102606) (lf 872488965) (lf 872488965)) (node (lf 3422855189) (lf 8560280132286187012132) (lf 3422855189) (lf 3422855189)) (lf 7315742763) (lf 109964249923656)) (node (node (lf 9887797121270128132100) (lf 990902975072010314) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1646665) (lf 1703984) (lf 1646665) (lf 1646665)) (lf 68727329366077) (lf 837748701971038224)) (node (node (lf 1261025489527685128) (lf 8707610877302113878028) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 120410953392339) (lf 1044949475913433156) (lf 120410953392339) (lf 120410953392339)) (lf 3195205) (lf 783720899605282860)) (node (node (lf 102815948431499) (lf 114359141892116) (lf 102815948431499) (lf 102815948431499)) (lf 778327) (lf 3359103) (lf 95665833902126))) (node (node (node (lf 11074183301) (lf 882780300131205128) (lf 11074183301) (lf 11074183301)) (node (lf 94905178124558541550665754) (lf 114360349851686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 130307833233580) (lf 981901280086278228)) (node (node (lf 13892722831) (lf 8707493781512778776584) (lf 13892722831) (lf 13892722831)) (node (lf 1044949476249747592) (lf 990889780730888242) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3285391) (lf 837764092583575576)) (node (node (lf 10335977612) (lf 1044912086343712780) (lf 10335977612) (lf 10335977612)) (node (lf 64327672045637) (lf 1044949476047650886) (lf 64327672045637) (lf 64327672045637)) (lf 3391821) (lf 8043681230626878980140)) (node (node (lf 33538124898317) (lf 8117513229723985657876) (lf 33538124898317) (lf 33538124898317)) (lf 1876131) (lf 13086851096) (lf 117655261069366))) (node (node (node (lf 13356032135) (lf 1062930883168428052) (lf 13356032135) (lf 13356032135)) (node (lf 680003) (lf 1098971775351783466) (lf 680003) (lf 680003)) (lf 16443662547) (lf 13087211632)) (node (node (lf 114358941237388) (lf 74770817613832) (lf 114358941237388) (lf 114358941237388)) (node (lf 51132458688581) (lf 114362363183164) (lf 51132458688581) (lf 51132458688581)) (lf 3490073) (lf 5100716056)) (node (node (lf 6509830161) (lf 127552744914956) (lf 6509830161) (lf 6509830161)) (node (lf 1098995421161226388) (lf 15570960488) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3440993) (lf 963864886311043116)) (node (node (lf 130303739076749) (lf 891802890870849572) (lf 130303739076749) (lf 130303739076749)) (lf 7315693637) (lf 94564442988588) (lf 109959216463944)))) (node (node (node (node (lf 1106053) (lf 116556554731596) (lf 1106053) (lf 1106053)) (node (lf 1369155862660497452) (lf 9002902910864219226148) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 15503777959) (lf 13087014966)) (node (node (lf 11476770955) (lf 778300) (lf 11476770955) (lf 11476770955)) (node (lf 98530627489893313900199942) (lf 129749620326448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7986798647) (lf 774698308798349328)) (node (node (lf 14295408773) (lf 1044949471886901256) (lf 14295408773) (lf 14295408773)) (node (lf 113813011087502) (lf 1062970465587003452) (lf 113813011087502) (lf 113813011087502)) (lf 3326257) (lf 116554675683352)) (node (node (lf 1908903) (lf 909808493555744788) (lf 1908903) (lf 1908903)) (lf 51133398294605) (lf 3539313) (lf 95663954690094))) (node (node (node (lf 1409392645) (lf 981901273442500692) (lf 1409392645) (lf 1409392645)) (node (lf 7852236837) (lf 9003056033251550101540) (lf 7852236837) (lf 7852236837)) (lf 15772246187) (lf 119859854393420)) (node (node (lf 11610988683) (lf 990907373118521426) (lf 11610988683) (lf 11610988683)) (node (lf 57729259970569) (lf 14764703792) (lf 57729259970569) (lf 57729259970569)) (lf 14020088513050675216444) (lf 981863889644388368)) (node (node (lf 1269907) (lf 8560054939110678544396) (lf 1269907) (lf 1269907)) (node (lf 120410819158163) (lf 9002956971651933814852) (lf 120410819158163) (lf 120410819158163)) (lf 3342661) (lf 94563100704812)) (node (node (lf 6862972516324592599178) (lf 7748515297854340235284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1585320401457348640) (lf 3539327) (lf 102259682132022))) (node (node (node (lf 1105927) (lf 1044909887320743944) (lf 1105927) (lf 1105927)) (node (lf 12550815898) (lf 108862791794726) (lf 12550815898) (lf 12550815898)) (lf 7584211051) (lf 116561319788628)) (node (node (lf 13892706439) (lf 7231790284410349322248) (lf 13892706439) (lf 13892706439)) (node (lf 58829979639883) (lf 9002902918560800620594) (lf 58829979639883) (lf 58829979639883)) (lf 3211529) (lf 94564442800152)) (node (node (lf 14765162636) (lf 107761535320076) (lf 14765162636) (lf 14765162636)) (node (lf 121510330785989) (lf 13960298570) (lf 121510330785989) (lf 121510330785989)) (lf 3195219) (lf 900814491796176940)) (node (node (lf 26941055082509) (lf 129752305074196) (lf 26941055082509) (lf 26941055082509)) (lf 1990891) (lf 94568939175980) (lf 900822185156345914))) (node (node (node (lf 40133852274697) (lf 114360215920676) (lf 40133852274697) (lf 40133852274697)) (node (lf 1728707) (lf 1062942977796046890) (lf 1728707) (lf 1728707)) (lf 2007157) (lf 774698303697911824)) (node (node (lf 5570207763) (lf 1062924286098276360) (lf 5570207763) (lf 5570207763)) (node (lf 51132458688525) (lf 1044942872669356092) (lf 51132458688525) (lf 51132458688525)) (lf 3178789) (lf 8053506072)) (node (node (lf 1351843) (lf 8707908114877520871436) (lf 1351843) (lf 1351843)) (node (lf 118211661586583) (lf 1062977069367787624) (lf 118211661586583) (lf 118211661586583)) (lf 3539297) (lf 94566053838892)) (node (node (lf 129753983303820) (lf 7305712384087305895972) (lf 129753983303820) (lf 129753983303820)) (lf 6778560549) (lf 94566053601324) (lf 8043735289215570313288)))) (node (node (node (node (lf 1138823) (lf 7516979276) (lf 1138823) (lf 1138823)) (node (lf 133603213598867) (lf 1044949473765949476) (lf 133603213598867) (lf 133603213598867)) (lf 66528037642341) (lf 10939760694)) (node (node (lf 11476885643) (lf 114362363404356) (lf 11476885643) (lf 11476885643)) (node (lf 118211393167559) (lf 990899676335603760) (lf 118211393167559) (lf 118211393167559)) (lf 206716307161192) (lf 783705507516235792)) (node (node (lf 5838675991) (lf 129751499767816) (lf 5838675991) (lf 5838675991)) (node (lf 114912791167120) (lf 936857587298123844) (lf 114912791167120) (lf 114912791167120)) (lf 3424567) (lf 119855089664024)) (node (node (lf 15637717129) (lf 1044916484390125588) (lf 15637717129) (lf 15637717129)) (lf 68725987057741) (lf 3449251) (lf 927837188803641390))) (node (node (node (lf 4630683653) (lf 117656066457686) (lf 4630683653) (lf 4630683653)) (node (lf 65424633258023) (lf 8707628905994274553894) (lf 65424633258023) (lf 65424633258023)) (lf 62129722662989) (lf 13087211596)) (node (node (lf 774698310208405636) (lf 15838576735) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 114912455614601) (lf 1062970465587003440) (lf 114912455614601) (lf 114912455614601)) (lf 1007727) (lf 963849491537641488)) (node (node (lf 12550627475) (lf 990868890009862156) (lf 12550627475) (lf 12550627475)) (node (lf 8929206034056095482002) (lf 134153572876356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3260743) (lf 94564442882092)) (node (node (lf 1417261) (lf 8707745989688981749780) (lf 1417261) (lf 1417261)) (lf 876647) (lf 900827137522073616) (lf 109958679560246))) (node (node (node (lf 9597689991) (lf 990868890211549196) (lf 9597689991) (lf 9597689991)) (node (lf 8389107757) (lf 127554489745446) (lf 8389107757) (lf 8389107757)) (lf 62129856913457) (lf 119859854573658)) (node (node (lf 26939175837705) (lf 738665109706276872) (lf 26939175837705) (lf 26939175837705)) (node (lf 99740291233316286277107722) (lf 120958225186866) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3244301) (lf 900815587817930776)) (node (node (lf 778255) (lf 936859782563315724) (lf 778255) (lf 778255)) (node (lf 134704470319253) (lf 120959835799626) (lf 134704470319253) (lf 134704470319253)) (lf 3359063) (lf 94566053675052)) (node (node (lf 59926672416781) (lf 9003001981259928535060) (lf 59926672416781) (lf 59926672416781)) (lf 1990819) (lf 900814494413422636) (lf 102261024456762))) (node (node (node (lf 13490004103) (lf 11140849702) (lf 13490004103) (lf 13490004103)) (node (lf 97926681079912863791333380) (lf 134151828045866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389599349) (lf 79169937670160)) (node (node (lf 12013707411) (lf 114358336585736) (lf 12013707411) (lf 12013707411)) (node (lf 59928551661581) (lf 13556596796) (lf 59928551661581) (lf 59928551661581)) (lf 3326245) (lf 954865381221548056)) (node (node (lf 1351717) (lf 7305649324896429572116) (lf 1351717) (lf 1351717)) (node (lf 14430027926) (lf 9003074072938827055186) (lf 14430027926) (lf 14430027926)) (lf 3178857) (lf 900815587817996334)) (node (node (lf 91277957943850287122169870) (lf 8560090981101837107236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15638241445) (lf 95668450803758) (lf 981894676372734024)))) (node (node (node (node (lf 1597579) (lf 8322416716) (lf 1597579) (lf 1597579)) (node (lf 1089973376418857106) (lf 120957285662756) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15638257865) (lf 107214866939962)) (node (node (lf 42332338626571) (lf 1062957271447494724) (lf 42332338626571) (lf 42332338626571)) (node (lf 118210990497927) (lf 13288128560) (lf 118210990497927) (lf 118210990497927)) (lf 8389615675) (lf 79169937915920)) (node (node (lf 14429642887) (lf 90169349013516) (lf 14429642887) (lf 14429642887)) (node (lf 102158438020456222141603906) (lf 8117477227315245695044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3440955) (lf 8322416664)) (node (node (lf 90068884478223274941366282) (lf 97866467393556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14832853205) (lf 3375485) (lf 981880382721572910))) (node (node (node (lf 13221568645) (lf 8322416736) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730988573316399126) (lf 1098969576328527910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 68726792233005) (lf 113262784806990)) (node (node (lf 5301723143) (lf 6051162634893771505672) (lf 5301723143) (lf 5301723143)) (node (lf 1044949476249747652) (lf 882803388063383602) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 3162371) (lf 79172891050000)) (node (node (lf 10403094669) (lf 9002812825677532119052) (lf 10403094669) (lf 10403094669)) (node (lf 51132995624981) (lf 9003056050843736145988) (lf 51132995624981) (lf 51132995624981)) (lf 3244363) (lf 7822257251347178405932)) (node (node (lf 59926672416811) (lf 111060607123476) (lf 59926672416811) (lf 59926672416811)) (lf 1892581) (lf 107214866432024) (lf 6443073590))) (node (node (node (lf 11208351879) (lf 882786897200971796) (lf 11208351879) (lf 11208351879)) (node (lf 1597507) (lf 882798990016774186) (lf 1597507) (lf 1597507)) (lf 1657386792662138928) (lf 13087211616)) (node (node (lf 114908697059469) (lf 765686706665242632) (lf 114908697059469) (lf 114908697059469)) (node (lf 981897982089117834) (lf 8707854092572713254962) (lf 981897982089117834) (lf 981897982089117834)) (lf 3440913) (lf 95665028186136)) (node (node (lf 1237135) (lf 13959790604) (lf 1237135) (lf 1237135)) (node (lf 134704470204565) (lf 8707854105766852788298) (lf 134704470204565) (lf 134704470204565)) (lf 3277149) (lf 954857685445673004)) (node (node (lf 59927477723149) (lf 93469494558756) (lf 59927477723149) (lf 59927477723149)) (lf 7852597349) (lf 954870334929666092) (lf 102262098362426))) (node (node (node (lf 900799099506311300) (lf 111057050353712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 117111478853765) (lf 11945787440) (lf 117111478853765) (lf 117111478853765)) (lf 134706416615636) (lf 79172353589264)) (node (node (lf 12013756563) (lf 7305793433487435923464) (lf 12013756563) (lf 12013756563)) (node (lf 12249124504285601103884) (lf 127557308317756) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3162411) (lf 102262903357464)) (node (node (lf 1026915284114751620) (lf 8707601874500905631764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960977617098) (lf 129757942218856) (lf 120960977617098) (lf 120960977617098)) (lf 3260781) (lf 95663954509870)) (node (node (lf 11745444006) (lf 11006345252) (lf 11745444006) (lf 11745444006)) (lf 16443547845) (lf 981880387217866798) (lf 109959216758856))))) (node (node (node (node (node (lf 90119) (lf 981901273039798348) (lf 90119) (lf 90119)) (node (lf 62125695688721) (lf 8707745998485074772004) (lf 62125695688721) (lf 62125695688721)) (lf 6912794663) (lf 95668451377198)) (node (node (lf 5033517067) (lf 107758515421244) (lf 5033517067) (lf 5033517067)) (node (lf 1026937276495052932) (lf 491568) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443539668) (lf 7379472327789397770256)) (node (node (lf 1677893637) (lf 936859782294880264) (lf 1677893637) (lf 1677893637)) (node (lf 114912858300559) (lf 15570108476) (lf 114912858300559) (lf 114912858300559)) (lf 3506479) (lf 7516815384)) (node (node (lf 1035923583015338118) (lf 801722100888240148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810525) (lf 9003074085033454960744) (lf 1810525) (lf 1810525)) (lf 3457393) (lf 837765196256067630))) (node (node (node (lf 1409359877) (lf 981897974907617358) (lf 1409359877) (lf 1409359877)) (node (lf 7852154917) (lf 8707854084876131860516) (lf 7852154917) (lf 7852154917)) (lf 7181262891) (lf 109964250021960)) (node (node (lf 9887797121270329483268) (lf 1062960569982378058) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57729259987013) (lf 127557308317744) (lf 57729259987013) (lf 57729259987013)) (lf 68726792364093) (lf 900799096754339856)) (node (node (lf 1269787) (lf 765688905688498188) (lf 1269787) (lf 1269787)) (node (lf 133605092925651) (lf 1062963874422947908) (lf 133605092925651) (lf 133605092925651)) (lf 3227973) (lf 783720901215895596)) (node (node (lf 129205167038635) (lf 9932603412) (lf 129205167038635) (lf 129205167038635)) (lf 778319) (lf 3383707) (lf 95665565597742))) (node (node (node (lf 13221666949) (lf 945830694914506760) (lf 13221666949) (lf 13221666949)) (node (lf 102816351084699) (lf 11140562982) (lf 102816351084699) (lf 102816351084699)) (lf 130307833233580) (lf 116561319559252)) (node (node (lf 11745222795) (lf 6051198663690790535176) (lf 11745222795) (lf 11745222795)) (node (lf 1044949476249731208) (lf 1098976173398392882) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3293443) (lf 900814488306286616)) (node (node (lf 120956615032972) (lf 1098955282677465100) (lf 120956615032972) (lf 120956615032972)) (node (lf 51132995510293) (lf 120959567364166) (lf 51132995510293) (lf 51132995510293)) (lf 3359055) (lf 900814489917128748)) (node (node (lf 59927477723179) (lf 9002956945263654748180) (lf 59927477723179) (lf 59927477723179)) (lf 1925351) (lf 10939662360) (lf 7516979254))) (node (node (node (lf 7305658333200028598407) (lf 765702102982148132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1614019) (lf 882798990016872490) (lf 1614019) (lf 1614019)) (lf 16443662515) (lf 13087244400)) (node (node (lf 114358941237384) (lf 909801896485978120) (lf 114358941237384) (lf 114358941237384)) (node (lf 59928551710789) (lf 945863679390810172) (lf 59928551710789) (lf 59928551710789)) (lf 3244315) (lf 116553870131224)) (node (node (lf 303139) (lf 129751768203276) (lf 303139) (lf 303139)) (node (lf 1098999269653250196) (lf 15839395948) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3473761) (lf 963864886579478572)) (node (node (lf 95119165653132) (lf 11006246948) (lf 95119165653132) (lf 95119165653132)) (lf 7315693605) (lf 107213927219244) (lf 109959484899400)))) (node (node (node (node (lf 1138821) (lf 117654187327564) (lf 1138821) (lf 1138821)) (node (lf 11216124826914795126800) (lf 111061680865316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127558852591782) (lf 10939662390)) (node (node (lf 13624254603) (lf 120952655151164) (lf 13624254603) (lf 13624254603)) (node (lf 98531217785703672605851654) (lf 134148203708464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986667575) (lf 774698309066784784)) (node (node (lf 116558232961156) (lf 1062963870396416008) (lf 116558232961156) (lf 116558232961156)) (node (lf 114912858284177) (lf 1098999263142838332) (lf 114912858284177) (lf 114912858284177)) (lf 3424565) (lf 116555749425176)) (node (node (lf 15637733513) (lf 945837291111579668) (lf 15637733513) (lf 15637733513)) (lf 68725718605901) (lf 3252619) (lf 95665028431918))) (node (node (node (lf 2483134469) (lf 116556554960980) (lf 2483134469) (lf 2483134469)) (node (lf 7852236821) (lf 9003074047650059616292) (lf 7852236821) (lf 7852236821)) (lf 129758144315562) (lf 13087014988)) (node (node (lf 9731940485) (lf 1044950569250971730) (lf 9731940485) (lf 9731940485)) (node (lf 114912455614661) (lf 15570108464) (lf 114912455614661) (lf 114912455614661)) (lf 14020088513050138345532) (lf 79171280273424)) (node (node (lf 1269899) (lf 8707628891700623392780) (lf 1269899) (lf 1269899)) (node (lf 133605092909203) (lf 120959433146436) (lf 133605092909203) (lf 133605092909203)) (lf 3162439) (lf 954857684640120876)) (node (node (lf 8633859947400709554314) (lf 107762072190996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 193520556818464) (lf 109964249595939) (lf 109956263641142))) (node (node (node (lf 2617319431) (lf 1062924286098661384) (lf 2617319431) (lf 2617319431)) (node (lf 12550750362) (lf 936859784308146214) (lf 12550750362) (lf 12550750362)) (lf 7584211047) (lf 117660831318102)) (node (node (lf 13892968591) (lf 9002677715489687502856) (lf 13892968591) (lf 13892968591)) (node (lf 99740291233317385855918146) (lf 9002920932959310135346) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 3293449) (lf 94565516541976)) (node (node (lf 270359) (lf 8117450174931155845132) (lf 270359) (lf 270359)) (node (lf 134705007206611) (lf 990906280787542090) (lf 134705007206611) (lf 134705007206611)) (lf 3227987) (lf 954857684640301100)) (node (node (lf 59926672416805) (lf 134150351650836) (lf 59926672416805) (lf 59926672416805)) (lf 1925315) (lf 107213926875180) (lf 7822320309438543102010))) (node (node (node (lf 9740205138888510980100) (lf 11006631972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1613893) (lf 8707746001783609655338) (lf 1613893) (lf 1613893)) (lf 8121131123) (lf 79168461275152)) (node (node (lf 5570453523) (lf 1098953083654111240) (lf 5570453523) (lf 5570453523)) (node (lf 59928551710733) (lf 1062957271447273532) (lf 59928551710733) (lf 59928551710733)) (lf 3195173) (lf 8321941528)) (node (node (lf 1368227) (lf 9003074034455920082956) (lf 1368227) (lf 1368227)) (node (lf 14430126278) (lf 120960372670546) (lf 14430126278) (lf 14430126278)) (lf 3162467) (lf 94566322274348)) (node (node (lf 129753983254668) (lf 936846590034198564) (lf 129753983254668) (lf 129753983254668)) (lf 15906709733) (lf 107213927415852) (lf 954873080219074632)))) (node (node (node (node (lf 1204359) (lf 8053850188) (lf 1204359) (lf 1204359)) (node (lf 102266595197074) (lf 1062963872275464228) (lf 102266595197074) (lf 102266595197074)) (lf 66528037642313) (lf 13087244342)) (node (node (lf 13624369291) (lf 13154115652) (lf 13624369291) (lf 13624369291)) (node (lf 127007486189767) (lf 1062957271447273520) (lf 127007486189767) (lf 127007486189767)) (lf 206716307144808) (lf 783705508053106704)) (node (node (lf 3691175955) (lf 134149546344456) (lf 3691175955) (lf 3691175955)) (node (lf 14027391120) (lf 108864805060676) (lf 14027391120) (lf 14027391120)) (lf 3506487) (lf 8053850136)) (node (node (lf 1908873) (lf 1098959680723877908) (lf 1908873) (lf 1908873)) (lf 68725718556749) (lf 3506553) (lf 954858784957300782))) (node (node (node (lf 4630814725) (lf 117655798153302) (lf 4630814725) (lf 4630814725)) (node (lf 11437260579116744491030) (lf 91263492030502) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 68727060930637) (lf 8322121763)) (node (node (lf 3154255887) (lf 16375513183) (lf 3154255887) (lf 3154255887)) (node (lf 128107132035269) (lf 1098999263142838320) (lf 128107132035269) (lf 128107132035269)) (lf 974959) (lf 981863890047156240)) (node (node (lf 14698111123) (lf 1062926485121531916) (lf 14698111123) (lf 14698111123)) (node (lf 1744981) (lf 8707854102468317904964) (lf 1744981) (lf 1744981)) (lf 3293511) (lf 94565516623916)) (node (node (lf 26941055131685) (lf 9002893894868871446548) (lf 26941055131685) (lf 26941055131685)) (lf 942183) (lf 107212048171024) (lf 109959216431158))) (node (node (node (lf 10134560903) (lf 1062926485121916940) (lf 10134560903) (lf 10134560903)) (node (lf 516155) (lf 129753513033766) (lf 516155) (lf 516155)) (lf 62129722695729) (lf 119859854671962)) (node (node (lf 10035244966473436872716) (lf 7231862342004387381256) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 99740291233317385788735498) (lf 129754318340146) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3293453) (lf 95662612267032)) (node (node (lf 86441664369572614215221262) (lf 111060070252556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 134705007206597) (lf 127556905664586) (lf 134705007206597) (lf 134705007206597)) (lf 3424599) (lf 94566322110508)) (node (node (lf 33538124849165) (lf 9003056024455457079316) (lf 33538124849165) (lf 33538124849165)) (lf 8929278100447367282850) (lf 900827139401121836) (lf 102262098198586))) (node (node (node (lf 9731907717) (lf 882798991828877354) (lf 9731907717) (lf 9731907717)) (node (lf 97926681115941660810297348) (lf 8707854088174666743850) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121131093) (lf 954842291477086224)) (node (node (lf 14161191059) (lf 9127297032) (lf 14161191059) (lf 14161191059)) (node (lf 59929625468941) (lf 990902974870536252) (lf 59929625468941) (lf 59929625468941)) (lf 3162407) (lf 102261024309272)) (node (node (lf 10773348923200854310916) (lf 936838892378947604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211594469526) (lf 127558113624156) (lf 118211594469526) (lf 118211594469526)) (lf 3211625) (lf 95662612332590)) (node (node (lf 91277957943850287122137102) (lf 8707664933691781955620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16443613413) (lf 837765199141748782) (lf 109958679756872)))) (node (node (node (node (lf 1597587) (lf 8322482252) (lf 1597587) (lf 1597587)) (node (lf 4094058533) (lf 127554355527716) (lf 4094058533) (lf 4094058533)) (lf 15638241481) (lf 102265521143866)) (node (node (lf 42334217707533) (lf 13288333382) (lf 42334217707533) (lf 42334217707533)) (node (lf 118211393151111) (lf 1062958370958917680) (lf 118211393151111) (lf 118211393151111)) (lf 8255135803) (lf 79171280093200)) (node (node (lf 117657878806662) (lf 9002749775282748817420) (lf 117657878806662) (lf 117657878806662)) (node (lf 102157552558725185994768402) (lf 8707773037675025088580) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3350935) (lf 8322482200)) (node (node (lf 90068884532266470469812234) (lf 8560090972305744085012) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14832845012) (lf 3391869) (lf 981880384332185646))) (node (node (node (lf 10000375941) (lf 8322482288) (lf 10000375941) (lf 10000375941)) (node (lf 1531963) (lf 882796790993616934) (lf 1531963) (lf 1531963)) (lf 110016824881924623630630956) (lf 113262784872526)) (node (node (lf 9731956875) (lf 6272523563778688778248) (lf 9731956875) (lf 9731956875)) (node (lf 936859236700815496) (lf 909824986230259762) (lf 936859236700815496) (lf 936859236700815496)) (lf 3187075) (lf 79173159485456)) (node (node (lf 14832328853) (lf 882782497342455820) (lf 14832328853) (lf 14832328853)) (node (lf 64327135158341) (lf 9003074065242245660740) (lf 64327135158341) (lf 64327135158341)) (lf 3260747) (lf 837764095133827116)) (node (node (lf 33538124898341) (lf 13959856148) (lf 33538124898341) (lf 33538124898341)) (lf 1925349) (lf 5100560408) (lf 7516815414))) (node (node (node (lf 13355835527) (lf 909808494965243924) (lf 13355835527) (lf 13355835527)) (node (lf 565315) (lf 891806189405732906) (lf 565315) (lf 565315)) (lf 1990771) (lf 10939760736)) (node (node (lf 114908697059465) (lf 765686707470549000) (lf 114908697059465) (lf 114908697059465)) (node (lf 1053955576127045770) (lf 9003001997752602951730) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3457297) (lf 95665565057048)) (node (node (lf 10335993998) (lf 1062963870664851468) (lf 10335993998) (lf 10335993998)) (node (lf 1098999269653364932) (lf 9003074068540780544074) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3318163) (lf 954857687056285740)) (node (node (lf 95119232770189) (lf 801730896981262372) (lf 95119232770189) (lf 95119232770189)) (lf 7047258181) (lf 981891932693938220) (lf 102262903865402))) (node (node (node (lf 1138699) (lf 115455096930352) (lf 1138699) (lf 1138699)) (node (lf 1026937276696404162) (lf 990889780730806320) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16443654372) (lf 79172890460176)) (node (node (lf 14161240211) (lf 936856483759947784) (lf 14161240211) (lf 14161240211)) (node (lf 1695823) (lf 134154378182716) (lf 1695823) (lf 1695823)) (lf 3244331) (lf 109958679560216)) (node (node (lf 1368103) (lf 747678905225494548) (lf 1368103) (lf 1368103)) (node (lf 990912328639266970) (lf 134155988795496) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342701) (lf 95665028251694)) (node (node (lf 11745443982) (lf 990882084149493796) (lf 11745443982) (lf 11745443982)) (lf 16443547813) (lf 107214061436974) (lf 109959485194312))))))
set_option maxRecDepth 524288 in
private def p16581 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4b408581488aff13642bf4bbd808a24ba2d4c1a1049e056c2d440d9840e03625dcc16500da16b61d78be10249163e2c78be68b57010c14044dd89c613722cfc4510b3d16a60d081fe8b4f030c07245a587f209fa2d0c0c303fd167e05c83008b1701842b4858a8b331314294459580c2163e257858d8ae6158a261c3ad0985162602a805702bd15be0ab856e89c3035c22d84e10b19161e2c0845a82030404234821c80bb00fc02e457784be2ee22b5c0291781157e1f18bbc89bf0bbc26f45038056140a22ec25f08b9152612f8bda8a4309842bb419d82d6067216bc26305ad0a2e130828a85230984148423b84b208ea0c1c169030506060b4818085a7098c169423d84b208f211bc259046d090e12b824284eb097c13a427384be09ca13cc25f04f10a36130828c851f0984147429384c20a4a18ec26506390c8e1328322863f099418f4301874e0c0228cc5210a31138629084e082af15ac0ab451f8ad61522272c56b09c9143628f850c89eb147c27a44d98a3e1362268c51f09a1135e2af84d68b0316242c345058b121412287c5950a1d155e2ca85568ae716842cf45458b421512275c5a709d515562d385548a8f169c2a3451b8b4e146a288c5a70a2115762c0855c8257163c095455b8b1e156a29ec58f0a79142e2c7850a89ab163c26a44e78b32139a25ec5990979152e2cc854a897716a425d45718b5a12ea2b7c5ab097513ae2d284ba877715c41dd44e78ade0eea261c5730775055e27581568257139c095400b8986002a25ec4bd00152fa60238359050d091612b824486d30e941b4436b874a0daa181c3a706050b4613182d085ab098c16a42cf84c60b3a190c26506410ea61d083a89607099c58148bd84ce22f24a4c2671291045e0b6811697cf059403044c7884e131a5ebc26b17ad2f661358bd897bb11a45ee4bcf84d62f3a5e5c25717952f0e1308bc29793099c5e44bb184ce2ec20d6c171035906be0b881ae850b099c142428384ce0a0a140c26705010a1e133828684ff099c13f42e384d60b8a16ec26b05b90b6e13582da80ef05cc03b418782de061a0d8c1710361085e0b98216843705cc10d433584da0cd210cc173043108760b9821c836705c40d942a384d20a8a150c26905410b7e13582de85c309ac170433384da0cca5c9c26b17252f1e0b98bc69743010c5d04551808e15425f2c3f108fd2f8e0918be18aca138e2ca84e296e700d413b4b39879211fa28ac5950a292cae098814496070fe414349c38196031c010427784be09da4d4c9a906860cfc4d749a993860d2c594496b86862caa1d7c3a1075d256e2b285938b2a164a4acc9d516720d045b9494f93522c0c1a08af092930124143457994360ce4501433184da0cc2267c5790abe133a256c4750959039605880e482fb05b41ff817c8a570f7c20d419f82d602040cf44ff89fe2cc41558b1689ff0ab41548b4889d313a427f894f05ce25aa27fc4e909fe0b944a84503855a0f7c13b44ff85d613a64ad895905e2252226fc2ed05d22cda263c16b010e067a22ec3e504f10eb62af852a83ef0ffc23f4117808205f206cc1650742114c12d80b7047e15842b385a70b1213a428184df0b0e07d40fb80d701b2116c22e819b080a013c0408025084a067c28084ff0abe163c26384f90016060c08b8157024e093a0fac45304b6081c05b81f480c30e841d6405d815a018402e802097bf0f8c252844087d72f7c1f583e7167d2f7e50383e314112f7608083348473096411c44cd899a14925edc02b04e92f6604782dc97af04cc09782dc97ab112c010812d02bd2a862d3850292bf030c073495595520b9c550494b92aa2c9c4a58b1892ab255417482e712bd25565a882f512a92f4e47f8907921e0b9c4834bd184d2039c02f80c50545252e17782e712952f3e04782e0979b0cac1c045698ad615a25e5c49f025209125e4c04705052f1e234810104352f1606180e29787101c0298290978305dc5dfc06f0b3713bc266c59b09992ef625182f708812eee25f8522977309d422085270af7163c2bd44c98a56132427981768a7714ec2cc8522976f14ec2cc84ec976b005400780e100f92ece29d859909a52ec60218282975f12545d6c4e50ad6165a5d5c2590226122c11d84950a22169c2c84ba984d610b404c82de876b0ed420c4b9f81e603c40af44f7973e13da030c13d015a057c078816f004204f40304ba780c600825cbc173172d14de2af85368a5f166429d44bf897e14ba5d2c52f173f16642ba455184ce2e7a27ec59909f9131626285508aef100c14744c1898215da5d0c3f3174114c62608530974710044974ba184ce0adc1414b9f87fa0d741434541899215025cec59909ed24be0b6817c890f101420d444b82360474010444988960efc224407781ea086a039c07300ee00820d1c1a303fd120624383c10901249e497892703b6298a497c1cf039a06dc4974b9b9442279c0ea891c973328bc4f581d5123d24e60ed81cf12712e5e07a846704352e560ac814a972704bc09982e09723056c0a54905854e0ab4482417782ce05da5c7c16f0792061a49dc93b1236089c4a34b8d826209325c5c3790c592e2602e806180c2057a48cc18903dd22f60218286917722f445d80250052246245dc8bd118e00bc45d48bd804e00b401988bc93b3071c0e981d913b1) (q (ReplayFast.packedGroup 6 0x1f9a27bc7ff087a1f8a272ca21037a2772036c48b175e01b20abc0c719cd04ae2028caf09ee1062092c8d311b1041e08a81130f8903ae23a8c8d075d021623a8c0e80d7244c4828900801711d405c83a702c2124c2cb859109ca147c0ab8c2509d6048c092830101d6021424d810700d604ac0054cf182c633c25dcc113177133c62458113075e1594677c4e30a2a164c11c81230452124a676c4cb00dd2f0e23a84928adf122c089856e93ef058c1d7497d92fa28bc11489f68a6f13ec29b8bc2942f1d3421b8742942b285450b4ceb9442115c50f4a1588ae2852674c0510999235e01388d699cf02340fd4ce582ba038a671c4cf00dd1c9e103872699c31d8423a875e99bf32841d740a789161252051c0a70006028a66ec95b075d01fe03f80a08b0b122c22c84950b26161266dc5670b02116266cc08d0169335e23d84770ee533560ad80e2996f00ac156804f195e32dc0374cd381c2334601c80b4999f016c1504c77809e148c2968525173a13442608c7680bb05bc02e41a39846068a5ffc0cb17fd15de1f28576989b0f6c626406d82c201b2637c02f18dd32760188c9c99830f7c6604c978062325a220c3e5088130be0e38c2e999b0fb46664cad805232b2281c25f0a05333601b827499970dec1704cc987aa0f4c2258021053a0dd2663c3f3176108e62458238998b023404481fe998704cc1c04b2587960f0c2104b1582b2051a02fc05f02bd2b86552890b01aa2572481c903133a087c4bc4903845608844f848ff8182057a47ec8fd11fe330c1558b2491ff240c47f48fd95c2240c47e4ae199862c520c0c40503012b36566822504622b4a566c9c1044e266a4ddcacd044e08944dd4acd933208c456649d793ae2b84118899e93af089c11289d699870ab41548b449207243415389028aab03140af4233842608ca181c0b908a20c0a1b4c1630aaa0da2660c2a716e532fe0f180b4997b119419a4cbb88ce11fa65cc53709e532de5ce84ca996b02340d74cb389a214e2403c33905ca201a625c3f9176105ae0b583db189532c60698312841f07cc107494988022522657c405009e0602656c3e102ed32ae233835b18f12c0e0238b029953119c653c0f5043932960f08c949947058c0308ca192b612525f1cbe300c1327e1fc8be8993b0ba413c455f857230da05ec1c90abd02ee05d80bd0979326e1ff8116993300dc2648278992f0bcc13c4c95808a05f25eec26d17b931de20c8c7700dd324e1fd8bbc992304ec1274c8f872a124c4ad806087570e841c98473075632364ad8492971f2e3c10d4c6d81060bb463648d391a6089c11488c691a7232c11888d29917110c1e38c70988f311c18e480786f2201a644c42b088d321e21682e0990b020c17780a0990704cc1cf4c81873e31fe099838485a7020c21182d2851f100c1558051051d067e21281c9033d31f620182ab08350b4e17782d28a170bd413a44f9877e0ef418282a1002a0b7a107c181041e142c27c4c7b803602d263cc3f7090911061738423088131de103818088fb0efc1e6847c98eb0acc2104c73802a02d2638c3ef084108360f9820c98df076c0bb455f884a157a636c37905a931ae03784cf083131a6201841898cf0d7408744cd805609dc266806e98cb07bc0f3842b0365318e1e38442975b2eb40914c6180a201c262fc0d500dd31761e6847e98b7003400b810e98b310cc2734c578432085c1e48c55802e061a629c08d0365020604080a098a30f1c0c34c4f885a02640d94c4d88ae10621ddc3bb0835312e21284e698930f1c16f4c47898a14d22cdc59b02ed148627684bf0a4131162068065030d10a62148bce98870fcc15b8bc898830c145d4428b88060a2a61fc37b179d30f604180a498770ff41ab88bc987310a42214c37807a0a0a21fc57b087d30d6233821898670fec0f281169863006c0874c2f848210940cf44d589aa13c2616c3f1090530ae232848485230aac2018051052114ae15384030a5530a61aa8c2781ee043a612c257093a13aa611c17102de07f21bbc32f06ed068e01089c3034530861fe8bb0974f057c07d8ba6983f058c09184e30aca0eba60ec13b0701306e05f80c1004130661c58060982f0e241658b4e982705941d74369822a12241b4451d8a2a14722b6c5650ace164c2c08495096e116228cc3af182614642b64c1588960dd2609c113091608ea608c44303dd2eae3a386cd0ed61cd420b8baa97372e6c60881db039e24ca608cab1039a259a607c48909251cc608981150e612d7608985ac963b04b40a240ff89d2137c58e82f516b903ee07f80fb02bd30365ac896705d22cca605c43b086e1dca5f0cbe108761c725f0c43d08721c1a2d6c1630b59163e098824e80db01b45f041198232163a604c42b035d301e2338482980b0fdc23f4c03807601f25e5c213179515c608c8570980303d410b4571874a095c2478213047214642b84bff830a08025fec9c304012fee136826b06fd1f6e06782008b1f123c11c4587893a126c3ed44b5887208245f3858f0ace12d42c343bb89820eea5fcc0cf03fd2fde01d858900412fd62c6806097e7056c0734a9181ea043a4aac95515212fc62ab856497df04c40cd824e97db02e406b45558aaa15841d7412f825a04bc0394bd5815e2f525f5c12d025e00825f0c11302492f6e099814a9783) (ReplayFast.packedGroup 6 0x7d25a1c1ad1017024468d45c5901611ec5a145c18b8a17040104cdb99b6057a6c3c171124e17625c3c3e507be0fa45c3482f887610f44174c0b98161dc421e883e9b0b0f441e284429b070f3c1e184429b030f1c1df84209aff2fac0a24d7d81aa0282016c02d014935ee202841891e300ec087414f829e23c26a7c0491a9d35e606a8c6a9aef0fe461c41838426122c24e8183178716445e141838a22146c0c14d758212058c09141398162052a09bc139026d35ce09981469ae30f5c16c8382827704ec1264d6f87fa09fa6b6c047050d04de09b80209ad735744584d69912e0cfc1a288ab06f622c26b3cc3701d10a1602382848b330fa42cc40e5818a0392415c47310553596626887a9ac70a941414003874e0e8c0014d6190de08b44464d5f85a221ba6aec34910c1356e118886e9ab300c4604853b04e9355e1d383a3010e109c16b4d55878e111a2acc2cf0ab20e62168c23110c1000e29984bf0a7a148c168800304e930261d383a31811354e1a288b087330e8c1d083988b330cfc13b85991aa30e8c1d28461063911761d183a5067e11846a8845c8733128c1cc4d518b320c726a7c40105050b3e1d383a308460b3a145c3a7074a0a2a604c08305a12fc62cc8ba387460e94076831e95430b442acc52f0ab1160e028828c8a0f0784604450587da05da25dc049174512861d78bf106d5116e1d08507154214142b4858309762f9c250845a990f02646434cb380ca32ca63dc01118f5061e5c481869a9b25344a982a712c932ce20682a08fdf32cc23d84750fdd192e325864d08ee19aa325c47b08ea192a405c80d08ea202a6a5c10b021a270a642cc8517660b4a6a4c8e9155e0ab45494d479566088c53e4d4588020a1202ccc230042270c02c8200997b0d9c65e83608baf242c20484208bab17542eb802091d7011c14048e791d60bac4734c6b80a2115c1ed8403055631aa6a1cc83028935061fc8442931f0fb44c749e5886227924fac3fb13e931be1f38c6e86ef046c1bb4ba784d22e9a645c3ef19152f8e597896305d22d525dfc95d169a0ba45904a7393ce2acc118899093f70fe461b45278ab6149a48dc9fb1235249e4938a728b17162c22d4b1f81d233546728bbe924f249c4ee81c9123929ce539896703822882531c16317c527ee4fc82e913f528ae0f98cb6932726a4511498f87ca0f7c515498d87c20f9c1f68b3a91bb26344c9898b100e263a468c8ed038723440e188dc94bf2a7454982a911d1249e0e1892694bb0f9c1ed8a1e947301440278a3893d300cc46649e587ca0faa4f1ca97153e0aa447649b1953a2a4c1538aae837f06fc4d849d994ba070c4f149c593ca070c52f41bf93b2298c0df89e89363296c54681c313c113a64e2833f136102064998aaf13ce29841f0808089ab0fb426a40818382020226fc26904ce0afa11cc3f71975060e11c8153048903fe27480ff09be0bdc1798b1e8017122408a800a80a7014c0c14cdf8ae612a2149c05305251bfe01c807c8b37059466f40718b3601c236ac6730dfe081c36a4d3f81ee0d7a69ec313057d34ee14c80669a73284c4df823116d12b6e1538c68944b0fdc22149d193a228941128ada9a6f0ba45744d35822608da487c4370b2924364868457121d34ce233821a9a6303141854d2f8182019a696c40318991f16244848b0f8934ae52b81f314e534a659a822715912efe2aa831092172efc4854d2792162c841568b649a4b02c40714c1599fe3052526c405149911a623384689a4705c40b681ea9a4309340d94d1f88ce07da045c08b0112057a68ec2130231346e04a815e9a33039c0cc80c1030d11a623483649a2f0e540304d1599fe193a689c47313ad276e0de89da86570e741954cef8226122c6774ca1875e122465049d78226122c4eb4d1182ba039a687c32706e534360b1810907262f8a685c29506dd34260b183aa92b7256c24b4d0788e6124a682c9cd08ae272a195c32b1985340e22b8b329a03042423b89d699ff09b4134836e8bcf0844126446982e609b423483d68bc7178c2f383d699fb08bc5114cfb845227c2151c2a3058533e6068815e895b11d42564cf7872a0ea2256c3a90aca158c2c98573092612cc2564cf5812206ba659c80108ee1fc25a1c477103d13965b28b21054e2d0a0dbc1b709c92fd60b1811317c52eb624e8242896311d42584acd8b1a0ea2516c47519e92866114811889630e540b184b093eb10041ff8b3e93df124c25984a893af2eb424944b197ea12c246cc9d711b227d45164977959a28644bb822913dd233e0288291196601ba092c8cf024933d625584b30925161620b858493eb08a411889f499e733cc10482070e4933ce34982050d1526ee1c98060937326bc4dc82a7139525ee08982388a33058c28c48d993ae25ea27fc9bb11b101ae27f806a99cf01446718c6899b72e7c08f4ccd844a08da612ccdb075d244e489845712292efe5a182a916410a4e2038292975f0b9c22e4a6d805232b41558051177d28365d4894a93db164c24841b78396073c0db8a6c89ab00dc26a443f887e13c24baca7911c20ab453748f18a2208ea26ac4c91999020601784d50101234e01780a309ab13540bb48cf82ea234c467822511e1241601981768003000413a48d9941a25d411489ec8fff023c05a47e381c22e6a28fc4390876))) (q (q (ReplayFast.packedGroup 6 0xb9c51082e9123a284c094801d19a6078c4ee89fd07a6007c11f8241043a27c222cc3e507be28841218a1e84bb0b9c22c423596ae0ba44b24129846a04a412e80b90bf2116c24a85b488b7137c241812904ba099c13586270c4a360c21b845a89bf04a412e80b90bf208d400f8019003a004c2ea82050c490e36133826b04da27f457a8b01160a0fb41c6814309920d044d344cb84d609b45078379143512f617282f312ad12561038624890704a412e862288b30bd44ab425d84d2099c0358129164908d609483d3003e0f0c12e8267002609a4135826d11d22a4c5558a5f153a2a8c028802b0b5e11644f3860b125e086c53e80ef0426120c26585230aea01bc630811302c2064c0c48aaf147614ac28182351a01120e0da84fd097a131c0418a6103be24ca22cc45914fa087c543445987a6007c10d4435956608b454343cb94fa089c559430b920224241738914825309a413382c302521164317830b01720f2c10385fe879702e41348267058604a422c862f061610d41e983c3079e099c1e5826b0b6e17fc10285e31b06116e0588c0c886b0a941348267058604a422c862f087610d422d8b17120201442b581931405116e1e983c304d209ac13682e712122d4c5a08051099a0cdc19f848316b50c2e1e7830b04862ac222cc45904d2099c16186350822007c00c801d0026116c4fb85c088b718e422d85650b2611d4248445b891233fc3154459825209a413382c30822116c24a83a90ace160426f8459086e19aa26fc45308a218fc3238604892b0e54335445b88b6165c2b48cf713ee172a22dc12904d2099c161841108b612dc2448cff09be190c1c883a90ace160424a845889bf116c67f8489025209a413382c3082209b424b846d06be0e1c1d4856d092b10dc328445b84d2099c161841109290e3669b89408617099c135825795260b9c551412984d2099c161841109be0a94135826d0c66199418582570b7204a431e865b08b619541c482cb0752242458d8b53168215940288593071a124222dc26904ce0b0c208865b0cca0c2c31983970cce0e7467b86490aca11cc4f6438d87d20cfc266425784ae196a185c4891a29095e069866504d209ac136816506260c340ae83711942193a029c40700a5054e4d48b35139e0d045b8412984d209ac1878d30817302e41e9801f003a0f3c10d8129171a06c42d04129818634940c58200817304a41858257070e191c135826d071a16a463f80b908b6197430e858717ce094c0a9445b830616f4678861a871b0f4c00f821b071a17cc2f78183171a174a1c6c257070e191c1e183cf088a0074133801304d60c4c05a894b0c6618bc22d8638861704a412b83d307860c2c309847f0c2e11d42e78255151e0824308430b8b520e1c30b860904a61834256861284af095c323826704d216cc2db8d3d00d22d742d842578c8e16ec59285b90b6a105c18a8b6482530c2c1e983c304ce09b423f835e8173199c31086410cae19ac2e5861708a2095c09483a70172127c0b0856e86170e5c00f8267002609b4185863b021e192c4ac838d0c5e18e41c5862c8c9b0b9c5a7444787860f3c223464784d209ac575464582b2052231dc3d30786121230ccb6f165e0cfc5bd45dd84ce09b45b78b2f068227221cbc13317f50e361cb838d0cad0c2e323830b18ba04cc32281310c3219341298942861731740ad864702661914134826b0bba0c2c31d8c170c51177662e815b0bba09a41358a77861a0c4a2eec64718ba04cc3228131078600741e780b10c9218a42ee8447036210ec1c48b0d14ee06e455a4aeb819e0c324a1c26704d60e2c4a18aeb15ee0ba43144c63845a27c262ec01f0026043c0a4458b886e162a623c73f03061cd2608c08b19f12fbe1de8c62940f0fb42644a0592062bea4c7c9cf12f2089c4ce483b8fb620ea4c6c3bf18b920ee5d481fc8fbb280c50d834112f11f1e4c6898f140e0f6c50244c9806e132413b442590761f1c41e81830fb906763ed8ba8800f06f40f984250302001c0ce432f81060282062c0c5017e0b7a14dc2690536046c1b9832f07ad2c4e0ef8cb49503030c100451d950208944cb431b84a6084c5e5851d02310a460288265097e12f418d82908e3f311c148470d869e1c32183c0251af1024e049830705b91c4e1e483c108411c461ac88ea89f313e41828283001a003c62482a08e1b119437dc37b06651bb6112822b158d179e0a48c3b028912be1ab8948877710141dd443d81060bb4052424387de110a11ec23d0e3e1c5c67b8708847b090c33f80c304021c5c38f85650ac614542b9823d087a1b440c58d24887b1c7c12a843d0e1a12ba11ec49d0df604c42f3823c887b10f4384423d818608040bf84b302be044411e86ec84871c7c12187110b521bec24e82530dda054e10981528e231c7c38b870d17cd090e36882090e35054e2b285610a2a146c122824302a6066c11b817f03f91c3e1e084428e1b0e5438446f586ae1b9e1fe82868d9708a44f544b587be0ab426641f583ea1c4222dc255096907d60fa86cb0e26120423a82550e1e10e42248b1283eb1c4c0fa867701621b9c0c186f502622e342c78145034e03d403b810f078205e460841f58e2607d42d486f50dce060e129818283eb1c3438787130db2096c2298207090211d43738a8f0916094c22d86f517de) (ReplayFast.packedGroup 6 0x80a2f8ca31037a29222f7c92303aa29220d6c08d049a06b22eac5d514d117ae51881bb1245178e46f81bb1181177e0c481ca8bbb056c64981448bb70fec64445d5837625022e9cc450585016600b80588ba3056c0a441418282057a2e4c02718d5072e2e881cb0b9617222e8c1cb13f9073e1018209196d072e0e781cb0b962c222e7c8f7055a2c1a10ac215079d080e027840500560f7c09584190406338a2e6c08b0169172e0da84488b93074c510451d81ea00821e1c51d0785171e1a88c2a8b8327ac49c8aba8b7b03e408f451d846214722ddc9c5153d16e6081824f043109961308265153516de5098b69044e2b422dac231161516ce4f38991044a29f22d8c98f04621bb22d7c8f705522bca2d1c3511add167662583f91acd06a60d481fe8b17077c64d448787ba121a2c3c1b50975160620080491ac515e6123815e8aef0fa45b9456f86e6046c08744e989d215bc4e38345135915be19c833b136d13a627489d48a3f13dc50b874889ef147c27b42dd87020b722b6c05f0541159e27784c118d115060ef8cb5077e045a29bc457017114ae367851399e21cda287c2ad18ee140a282c04506b62a42280c6b307161ab227cc115183d1396385838b0e05137e0068c7289a710045de44cb86a62c0a264c2f7152d131e0998cbc897b15a460944b1932e261c113897080bf018c02f4495813210b40d740cd819a0082242c08d197d0c8607683208907126c1c584eb0ac20182234c3950b15014e29b80528027004c5fe445b802635c209bc013026d11660098d7e80b3004c02c444b8026352a223c01317a9109e0098bea825f004c09741a38026068a1ebc01318350f4e0098bf680bb004c02e43d18026112a039c01300e500860098020879f004c1eb43c584a62f2a0e6cb99039a073c4b743c38d96277a191c3c1064509160b68244872f0ba46ac438d806e14121bcc2af09f10cbe0248d44824f004c0f8812713850c8e1e484688637058c64742518556233a119c0cd1a75027e04f843b09c106fe1e283d1064611140b98171049609441bc831b02da05c41c681bf065e08cc2e386630cb218c40e784b0871b17ac0c185d0865f049c0b68171065d0de6093816d02e2183c2e6832f840a06fa18dc6150b9219a4678865e84a3094412982550ba109462f882510c3d049e6118126848b348c6c3423382da05c44ed8a00841f2c3c4ff82271589049e30385f5065e0c6c10785f707aa05cc1e2849d0c020de425585a30b3a143c28d821304662f2c5638245020a17f42428127073a05221bcc4370bf50cbe10785f704a6181a191c16d02e236140f4431b8c0e11d4301420f82e605c404340b9837a083a00ec7ed0f9e1fc43f5831b0f61004e00e8012803f0fa413b401d836a111c05c801f036a00741e781af014909b62458d0684d7122c684426982c2275a036c41700d9099e15283168483337c2b1423585d22be20dbc5730a2504a6567893d05d22b2a052c1b7037d021e09882488027004c00fc1910251006657982a7160d004e09481970252004c04382a5003201f4069801f04ce09a413580a507da00dc0bb84f309ae090415384e516ae03846a68235065d090600f8269010e029401b80d30252099c1358b4109ca03846a682e9065d029650582a7143d02861d283a30645007e1338a0301420cdc133801f048226ba00fc01f0026043a050c2671406028410f8ae88143099c5018ac901422cd41168ae88143099c05080a5135e099c501824184562ba2052c26704d60d6c655814304ba18a2050c087054a04a400c8013014201f2051c3ed193102860528129079e099c135826d01a6028c5018a0f0af20e3450980e1123a00c404180a109b214b422c8c968147034c052826704d609b41e18b1b16520de41cb85df016209044a688d301460ec4269852f18d90f0e09480d304da0fb401b817709e60eb41c6827906722d8407088d312c10e36094826704d6090417280e11699029604382a50252007c133801304d628745978b5507da00dc5b180a501a6038412089630106028426c852d04f20cdc08785dc814b04a400c801300f9021e1e9801f010e02941c683c3160a087c10d8ad487870e5c1e183950712195a1e1c3970cc20e3c329438d8786050c052808707a6099c135838d04560b544d789bd07da0b9c4e68c79066e13221c6c387014a099c1c68ae88787099c13580a51b06097216ac22d0456273a12ecc0d04ba2c6c177894c84832f8c25e8b1b05da2532052c087014a099c26a8ae8814b021c133826b0482029426a8b1a8483099c13684d51651029604380a507a6007c116821f0482086c481424187a6007c009810f06b6086c56c40a5872e2e2c13384d5165d021e22d85db08b609041358a0f04ce280c1e78087123a020c05284d90a5a116413a408788b6021c4ee824113fa09ac507826714060f4c1e181e31442108c2bb84a508fe288a120c267140600c401a891d12f204f40a18bfb143a132c316408788b609ac50783d3003e021c28084c7047e08744f8824113f9021e1358a0f084e021c1368a1b04ce280c1e783ad0a820b541bc8a1d08b209d413980310fba050c48e445b84da09ac5078267140604a400e83cf05ca0b9c1748a1d144224745098cd303c6050c4ee89790fba00d422d84c70a020eb422c827688b709ac50782671406)) (q (ReplayFast.packedGroup 6 0x133446a452193c22a2c4728a85195a01442904717988a0b02387c18903f91bde37b899b045e2b4a37bc22104462702378c3fb008a043c09c80f70dee0e7a31fc15b028917ee163830905850d96085810d0bf508e611c8bc706c908d63788a08844f246c49d863f05d208d41138abe819b0c34064c0c9019918ce69c8ca70b6d04063198100891f1f143e4848f106d08d611a89468e1b04fc0af4709845608b44db4703801e30c237bcc3907091bc6378891e8de72d8c5b48345164118fe4fc8abd044e2bc230cc58f18010cee30c863f068a0cea31fc63f166918be099837e841f18bc10746f185d22842317c62f1452087c56f46ed8dda1bc41118c628de32b6410f8a228ddb2c2c561822713f90cee19d8b288dd30cc45e381528bef0354642449199ba12420f9c05f02be02440104089811217da095c1f3025516f61ca82408af316f42bc46e5821604f402f802084af095c55846e386a60dba21fc43f02ed1b2e1fc8bc88cd703e410d466985ce2d52333c2ff1961198e33187068ccb06e4552466388721c2a330c3fd06ae09fa32fc0fd049d087607c821c827730745e3813a8b6328844e6822515ad16be6948a0282b305640a244e9877a2ce21a4c5af09d20d242d8465d8372281a32dc22d13cd19665cf810e8caf332c1e686fa8cab087412381ec81f303f407c815e8993195449884c91529195632a82f105e624da32acab505ea24d2329c9e1140e2a0a24ac1b50929194601e86f48c9f2634512447d88fa2892258c9e709aa2a4a1e1c3c30961192e4ae8b4d05da2d8a2c2c4530b0919261828c49199d0dd641d83748c8f2a4c49982f51561025609880948c870c441868375990e04ec627411b86ea0dbc08d870c8c832a1c0ee8932892b1254493463f86722dc231ecab315260d14556463b83ce10ac1214639877a3552308c3cd0e1d075e0dc89e71266075c54345dd956629f411489908b832a1c559822f132107360e685c08b7706e42dd4459837e1162106c1b904190c8e155861083f307e42ee40139846004a105c3cd064507560dc820a8353077c0ea40c7818e06a231ac1b90719182e15c89fa8c070dec1a683bf05c2006c1e08332877301e403a860a841306fc1e7409f8412027a148c3b90521069e0dc8603150d04d609a81a68c6732445ee463186ca0d9c1ce83348c5f08b411189f28b630cf42d88b2c8c5b2a744f38aaf14da23a2315c5c50c5329d448b8b7f166a29645158ab287070e141a683828bfb17f438445ff8e2e1bdc2ff8718834f06fc0d3824e8c1b183452940b9809e101405c46278fca1f343f381830f5d189648189a713fa089456143278f4a1df43d181830f09085619387fa834f069c10a824c8c4731140cc462187a20dca30fcb77143a2d1c5368910812b02540d945af92b216bc4b584e88483090403043c3820a0f0a30ec6c70e961cac67887468c3702a40578020823b047422346178e62048a1a1c34b06862b9a30ac459084e336a309cb9f01f60d92308c3e10052339a307c29d0041183652582e7149d18060dc86008c1706fc010460987fa0a0a300c601152d181e0dc88d0838706e42dd89e30c020aa40e1460588022ec2301cab103b2279a300c1b913b117fe0c186e88bfb1c2c37981830dc917ee1eb80e2839306e45308ab1039224ca1bbc15d031a080214dccc905360dda2fcc0db173e01ca1f6c3e907da279451745f7811e0c322fac3f5177917ce1728b58888f02a4223444587ee263422241bd802a06f2193c7d1064e1eca2f8c3bd030d17be2e981988bd7315410d45df81ba057a2eeccf5078e061a02cc01500b117565e3836e8b630d1c27445af89d20d2c4ac4059801a0162283c7fb10021c0467887b8890b122c0754331931e16c467d8a22864f060c3fc43158de2060c371420588d603ec193811e84070a5416141d5808233620e9c47b139d074607d8330839f115c4b241cb807212120dec01b023d06ee2d78ae88373072c0c981cb032206ec0dc81bd036a072c25d81cf03aa17d20e7c1d303a2254446282ad12d906ee0e58191039606240dc81bd036a072c25d85ee837306ec0de81b503960fec497800f0a0e17540de81bb039606d41fd892f001e141c0dc81d1125506ee0e58193040a080c0de81b5039612ec0c481910fb617d40ea8bc503760c545228afd15ca073c47a420383a2074c0de81b5039612ec0c98189032208144a8896d04060ab44624205839606d41fd8189191207f20dec1b50396045c1df8205196a0fd461984bb031206442ee85fd0bee17c40de81cf0bf117760dc81d312ea17ea102c1b50396010466280b50396062454041bd8bf217dc10282ad0379075610281d5128a0ab449f420596220ab457741bd837a29aa0ddc5df054a072c0da8193032212ec102860107f624bc00785dd0a0e06ea2eec5dd040108160da81cb097606440c985df0082045c61983bf0bfe081465a45e38322064c1634205950233620ddc2050bd6178c2f981bb14d6073c53346018bbe0a942f7c2030bea17bc2f981d51622073c57745ff8bbe0a942fd85f10bf217dc0e785fd94d606f458845fb8372074c51a8a7911c2073c53745f991f606f446f45f794ce06f457745f591f6075446045f3928a073c49f420583720744490892d117e073c494420383a60744462896d124a25440e7c1cf040a) (ReplayFast.packedGroup 6 0x3444073808b0aaa0f5c081832d06520b8c5e882c111fa18740dc89550c4d0d9e11c82530d8a1cfc3948cf10e81074606e81d0869310dc37041d18152054e1b3814107a2184a096c761008206240698a81025a02c425d892f077e2c4c2f18d270c5104b6540804102da034c4a480b1125e0efc1e08b130da6092c0a98149084e2e4c0968133009a0ccc1a4866b03721c5c35c88dd045e1bc20a9c0dd1906177c05483d103a218ac3a68153037220bc55846298fde18a23d8c1b900d6147c69587228ee7113c52b44078806101c52a42a3861e0a8a3b0ccd502891d36069874c8eaf0164224474d847216d423d86288c57034c31547458fde147c5ba4743849a2d0a0d7c22700ee0f340d7824e8e7b1c4c61645f1856e25246b685f103311aee35d845713a11cbe20b84968cd70d242da43ed996a06b41e6866a87d70fb41f5472d877a0a1a142c3fd0509025e04b82de8def1dac20b876c8a6f0ff460344b5970e12d459e83e3167512d61ed872c81731bdc05c8537099a12d41f28b108a6f236c47c88df11f6101429b40b981722bba396c3dd167d1c9e6818b308e2f239451b804f0def2a0c47284b51515091e12382268de323bc25a8ab881732bb44798a3f0172299a2ddcce90b7517ce17885f2866b0f3419a46d38cd633d410d46bf87fa30da35ec7430e8a0e3c3a646bb944e274c1128adc8d732a641118a7a8d6f057408180c88d6b2a2455b822314fd197e341868d091619b43458ca30d19192647288ef0446238a310c76b0d9e2d7439b401b80360ca431046438eaa1d4c3648cf10e5918ce319868c8c7728e4266463383721c9c3b84631988e1db2317cc7b0a39175e2eb86c88bdf088c11789808b9b00fc2e645d78eaa1cb428c875286ff0b741bf45b58e5e1d7c3b081830e79169e36487530eae1cb43aa826b0e9d15c61d083a5074e209228ec03f021d14065438991044229f20d1c64f0345113e1ef844e87130e2435b851d0d5d0e261c485008a3b0e3c35f405d821601721c4c39507121ae2287c8ff09bd113e015844e89970ad432441f982b607e20b9c1730a3908160ae82048197032c100429b87820a6a241c3a3090502e622b80b8889f1014287444d889a113c273445983ea1d7c3ae8cf10e5d0fbe20e83ce847308e436943b98566019a1b9c71703310a86213814a84731dcc39d8cf10edd0876086810b0041086e10d865f0431080e0fa875d0e5e14643af41e38e721b445fa876c8347112402c83f9088610ac2c781e31aee184410181e50c7e068c10e8228846b0e2438a4135843604d410c422781f2085a101c1e3034b069416a8cfd12f1078e02c83f9193e011c6b684cb021635dc22186110c5e0334215858f0c6607940c8870f172a0dcc570864b0ae106964d385b513f9068e31f807580ea0c5a066c1bf055e033418940e5830a068a03ac2af14ed0166101819700b1006600c8ae880b3193c1018059032217bc69c40598406078c07280750322016406f80e103ce190c0f381bf01f201cc0d2821683c701d418b40918c22086a02cc203031601d40f185a700b2300c04841e38406062c3ed8075062102460fe820103c618fa03cc9a304622bc203ac203032218446028091040601e403a83310436086407e8458812318446028203012202b42eb83b88123080c0c5861100ee02441ba81e68123080c0c580e5057a01ec189830d0122056c1264129844e04a411a4137826e0e12072c64f0472080c1f7807b00b62fbc07282a087df080c6c280e10bde04bc0a24129845a087c09442398c9e080c0c883ef0bde08e419845ef8406064430880770dd90fbe10183ef032217bc69c445988b2078c12745ef8406064447885d781ea1bb21f7c203056a0c5a133c3171549090e02d86fe8407090c10182a51915090e121820304ce07940f185a10c4601aa133c24304060a9458f42438486080c13383ef054a175a19ac35f0bde0cd2079c0f30299099e13382028487080c15283171a4d080e31d81e30406090c2c7861103ca2634318463b8406064c31d82028bdf34fc1b340918fb6079c6328091033b067462745d3990e0c32048c0910619061e0c3819887f7174c58581fb939e088456c4127824e07ea114c6f7134a2bfc1148ac08407080c3088bef0bde2c7c0f281e30b420fec3278199030e056c34fc66b06610fee0f283fa8bdf080c308864f0bde07940f086b519aa093c0c482190d3d1ad62f7820303ca33540df83650de117be1018bef03321ad40f185a10bdd1ad65e286a599aa061a1fdc07701622f140f380e319aa10ac0488d208407193c1fd8203062e1a940f281e10d6a062411c869e87f718441fd807717190fee10183170c22329c31385b703ca0fec61c8bbe8d6b1fbc5b446a5862e34e2101c64f04060b1a2b8c5710c2a1a7467886b08d3f1ecc3d885d38ba608bc1148ac28ba7267411189a684070c4c10185d28ce3094c516466f8d7a1afc34f81830d491856337867f0ce2060c34045d3862618540f281e303322fe42e9461586261ad40df82c30bf60a64622819902f2185235ac61106262fe40f085a90c63086437646138c2618c22b8c6930d6e1a7c35a86bb0d4a127c22985708f67351c54347b192d2245c06a86288f5f2fe46438aea81e7043c079814a8f0b00ac01a88c686cb33541b281448e632a4c50389e68e33)))) (q (q (q (ReplayFast.packedGroup 6 0x108c0418bdf0afe00b219dc343129d0196155805100c90cce0128d7c866326240e38982850f180c1a68287001e004432b432186422d5c1758b7686430c845ab82e716610ca607082b900a90c865ab82ef12ca050c5ab89cb05de259461d8b7f045e2c1a160c0e10572080c601429b879a0a6a150c04718cd072e07081ca83e700fc372417182e207ca07ec0fd0ca90a6e1ea829a849706fc15041e783de05740f34235825e33520afc41f07dd057621584490662110a07dcc3f06f60f3404980fb0665035e015845718d6199c06b4127979a116a06bc3df051e2e9456d40578802157a02ac6ff00aa015c0a040b5807e02d205bc02100be3052043c1a9003b064400e8c951866050c09e85f5097600fc2e680b509be06240ab862f06be057466d836d00d60b0c160401d803a02dc1a9835d02f62fa40ef8619010d02de0a1803f003a07940df813d015a2f0437283d303260b0c18b890b16c62d9c57d84a70a0d021e0ef824b03ca00740bd81bf007e026c082813d015a049c5e086e500ba064c207846b06420f3c21782c905ba03240af8111010e0e2411a85ff064e0ca40b080b701ae13740914235983e13941ca823486530c9c1038424810f1ad404380b3864e1094103866e810f298c1d485fd0c2a158c2a282fb010e1c7437c871b04a612b2043c207069100760bd81df007e2a4428e8c2718b6050c09e80b3010e03c45cf81930312064424081fd1986304419482c70ade349c19d801c865317ec18b432182860e02093c143007e01745e081268603023c265428586ba0a12171cc5103650b364c8834715590b2e02187fe849304c430c8248853b06fc086821d015a0a82127c08d0c3109161a58576843706e42b5420f87c232b4155856680e30f84155805100e1080e09e85888403064402641f9851e32e465641e385860c1416341e18cd22de20e6c95b13ed006e60a801b0c1d02ce059828683871c2403c41bb87ce10fa08ec52704f103b60df811d172902ee0768027080612fc2a5844d09ce0a3c19082cd01760c020d7c4db0a8e167a0c3c2cb0b3d056e0898d7481ef1b243a884f90ea5037e09e85de807700ec08680a389020132040cb2716320bac591407f85e21932039c9e7152600dc051815b00760e3425884f3054a26c455284d700b601f406980df01c202045cf893302e201fc03940a3832e2a4c4f3838d014612c42788337054a297c2bd84090e7a18f419b873d15660cfc55580f718e22ac438986fb154611ec220415b9a9212c20a5c91311d104e6239895b137504a6017817680e300a4038410383c2176a062c407149a2d22037c15b0d6d019603784cf18f90136032804d018a03a4621875700ca031402680e91886339466a81930aaa057c05f80c103de040c12e8ba90c321bb2081c2450c8608742e281cc81cf011c0b740c5809a03a4026806501ce031431c8c9305c50316073804d00ca04e40818045125e309c07183bf018a32040794103809a019409c8bc501ce041466a80e303322e6c0a5817f070e06bc0c381030472080c2eb81e3078e0f2410d8473018a04a20d7c04d00ca2c7c66a8bc50be104e6026810f837e0d92081c1f901c5039e026806519aa039c02c8c9f0271039e0268cd500ca07bc48c81ed008a039c6138a9102960dd41c2839e81cf348c1b2404d809a02e60588448809b02e40268d1117e601940c981bf007e02c428780a90286257c0b9861b043a06b412680f7014a039c20f8287067616d2073ccc70de616d2026c0b9031a01940c981bf007e034c06e8ba1027a057c5cf80b101520f44087861b023e0cdc02682010892040c1f683eb0386163c1b381bb049d02e6073844901ce30cc05c83c3033206bc16240e7817206fc032803f016204f40548d1112be039c287821d041e134c2f1420f853a1cb41b940e7828602a409e81bf007e34444af80e70a1e15541eb8173043a03dc3a185ab05ba0dfc107892f077a15b447e851f0fde1d144fa8b85100e2d7a107c199014a32cc47e86bd041d06be206829c817306fc032803f01a6037409e815f173e02c405483d1021e186c08f8337009a2e24100819908920fb40d784d3125e163c1ec8329054a02e41b381b90c9218ec35c4329889201ac160c7b10a3e2ac2127c5af140e1c62032c065032606920e1c60703860b020b7c3f3050502be1758b1a80cb019405780e88207089c09883ed049d02be0588449015e0194081819917e6257c073814903f202940cc8c4502de0dcc47e861c82df06640b780e707ae34445f98d1903f20ef41e483290b7101e603c89f887830ef41e085ea853b257c68c412d853a04b21e1c59d00b10cc61fc8058823f018c08f432d83720742194c34d050d0b8e5e282e280cb01942248065020601646a086110856079c06e869e85c71a940cc42479816207c21c881a824b2f843314065820606640b781250c4601940618bc5066203e430d41258206066406982e3048e335445d8bc501c607e44938125049e315a092c1250785091e06e810303320cc411382470b1d0b8e08181ef0206066406e81e9048e0cc2160c5bb0c01091e12382270baa2e242bc41d18e561d2c3a385190d8d049609288d909fe29b4635897c82071d846198102825b0f4469741038ec201040c4816d025a2a0405884bb125e0ef41df83c116261b4c12581d117e6) (ReplayFast.packedGroup 6 0xabc1bc871111d60cdc45188b1005a22d202ac3a7074a160a018c0871ac222da016c2eb0ab1009e44b8031116e354c01380311161009e11088b7004e00d402a4027804e00b4110809310de021c43281dd10b5024e11088b7006e015608e88b4804f00c40138055005a22a41108092804f009c01888a9003e088445b83a500d209e4428889d1132217406e84a310f606e406f8d2501da1d9a13cc279057504761f4811c84f322c444081dd85e2014a013c1dd0062225c01382bb05e222c2013c027116e04141ba8221116a22dc1f482790a5215741cc88b083bb041401888a9044222dc02a8375006a0774049c0e11086024c02941dd916e0fa400f822110ae215408ec2f1023a0e62049c84b05e2213a02ac8a9003e214407088448063225c01688a9116e0154424802b0286218401880930b320914455852306f612fc5ec8343060a227a049c2a50552024c44f40bd805600d44204093860a0c4202ac02d1152038404982a500a900c611088b7116a21844518035069600c2049c02d116e024c1a5814310c1024e11088b5115200b40df8039116e050c43080350b3200c44558093114500c6181853b175d00b6429801f915222dc15d801f00620bd422e8383116e0aec0ee801f00620f8c17a82790a52157418388b1116e0aec0ee801f07c60bd41bf802d00a621f2016c3a307420dec409401f865e225c00f88b71a9e0ef40168859045a269a016c8b7005a225c00f8d4f065e0d141de82d71162077415d88b7074a128c17b83070aba15f411880bd10ce0c9464343bd86a623aa1a2c34d07790cbe44b802d03ba0aec00f88b7065e22846a8854f0ab60c1c45287111a9e0b5e16b885e865f225c15d83a507420de41b7880f074a0e8441a843710650c964068325102100b60ee88b705760bbc00f802d07090b461d183a50742203c1928812805b00b438882d11a9e21ba016c2ef074e0b4c29f855d073213146a888ad068a21c4197835310c600b44474345874e0b4c2a184d905de00bc0ed8c3c83bb007c45b8337068a07746a98d6b11d622620eec2bb003e22dc19b81dd077b225c19787111abd07760ee82f5006209bc1d383a30742204c6b488a305a60ee62a184d9187907760ee888c872f06e443d438380a621fa149c3a7074a0a4a1a4c2ef05ea224a1a2c8b7003e0d1419b8d5d11d6225a041c083074e0e8c1768aa10705007e110801f11690aee11088b4803f007c15782b705720aea183c2f707310aee44f83071165007e44b801f0566227c15280310692148c25f801f05760d0c424401f91660a9444b8031003e0e5a1d8c2af0566226a1b3c36710f50c1e424830711010e7e0ed8cac872f227c1b48348803f0e7c15288b707d20e5c00f8221116e0e9c1d18d53116a228c1bd82f5060a200a00fc8b707d20e5c0188221074e0e8c00f8529116a228c2ae82f507320c14458837b10050e7e15288b7006216644554389854a0a2c1a188af0576211a1c2c05310f50e0e1d183a105da0e6a16bc23110d5088622480591aee08844298059116e088445483831146016445b82d711010e0e1fc855f074e0e8c1d081a3061e33544138383104220ac41442d780a60bb43658d4f0b4a0cdc16b88ab069a22c216bc083036a0e9c1d18d510aa6153c27a853d05ae0ec46ad812910b10cce0418c0917660cca1bfc2e9181214ec64e436997760a2a110c44906d2088402c436986d203840264369889207941b488b686eb0d141a5886286e70a9c145436990da08b44454367837217da1b2c4c517450d7e018834987ca142a1a1c3a7074a0144154828c86070b9c16740af8be602bc59941e183c22cba135c32116d904c6098814884b71b643cc879719e21de207fc0ff00a504560cb804c8177058c08a8489075e12842d685650ac201442c98547022a12240b184a106d2303c65084f90b5a118420a8027017633b2110c1a31895080636884170d9d06ce0dc87230d0e081c3a4419b901606ca068cc5b01a21962042c2210446273a029c1b90c86080412d85a90bfa096c2d480530fae1efc40d81831039014e12d85a900a6205c3de87d503062062029c25b0b5209ac0fe87db03360c4c0b183af0ac2146c1a18163075e15842a385650b2633c434e87ad0f761f0c181825308ea0214522872f00a50d0e3e087d9103e084c1298bac84d7096c2d4817f04d60d0c3e087d9042634d425e8516868705fc12d85a913ee14642b285630f5a164c2b9834308ae19c43e14343839a11d43e1426b8d3a146435840e581ca004a12dc25b102a206c3838cf10f7d096e12d879304b60d0c34887910f1a0594242877684b7081c12d845306861acc35886af0cea058c34e826b0916060c35584830d461ab41ce813a868708040dc864284030804058810f0322079a100c34309020d2410081e6869306e42d34343837202c405486c90bb21d3c2e284810212273c2fc804c867f163425542e5884e179a03fc07f16a20b945b542358aea001e27e8b9d000d05f615d83b881b7036c02680b11929054e020817d0401051e245849282031754080401d895e12ec0b6801d12920d74024c0b1046a051a00ec4af0aa2053419f846508ce0f342578049097605b40ef801d198602b4170815316cd0cfe200847e82a701d40378312805b0bbc0164093811e0dec61f80fb01260f340a9402d83ba)) (q (ReplayFast.packedGroup 6 0x9e1ef82ad08ae04aa004c0e1001100961578bb080130ad4121400587e2102463a400387be00ac13b8525098214a42ae852d09ea148c2a5800f013612e41d1815102aa0e941d0865d195a21fc18f831d00120edc26681430832027c270839b03b2223a000c005115622a400f84650006009c017828900d6015c01c80a1004a0e1c63c8083000222d2012c02700ae02f4001802f051201ac01884bf0a4602dc1ef8277004a218205bc003116502860138057017a000c017828900d600c425f8523066e09dc1ef88b28073007c02a800e804f009c0078039000a007c4558c2910c1009e02b8003000a003c45588a911660a9c1b980270a660cdc1a3853d010600046ab8093916a072c43c4055807e30a2001c0551916000c45a4055800622d4224800f0162068a001c197005e22a40498897066e22a4001800507ca0284178805504e6148c25f82d10711028619b8003000a007c05080bd04ee148c25f8343108e0d3c42540a1803e0d6c1aa88ac8127015c424800300020f941a184bf0a46152417880051156020e00788b101f6228a02bc02f112d01561d087e0800700bc44b82a9109100061d383a507ca0b9c18180030a5e0a342918000805f007c1fe8005001e22f41a888aa800b003c00f8319000a30ec1fe88a9116215445d888610abe0a9419e802f1091001644b800f000a0d0419c8861005b050c4584005800a148c25f8054800b0e8c1d28057174600b418f831d000a0ecc13b82a50552003c45488611092221401f8bb5040605ca02bc54d0a6201561a1829306e6212443a818f116500961a388b0801f00940a6801f00aa0fdc007885307460e8402b881305d230e44514057803e01541ce847c80ab00941d08057073a015440487050212218202ac00f00aa214a02bc00f10a60e8c1d080551025009600f848100ae009400f835b06aa0df202bc025003e0e8c1d0805706b6020c409405781260e8c1d083a7104e0094454830f00ae204a049c3a3074220b400787f504e2204a041c00f10a60ba417988a480af003c42982e905ea068c453402580ae02dc012808307421ef2041c057016e009408283a1102e007c236815113ae1c1202bc057003e003c42983a3074a0e84041880f10620bd416c8a251169020e4548057060a046c00f4057803e003c42983a70742201417a80a11169015617a88b4804b003c42982f505e622e2007c00f112e009442988a9003e0ff4152827f06ae0cdc61b8849116222cc04182ab11460de444f400f804a0a9444b816f001e007c1fe827f06ae168c6a780551aee0e941d084211b02102420582e106de20ec60e8495033a07ac3b14055803e225c1fe8025054a0a1442986611a9e09fc19b80550106217c444822b10d5015643888630456223a012c897115200941d183a100aa0e1c02b8d730fe9015e1c38b15003e0abc1fe80570b8e0dc202bc38707460e941d08d731061015600f88b106ae00946a1402f80aa14d41b288aa804b007c076885300ae007c1d183a5074203bc01280df01260c14184802f10d205b402287f50fe60a7c09b836d0e19024e1d383a10fd100be04981b5003e015c0778305112600bc44e801f06b611f2017c02f06920ee416740df90a6007c02b80ef004a037c43d88531132227408ec2f700a5037e00f805701de0e8406f8869194a092410a40df805e024c00f83f700ae03bc44c8195036a0bb4604854309b210f2049c01f00ae03bc1d083970e8d009600f885300ae03bc0128397003e03bc44c82b5108a214c094889d016e224c43d82ed06650096429801f01de0ad44228093003e224c1ad8025074e037c1b3889c81bf11f400f409390a6024c00f80ef056a21141d88c4110ee037c43481c11959037e00f83ff192a30e40f64093803e03bc27684fd0a5e024c44980df10d20ffc6208877023a067c61c889c833f007c2828883185e221a08ec01f01de0472094c2f70709037e00f80ef09da14bc049889309fa310443b80df033e028444e40df803e08fc65480de823b0c141d383a1113202dc44e82f7100903be157828480af007c02b8551112103b62a8889480af007c02b80ef07e204a429c84f5023a227407681959872224a094c29300aa21cc0c78844823b015c08e8845032a21a41f3887b037204a208ec057004a014402a853909a2317c43d40ef80ae226c201828b097e15d40778d65113903be02b889b051603b405b889281db007c299853d1812355c176887711323294655886901bf221c10f8882816f007c050c3f71871024e1d38d5705a621dc0ae889c80af154400f403185160154426402d88c603bc0504027854e0da4660401f803e214c01388b7006200b419b8056805b00c401388b7005a015e4a48d5e805b00c44548027044222dc049834d01be218445a88b1005a228c05b884900ae356a05bc8a9004e0de444f8403044222d41d3828f055612fc2ba8c4d1101024e01388a91742024c4598031004e22a445b83a3074a218445584610e3e227c15782310c0a21ba049c03106c622a40138329109100c64548027058200c419b8093109100c6454803101ba2e7c0138043050206fc18780a9027a02dc2b8409381be22a40188027044222dc1d383a3074a22d4440845701da22ac23080930e3e227a076c353077a0c3c41140df9152009c5d088b28127009c4548221116e) (ReplayFast.packedGroup 6 0x54c2ef80e1009a02e407883d10aa22e5c0108b890332011c06581ad014a000c07b400f8286003c5e081bf007e01740c9818d032e004c03b807d03e602a4056803880fb0afc150810e80ef01740c6803f0286003c5e0801303263604389811d00ee2e34629811a80bb050c0078bc1037e01f40f980a9049e021c040805d058e0a842db4081801e06fc0f980ad0152062c0ab803980722a9203ec143001e2f040df813d007e04b42c483d3010201f404581bd0dc60af2096c2c500bb01a4043800f03322a9402e8121800a00e208dc6190b6d043e5b48a13045a2bea007c03f1522196400780ec81f711ec1c980fb075503fe1558d2c805f00dc01740cd819a0c5a06cc07b0545031e006812c8133091c3aa408d872a243a041c70b0e0e020c36484390892014c12a8a8c8107020c044c0b100d201ec08780a2810717f43828675036a1c1c2df85c30b52036436b406d81120c4a02cc07b00d1011e1f8898d08fe120419582e0808b011401f81ef008e016202ac4c900e500ee01d804700b2011401d803f03dd00ee002803b007301540dc8123007233ca02ac1b90c6500e60dc8055040e1b046788720805701a418b400b855a00ac1f284fb173a0eb42ba8275087635ea002c0c30372001430e81230016105c01c868b0e6a01b43664039837201540dc859b09161b0c01c873a80171a343b6873917721b42002c1b90016046c11c8123024200143b681b901861a340b2873917fe06fc04180c70e82084c046814d03460264213814881330044020821700a60e5435d408d97fe030c0df844b043a30040ff808d15b2068c04c855101fd031e0df80c7043a04c2041c1b9073a014c3b48c0b093616f2002c1b9024608e400286c30e6a058c0e680eb08ae12cc041824104a60e1c1c5872902761cca002c1b90472030c2458005025e14445e1412f83721b34318897b04222e32002c48b037200146468c1282471dac2958770824306e411c80c308ea1a343b687390da20594097856509c6145409081230eca286430b412383721db4061844900a6302c1ca8b6d17060c4c1ce82950f5d04862b2851509c611c423c81130372030c34681650bda17a415281f108ae115409184b3091a106c2ba8b9d00a60e542ca822f044604846578236825f06e43b681299a2e014a091c2590aca158428a8001047612641dd411b818606e422c811b0472048c094868b0eda1cd4366848b02c2044c680412987260ea42b2856309c6164c2b98393037204a40ad826d0da104a60dc87370e72115c4f7400b8372002c0618411031a1f6c11c812f0da21dc43ad816308a204a4612412f882200e433686c302ca1212005c0c3082206e40c687db024607f41bb81bf0ede1dac2f085e50d161d643b684510e6a18c436682590356002c0af8d0f0ec5048e0dc811b02461a2c3ae876d0e6a1b340848268824706e408d81230ebe07340fa4123837208e41c983a90cbe15940b284e302721b440ad87388187030c152806881872a040c2817f0b42030c0df832d00f62f146628123036204ae4c6804c8253302c0294123888e15e45c6406980d202c4091406980d2054c091c06903222c7a08ac4750e5d01a6077806881f712cc12040ef8162079a034c0fb00d203ba07dc71317ca0452077c0ef01f601340cc846d02fe04a4091812b0d9a1b443618497091616440a78490825704ac0e68baa82571db439c89f70226159428a82370422084c5c68740824705fc19686f70402058c097812b075e105c2b2873909c614540898ccd024504be0bf832d04021bdc675812b8a261dc2094c9e701de0134557819902fe034c4748a6d153a188c5e28c211a92074208dccd719c103be077811a823b1c4c5f2411b8b96029207dc445009903be0ae81a6807b00f415c8afa807b30dc1fe8d4f15f600f416081a4807b00f40778b051612250408e8a86807b30dc1fe8d4f007a0d640d240ef8c162bea01ec191007a03bc5488537034903be0c880ed89021bb206fccf10f9501a6224819700d2037c07680ef0c86188411c843716da1bdc100841716ba1ce2077c07b0622062c3ed80ed01be01a43218621037e04bc2aa8239022210dc07785ad0e6a1db42c2872481df1b0436185850da103b60c88449034d037e03d861d0322112403d87e3037213dc55440db8902074a06cc0d9182502f60f88540806b00dc3c24033806a00cc46b40b7856e0fcc21083c908fe045418b40af954e09ac02940a18b1e085a04fc1a300f6193c0264093807e017432c4083867e0eba040cbc1037e186c0a6810d049501fe5eb82dc80af233432e88c680ab0014341403988ea0732018ca2105ee2472017c02913d100b603f8080804f06d405281170391000600084ea803f0c4c506400f81b6021a002c66d02c600142b2868f00c20e1c1c586890276060c342400582c633ba001c0af03c1000645480010006001400f4003805e00c4013800f116621bc02a88ab0072218400183390059000e455803910c20ab40014055801e007c02b805510c1015e1128bc7110900c6013802f109222044378031176e18d2000c001113d00c600788a90002227c18088a31aae0c0c049402f803e225c1fe802e804f0644424800f1866007c2c58189006222cc43a888110f2009c45a403986822fc42814031803e0ffc017c001001e227c4548025112d))) (q (q (ReplayFast.packedGroup 6 0xcc1648bcf079a263410c8cf70ac6151417d84a503f500ce0208193015e10bc00d80330412064c05780530b1e33dc2b280030bf6014c19b8141044e0c340888063040a0a24185808108da01d421b87730e4d01d62c98557091e124c1b5883680df014c02c8bd91642241c135844f0c1900760518017154a0164003817b03be07940c88189032600cc02c801703c6021c217820904161402003c007154a001c0518087003a0d5c2e0401d82f6009400380a303be021c00e817b004a028c00380cd0082021c1a88d1f131a01bc6618bcf061900761b181010bb9001e00380a306a2263400e8189032630ec66180a303be01040f28bc100a62f3c04080b908ae0372003c0070146021c1b18bc707f5001e0bd80a3010e2ec40c98189015a0e740038bd905c200cc1e6813507f5001e06d81df03ca0104051817b0b1e02cc1a6818903262ec41528053070e09bc043809b0102001c1ee83a90ac6151417c82fd04c6108c22b80dd004a016403a840f018a01bc09a841908be15d4273816b02d228ca06ecb6714a201cc53840db83be1c3a058c9991196267c07f89a0814712040bd8949015a077c02081e501b600ac02c81910312064c019858f0196078c2fd8299085e089c0588209014611aa06dc08715f62da411789be800f29645c0800714e9036647489e7041e2a72024c0e502f209f402440d3866e036a068c01112310076008801c819f0044599401f8022007a066c059154900d6693800480670a5c207402f806a00bc01940af802e00ac0298005164202bc1568bd2819701ac16180c9800a005a063c8e711d9005e00b8266809b005c026401b837e006a061c0170241030600b8cd08167005c059401f802e007a05fc017059502ee0df82e4810f005c043406f837e01ba03ac01700e902e600b80cc816f005c0d440b5802e3362058c1bf084d02ae00b8c7a8153005c37f40a3837e2e9a04cc0170ced025e00b867c8127005c34c4091802e1a42046c0170d25022e00b86808113005c339407b802e1a5a03bc0170cf501a600b867e80cb005c350405f802e1a5202cc0170625014600b8678805b005c016400f873a003a01cc25f09860d7a00bc0390022017c02c801700f601dc0448059002e054c074403980ca0f9c04581750022017c0448059002e034c55280690186243401c82a5043601443118b4480cb004400b8b6680bf005c04486650245013638180d0805306dc254400580d200140148005042900a60dc80290b521d1a002c005009a16a402f823d062a1c0202fc005009a16a402f80650f6e1ed43dc89f70ac615cc2b2859304a611d4516845703990196002804d0b52017c0b18cf10ffa141c24e8253011a014a02fc7d319e21eaa002c0050365013601486d5009a1e2c3fe82070d5101360268cf10eea081c34d404d99e21ed2014c7f70d4e081c3c440278676269a00bc0590052022c03482c3061e005c0138011009a030c2d08ba900c90136026801702a6022c02c8622809b016407180bf19ca33542aa8027002200a412e82df131a01640264017811600a402c8069009a028c27482c301de05b40fb818902f2024406c8015002e030402f80e28123343c14d80ab19c9009e00880590122335401381ef0126093468f804c804f025c02c8091178a038c0458011009a188c4c6864307fe33d4013409780d2016404580290585024e048801103da01645e28ce50256066a048c00901ba016404880f91a660132048c0530122054c2d9409181ba0164692408b80b201ee02e804c80cb00a412b404b886e020a024c045009500c66828990805301a403d855107fa01a4157809f016e01640698029117a25246038b9b0c5a014c6a180308053034c02c80b700d2027c1578049061e0d5c1a880910051012600e8b7d122a2ac45a58a21037229b2014c0d300b202dc034809f055e15441ab808b06a20cdc152804914ba024c55789e711d22a741328aa302ce00a41918a6d05d601941288439024a02ec40c409380a60c8417589bd121217245a040498aa20d5c0b68049097502464c682db012e0e02045c91113922ddc5bc8b470b922ab2018c61f0b620bdc0188965118629b44a9408186422df203dc07b009901f61ed83b50375001e22b83db000e15d42c08d7a80ef28545524073841a001c284406d808a309a02fc1f30c36031c031805f0282131a033c1b50e6101761f88cbb00ba12041ad81930c49017624083f108fe11940c68197023a2f040338d3300b9019e0a686450ba20d84158806700d901760c68193023a04340048b951722092c0be805c80db06fc02182e480bb2b4457d821f142500ce0198972805b0c4c0164011813e1d5c1fc828300222f246a7805d00da02444bb406d9a66281202ec317013e01a2016caa5005a014a023caaf007f02dc552403988ae06e4091402198160262007c13317b60524004c0090042003c01c8cc5188a01b201cc00f0042002405a813d1712021c01f80ad012605cc0158313019e2e3404f82e303d100260108087001e06fc0a1813d007e00e4004802b0626027c0cc81e9083a107c15980471782049c06485d2808f2a4407640398072002609e8589004200fc0078009010e06fc036821d02e603b201cc00f007e00843ff8087028606642248ba1034e000c02980728043003c0df8143027a00fc08280b10152) (ReplayFast.packedGroup 6 0x8ac0184013803200340c6803f01ea10d401d8012803300440058175003a00dc0ba86e9140e00a2006c011000a05d400c800d0332017400e8175000a066402e86e8801b0cdc5e383c1180e009c07a8a91001a2e3a00cc01902ea00d40ba8005005e002c00881990f8e31140bb806b09de281c26080230456262c02b89ab136a03fc4d94037800a05d416a85cf00f1008e005800502ea23dc583865315de03fc57140198012010400a804a800b010c00a8005003200f411582b9137d006600286bf00850016021805d000a2c1c11589ca800b00640028011054a010c0058023008e115c0278037071a281c27784c101a601f2027c0050032010c1528011004626ba023c0111399008e0ba805d0f8e002c115890509de130458484571af6062c523401980460016021804b008e0064002805d009e26e200cc005008601741158019009f016c054404b802205d40f780c3008f2a1c1158990803b002400e4043807e0024020c01102ea007201fc1750349008e152800b1526281c01184d4805305d40e1402393220d0400882570c8e0b340118aaa804b00fc020802504b6023436d804302c20424689877c804b00943d086db00861df43d28475171a003c3c682110f3a10dc4bd849b071e00a2021c03f0f45009601280418f4a00fe01f8040804b00941934041804a1ea201fc0250dc200fc012816513ee15946778782807f024c012c041007e0244020807b00be10dc1ca8475048212cc18d80248083059402087a70dbe1e040898bb91a1a1e2c12d800f0f3e30642b285610a2a146c2a383c50f0e2e341088bc70f2204640c3879b1a161e52020c04102ca010c0238cf101d612dc2348776808f00440258ab080871b7423a877f09160c6c3c7404180821b74678877e8083011c2b285930086059424284570ac615cc02080fb04b50106007877b07160102023c1650251010e23a8496808311d44f7403f82ca058c012403980720adc0c9805d021d00e66a780e7006b01740d24033801207ba013c99305aa009a012c09700ee01a40458475010610dc1ca802500a2126c56684a8804b01dc0458083072a025c21b806908ea00cc04c8035054a0044195839d170a11fc0fb827b144e009459b40358116022404b807700d200cc08a80990b2e003c2b4805107160ea2019c33708ee12040088033012e00e4045403388ee00cc0b280610aca164c0a386eb006a11dc19b8481002200e60258b80806b11dc019816500c215942c981470ddd00ce1c88082805b0684003c00703d900960058a0680470dec0478c3f085210b400380c0801706d422481a70016021c011400b8b96064c00581b9156213dc0c880230c0a3522005c023037200942c3800b13162a641178a82801706240da8191022e0fd41df81b918662ac40128033005a23244ca897f0662013c00580bd030100ce0dc81b511de2ae451e8a8f009e002c0c081c703e232d4532402d854a091429284c10a46097c0c481b5022e0fd40dc8c33156202dc1178b07146e296c202848708de05aa012c023036a326a011c1d7037224cc0118a87156207140818a60804706e4320401b808a01b42b74015801200540eb801a802b3254240819106b60d7402e80110046005401680af05320a7200ac481192a0d6c0fb898d06560b8400a829c804712040c8835d00ba032a00dc0110012120401080c30035008600481e680370d6c1ae8054802f006c0118021008e00941778aa515462acc143837904ca2aac54e8461002e00cc4f3840117d21702019c1db0065005e47482b9002d00ce0b3840307b60e7c1078c5909d9009601080251265008e01080251266008437a802307fa0d5c13f89490ca2009402383db08620bbc55282af13ce2e6c47480d915462a740b38c6f08660a1c130840314da13b42738aab013a0a42012cc3b0065008601f8aa5155e008401a803307fa009454e8021008610c4020803913cd01060da80b5014900e621880210066010c30482b90dce0d4401c80c701362ab45368071041e07e41758161035e2fb201cc08f017e01fc0da82ff03f223a2010c021126500ce0198035800212ea010c2f7155900760f7801101862ac400e8123047210dc321401d818600d400e80b7010e02ac05085dc803b030c00b801d152600440618ab1154a00d40c980590042005c00e8041002212d41528ab1060a2acc4998647155e2a8c23a846f103a18dc2098423007101060618017003a00d40c98191019500d60618011173600ce0048a72803b0a9406180cd05fe12ec0088a7300122e6c55282b715660ae4157865b0a41006e0088ab0800f00040f44003858e00d2000c0a3001e006c00e805303ca028c19b8007000206240c888f703262c1c001843703be01bc0198a45147e0b9c06b8a43060a2902019c44f00e6299a00dc1890322000447b801d000e028c19b81e503262c1c001845700ea20f2001c0cf089e2922000c01d00a6001c0bd80a3066e077c02081e5010e02b438781910312064c2c780b3001e01bc0198063015e006c0018387075215942b085150b2601d40328081014e11540004081907234743ef400184b2122c67880010dfa127c38a40658f06081c03240758e3a037c41f4063979e0f344c68219045202141828ad90bde08bc4c280b1133e08d44d04033866e064c037858f0166014c043809b072a)) (q (ReplayFast.packedGroup 4 0x190c000c007032600040648001000e353c00381911a92001400140078026001601580018002064c00240018002064400240018002027c004804503de003432c8949000e17ec0144007813e000400a8009008a003407981ef000e006c5488b8d129212d43d9838703120a9400e801f001e052c39385490a5a143401781d4801f00040828083020e298c212400d8002027c0228007001207bc00a810b001e009400685e30586005c14a8058802f042c08f8171027e0cd4011400d813e00040048045000e07bc085800f03120d64643829d172a02e411980cd0c96014a002c02100030014240800d00022cac31f822707f500360168005813e00140008b2b028a001c0ac800d004e0f344c680fd07f500360028001163a06440124005866e027c00c800f000e321c0188053000a0034173801680630a940334019813e09f400381a50176179c4c68023003100be06a81cf12cd00b624081a4804b0124012402983e20132013c1f10335008e0f88094803b1f6c012401997fe0092002c0051405005e0028a0e80270014509400d94420016008800502ea003400a83cb0066030a006c1750c4a00160068013000a002401f4005801a00e40ba80050332002c06880c3002e190a009c3fd19750036009805d002a0044005800d186a00b409180c3150e) (ReplayFast.packedGroup 1 0xb000e002c002801100022ac421b8002800b002c00240018002030a003c0010471001600081228007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16581 : (runProg 6 (evenMask 217) (s16581,get4 s16581 0) p16581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h76 h78 h84 h88 h90 h94 h96 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u94 94) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95) 96)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have good : Claims4 f s16581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5788 u124 124) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z7246 u94 94),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R u113 Z2577 113),(R Z4358 u120 120)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1760 u102 102),(R Z7500 u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R Z4750 u76 76) u126 126)⟩,⟨⟨(R u65 Z452 65),(R (R Z6843 u44 44) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z2001 u40 40),(R (R (R Z7718 u44 44) u94 94) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3524,(R (R Z5020 u76 76) u126 126)⟩,⟨⟨(R Z940 u20 20),Z7055,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2344 u111 111) u125 125),(R (R Z7848 u44 44) u108 108),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3823,(R (R Z5441 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5819 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1294 26),(R (R Z7285 u44 44) u108 108),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R (R Z2694 u120 120) u124 124),(R Z4512 u126 126)⟩,⟨⟨Z270,Z6607,Z270,Z270⟩,⟨Z1814,(R (R Z7539 u40 40) u88 88),Z1814,Z1814⟩,Z3185,(R (R Z4837 u91 91) u126 126)⟩,⟨⟨(R Z586 u28 28),Z6917,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2108,(R (R (R Z7749 u40 40) u44 44) u108 108),Z2108,Z2108⟩,Z3620,(R Z5314 u91 91)⟩,⟨⟨Z1051,Z7105,Z1051,Z1051⟩,(R u63 (R u15 Z2411 15) 63),Z3875,(R (R Z5503 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5959,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1452,(R Z7344 u94 94),Z1452,Z1452⟩,Z2778,(R Z4648 u126 126)⟩,⟨⟨(R u79 Z331 79),(R Z6720 u94 94),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1867,(R (R Z7581 u40 40) u94 94),Z1867,Z1867⟩,Z3320,(R Z4937 u76 76)⟩,⟨⟨(R u78 Z706 78),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z2145,(R (R Z7771 u44 44) u108 108),Z2145,Z2145⟩,Z3668,(R Z5361 u124 124)⟩,⟨⟨Z1082,(R Z7157 u40 40),Z1082,Z1082⟩,(R u113 Z2527 113),(R (R Z4086 u76 76) u102 102),(R (R (R Z5623 u91 91) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6151 u44 44) u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2920 49),(R (R Z4720 u112 112) u126 126)⟩,⟨⟨Z392,Z6791,Z392,Z392⟩,⟨(R Z1922 u102 102),Z7631,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3399,(R (R Z4965 u76 76) u126 126)⟩,⟨⟨(R u15 Z763 15),(R (R Z7022 u44 44) u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2184 u108 108),(R (R (R Z7818 u40 40) u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3758,(R Z5402 u126 126)⟩,⟨⟨Z1109,(R (R Z7204 u88 88) u94 94),Z1109,Z1109⟩,(R u49 Z2545 49),(R Z4297 u112 112),(R (R Z5757 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5798 u102 102) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1198,Z7256,Z1198,Z1198⟩,(R u113 Z2623 113),(R Z4424 u91 91)⟩,⟨⟨(R u65 Z221 65),(R Z6503 u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1765,(R (R Z7518 u88 88) u94 94),Z1765,Z1765⟩,(R u63 Z3024 63),Z4794⟩,⟨⟨(R u26 Z475 26),(R (R Z6858 u44 44) u108 108),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z2010,(R (R (R Z7725 u44 44) u94 94) u108 108),Z2010,Z2010⟩,Z3545,(R (R (R Z5027 u76 76) u102 102) u124 124)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z7084 u88 88) u94 94),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z2350,Z3830,(R Z5469 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5833 u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1298 26),Z7289,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2732 113),(R Z4596 u102 102)⟩,⟨⟨(R u78 Z275 78),(R (R (R Z6635 u40 40) u44 44) u108 108),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1822,(R (R Z7550 u40 40) u88 88),Z1822,Z1822⟩,(R Z3198 u64 64),(R Z4866 u124 124)⟩,⟨⟨(R u15 Z634 15),Z6936,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2113,(R (R Z7754 u44 44) u108 108),Z2113,Z2113⟩,Z3637,(R Z5340 u91 91)⟩,⟨⟨Z1063,(R Z7127 u94 94),Z1063,Z1063⟩,(R (R (R Z2475 u40 40) u44 44) u64 64),Z3884,(R (R Z5508 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6011 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z7351 u94 94),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R (R (R Z2803 u102 102) u120 120) u126 126),(R Z4664 u120 120)⟩,⟨⟨(R u79 Z341 79),(R Z6734 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1871,(R (R Z7592 u44 44) u108 108),Z1871,Z1871⟩,Z3326,(R (R Z4943 u76 76) u102 102)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z6993,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z2155,(R (R Z7788 u44 44) u108 108),Z2155,Z2155⟩,Z3686,(R Z5379 u120 120)⟩,⟨⟨Z1086,(R (R Z7163 u44 44) u108 108),Z1086,Z1086⟩,(R u113 Z2531 113),(R (R Z4118 u76 76) u126 126),(R (R (R Z5650 u91 91) u120 120) u124 124)⟩⟩,⟨⟨⟨Z141,Z6195,Z141,Z141⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2958 113),(R (R Z4730 u124 124) u126 126)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z6801 u44 44) u88 88) u108 108),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1931,(R (R (R Z7692 u44 44) u94 94) u108 108),Z1931,Z1931⟩,Z3460,(R (R (R Z4987 u76 76) u91 91) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7030 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2212 u44 44),(R (R (R Z7826 u40 40) u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3762,(R Z5410 u124 124)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z7213 u88 88),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u49 Z2549 49),(R Z4305 u124 124),(R Z5764 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5806 u102 102) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z7271,Z1235,Z1235⟩,Z2647,(R (R Z4460 u91 91) u120 120)⟩,⟨⟨(R u65 Z232 65),Z6535,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1789,(R (R Z7524 u40 40) u88 88),Z1789,Z1789⟩,(R (R Z3092 u44 44) u64 64),(R Z4804 u102 102)⟩,⟨⟨Z512,(R (R Z6874 u44 44) u108 108),Z512,Z512⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z7730 u94 94),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,Z3572,(R (R Z5040 u76 76) u124 124)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2359,Z3858,(R (R Z5479 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5853 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1308 26),(R Z7296 u94 94),(R u26 Z1308 26),(R u26 Z1308 26)⟩,Z2753,(R (R Z4610 u102 102) u120 120)⟩,⟨⟨(R u78 Z287 78),(R (R Z6675 u44 44) u108 108),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1847,(R (R (R Z7559 u44 44) u88 88) u108 108),Z1847,Z1847⟩,(R Z3203 u64 64),(R (R Z4874 u102 102) u124 124)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z6949 u88 88),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z2133,(R (R Z7760 u44 44) u108 108),Z2133,Z2133⟩,Z3644,(R Z5346 u91 91)⟩,⟨⟨Z1074,Z7133,Z1074,Z1074⟩,(R u49 Z2510 49),(R Z3976 u76 76),(R Z5610 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6063,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1505 26),(R (R (R Z7378 u40 40) u44 44) u108 108),(R u26 Z1505 26),(R u26 Z1505 26)⟩,(R u63 Z2814 63),(R Z4692 u126 126)⟩,⟨⟨Z349,(R Z6750 u88 88),Z349,Z349⟩,⟨Z1893,(R (R (R Z7613 u40 40) u44 44) u108 108),Z1893,Z1893⟩,Z3359,(R (R Z4950 u76 76) u124 124)⟩,⟨⟨(R u15 Z730 15),Z6999,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2170,(R Z7801 u40 40),Z2170,Z2170⟩,Z3703,(R Z5384 u102 102)⟩,⟨⟨Z1090,Z7167,Z1090,Z1090⟩,(R u113 Z2536 113),Z4266,(R Z5668 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6219,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1723,(R (R (R Z7469 u40 40) u44 44) u108 108),Z1723,Z1723⟩,(R u26 Z2972 26),(R Z4739 u76 76)⟩,⟨⟨(R u65 Z434 65),Z6817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1941,(R Z7696 u94 94),Z1941,Z1941⟩,Z3491,(R Z4992 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7039 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7836 u44 44) u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3767,(R (R Z5415 u120 120) u124 124)⟩,⟨⟨Z1129,(R (R Z7222 u44 44) u108 108),Z1129,Z1129⟩,(R u113 Z2569 113),(R Z4310 u126 126),(R Z5773 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5813 u102 102) u112 112) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1283 u90 90) u91 91),(R Z7277 u40 40),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,(R Z2670 u20 20),Z4488⟩,⟨⟨(R u65 Z239 65),Z6555,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1798,(R Z7530 u88 88),Z1798,Z1798⟩,(R u63 Z3126 63),(R Z4812 u126 126)⟩,⟨⟨(R u15 Z531 15),Z6884,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2083,(R Z7741 u40 40),Z2083,Z2083⟩,Z3579,(R (R (R Z5053 u76 76) u112 112) u126 126)⟩,⟨⟨(R (R u84 Z1019 84) u88 88),Z7098,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,Z2369,Z3866,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5862 u124 124) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),(R Z7311 u88 88),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2768,(R (R Z4620 u102 102) u126 126)⟩,⟨⟨(R u15 Z309 15),Z6695,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1857,(R Z7565 u88 88),Z1857,Z1857⟩,(R u63 Z3244 63),(R Z4897 u126 126)⟩,⟨⟨(R u79 Z659 79),(R Z6958 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2141,Z7765,Z2141,Z2141⟩,Z3651,(R (R Z5350 u91 91) u124 124)⟩,⟨⟨Z1078,(R (R Z7140 u44 44) u108 108),Z1078,Z1078⟩,(R u49 Z2522 49),(R Z4040 u120 120),(R (R Z5616 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6103,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7391 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2880 u40 40) u64 64),(R (R Z4710 u112 112) u120 120)⟩,⟨⟨(R Z378 u40 40),Z6763,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1911,(R (R Z7626 u44 44) u108 108),Z1911,Z1911⟩,Z3380,(R Z4959 u76 76)⟩,⟨⟨(R u79 Z747 79),Z7012,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2180,(R (R Z7810 u44 44) u108 108),Z2180,Z2180⟩,Z3742,(R Z5393 u112 112)⟩,⟨⟨Z1094,(R Z7188 u88 88),Z1094,Z1094⟩,Z2541,(R Z4278 u102 102),(R (R Z5678 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z6331 u44 44) u108 108),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1737,Z7486,Z1737,Z1737⟩,(R u26 Z2983 26),(R Z4746 u76 76)⟩,⟨⟨(R u65 Z446 65),(R Z6836 u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1946 u40 40),(R Z7711 u94 94),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3501,(R (R Z4999 u76 76) u120 120)⟩,⟨⟨(R u84 Z902 84),(R (R Z7048 u44 44) u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2300,(R (R Z7844 u44 44) u108 108),Z2300,Z2300⟩,Z3799,(R Z5436 u91 91)⟩,⟨⟨Z1167,(R Z7238 u94 94),Z1167,Z1167⟩,(R u113 Z2573 113),Z4332,(R (R Z5784 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5791 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1185,(R (R Z7252 u44 44) u108 108),Z1185,Z1185⟩,(R u49 Z2597 49),(R Z4362 u124 124)⟩,⟨⟨(R u1 Z201 1),Z6411,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1761 u102 102),(R (R Z7512 u88 88) u94 94),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z3015 u90 90) u124 124),(R Z4786 u91 91)⟩,⟨⟨Z455,(R Z6849 u40 40),Z455,Z455⟩,⟨(R Z2002 u40 40),(R Z7722 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3536,(R (R Z5024 u76 76) u102 102)⟩,⟨⟨(R Z941 u20 20),(R Z7068 u88 88),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7849,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3826,(R (R Z5442 u91 91) u126 126)⟩⟩,⟨⟨⟨Z35,(R Z5820 u120 120),Z35,Z35⟩,⟨(R u26 Z1295 26),(R (R Z7286 u44 44) u108 108),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u49 Z2706 49),(R Z4556 u102 102)⟩,⟨⟨(R Z271 u14 14),(R (R Z6611 u44 44) u108 108),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1817,(R (R (R Z7541 u44 44) u88 88) u108 108),Z1817,Z1817⟩,Z3194,(R Z4840 u102 102)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6921 u94 94),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2109,(R Z7750 u40 40),Z2109,Z2109⟩,Z3632,Z5317⟩,⟨⟨Z1052,(R Z7118 u94 94),Z1052,Z1052⟩,(R u63 (R u15 Z2417 15) 63),Z3876,(R (R Z5504 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5975 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1469,(R Z7345 u94 94),Z1469,Z1469⟩,(R (R (R Z2800 u102 102) u120 120) u126 126),Z4652⟩,⟨⟨(R u79 Z334 79),(R (R Z6726 u44 44) u108 108),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1868 u108 108),(R (R (R Z7583 u44 44) u94 94) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3321,(R (R Z4939 u76 76) u91 91)⟩,⟨⟨(R u78 Z715 78),(R Z6988 u94 94),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z2146,(R (R (R Z7777 u40 40) u44 44) u108 108),Z2146,Z2146⟩,Z3670,(R Z5373 u102 102)⟩,⟨⟨Z1083,(R (R Z7158 u44 44) u108 108),Z1083,Z1083⟩,(R u113 Z2528 113),(R (R Z4087 u76 76) u102 102),(R (R (R Z5624 u91 91) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7409 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2932 49),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z6793 u88 88),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1923,(R Z7688 u94 94),Z1923,Z1923⟩,Z3434,(R (R Z4981 u76 76) u91 91)⟩,⟨⟨(R u15 Z765 15),(R (R Z7027 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2185 u108 108),(R (R (R Z7823 u40 40) u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3759,(R Z5404 u112 112)⟩,⟨⟨Z1112,(R Z7205 u88 88),Z1112,Z1112⟩,(R u49 Z2546 49),(R Z4298 u112 112),(R (R Z5758 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5800 u102 102) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z7260 u44 44) u108 108),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u113 Z2624 113),(R Z4432 u91 91)⟩,⟨⟨(R u65 Z225 65),(R (R Z6507 u40 40) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1786,(R (R Z7519 u88 88) u94 94),Z1786,Z1786⟩,(R u63 Z3025 63),(R Z4795 u112 112)⟩,⟨⟨(R u78 Z492 78),(R (R (R Z6864 u40 40) u44 44) u108 108),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z2025 u111 111),(R (R (R Z7726 u44 44) u94 94) u108 108),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3547,(R (R (R Z5028 u76 76) u102 102) u126 126)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z7085 u88 88),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2351,Z3831,(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5834 u112 112) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1305 26),Z7290,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u113 Z2733 113),(R Z4600 u102 102)⟩,⟨⟨Z276,(R (R Z6655 u44 44) u108 108),Z276,Z276⟩,⟨Z1828,(R (R (R Z7552 u44 44) u88 88) u108 108),Z1828,Z1828⟩,(R Z3199 u64 64),(R Z4869 u102 102)⟩,⟨⟨(R Z643 u14 14),(R (R Z6941 u44 44) u108 108),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z2115,Z7755,Z2115,Z2115⟩,Z3639,(R Z5342 u91 91)⟩,⟨⟨Z1064,Z7128,Z1064,Z1064⟩,(R (R Z2477 u44 44) u64 64),Z3885,(R Z5588 u91 91)⟩⟩,⟨⟨⟨Z87,Z6015,Z87,Z87⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z7355 u40 40),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z4668 u124 124)⟩,⟨⟨(R u79 Z343 79),Z6735,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1873,Z7596,Z1873,Z1873⟩,Z3351,(R Z4945 u76 76)⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z6994 u40 40),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z2156,(R (R Z7789 u44 44) u108 108),Z2156,Z2156⟩,Z3697,(R Z5380 u124 124)⟩,⟨⟨Z1087,(R (R Z7164 u44 44) u108 108),Z1087,Z1087⟩,(R u113 Z2532 113),(R (R Z4120 u76 76) u126 126),(R (R (R Z5651 u91 91) u120 120) u126 126)⟩⟩,⟨⟨⟨Z146,Z6203,Z146,Z146⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7441 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2961 u123 123) u125 125),(R (R Z4732 u124 124) u126 126)⟩,⟨⟨(R u1 Z411 1),(R Z6802 u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1932,(R Z7693 u94 94),Z1932,Z1932⟩,Z3465,(R (R (R Z4988 u76 76) u91 91) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7032,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2214 u44 44),(R Z7828 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3763,(R (R Z5412 u112 112) u120 120)⟩,⟨⟨(R Z1125 u88 88),(R Z7214 u88 88),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u49 Z2550 49),(R Z4306 u124 124),Z5768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5807 u102 102) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z7273 u40 40) u44 44) u108 108),(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2652,(R (R Z4464 u91 91) u124 124)⟩,⟨⟨(R u65 Z233 65),Z6539,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1791,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1791,Z1791⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4809 u112 112)⟩,⟨⟨(R u15 Z518 15),(R (R Z6875 u44 44) u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z7732 u94 94),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,Z3574,(R (R Z5041 u76 76) u126 126)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R Z7091 u88 88),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,Z2360,Z3860,(R (R Z5480 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5857 u112 112) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u26 Z1311 26) u28 28),(R (R Z7302 u44 44) u108 108),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,Z2756,(R (R Z4612 u102 102) u120 120)⟩,⟨⟨(R u78 Z290 78),(R (R Z6679 u44 44) u108 108),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1850,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1850,Z1850⟩,(R u63 Z3237 63),(R (R Z4875 u102 102) u126 126)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z2134,(R (R Z7761 u44 44) u108 108),Z2134,Z2134⟩,Z3645,(R Z5347 u91 91)⟩,⟨⟨Z1075,Z7134,Z1075,Z1075⟩,(R u49 Z2511 49),(R Z4000 u91 91),(R (R Z5613 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6083 u44 44) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1507 26),(R Z7381 u40 40),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u63 Z2815 63),(R Z4696 u112 112)⟩,⟨⟨Z353,Z6751,Z353,Z353⟩,⟨Z1894,(R Z7617 u40 40),Z1894,Z1894⟩,Z3372,(R (R Z4951 u76 76) u126 126)⟩,⟨⟨(R u15 Z731 15),(R (R Z7004 u44 44) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2171,(R (R Z7803 u44 44) u108 108),Z2171,Z2171⟩,Z3706,(R (R Z5386 u102 102) u112 112)⟩,⟨⟨Z1091,Z7168,Z1091,Z1091⟩,(R u113 Z2537 113),Z4268,(R Z5670 u124 124)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z6255,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1733,(R (R Z7481 u44 44) u108 108),Z1733,Z1733⟩,Z2977,(R Z4741 u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z6829 u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1942,(R (R (R Z7700 u44 44) u94 94) u108 108),Z1942,Z1942⟩,Z3495,(R (R Z4993 u76 76) u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7043,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z7839,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3773,(R (R Z5417 u124 124) u126 126)⟩,⟨⟨Z1130,Z7223,Z1130,Z1130⟩,(R u113 Z2570 113),(R Z4312 u126 126),(R Z5775 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5814 u102 102) u120 120) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R Z7278 u44 44) u108 108),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,(R Z2671 u20 20),(R Z4500 u112 112)⟩,⟨⟨Z247,Z6559,Z247,Z247⟩,⟨Z1799,(R Z7533 u88 88),Z1799,Z1799⟩,(R u63 Z3127 63),(R Z4828 u91 91)⟩,⟨⟨(R u79 Z551 79),(R Z6906 u94 94),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2099,(R (R Z7743 u44 44) u108 108),Z2099,Z2099⟩,Z3589,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩,⟨⟨Z1023,(R Z7100 u40 40),Z1023,Z1023⟩,(R Z2370 u14 14),Z3868,(R Z5497 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2769,Z4624⟩,⟨⟨(R u15 Z315 15),Z6713,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1863,(R Z7566 u88 88),Z1863,Z1863⟩,(R (R u63 Z3247 63) u64 64),(R (R Z4898 u112 112) u120 120)⟩,⟨⟨(R u79 Z660 79),(R Z6960 u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2142,Z7766,Z2142,Z2142⟩,Z3661,(R (R Z5351 u91 91) u126 126)⟩,⟨⟨Z1079,Z7144,Z1079,Z1079⟩,(R u49 Z2524 49),(R Z4044 u124 124),(R (R Z5617 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6115 u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7400 u88 88) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2883 u40 40) u64 64),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨Z380,(R Z6768 u94 94),Z380,Z380⟩,⟨(R Z1918 u102 102),Z7627,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3392,(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u79 Z748 79),Z7014,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2181,(R (R Z7811 u44 44) u108 108),Z2181,Z2181⟩,Z3745,(R Z5395 u124 124)⟩,⟨⟨Z1095,(R Z7191 u94 94),Z1095,Z1095⟩,(R u49 Z2542 49),(R Z4280 u102 102),(R Z5700 u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z6363 u88 88),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1752,(R Z7491 u88 88),Z1752,Z1752⟩,(R u26 Z2984 26),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u65 Z447 65),(R Z6837 u94 94),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1948 u40 40),(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3505,(R (R Z5000 u76 76) u124 124)⟩,⟨⟨(R u84 Z903 84),Z7050,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2326,(R (R Z7845 u44 44) u108 108),Z2326,Z2326⟩,Z3813,(R Z5438 u91 91)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z7240 u94 94),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2574 113),(R Z4334 u102 102),(R (R Z5785 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5792 u102 102) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1186,Z7254,Z1186,Z1186⟩,(R u49 Z2598 49),(R Z4364 u124 124)⟩,⟨⟨(R u1 Z212 1),(R (R Z6431 u44 44) u108 108),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1762,(R (R Z7513 u88 88) u94 94),Z1762,Z1762⟩,(R (R Z3016 u90 90) u126 126),Z4787⟩,⟨⟨Z459,(R (R Z6851 u44 44) u108 108),Z459,Z459⟩,⟨Z2004,(R (R (R Z7723 u44 44) u94 94) u108 108),Z2004,Z2004⟩,Z3540,(R (R (R Z5025 u76 76) u102 102) u112 112)⟩,⟨⟨(R u84 Z949 84),Z7069,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7851,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3828,(R Z5450 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5824 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1296 26),Z7287,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u49 Z2707 49),(R Z4580 u120 120)⟩,⟨⟨(R Z272 u14 14),Z6615,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1818,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u108 108),Z1818,Z1818⟩,Z3195,(R Z4845 u112 112)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z6930,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2110,(R Z7751 u40 40),Z2110,Z2110⟩,Z3633,(R Z5323 u112 112)⟩,⟨⟨Z1057,(R (R Z7121 u40 40) u94 94),Z1057,Z1057⟩,(R u63 (R u15 Z2420 15) 63),Z3880,(R (R Z5505 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5991,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1470,(R (R Z7346 u40 40) u94 94),Z1470,Z1470⟩,(R (R Z2801 u120 120) u126 126),Z4656⟩,⟨⟨(R u79 Z335 79),Z6729,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1869 u108 108),(R Z7584 u94 94),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3324,(R Z4940 u76 76)⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z6989 u94 94),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z2153,(R Z7779 u40 40),Z2153,Z2153⟩,Z3672,Z5377⟩,⟨⟨Z1084,Z7159,Z1084,Z1084⟩,(R u113 Z2529 113),(R (R Z4088 u76 76) u102 102),(R (R Z5640 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6163,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7410 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2946 113),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z6795 u88 88) u94 94),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1929,(R (R Z7690 u40 40) u94 94),Z1929,Z1929⟩,Z3437,(R (R (R Z4982 u76 76) u91 91) u102 102)⟩,⟨⟨(R u15 Z767 15),(R (R Z7028 u44 44) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2186 u108 108),(R (R (R Z7824 u40 40) u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3760,(R Z5406 u124 124)⟩,⟨⟨Z1121,(R Z7206 u88 88),Z1121,Z1121⟩,(R u49 Z2547 49),(R Z4299 u112 112),(R (R Z5759 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5801 u102 102) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z7264,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,(R u113 Z2636 113),(R (R Z4456 u91 91) u112 112)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1787,(R (R Z7520 u88 88) u94 94),Z1787,Z1787⟩,(R u63 Z3036 63),(R Z4797 u124 124)⟩,⟨⟨(R u78 Z503 78),(R Z6866 u40 40),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7728 u94 94),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3551,(R (R Z5038 u76 76) u112 112)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z7087 u88 88),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,Z2353,Z3832,(R (R Z5477 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5843 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1306 26),Z7291,(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u113 Z2745 113),(R Z4604 u102 102)⟩,⟨⟨(R u78 Z281 78),Z6659,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1834,(R (R (R Z7557 u44 44) u88 88) u108 108),Z1834,Z1834⟩,(R Z3200 u64 64),(R Z4871 u102 102)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z6943,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z2116,Z7758,Z2116,Z2116⟩,Z3641,(R (R Z5343 u91 91) u102 102)⟩,⟨⟨Z1070,Z7131,Z1070,Z1070⟩,(R (R Z2478 u40 40) u64 64),Z3886,(R (R Z5589 u91 91) u102 102)⟩⟩,⟨⟨⟨Z88,Z6019,Z88,Z88⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z7365 u44 44) u108 108),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R u63 Z2808 63),(R Z4672 u126 126)⟩,⟨⟨(R u79 Z344 79),Z6738,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1885,Z7604,Z1885,Z1885⟩,Z3352,(R (R Z4948 u76 76) u112 112)⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R Z6996 u44 44) u108 108),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z2167,(R (R (R Z7798 u40 40) u44 44) u108 108),Z2167,Z2167⟩,Z3699,(R Z5381 u126 126)⟩,⟨⟨Z1088,(R (R Z7165 u44 44) u108 108),Z1088,Z1088⟩,(R u113 Z2534 113),(R Z4262 u91 91),(R Z5663 u102 102)⟩⟩,⟨⟨⟨Z159,(R Z6207 u40 40),Z159,Z159⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7442 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2965,(R Z4735 u76 76)⟩,⟨⟨(R u1 Z415 1),(R Z6804 u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1933,(R Z7694 u94 94),Z1933,Z1933⟩,Z3488,(R (R (R Z4989 u76 76) u91 91) u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7034,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2230,(R Z7830 u40 40),Z2230,Z2230⟩,Z3764,(R (R Z5413 u112 112) u124 124)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z7218,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u49 Z2551 49),(R Z4307 u124 124),Z5769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5811 u102 102) u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1280,(R Z7275 u40 40),Z1280,Z1280⟩,Z2658,(R (R Z4466 u91 91) u126 126)⟩,⟨⟨(R u65 Z237 65),(R Z6543 u40 40),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1796,(R Z7527 u88 88),Z1796,Z1796⟩,(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z4810 u120 120)⟩,⟨⟨(R u15 Z519 15),(R (R Z6876 u44 44) u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7734 u40 40),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3575,(R (R Z5050 u76 76) u126 126)⟩,⟨⟨(R u84 Z1012 84),(R Z7092 u88 88),(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2362,Z3861,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5859 u112 112) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,Z7305,Z1356,Z1356⟩,Z2765,(R (R Z4616 u102 102) u124 124)⟩,⟨⟨(R Z296 u102 102),(R (R Z6683 u44 44) u108 108),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1851,(R Z7562 u88 88),Z1851,Z1851⟩,(R u63 Z3238 63),(R Z4890 u112 112)⟩,⟨⟨(R u79 Z656 79),(R Z6955 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2135,(R (R Z7762 u44 44) u108 108),Z2135,Z2135⟩,Z3647,(R (R Z5348 u91 91) u112 112)⟩,⟨⟨Z1076,Z7135,Z1076,Z1076⟩,(R u49 Z2514 49),Z4012,(R (R Z5614 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6087,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1518 26),(R (R Z7389 u44 44) u108 108),(R u26 Z1518 26),(R u26 Z1518 26)⟩,Z2866,(R Z4700 u120 120)⟩,⟨⟨Z365,(R Z6753 u94 94),Z365,Z365⟩,⟨Z1896,(R (R Z7623 u44 44) u108 108),Z1896,Z1896⟩,Z3375,(R Z4956 u76 76)⟩,⟨⟨(R u15 Z739 15),(R Z7009 u40 40),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2172,(R (R Z7808 u44 44) u108 108),Z2172,Z2172⟩,Z3716,(R (R Z5388 u102 102) u124 124)⟩,⟨⟨Z1092,Z7169,Z1092,Z1092⟩,(R u113 Z2538 113),Z4274,(R (R Z5676 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z6275 u44 44) u108 108),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1735,(R (R Z7482 u44 44) u108 108),Z1735,Z1735⟩,(R u26 Z2978 26),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R u65 Z440 65),(R (R Z6832 u40 40) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1943,(R (R (R Z7707 u44 44) u94 94) u108 108),Z1943,Z1943⟩,Z3496,(R Z4995 u76 76)⟩,⟨⟨Z864,Z7044,Z864,Z864⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z7842,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3793,(R Z5433 u91 91)⟩,⟨⟨Z1153,Z7224,Z1153,Z1153⟩,(R u113 Z2571 113),(R Z4318 u91 91),(R Z5779 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5815 u102 102) u120 120) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1286 u90 90),(R (R Z7283 u44 44) u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u84 Z2683 84),(R Z4508 u124 124)⟩,⟨⟨Z251,Z6563,Z251,Z251⟩,⟨Z1800,(R (R (R Z7534 u44 44) u88 88) u108 108),Z1800,Z1800⟩,(R u63 Z3128 63),(R (R Z4829 u91 91) u102 102)⟩,⟨⟨(R u79 Z556 79),(R (R Z6912 u44 44) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2104,Z7744,Z2104,Z2104⟩,Z3593,(R (R (R Z5055 u76 76) u120 120) u126 126)⟩,⟨⟨Z1046,(R (R Z7102 u44 44) u108 108),Z1046,Z1046⟩,(R u78 Z2381 78),Z3873,(R Z5499 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1367,(R Z7319 u88 88),Z1367,Z1367⟩,Z2773,(R Z4640 u120 120)⟩,⟨⟨(R u15 Z318 15),Z6714,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1865 u108 108),(R Z7578 u94 94),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3317,(R (R Z4899 u112 112) u124 124)⟩,⟨⟨(R u78 Z702 78),Z6970,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z2143,Z7767,Z2143,Z2143⟩,Z3665,Z5356⟩,⟨⟨Z1080,(R (R Z7147 u44 44) u108 108),Z1080,Z1080⟩,(R u113 Z2525 113),(R Z4076 u76 76),(R (R (R Z5621 u91 91) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6131,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1659,(R Z7401 u88 88),Z1659,Z1659⟩,(R (R Z2884 u40 40) u64 64),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z383,(R Z6779 u88 88),Z383,Z383⟩,⟨(R Z1919 u102 102),Z7628,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3394,(R (R Z4963 u76 76) u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7017 u40 40) u44 44) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2182,Z7813,Z2182,Z2182⟩,Z3746,(R Z5399 u112 112)⟩,⟨⟨Z1096,(R (R Z7197 u44 44) u108 108),Z1096,Z1096⟩,(R u49 Z2543 49),Z4288,(R (R Z5702 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6371 u88 88),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1753,(R (R (R Z7496 u44 44) u88 88) u108 108),Z1753,Z1753⟩,(R (R Z3012 u124 124) u126 126),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u65 Z449 65),Z6839,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1950 u40 40),(R (R Z7715 u40 40) u94 94),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3517,(R (R Z5001 u76 76) u126 126)⟩,⟨⟨(R Z915 u90 90),Z7051,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2342 u111 111) u125 125),(R (R Z7846 u44 44) u108 108),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3814,(R (R Z5439 u91 91) u112 112)⟩,⟨⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z7243 u44 44) u94 94) u108 108),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R u113 Z2575 113),Z4350,(R (R Z5786 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5797 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1192,Z7255,Z1192,Z1192⟩,(R u49 Z2610 49),(R Z4366 u126 126)⟩,⟨⟨(R u1 Z213 1),(R Z6495 u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1763 u102 102),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R (R Z3017 u90 90) u124 124) u126 126),Z4789⟩,⟨⟨(R u26 Z473 26),(R Z6856 u40 40),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z2007,(R (R (R Z7724 u44 44) u94 94) u108 108),Z2007,Z2007⟩,Z3542,(R (R (R Z5026 u76 76) u102 102) u120 120)⟩,⟨⟨(R Z969 u91 91),(R Z7082 u88 88),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2348,Z7852,Z2348,Z2348⟩,Z3829,(R Z5452 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5828 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1297 26),Z7288,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u49 Z2719 49),(R Z4588 u126 126)⟩,⟨⟨(R Z273 u14 14),Z6623,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1821,(R (R Z7549 u40 40) u88 88),Z1821,Z1821⟩,Z3197,(R Z4864 u112 112)⟩,⟨⟨Z618,(R Z6932 u88 88),Z618,Z618⟩,⟨Z2112,(R Z7752 u40 40),Z2112,Z2112⟩,Z3635,(R Z5325 u124 124)⟩,⟨⟨Z1058,(R (R (R Z7123 u44 44) u94 94) u108 108),Z1058,Z1058⟩,(R u63 (R u15 Z2421 15) 63),Z3881,(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6007,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1490,(R (R (R Z7348 u44 44) u94 94) u108 108),Z1490,Z1490⟩,(R (R Z2802 u102 102) u120 120),(R Z4660 u112 112)⟩,⟨⟨(R u79 Z340 79),Z6731,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1870 u108 108),(R Z7587 u94 94),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3325,(R Z4942 u76 76)⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z6991 u94 94),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z2154,(R (R Z7787 u44 44) u108 108),Z2154,Z2154⟩,Z3680,(R Z5378 u112 112)⟩,⟨⟨Z1085,Z7162,Z1085,Z1085⟩,(R u113 Z2530 113),(R (R Z4110 u76 76) u120 120),(R (R (R Z5647 u91 91) u112 112) u120 120)⟩⟩,⟨⟨⟨Z139,Z6175,Z139,Z139⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7434 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2947 113),(R (R Z4728 u120 120) u126 126)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z6798 u88 88),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1930,(R Z7691 u94 94),Z1930,Z1930⟩,Z3445,(R (R Z4984 u76 76) u91 91)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7029 u44 44) u108 108),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2188 u108 108),(R (R (R Z7825 u40 40) u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3761,(R Z5407 u126 126)⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z7210 u44 44) u88 88) u108 108),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u49 Z2548 49),(R Z4300 u112 112),(R (R Z5760 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5803 u102 102) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1205 u20 20),(R (R Z7267 u44 44) u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2645 u119 119) u123 123),(R (R Z4458 u91 91) u120 120)⟩,⟨⟨(R u65 Z227 65),(R Z6519 u94 94),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1788,(R (R Z7521 u88 88) u94 94),Z1788,Z1788⟩,(R u63 Z3037 63),(R Z4798 u126 126)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6867 u40 40),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z2063,(R Z7729 u94 94),Z2063,Z2063⟩,Z3566,(R (R Z5039 u76 76) u120 120)⟩,⟨⟨(R u84 Z1006 84),(R Z7089 u88 88),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2356,Z3854,(R (R Z5478 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5851 u120 120) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1307 26),Z7292,(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R (R Z2750 u119 119) u125 125),(R (R Z4608 u102 102) u112 112)⟩,⟨⟨(R u78 Z284 78),Z6663,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1845,(R (R (R Z7558 u44 44) u88 88) u108 108),Z1845,Z1845⟩,(R Z3201 u64 64),(R (R Z4872 u102 102) u112 112)⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z6944,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z2125,(R (R Z7759 u44 44) u108 108),Z2125,Z2125⟩,Z3642,(R Z5345 u91 91)⟩,⟨⟨Z1072,(R (R Z7132 u44 44) u108 108),Z1072,Z1072⟩,(R (R (R Z2479 u40 40) u44 44) u64 64),Z3934,(R (R Z5608 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z7370 u40 40),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R u63 Z2811 63),(R Z4684 u120 120)⟩,⟨⟨(R u79 Z346 79),Z6747,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1892,Z7611,Z1892,Z1892⟩,Z3357,(R (R Z4949 u76 76) u120 120)⟩,⟨⟨(R u15 Z727 15),Z6997,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2168,(R Z7799 u40 40),Z2168,Z2168⟩,Z3701,(R Z5383 u102 102)⟩,⟨⟨Z1089,(R (R Z7166 u44 44) u108 108),Z1089,Z1089⟩,(R u113 Z2535 113),(R Z4264 u91 91),Z5665⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6215 u44 44) u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1712,Z7451,Z1712,Z1712⟩,(R u26 Z2969 26),(R (R Z4738 u76 76) u91 91)⟩,⟨⟨(R u1 Z426 1),(R Z6805 u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1934,(R Z7695 u94 94),Z1934,Z1934⟩,Z3489,(R (R (R Z4990 u76 76) u91 91) u126 126)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7036,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z7833 u44 44) u108 108),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3765,(R (R Z5414 u112 112) u126 126)⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R Z7220 u40 40),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u113 Z2568 113),(R Z4308 u124 124),(R Z5772 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z7276 u40 40),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2664,(R (R Z4468 u91 91) u126 126)⟩,⟨⟨(R u65 Z238 65),(R (R Z6551 u44 44) u108 108),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1797,(R Z7529 u88 88),Z1797,Z1797⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4811 u124 124)⟩,⟨⟨(R u15 Z524 15),(R (R Z6877 u44 44) u108 108),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z7736 u44 44) u108 108),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,Z3578,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z7094 u88 88),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,Z2365,Z3863,(R Z5490 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5860 u120 120) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1362 u28 28),(R (R Z7309 u88 88) u94 94),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2767,(R (R Z4617 u102 102) u126 126)⟩,⟨⟨(R u15 Z308 15),(R (R Z6687 u44 44) u108 108),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1856,(R Z7563 u88 88),Z1856,Z1856⟩,(R u63 Z3241 63),(R Z4894 u112 112)⟩,⟨⟨(R u79 Z657 79),(R Z6957 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2136,Z7764,Z2136,Z2136⟩,Z3649,(R (R Z5349 u91 91) u120 120)⟩,⟨⟨Z1077,Z7136,Z1077,Z1077⟩,(R u49 Z2515 49),(R Z4036 u112 112),(R (R Z5615 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6095,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7390 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2872,(R Z4708 u126 126)⟩,⟨⟨(R Z377 u40 40),Z6754,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1897,(R (R Z7625 u44 44) u108 108),Z1897,Z1897⟩,Z3378,(R (R Z4957 u76 76) u102 102)⟩,⟨⟨(R u15 Z741 15),(R (R Z7011 u44 44) u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2179,(R (R Z7809 u44 44) u108 108),Z2179,Z2179⟩,Z3719,(R (R Z5389 u102 102) u126 126)⟩,⟨⟨Z1093,Z7171,Z1093,Z1093⟩,(R u113 Z2540 113),Z4276,(R (R Z5677 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6311,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1736,Z7484,Z1736,Z1736⟩,(R u26 Z2981 26),(R Z4744 u76 76)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1944,(R Z7708 u94 94),Z1944,Z1944⟩,Z3498,(R (R Z4998 u76 76) u112 112)⟩,⟨⟨(R Z887 u20 20),(R Z7046 u40 40),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7843 u44 44) u108 108),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3794,(R (R Z5434 u91 91) u102 102)⟩,⟨⟨Z1154,Z7225,Z1154,Z1154⟩,(R u113 Z2572 113),Z4322,(R (R Z5783 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5816 u102 102) u124 124) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1293 26),(R (R Z7284 u44 44) u108 108),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u84 Z2689 84),(R Z4510 u126 126)⟩,⟨⟨Z263,(R (R Z6583 u44 44) u108 108),Z263,Z263⟩,⟨Z1809,(R Z7537 u88 88),Z1809,Z1809⟩,(R u63 Z3140 63),(R (R Z4834 u91 91) u112 112)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z6916,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z2105,Z7746,Z2105,Z2105⟩,Z3613,(R (R (R Z5056 u76 76) u124 124) u126 126)⟩,⟨⟨Z1048,Z7104,Z1048,Z1048⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),Z3874,(R Z5501 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5872 u120 120) u124 124) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1447,(R Z7343 u94 94),Z1447,Z1447⟩,Z2775,(R Z4644 u124 124)⟩,⟨⟨(R u79 Z328 79),Z6716,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1866 u108 108),(R Z7580 u94 94),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3318,(R (R Z4900 u112 112) u126 126)⟩,⟨⟨(R u78 Z704 78),(R Z6982 u94 94),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z2144,Z7768,Z2144,Z2144⟩,Z3666,(R Z5359 u112 112)⟩,⟨⟨Z1081,(R (R (R Z7153 u40 40) u44 44) u108 108),Z1081,Z1081⟩,(R u113 Z2526 113),(R (R Z4085 u76 76) u102 102),(R (R (R Z5622 u91 91) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6139,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7402 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2912,(R (R Z4718 u112 112) u126 126)⟩,⟨⟨Z386,(R Z6782 u94 94),Z386,Z386⟩,⟨(R Z1920 u102 102),Z7629,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3395,(R (R Z4964 u76 76) u124 124)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z7020 u40 40),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R Z2183 u108 108),Z7817,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3756,(R Z5401 u124 124)⟩,⟨⟨Z1108,(R Z7202 u88 88),Z1108,Z1108⟩,(R u49 Z2544 49),Z4296,(R (R Z5707 u124 124) u126 126)⟩⟩,⟨⟨⟨Z194,(R Z6379 u88 88),Z194,Z194⟩,⟨(R Z1759 u102 102),(R Z7497 u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u65 Z450 65),(R Z6841 u40 40),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1977,(R (R Z7717 u40 40) u94 94),Z1977,Z1977⟩,Z3521,(R (R Z5018 u76 76) u120 120)⟩,⟨⟨Z917,(R Z7054 u88 88),Z917,Z917⟩,⟨(R Z2343 u111 111),(R (R Z7847 u44 44) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3817,(R (R Z5440 u91 91) u120 120)⟩,⟨⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z7244 u94 94),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u113 Z2576 113),(R Z4356 u112 112),(R (R Z5787 u120 120) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16581 ok16581)
