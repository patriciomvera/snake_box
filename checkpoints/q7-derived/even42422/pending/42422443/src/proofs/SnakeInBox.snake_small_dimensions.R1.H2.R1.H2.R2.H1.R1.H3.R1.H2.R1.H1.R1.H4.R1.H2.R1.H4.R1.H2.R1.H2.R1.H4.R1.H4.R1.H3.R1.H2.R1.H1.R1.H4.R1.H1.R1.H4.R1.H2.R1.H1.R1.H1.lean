import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s38425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 945866977925742628) (lf 57349)) (node (lf 1319067) (lf 819738700702728216) (lf 1319067) (lf 1319067)) (node (lf 11658900734477227950124) (lf 119852807913548) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 62129722712141) (lf 81368558239752) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5033517067) (lf 3473751) (lf 101159767867448) (lf 5033517067)) (node (lf 31338833158153) (lf 981870486714220572) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339945998) (lf 129757338238984) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 120953259130888) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 1597475) (lf 120953259130948) (lf 5570256915)) (node (lf 1466419) (lf 810742497369554988) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 122609640030244) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114361) (lf 8707773006888699510796) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598996) (lf 756683907872915472) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135801968418983) (lf 981883681256456244) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 6375915588) (lf 1892581) (lf 1892581)) (node (lf 1153058960071049438) (lf 1062930883168223252) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1138823) (lf 3408183) (lf 828753595599355942) (lf 1138823)) (node (lf 6509830169) (lf 927825091759816728) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 8043744299713359953998) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 120952453365768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217707533) (lf 3473761) (lf 101162049650744) (lf 42334217707533)) (node (lf 15772000427) (lf 6862999535715749363752) (lf 15772000427) (lf 15772000427)) (node (lf 102157552558725185994768402) (lf 76972189843468) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676543674628493180980) (lf 747674506507878412) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190542357) (lf 13087637548) (lf 1099008059235991622) (lf 46731190542357)) (node (lf 8929061900174174208146) (lf 117659287601196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555817045) (lf 1004418176765280294) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 81368558370836) (lf 16846250203) (lf 16846250203))) (node (node (lf 85232590957988797898440714) (lf 113259361976336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524279119897) (lf 12482871354) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852597349) (lf 115455096930374) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 91264028819492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 1062940778773151782) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 756690505747988508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829174300683) (lf 1135039055815114848) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974511) (lf 101159633616904) (lf 1974511) (lf 1974511))) (node (node (lf 774704907479523466) (lf 3244397) (lf 6979878972) (lf 774704907479523466)) (node (lf 4094009357) (lf 119858042454056) (lf 4094009357) (lf 4094009357)) (node (lf 64327135158341) (lf 122605478903828) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 8707628891700623392780) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516071190661) (lf 14631329882) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 94564443127852) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718556749) (lf 909824987639660594) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245789) (lf 801722102230433812) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 8855401004873196158992) (lf 33537050976269) (lf 33537050976269)) (node (lf 1116994424628740264) (lf 16107044940) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7449927751) (lf 1062972121162809418) (lf 7449927751) (lf 7449927751)) (node (lf 3457297) (lf 990889780730806308) (lf 3457297) (lf 3457297)))) (node (node (node (lf 91269532598407) (lf 3391821) (lf 1098976173398392882) (lf 91269532598407)) (node (lf 15503515783) (lf 102265050841116) (lf 15503515783) (lf 15503515783)) (node (lf 59929625469003) (lf 101161445556232) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663541484) (lf 111055641018376) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9346855575561) (lf 3449251) (lf 1098999263142838332) (lf 9346855575561)) (node (lf 16040419495) (lf 9298122875837170237480) (lf 16040419495) (lf 16040419495)) (node (lf 14430134423) (lf 122605479460884) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 990868890009960460) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 113256140750883) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319124) (lf 117659824472116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778327) (lf 122607895380024) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 909808493555843092) (lf 1007727) (lf 1007727))) (node (node (lf 121506572181645) (lf 6862963498122637312024) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260044443) (lf 136353804124246) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742763) (lf 134148204068959) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 120952453562404) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 1098989367538040868) (lf 90119)) (node (lf 1269911) (lf 113259898847256) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 981902372551442508) (lf 1597507) (lf 1597507)) (node (lf 68727060930605) (lf 81370839941128) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3440987) (lf 101162049568824) (lf 13624254603)) (node (lf 7046897705) (lf 963856088607408156) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998050958) (lf 1004384090159480844) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159701) (lf 134148204068872) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 9664225296) (lf 134148204068932) (lf 12013707411)) (node (lf 102816619602099) (lf 819749695282135084) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 14966128676) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 9002956940865608237068) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094462613) (lf 8855193839290336739344) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107986675685277846) (lf 837769591349788726) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876131) (lf 115455096930372) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 8707773011286746021908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3522871) (lf 91264163217446) (lf 1204363)) (node (lf 10805780625) (lf 981868287690965016) (lf 10805780625) (lf 10805780625)) (node (lf 12027736550504854511682) (lf 981902372551442516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080994218402152620) (lf 828753594659684360) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 8707773031077955321912) (lf 81000833945388945089052676)) (node (lf 15772115115) (lf 9297969753449839362088) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 909804096918732812) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 76970511859724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 981883680853491747) (lf 1062960569982451786) (lf 46732801187861)) (node (lf 31339638579237) (lf 136350985551916) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398294605) (lf 122606955561002) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 81370840072212) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 9664462864) (lf 14698127515) (lf 14698127515)) (node (lf 11511308765289616048152) (lf 119859250413626) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 7315693637) (lf 6980100166) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 91266444738596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1062942977796046890) (lf 10000375941)) (node (lf 10846928731713944436742) (lf 6715389547731715719196) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291179273090748661770) (lf 14965850175) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958119) (lf 990893079265738760) (lf 1958119) (lf 1958119))) (node (node (lf 5301739535) (lf 3408241) (lf 129749620408380) (lf 5301739535)) (node (lf 59927477723173) (lf 138549740404776) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 122605479100436) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 828739301277106188) (lf 7986896951) (lf 7986896951))) (node (node (lf 810733705035423890) (lf 16107462768) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 64325524299813) (lf 981879283209945132) (lf 64325524299813) (lf 64325524299813)) (node (lf 105181121531399715726983244) (lf 122607492726834) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224653533) (lf 9002812830075578630164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85835946946058649289785356) (lf 6641530511643681980440) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1116994424494424216) (lf 13825212494) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135255904018598) (lf 115455701016658) (lf 135255904018598) (lf 135255904018598)) (node (lf 3326229) (lf 101159096746020) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666164741) (lf 3490127) (lf 1062947375842623538) (lf 22541666164741)) (node (lf 2751782949) (lf 117658213859356) (lf 2751782949) (lf 2751782949)) (node (lf 51132458639373) (lf 14965833736) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 129749620391944) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957193) (lf 3219847) (lf 111055641034820) (lf 1140957193)) (node (lf 15973302438) (lf 1134999473396383784) (lf 15973302438) (lf 15973302438)) (node (lf 1761433) (lf 122606686879780) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 76970512121868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 6346364587667236257808) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 136351522422836) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 14965833788) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 1062930883168141332) (lf 909407) (lf 909407))) (node (node (lf 990879889489084556) (lf 8043555118842196099096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 137451504222362) (lf 136354072559706) (lf 137451504222362) (lf 137451504222362)) (node (lf 109412288176133265261412394) (lf 76969840574472) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260709) (lf 4698177572) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 1098993765584617508) (lf 155659)) (node (lf 1826967) (lf 10201333784) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 119853210615884) (lf 680003) (lf 680003)) (node (lf 110016824881924623630630956) (lf 93461307228168) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3178845) (lf 909828284765208632) (lf 13624369291)) (node (lf 1384614) (lf 1134992876326617116) (lf 1384614) (lf 1384614)) (node (lf 16107815056) (lf 1004393985764278284) (lf 16107815056) (lf 16107815056)) (node (lf 68727597867061) (lf 666609714691473420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 13087473688) (lf 1062960569982206022) (lf 12013756563)) (node (lf 133603213615283) (lf 9150404810258172526636) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407855771) (lf 134155384815652) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255266907) (lf 1062926485121990668) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805780629) (lf 774698306382430224) (lf 10805780629) (lf 10805780629)) (node (lf 31339772813353) (lf 117659958689846) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990891) (lf 6979878975) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 990873288862040084) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 945847186716393510) (lf 7158066364012550996100)) (node (lf 352291) (lf 981868288093667352) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 1135026961187029076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 91266444738568) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 3342691) (lf 990893080071340088) (lf 95118293049483)) (node (lf 4094009387) (lf 102265856147496) (lf 4094009387) (lf 4094009387)) (node (lf 1089990970954113218) (lf 990868890211549196) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461493) (lf 76972793561100) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840614172431630340) (lf 1335372) (lf 8707854110164899299410) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 981879282807177260) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398229021) (lf 122606955855914) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366077) (lf 747678906701889556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 79170474967056) (lf 14698111115) (lf 14698111115)) (node (lf 101717107875993) (lf 138550948364346) (lf 101717107875993) (lf 101717107875993)) (node (lf 6778560549) (lf 134155384815686) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 93463052107812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 828760191998033970) (lf 1543577607)) (node (lf 12282306727) (lf 9150359765465805717532) (lf 12282306727) (lf 12282306727)) (node (lf 1053962173398212802) (lf 76972189384712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211049) (lf 4563894280) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956871) (lf 3178869) (lf 1062960569982206012) (lf 9731956871)) (node (lf 130303739125901) (lf 1080956277062467624) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509879316) (lf 122605479182356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130791) (lf 7748461250260765179916) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 9298276000423524368428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16913244378) (lf 101161445654584) (lf 16913244378) (lf 16913244378)) (node (lf 1153060609606975708) (lf 7453313349478921994260) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663780156267462668) (lf 702645111196188696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 14362001492) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66528037642281) (lf 1099000918718709842) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 990893079265738788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061028098481635332) (lf 3227987) (lf 9002920932959310135346) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 138548935098396) (lf 2751782921) (lf 2751782921)) (node (lf 12249052438445024641036) (lf 122609103093768) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7718199347) (lf 134148203790344) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 3506557) (lf 134148203790404) (lf 10805715085)) (node (lf 3020234769) (lf 6715425585324827770924) (lf 3020234769) (lf 3020234769)) (node (lf 1794139) (lf 14965768228) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 76972793823244) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 6715317483540607893520) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 98962489573428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 122609103093820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 945837291111743508) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 98966247473176) (lf 270359) (lf 270359)) (node (lf 68723570860085) (lf 16912449632) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906726059) (lf 76972793364488) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 6979878948) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 129749620686884) (lf 1138821)) (node (lf 2214830105) (lf 83568521478168) (lf 2214830105) (lf 2214830105)) (node (lf 46734412128261) (lf 138546787385420) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507057873069) (lf 4563697672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42333143932939) (lf 3318163) (lf 1062950674377506872) (lf 42333143932939)) (node (lf 10994736873683535806474) (lf 774711501327269928) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 47834460741651) (lf 828739303625916428) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676557187077582389332) (lf 8117234002149041668108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 11274616867) (lf 120953259130950) (lf 1220629)) (node (lf 133603213598867) (lf 9150422824656682041388) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 91265841004582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 801722100888141844) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 98965710602256) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 136351656640566) (lf 66524279136297) (lf 66524279136297)) (node (lf 1597603) (lf 129757338239044) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 1098959680724336660) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 1062940778772873254) (lf 2483101701)) (node (lf 1466531) (lf 6641584557038233780252) (lf 1466531) (lf 1466531)) (node (lf 43435877294091) (lf 1080981565830070358) (lf 43435877294091) (lf 43435877294091)) (node (lf 7449960527) (lf 945853783786012680) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293049477) (lf 3309929) (lf 4698177596) (lf 95118293049477)) (node (lf 59926403964941) (lf 11274911784) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 1062926485121916940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498612) (lf 747674507984289804) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99516071190675) (lf 688163) (lf 1098999263142936668) (lf 99516071190675)) (node (lf 64324987412501) (lf 8043708252224643252268) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767837) (lf 122607492366386) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 9002776801278559600660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 927820694518611984) (lf 51129237069845) (lf 51129237069845)) (node (lf 136901614280873) (lf 688204) (lf 136901614280873) (lf 136901614280873)) (node (lf 7449944167) (lf 111057654333503) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 1098971775351734308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 909824986230259762) (lf 4764917767)) (node (lf 127005875314855) (lf 810733700471226396) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 6375637000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8657969257) (lf 6979813384) (lf 8657969257) (lf 8657969257))) (node (node (lf 1171591) (lf 3342709) (lf 1062964968028782652) (lf 1171591)) (node (lf 129753983303820) (lf 92365419872296) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248672326) (lf 1004418175557320724) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880247) (lf 9002839847275296391180) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (node (lf 134702322573461) (lf 837768491838160948) (lf 134702322573461) (lf 134702322573461)) (node (lf 16913244316) (lf 1004413779926663224) (lf 16913244316) (lf 16913244316)) (node (lf 1056887) (lf 8707691946493453205524) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 6641584554839210524696) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124557991190806554) (lf 16643981396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13282196226605860044840) (lf 1062972122370768988) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522845) (lf 4563894308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885787659) (lf 3424597) (lf 9003001997752602951730) (lf 2885787659)) (node (lf 57727112241161) (lf 85768350040092) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 122610311200776) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1098989367538040840) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 3408255) (lf 1098989367538040900) (lf 1812111379)) (node (lf 167128720539664) (lf 7600869300864496861228) (lf 167128720539664) (lf 167128720539664)) (node (lf 67626072694811) (lf 14965850148) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775554745) (lf 990868890010042380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143619751945) (lf 6346436645261274316816) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669491) (lf 98962489638964) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 14966128700) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 1098959680724041748) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 810731502253277208) (lf 221199) (lf 221199)) (node (lf 33538661785629) (lf 113255335444556) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250155) (lf 801722100888010760) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 120952453644324) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 990902974870536228) (lf 90117)) (node (lf 1319063) (lf 102264782405656) (lf 1319063) (lf 1319063)) (node (lf 11658900734476825231388) (lf 6443139148) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 68726792478797) (lf 909808493555515400) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3490135) (lf 909828284765143096) (lf 9597722763)) (node (lf 57728185999397) (lf 85768350105628) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339913230) (lf 134148203995144) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 1062970465587003400) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 774698305241579536) (lf 1062970465587003460) (lf 5570453523)) (node (lf 32439284441139) (lf 9297969755648862617644) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 120952655151140) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018041) (lf 9002920912068589207564) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428896601853558792) (lf 7895963147455695224848) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418967) (lf 9298140896832749518900) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925349) (lf 14965850180) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 1098959680724058132) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204359) (lf 3424567) (lf 8117396146029278461990) (lf 1204359)) (node (lf 6509830161) (lf 927825092565123096) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115943859833552900) (lf 963883576398102606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127590573) (lf 6979616776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42333143932933) (lf 3490145) (lf 1062950674377523256) (lf 42333143932933)) (node (lf 102815948431499) (lf 98967321215016) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438002440724053245970) (lf 122604942295052) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187076642734132) (lf 765688905285795852) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29138736029701) (lf 12080021539) (lf 945866979402203210) (lf 29138736029701)) (node (lf 8929061901273685835922) (lf 119858310889516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 1062972118746890278) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 909808493555646484) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 9664364560) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 113262180548666) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258181) (lf 122609640030278) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 91264163037220) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 93463052255274) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 8855193845887406506012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979607051) (lf 122605479125012) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943823) (lf 101159767834632) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907278172292) (lf 3309933) (lf 129749620391996) (lf 774704907278172292)) (node (lf 7315365933) (lf 11275075624) (lf 7315365933) (lf 7315365933)) (node (lf 46734814781461) (lf 1004396185324437524) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 6789203536828359393292) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 786467) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 1116987273641623596) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995575837) (lf 1004413779524010034) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067180253) (lf 8117369114535909539860) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 981863890047156240) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116994424628740248) (lf 16643981388) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 97863514603556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3457357) (lf 97861233049650) (lf 13745036271623)) (node (lf 127005875298439) (lf 10469605404) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458688525) (lf 122607894986760) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 115454224400392) (lf 1990771) (lf 1990771))) (node (node (lf 1140973581) (lf 3506553) (lf 129749620686908) (lf 1140973581)) (node (lf 16040419471) (lf 981877084186689576) (lf 16040419471) (lf 16040419471)) (node (lf 16577650839) (lf 1062930883168428052) (lf 16577650839) (lf 16577650839)) (node (lf 2039929) (lf 76972793757708) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 113256140750915) (lf 10268893319) (lf 10268893319)) (node (lf 134152566751380) (lf 119858847760436) (lf 134152566751380) (lf 134152566751380)) (node (lf 778319) (lf 1062972119954849848) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 945837291111677972) (lf 1007711) (lf 1007711))) (node (node (lf 720662262378037388) (lf 94568200896536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816283967642) (lf 138552827412566) (lf 102816283967642) (lf 102816283967642)) (node (lf 7449960523) (lf 134155384815720) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 6979813412) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 990907372917112868) (lf 155655)) (node (lf 1269903) (lf 10201235480) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 117654187327564) (lf 565315) (lf 565315)) (node (lf 62129722466349) (lf 1062930883167813640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3473755) (lf 1062950674377441336) (lf 11476787339)) (node (lf 7046766601) (lf 981870487116922908) (lf 7046766601) (lf 7046766601)) (node (lf 1974479) (lf 76972189581324) (lf 1974479) (lf 1974479)) (node (lf 68727329415253) (lf 1099008059235991560) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161191059) (lf 13087408144) (lf 1099008059235991620) (lf 14161191059)) (node (lf 100617462112403) (lf 819749695819005996) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139035) (lf 129749620613156) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615723) (lf 990868890815528972) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893333) (lf 9297915697060171284496) (lf 10268893333) (lf 10268893333)) (node (lf 1107986675685179542) (lf 12214435894) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925351) (lf 122609640030276) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 8117513229723985657876) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3277113) (lf 91266444918822) (lf 1335435)) (node (lf 88521156264080) (lf 83569326850072) (lf 88521156264080) (lf 88521156264080)) (node (lf 12027664488512300269574) (lf 117654187327572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399415980) (lf 91263491948552) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 8117513249515194957880) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 100066832859176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 1004413776973873164) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 909804095509135372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83417800140907063963435012) (lf 13087719478) (lf 1098989367538286666) (lf 83417800140907063963435012)) (node (lf 31339638579221) (lf 138550008840236) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605909) (lf 122606955577386) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084829) (lf 1062930883167944724) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627475) (lf 131951059927056) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974313) (lf 12483035194) (lf 101717107974313) (lf 101717107974313)) (node (lf 7315693605) (lf 129749620613190) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1062940778772611108) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9933258885) (lf 3162439) (lf 990885382684442666) (lf 9933258885)) (node (lf 10847144912192706764834) (lf 94568469331996) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99740291233316286277107722) (lf 122609103093823) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958095) (lf 101162049536008) (lf 1958095) (lf 1958095))) (node (node (lf 5301723147) (lf 3457393) (lf 134148203790396) (lf 5301723147)) (node (lf 59926403915789) (lf 92364614500392) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045589) (lf 81370236354580) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 828739301813977100) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 16107724912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299797) (lf 1080958476085887020) (lf 64325524299797) (lf 64325524299797)) (node (lf 105181121531399715726983196) (lf 1062947375842844722) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664527069) (lf 828743699323617300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 85772107743256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1531963) (lf 131955220676686) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 122609640210514) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 101159633616932) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 1098976173398458418) (lf 22541666230281)) (node (lf 31338833174565) (lf 10469769244) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 6375915528) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 134148203773960) (lf 7852679219) (lf 7852679219))) (node (node (lf 2214731785) (lf 3375485) (lf 120952453644356) (lf 2214731785)) (node (lf 15973302414) (lf 9150666016837537234984) (lf 15973302414) (lf 15973302414)) (node (lf 16711868569) (lf 122607492284452) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515496) (lf 909804095509397516) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 83572547584016) (lf 14429642899) (lf 14429642899)) (node (lf 93694038668630720082395158) (lf 138550545711156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1585337444088922204) (lf 6375915580) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 1098959680723976212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990878240020267148) (lf 774702705234247704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126002723126591642) (lf 138553095848026) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040960235) (lf 76970377445384) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 111055641018404) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3227955) (lf 120953259130916) (lf 286739)) (node (lf 1826959) (lf 131951596797976) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 1135026961187029068) (lf 1663171) (lf 1663171)) (node (lf 110016382146554406048989228) (lf 97859890610184) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 3244381) (lf 945857082321043512) (lf 13624500363)) (node (lf 12349415590) (lf 94569274638376) (lf 12349415590) (lf 12349415590)) (node (lf 1728595) (lf 765688908842614796) (lf 1728595) (lf 1728595)) (node (lf 66528306044981) (lf 666609715228344332) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161240211) (lf 10469269532) (lf 990907372917112902) (lf 14161240211)) (node (lf 133602810945683) (lf 9297978762848117375020) (lf 133602810945683) (lf 133602810945683)) (node (lf 138003407790235) (lf 1004400584578973734) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 1098955282677825548) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393365) (lf 774698307187736592) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813337) (lf 119858981978166) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925315) (lf 6980100164) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 8707854076080038838292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3506491) (lf 91266444984358) (lf 1089541)) (node (lf 417827) (lf 9150566928849641881624) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 131948912312404) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 1062940778772611080) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720901) (lf 3178857) (lf 8707854095871248138296) (lf 86321394720901)) (node (lf 3020251149) (lf 837761894768394280) (lf 3020251149) (lf 3020251149)) (node (lf 981902380672499858) (lf 1004423672578670604) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 1062926485121433612) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980840616371454885892) (lf 622659) (lf 9003002015344788996178) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 94564443062316) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 1062942977796333610) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 7748380189865518874644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 963849490866470928) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297257) (lf 927843784262795322) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443613413) (lf 1004418179181199434) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 93463186325540) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 8707691962986127622194) (lf 2617319431)) (node (lf 11342766215) (lf 9297933718055750565916) (lf 11342766215) (lf 11342766215)) (node (lf 981897982089117834) (lf 122604941836296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 4698112008) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187983) (lf 3195253) (lf 1098989367538040892) (lf 1187983)) (node (lf 11611226252) (lf 1134999473396219944) (lf 11611226252) (lf 11611226252)) (node (lf 1761367) (lf 909808494965243924) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 8117396131735627300876) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910035) (lf 16644595832) (lf 1677910035) (lf 1677910035)) (node (lf 93091568007182266614972436) (lf 100067638165556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832844956) (lf 122607895085112) (lf 14832844956) (lf 14832844956)) (node (lf 1153060609606910172) (lf 7748461254658811691028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736230924) (lf 8855139800492854706200) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665770) (lf 14630469716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13282196226605860044900) (lf 120953259155548) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 101162049536036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061028098951421958) (lf 3277139) (lf 945853785262669874) (lf 9740061028098951421958)) (node (lf 7046766631) (lf 85767544733724) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285601153036) (lf 115455096930312) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 990902974870536200) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 3539325) (lf 990902974870536260) (lf 87970662170764)) (node (lf 7583670313) (lf 6862999537914772619308) (lf 7583670313) (lf 7583670313)) (node (lf 51133398278219) (lf 6375899172) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 1062926485121695756) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7896026202252887867526) (lf 85771570872336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 1135006070465986612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585337444088922144) (lf 122609640030268) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 990873288056537108) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 810731500911099928) (lf 270351) (lf 270351)) (node (lf 33539064438813) (lf 136355548954736) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040943819) (lf 1062926485121237000) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 129749620391972) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 134148204068900) (lf 1204357)) (node (lf 2214830097) (lf 981868287690899480) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565911115702338) (lf 1135043453861691468) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 139104127639725) (lf 4697915400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42332338626565) (lf 3375457) (lf 1098979471933341752) (lf 42332338626565)) (node (lf 90068884532266470469812234) (lf 8855211866882985787432) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026200147) (lf 1004403881369075724) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389300) (lf 666609717644263436) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944596496403) (lf 11274838056) (lf 1062970465587003462) (lf 15944596496403)) (node (lf 6863008549520194945170) (lf 11543347244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029609626) (lf 122606687125542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 828743699055018004) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 100065222246416) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 134155384815684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 9003074038853966594068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 909818391173873702) (lf 4630585349)) (node (lf 29140078370853) (lf 92369446043676) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 1135024762163822678) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927759) (lf 990889780730806280) (lf 7449927759) (lf 7449927759))) (node (node (lf 6346382602072256233604) (lf 3342697) (lf 111055641018428) (lf 6346382602072256233604)) (node (lf 4094009381) (lf 113260972589096) (lf 4094009381) (lf 4094009381)) (node (lf 51132995625029) (lf 1062972117002059788) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980596) (lf 8117315066942334484492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626131) (lf 688195) (lf 9003074078436385194076) (lf 99516339626131)) (node (lf 33538930286629) (lf 927836087681400876) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057741) (lf 97862910771250) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672121417788) (lf 6789203541226405904404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025421) (lf 1080943082922999824) (lf 33537051025421) (lf 33537051025421)) (node (lf 136901614280857) (lf 14362001484) (lf 136901614280857) (lf 136901614280857)) (node (lf 7986815079) (lf 111057654505546) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 828760191729549348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 990889780730888242) (lf 4765048839)) (node (lf 127004935774343) (lf 810733701276532764) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132458688581) (lf 14965571592) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 129749620326408) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 3252619) (lf 1098993765584617532) (lf 13892706439)) (node (lf 129753983303820) (lf 1080956277062533160) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248672278) (lf 990873288258060308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 76970377838604) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 5637767203) (lf 3691175955) (lf 3691175955)) (node (lf 134702591025301) (lf 12080218164) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 1004418177973239864) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 9002839851673342902292) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 6862945483724127797272) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 16912449620) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860028456) (lf 1099000919389798492) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359007) (lf 4698112036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033271307) (lf 3359063) (lf 1098976173398753330) (lf 5033271307)) (node (lf 3825541157) (lf 1134992876326453276) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 6980100104) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 990907372917112840) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3441023) (lf 990907372917112900) (lf 3422724115)) (node (lf 167133283975208) (lf 810742496564248620) (lf 167133283975208) (lf 167133283975208)) (node (lf 67626072629275) (lf 111057050353700) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130745) (lf 1062926485121712140) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759285257) (lf 6641584550441164013584) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 1080962874132299828) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 129749620613180) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 909808493555925012) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 8855247886883911794712) (lf 188431) (lf 188431)) (node (lf 68723570810925) (lf 981897974504865868) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772246187) (lf 828743699054886920) (lf 15772246187) (lf 15772246187)) (node (lf 3162411) (lf 6979895332) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 111057654333476) (lf 155653)) (node (lf 1319055) (lf 837753099212242968) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 136347495596108) (lf 516155) (lf 516155)) (node (lf 62129722662989) (lf 945837291111350280) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10403029131) (lf 3359067) (lf 945857082320977976) (lf 10403029131)) (node (lf 57727112224777) (lf 1080949679992766492) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 134155384815624) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 1098999263142838280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 9663963152) (lf 1098999263142838340) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 6863008545114027376684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 122610311200804) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 8117513225325939146764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428900450345598984) (lf 8043537100045640073232) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 135801968320663) (lf 1135006070466150452) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990885) (lf 111057050353732) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 8117477200926966628372) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335431) (lf 3473719) (lf 828753597881057318) (lf 1335431)) (node (lf 10805813401) (lf 9298086838244058185752) (lf 10805813401) (lf 10805813401)) (node (lf 56630687948871) (lf 981897974907617358) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399416036) (lf 129749620129800) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42334217805837) (lf 3514795) (lf 8117477220718175928376) (lf 42334217805837)) (node (lf 129205167038635) (lf 810740297540993064) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 76972189859852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 76969840771084) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46730922074117) (lf 12080144436) (lf 990902975675990090) (lf 46730922074117)) (node (lf 1482805) (lf 11543511084) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 1099000915765919782) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 945837291111481364) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 117657408552976) (lf 10537361547) (lf 10537361547)) (node (lf 11511025036863824265240) (lf 12482936890) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7047258149) (lf 120952655151174) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 909818389160312868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 93463186473002) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 9297915703657241051164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291233317385855918146) (lf 14965792804) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958123) (lf 909828284765110280) (lf 1958123) (lf 1958123))) (node (node (lf 774704907479523460) (lf 3342701) (lf 134148203774012) (lf 774704907479523460)) (node (lf 7315234829) (lf 131952670539816) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158293) (lf 1004400583371014164) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 801717703512834060) (lf 8121147479) (lf 8121147479))) (node (node (lf 6641530511650192507012) (lf 786499) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 1135001672419541036) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556701) (lf 990889780932476978) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 801722104512135188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 8855419019271705673744) (lf 51131384569877) (lf 51131384569877)) (node (lf 9150418326558640242840) (lf 16912449612) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16040911015) (lf 990907373118521426) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 1062947375842476068) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541129293831) (lf 3359055) (lf 990889780730953778) (lf 22541129293831)) (node (lf 8486322021408760414342) (lf 113260167282716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 14965768200) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 120952453627912) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973577) (lf 3539321) (lf 134148204068924) (lf 1140973577)) (node (lf 16040386703) (lf 1080956277062631464) (lf 16040386703) (lf 16040386703)) (node (lf 1108007568553951382) (lf 1062972117538930708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393833) (lf 1062926485121630220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282175639) (lf 10939531348) (lf 12282175639) (lf 12282175639)) (node (lf 134152768102548) (lf 12080382004) (lf 134152768102548) (lf 134152768102548)) (node (lf 1827035) (lf 1099000916973879352) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 990873288056471572) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 774702703892070424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 137451504287914) (lf 14630518874) (lf 137451504287914) (lf 137451504287914)) (node (lf 8255266891) (lf 76968229961736) (lf 8255266891) (lf 8255266891)) (node (lf 3195173) (lf 129749620326436) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3326257) (lf 115455700910116) (lf 286727)) (node (lf 1826971) (lf 117657945423896) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 1080981565829988428) (lf 581699) (lf 581699)) (node (lf 68726792429645) (lf 1098959680723648520) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624270987) (lf 3490139) (lf 1098979471933276216) (lf 13624270987)) (node (lf 57728185999369) (lf 9298140883638609985564) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695889) (lf 122604942032908) (lf 1695889) (lf 1695889)) (node (lf 64329148440629) (lf 666609713080860684) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12013723795) (lf 10200834072) (lf 990902974870536262) (lf 12013723795)) (node (lf 133602945179827) (lf 7896026213243641315372) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855819) (lf 129757338239012) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8707854071681992327180) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393367) (lf 6641602564839673528336) (lf 12416393367) (lf 12416393367)) (node (lf 1107986125593821334) (lf 113261912113206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 120952655151172) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 945837292588253204) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1062940778772791334) (lf 1597579)) (node (lf 303139) (lf 1080947480969510936) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 119853210615892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413930598572) (lf 91264163037192) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321394720907) (lf 3260771) (lf 945857083797553208) (lf 86321394720907)) (node (lf 1417261) (lf 7896026211044618059816) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 945832893937762316) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028021) (lf 945832893064970252) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 83418980732527781374738436) (lf 13087752250) (lf 9003074068540780544074) (lf 83418980732527781374738436)) (node (lf 64325255864371) (lf 94563637755948) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 909820589593149482) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558109) (lf 1098959680723779604) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111123) (lf 136349106503696) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974297) (lf 131953878499386) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852564549) (lf 129757338239046) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 828755793682972708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3211591) (lf 93465468239914) (lf 1105927)) (node (lf 10847144904496058220550) (lf 774704903452196892) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385788735498) (lf 122609640030271) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1062950674377408520) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3482023) (lf 990902974870536252) (lf 5301723143)) (node (lf 59927477723149) (lf 981877083783921704) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135043605) (lf 122605479165972) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 828739301948194828) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 16643981347) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 64324987297813) (lf 1116987273641721900) (lf 64324987297813) (lf 64324987297813)) (node (lf 105181121517887267174711324) (lf 1099000916571226162) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445872513900345131228) (lf 828743699860488212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 702645109854011416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 136353267253326) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500754985) (lf 1062964968028889170) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490073) (lf 909828284765110308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79790579942186610048679940) (lf 3162451) (lf 1098976173398474802) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 131951865233436) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468941) (lf 14965850120) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332435) (lf 115454224416776) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 6979895364) (lf 10035172900632860393480)) (node (lf 15973269646) (lf 9298239969427482083368) (lf 15973269646) (lf 15973269646)) (node (lf 2039961) (lf 101161445556260) (lf 2039961) (lf 2039961)) (node (lf 113643749955258445950943288) (lf 945832893065232396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 684626313297985552) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 98961684267060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457348640) (lf 14965850172) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 81368558632980) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489035404) (lf 9150359763266782461976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 33539064504365) (lf 16107044960) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846266603) (lf 909804095508938760) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 115454224400420) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 1062970465587003428) (lf 77978150488493595035746308)) (node (lf 999887088542466190) (lf 136349643374616) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1728707) (lf 131948912312396) (lf 1728707) (lf 1728707)) (node (lf 110016824868412175078228012) (lf 101158828146696) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1155085) (lf 3277149) (lf 990893079265837112) (lf 1155085)) (node (lf 1507497) (lf 774711499985092648) (lf 1507497) (lf 1507497)) (node (lf 50033618231379) (lf 801717705861644300) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 7453151215494289850380) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 10469531676) (lf 115455700910150) (lf 14161436819)) (node (lf 102816619585683) (lf 102266124582956) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 1004403883113906214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 9003074034455920082956) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458905) (lf 9150359758868735950864) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136309) (lf 12214599734) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990851) (lf 14966128708) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 9003001981259928535060) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1098969576328691750) (lf 872488965)) (node (lf 1368227) (lf 9298140881439586730008) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 138546787385428) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 93462515236872) (lf 7584211047) (lf 7584211047))) (node (node (lf 95117487743109) (lf 3211625) (lf 9003002001051137835064) (lf 95117487743109)) (node (lf 7315234859) (lf 837761895305265192) (lf 7315234859) (lf 7315234859)) (node (lf 1089988771729391762) (lf 76972794044428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298276040563618513076) (lf 1098955282677268492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 83418980840616371656237060) (lf 1597516) (lf 1098993765584797778) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 1116987273641558060) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555767885) (lf 1099000916034355242) (lf 53332555767885) (lf 53332555767885)) (node (lf 68726792364093) (lf 9002758786880050085908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 79171280273424) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136901614297241) (lf 981886979791339578) (lf 136901614297241) (lf 136901614297241)) (node (lf 16376496357) (lf 990902975072010314) (lf 16376496357) (lf 16376496357)) (node (lf 3260681) (lf 93465468026916) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 9002839868166017318962) (lf 4764803079)) (node (lf 15503532199) (lf 98966515908636) (lf 15503532199) (lf 15503532199)) (node (lf 1053955576127045770) (lf 81370235961352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194665) (lf 111055640952840) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171595) (lf 3277173) (lf 990907372917112892) (lf 1171595)) (node (lf 15839109290) (lf 927833888658145320) (lf 15839109290) (lf 15839109290)) (node (lf 65426781003847) (lf 1004413777510744084) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 828739304229896204) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 16912449571) (lf 1677910023) (lf 1677910023)) (node (lf 101716973740181) (lf 819754093865517108) (lf 101716973740181) (lf 101716973740181)) (node (lf 138553297944732) (lf 101161445670968) (lf 138553297944732) (lf 138553297944732)) (node (lf 1139548161054703836) (lf 8117396136133673811988) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86322065875085) (lf 9297861658262689251352) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 786516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282160193960349040680) (lf 122610311299164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440925) (lf 1062950674377408548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061028098951421956) (lf 3342675) (lf 990889781536456754) (lf 9740061028098951421956)) (node (lf 31338833174537) (lf 963856087936237596) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601103884) (lf 122609640030216) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846332147) (lf 111057654333448) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3359103) (lf 111057654333508) (lf 1204243)) (node (lf 7583670289) (lf 98967589650476) (lf 7583670289) (lf 7583670289)) (node (lf 67626206978123) (lf 14965833764) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710125199416) (lf 1098955282677530636) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1253401) (lf 702640712344371216) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 8043708256622689763380) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 120952655151164) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 81370840334356) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 810731501447970840) (lf 778273) (lf 778273)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943787) (lf 1098955282677071880) (lf 16040943787) (lf 16040943787)) (node (lf 3260711) (lf 134148203773988) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1099008059235991588) (lf 1335429)) (node (lf 6509830173) (lf 83569326784536) (lf 6509830173) (lf 6509830173)) (node (lf 11953868503918561476612) (lf 963883575726997582) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 139104396091621) (lf 111055640756232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957921293) (lf 3408225) (lf 909828284765225016) (lf 24740957921293)) (node (lf 12550774955) (lf 9150359772062875484200) (lf 12550774955) (lf 12550774955)) (node (lf 50033618214931) (lf 76972189777932) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582258228) (lf 8707529812508821061644) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46730922074131) (lf 13087604776) (lf 1098999263142838342) (lf 46730922074131)) (node (lf 8929061901273753084066) (lf 113261241024556) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956382669815962) (lf 122606687141926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 81367887282196) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 102264245534736) (lf 6107144219) (lf 6107144219)) (node (lf 31339638497305) (lf 100062001201206) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876069) (lf 111057050353734) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 801731996492808228) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 9002956955159259398182) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 756690504405811228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979639883) (lf 1117012562409160794) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 1098976173398310920) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3441003) (lf 115454224400444) (lf 702640716170477700)) (node (lf 3020201997) (lf 11274977320) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045651) (lf 1099000914021089292) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748852) (lf 765688906493804556) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 86321931657349) (lf 1597524) (lf 1099008059235991656) (lf 86321931657349)) (node (lf 33538930286613) (lf 963864884029325356) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555702301) (lf 122607492431922) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792886373586534460) (lf 801722101559345172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477261) (lf 1134986279256752144) (lf 33537319477261) (lf 33537319477261)) (node (lf 136901614182553) (lf 14630469708) (lf 136901614182553) (lf 136901614182553)) (node (lf 7047274567) (lf 122609103339594) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 97860561813540) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 97863514685490) (lf 11208351879)) (node (lf 12282290311) (lf 8855247889082935050268) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710789) (lf 122606686879752) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194349) (lf 134148203708424) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695887) (lf 3375481) (lf 120953259130940) (lf 1695887)) (node (lf 15839109260) (lf 1116985074618368040) (lf 15839109260) (lf 15839109260)) (node (lf 12618104422856248573974) (lf 1004423673115541524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 76970512056332) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 119859854393420) (lf 5838659603) (lf 5838659603)) (node (lf 101167217918100) (lf 113261777895476) (lf 101167217918100) (lf 101167217918100)) (node (lf 794719) (lf 1004423675531460664) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 81368424349716) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682645) (lf 92369177608216) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001260109995) (lf 14362083414) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 129749620686943) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 111055640952868) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885804043) (lf 3408215) (lf 9003074055346641010738) (lf 2885804043)) (node (lf 2751766537) (lf 7896134290838605381660) (lf 2751766537) (lf 2751766537)) (node (lf 12322920488879339946054) (lf 14966128648) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 115455700910088) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 3506559) (lf 115455700910148) (lf 5570207763)) (node (lf 1369155862324903952) (lf 7896017206044386557996) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 104576584825608357357961242) (lf 122609103093796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 8117477196528920117260) (lf 17249018101) (lf 17249018101))) (node (node (lf 84626873552489231146975240) (lf 6862945479326081286160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 1135006070466052148) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 129757338239036) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 990873288056553492) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 9297969744653746339864) (lf 778263) (lf 778263)) (node (lf 68723570810909) (lf 113256140750924) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224444023324234301610) (lf 81367887151112) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195179) (lf 129749620408356) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 1062960569982205988) (lf 286725)) (node (lf 1826977) (lf 10201169944) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 138546787287116) (lf 516151) (lf 516151)) (node (lf 68727060930637) (lf 990873288056143880) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3391835) (lf 990893079265771576) (lf 11476770955)) (node (lf 3825541129) (lf 1134992876326518812) (lf 3825541129) (lf 3825541129)) (node (lf 13893197967) (lf 666609717040283660) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 129749620686856) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 10939924496) (lf 129749620686916) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 100067101294636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 6980100132) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 945832894541742092) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 756683908678221840) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1107986675685277862) (lf 102266795671606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1876163) (lf 122609103093828) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 909808495569223700) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3506487) (lf 91264028999718) (lf 1597575)) (node (lf 10805813393) (lf 963853888913047576) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 1135020364117311566) (lf 47834057990151) (lf 47834057990151)) (node (lf 9298240007368016167084) (lf 134148203511816) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 909828286778523704) (lf 80999653353768227677749252)) (node (lf 12550758539) (lf 810740298346299432) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 122604942311436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320629) (lf 76970377641996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801155093) (lf 13087703092) (lf 8707854105766852788298) (lf 46732801155093)) (node (lf 33538930286643) (lf 131952938975276) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 93464864260138) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 990873288056274964) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 119856431841296) (lf 12550643867) (lf 12550643867)) (node (lf 94300641405253634983526424) (lf 117660227125306) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852630117) (lf 122610311200838) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 990883183660941348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 93465468174378) (lf 4630814725)) (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 14965833791) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 945857082320945160) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3285391) (lf 120952453644348) (lf 1171471)) (node (lf 33538124849165) (lf 136350717116456) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045637) (lf 1004403881905946644) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 9002812825677532119052) (lf 8121147447) (lf 8121147447))) (node (node (lf 702645114753925252) (lf 1597536) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33538661720085) (lf 9298122878036193493036) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 1004423675128807474) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719069) (lf 8707664924895688933396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 6346382606463792283672) (lf 51131384569869) (lf 51131384569869)) (node (lf 1116994424628641944) (lf 13825114190) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16577781927) (lf 1004423677276291154) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 1098976173398310948) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 97863514751026) (lf 13745036271621)) (node (lf 1384489) (lf 10469670940) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 6375899144) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255348851) (lf 6979878920) (lf 8255348851) (lf 8255348851))) (node (node (lf 18143082815497) (lf 3187075) (lf 1099008059235991612) (lf 18143082815497)) (node (lf 11409866894) (lf 1116985074618466344) (lf 11409866894) (lf 11409866894)) (node (lf 2040023) (lf 1099000914557960212) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 1098955282677465100) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429659287) (lf 5756068777307456864272) (lf 14429659287) (lf 14429659287)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 6375899196) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 81370840268820) (lf 974943) (lf 974943))) (node (node (lf 990879889489084564) (lf 774702704428941336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 137451504287898) (lf 131956025983066) (lf 137451504287898) (lf 137451504287898)) (node (lf 7181262891) (lf 828739301008310280) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 134148203708452) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3162419) (lf 1062964968028782628) (lf 548871)) (node (lf 1237135) (lf 119856968712216) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 1135024762163740748) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 91262015537160) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476885643) (lf 3539291) (lf 101159767932984) (lf 11476885643)) (node (lf 12349415590) (lf 1080949679992864796) (lf 12349415590) (lf 12349415590)) (node (lf 1974417) (lf 747674510333100044) (lf 1974417) (lf 1974417)) (node (lf 68727597867093) (lf 6789068428839538032652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 10201096216) (lf 111057654333510) (lf 14161207443)) (node (lf 102816485367955) (lf 819749696624312364) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410684874907) (lf 134148203995172) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 9003001976861882023948) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 94567664025616) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515577) (lf 12214501430) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 122610311200836) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 9002956945263654748180) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3391803) (lf 91264163282982) (lf 1597587)) (node (lf 319523) (lf 1134990677303263256) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1117012562409111636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399366828) (lf 990883183660941320) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 95117487743115) (lf 3309923) (lf 9002956965054864048184) (lf 95117487743115)) (node (lf 3020251173) (lf 9297978760649094119464) (lf 3020251173) (lf 3020251173)) (node (lf 133605361344659) (lf 1004418175020449804) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205941) (lf 990868890009763852) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 83418980840616371656237074) (lf 622627) (lf 990907373722501202) (lf 83418980840616371656237074)) (node (lf 33538661834789) (lf 963864884029259820) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605901) (lf 1004413778987139114) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 747678906567671828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 138548129792016) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297269) (lf 136351925076026) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564517) (lf 134148203995206) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 93462515236900) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1062942977796407338) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 774704904257503260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 14966128703) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211053) (lf 1098979471933243400) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956875) (lf 3506545) (lf 111057654333500) (lf 9731956875)) (node (lf 90673421238057828838834188) (lf 92365419806760) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308438262509879364) (lf 81370236370964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130803) (lf 7453313345080875483148) (lf 16712130803) (lf 16712130803))) (node (node (lf 810733705035423876) (lf 16644333688) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93089501971846011145191444) (lf 1135001672419639340) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 139103053766813) (lf 122607895019576) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 828743699994705940) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127663781805736280076) (lf 8043483061248158040088) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67624059232307) (lf 138552290541646) (lf 67624059232307) (lf 67624059232307)) (node (lf 66528037642341) (lf 1062972121699680338) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244315) (lf 945857082320945188) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740061023700435124228) (lf 3195219) (lf 909824988243640370) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 136349911810076) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153092) (lf 111057050353672) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255332403) (lf 120952453644296) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956877) (lf 3416479) (lf 129749620408388) (lf 9731956877)) (node (lf 130853293572238) (lf 9298275998224501112872) (lf 130853293572238) (lf 130853293572238)) (node (lf 16644751512) (lf 122607894986788) (lf 16644751512) (lf 16644751512)) (node (lf 13872528070710259515448) (lf 990868890010025996) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 6198808649475800924176) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 981883680853688372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 111057050353724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 909808493555908628) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 6862999526919656341528) (lf 270363) (lf 270363)) (node (lf 33539064504349) (lf 16643981408) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906726091) (lf 990868890009567240) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 120952453627940) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1098999263142838308) (lf 1106053)) (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 136347495694412) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104396091627) (lf 4026826760) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42332338626571) (lf 3342685) (lf 101162049634360) (lf 42332338626571)) (node (lf 1400875) (lf 774711500521963560) (lf 1400875) (lf 1400875)) (node (lf 63227757764691) (lf 1004400582834143244) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329169461) (lf 7748299120674179547148) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 1062964968028782662) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 837764095133827116) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 122606687060006) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 765693303332306964) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635278484) (lf 9297933711458680799248) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339772715033) (lf 131953610063926) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990819) (lf 129749620613188) (lf 1990819) (lf 1990819)) (node (lf 141304157634800) (lf 1062930883168501780) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1409359877) (lf 3178813) (lf 909818389160575014) (lf 1409359877)) (node (lf 1400995) (lf 1134990677303361560) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 981902372954128470) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 1062942977795899400) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293082253) (lf 3228009) (lf 1062950674377801784) (lf 95118293082253)) (node (lf 33538124898341) (lf 8855274917277769089064) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 122604942589964) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863540) (lf 6789149493632830849036) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86321931657363) (lf 13826023502) (lf 1062970465587101788) (lf 86321931657363)) (node (lf 64324987412517) (lf 1135001672419475500) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057749) (lf 1004403883919212594) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 765693304540315668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 1080943082922934288) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 13825065036) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 1062942977795899428) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 97861098766386) (lf 2617368583)) (node (lf 100616656707719) (lf 810733699934355484) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 122605478772744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8657969261) (lf 120952453562376) (lf 8657969261) (lf 8657969261))) (node (node (lf 13892706443) (lf 3309941) (lf 115455700910140) (lf 13892706443)) (node (lf 129753983303820) (lf 981877083783987240) (lf 129753983303820) (lf 129753983303820)) (node (lf 47834326425623) (lf 945837291984273428) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 8707691942095406694412) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 16912449603) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025331) (lf 102266661453876) (lf 134702591025331) (lf 134702591025331)) (node (lf 138553297944732) (lf 122607895101496) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609204256988) (lf 828743702276407316) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572230805) (lf 6346436649659320827928) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 16107044948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196222757368004648) (lf 1062970465587028060) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490077) (lf 1098979471933243428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3375445) (lf 8707854092572713254962) (lf 1138699)) (node (lf 57728185999399) (lf 981870486714155036) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 120952655151112) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1062960569982205960) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 3383707) (lf 1062960569982206020) (lf 1543675923)) (node (lf 7583637521) (lf 810742496027377708) (lf 7583637521) (lf 7583637521)) (node (lf 67626072694859) (lf 6375915556) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130805) (lf 909804095509413900) (lf 16712130805) (lf 16712130805))) (node (node (lf 13745439023113) (lf 702640713149677584) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 981883680853753908) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 122610311200828) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 1062930883168206868) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 8043591147639215128600) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 81366276538376) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 111055641034788) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 828753595465138214) (lf 1597573)) (node (lf 2214797329) (lf 1134990677303197720) (lf 2214797329) (lf 2214797329)) (node (lf 11953940561512599404548) (lf 113256140800078) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507057823917) (lf 115454224138248) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42333143965709) (lf 3440993) (lf 990893079265853496) (lf 42333143965709)) (node (lf 11611234443) (lf 6715425583125804515368) (lf 11611234443) (lf 11611234443)) (node (lf 102158438020456222141603906) (lf 122604942229516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 9002677717688710758412) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004497941) (lf 11544059948) (lf 129749620686918) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 11543412780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 1004413778718703654) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 81368424153108) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 9664299024) (lf 6107389979) (lf 6107389979)) (node (lf 66524279119913) (lf 963870381587464246) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315726437) (lf 122609103093830) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 91263491948580) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 990883184466690086) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 756690504942682140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 50033081278475) (lf 1135026961187078234) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 101159096745992) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 3178861) (lf 120952453627964) (lf 774698310208405636)) (node (lf 7315234853) (lf 117659019165736) (lf 7315234853) (lf 7315234853)) (node (lf 51132995624981) (lf 81370236092436) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 765688909446594572) (lf 2023543) (lf 2023543))) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325524332597) (lf 981879282807242796) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057693) (lf 122607492448306) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 801722102096216084) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521677) (lf 963849491537641488) (lf 51129505521677) (lf 51129505521677)) (node (lf 833265998702641304) (lf 786508) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7047274535) (lf 1062960569982378058) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 97861232902180) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 1062947375842558002) (lf 11208417415)) (node (lf 15503646887) (lf 100066027552796) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 122607492284424) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952557) (lf 4698177544) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 3424633) (lf 1062970465587003452) (lf 1187857)) (node (lf 11476983951) (lf 1134999473396285480) (lf 11476983951) (lf 11476983951)) (node (lf 16577650899) (lf 81370840555540) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 909804095509331980) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 10939531340) (lf 5838921751) (lf 5838921751)) (node (lf 134152768102578) (lf 12080283700) (lf 134152768102578) (lf 134152768102578)) (node (lf 778331) (lf 101162049855544) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 81368558567444) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 6641602569237720039448) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001260109979) (lf 131955757547606) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742795) (lf 129757338239080) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 115454224334884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033385995) (lf 3424599) (lf 101159633649720) (lf 5033385995)) (node (lf 7046766629) (lf 927827291588378652) (lf 7046766629) (lf 7046766629)) (node (lf 12322848423038629232654) (lf 129749620613128) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315731) (lf 1098993765584617480) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 3539327) (lf 1098993765584617540) (lf 5570224147)) (node (lf 167133283942416) (lf 8043591158634331406380) (lf 167133283942416) (lf 167133283942416)) (node (lf 104576584825608357357895706) (lf 115455096930340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 909804097522712588) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330320810210796666888) (lf 92368640737296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 100617327796375) (lf 8043744285419708792884) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 134155384815676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 81370840350740) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 100065759117336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 117653516222540) (lf 68723570745373) (lf 68723570745373)) (node (lf 1941613) (lf 81368424022024) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 134148203790372) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p38425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2294441482391c2208a938c05d042949be3208660a4db069c0f1526b8d3e49a621088d7908e235a79ac0fb245d3cbe7978f34a4cf1f1c46b52658c2e18742cd52638362053a930c78105ca085292fc2390e361c54191525d81b2035401844218816108292dc6d524b305941c4503185e20bcc4d54f338e32153c3a844b5882a12d2797cf2f1e6613348184f2f898a1304797525781a645aa92ac19b0399494e26290faa4a3133426290fca49f06c40678214a49b1e342b09247092a221444388f711de226c43e856f03e2136a925c78d0a7248dc924c21d114e07343ecc83d0fb1491e0cf8713092a13f2922c229032d490e38d83e4a483481c7f68f1f097e3fba2b9c55d0ae548fe31f863d0b3548f60d18030a47715743c6856f0dd648e644f88df91c2237a91bc55d043a14e42b75235a46a27741cd8aaaa46b0e8c1cc89fea46702dc0f55231957a2afc24a8ac09e0711742358f02a2673e5488284c3226548be20580450262478c21044b58d0612d2911d2231429483e9078a6ea07b069405881e2a06b1e4c310874e9e6b3cd481e84c3206948b66738dd10986366a915cf6b21b6130c86244b5822a12d2914c4130bf6166a907d20f1651489e2c7802704c948961008209032d200e2f080790afe0a64458883b1005488e5638397173148861038211032d487e90882250412079a90ec10b096d486e2b384eea4330c8c01882a7035e0fa290bc5650ace12c290ac5c70b8a1e02909c29d07c90c161198304a42308940cb520f87e62eba906c415021612d2905c4c321a9482638d83e6a40f481c79284bb1e4d481e26484c3201546a63c991a8a40b105425a52038b7a01542eb920180e247fe45c87b791321eda8a5c77d229547f638d83e8a3f7069c0f451f98bf6024c15551f78f0a1a4439c51f58b46175a8f8c2e91e1b1924322859a883b102c20e4eeb9dd647c4777845d1e1947c677591f108b63bca8f9c5a3084147c62308eeb9e023bf42338eeaa3df455c8f78b5307362da28f7d15713e147b6231845f220547ae1188081053547a62d48422908f226442351e781fa010c1a684c522ea1f1409847c791321f1a8f2c40b08d2070c8bc91a323c721243e4c83b0f91478673d8e85098239928efc46708d237ca8eec5830b0a1c9a8edc129039947663bb826105dd475e47688ef119115c62ae878f0ae11d5e05b80b10eae017401851958b4e00e48ca51d58b4e1cc430a51d3a3721e443c051d181020a62407c8e7101d473e8e786090c1630628e7cb330c0e2d3a8e6d1cd0b5e16ac88551cd9fe6169c7fa51cb8b361a9431251c9822a12e21b7c40706dd471e3d88840a38b00ec20f51c38112114a8e0c1a9034a114a8dfc5670c5e00c40d18214a37b15742b881cb237722743e9c8ef0fa546e638b87150b3503162938b308183030400c80c4a36f022422a402b8bee1154228802b0e3a166a8dac7190a9e1d4a8d9c19d09fd46c60448456a35f153c3aa48a3914a228a8d6c049116a00c28d5c713033e0f528d4c63d0f01469e2b287250f0146963418115063d07b6339859b0da21ae20f5c1eb040207b28c3c57f230e18528d1c339099a03ec09951a1872e2e2a8cfc5a5048546762e1805b085d466e120919980de465e3f287b191d21ec28cac22d06920b24122519380aa05d40385191845a1f8c41f88b30486108434a85d6a31f1c6c3c0518d850a09028c5c79b107d462613f82af0481461e45f88e7115146161168349056e09128c1c0bb03aa076c10a5181883e18548bfc8431183236c460517d86921cc435047a58f4a2354350517b8dbe05c41c4485790ae239c41f51798b5a01142668422a2ef131407e8132a2eb16bc1a68244a2e704cc3e2c7e9118e1f128b8c7290c361a6c331859aa2df1f3445288e2a2db081410182ed0ef60e2a8b5c64105d9053e38c85188293053c00d8148a2d3104c2fd809308a9459e2bc85d4916b041c0828214800f16fc00385d70fdf22d43f751438ad2192c244475783aa076c0588215020a450a3aac7550eda1d5a8a1c235017a00c40ea81db2285455611c835922a91fe60b283ad032d1eb63d687f890a72264429484b91ce215a3cdc79b1095001e00380010b7e09328b2c84b116b239c4594863919a218a3fdc8e70ff521ce192814c82cf059c10a48718f4a21ca3cfc79f116920563d28814909b1e7c426481190b2236c43847f18fe223a440851638f52200242ec8e90fe11ea63d4885c9027239c3f747ff9026236c3ff516191421f0646687c08c5f05ac0b780308c5718bc2c1862aa2bf05b40b48030a2bb058c0b08030a2b71c640d48518a2b30d54084831e8d7b0a7c17546b78d7a161435b5157a2ae0e841ca89fea2af2e641c98a149d830afc15e82af1d812ea68ab8ba907da2c8c2908b2497532eac2908ba8a2af2c7c1f68ba4a2ab042433c831ea2a7080c10481e8a2a3454484a845f2149454623184692121453e8a790a908d642428a7c46508be42628a6c46b2175452e0eb81dd0429451e102820b03d145161ba83c2848308b41204fbb9f76451c8a24ec59d8a3a9419b8ee6a28f451c7f3832920c13eee7dd833f064e0cec7e35149834e0f9a8a3c32d06863ef28a2d1451f77451c19983491f75451e7eb832f20a945167e49051066e42328a1c05f04294506024814ca27f00dc01e80431bc9) (ReplayFast.packedGroup 6 0x4cae1769329841e0e2a993c29d249b037492653258bae4c8e3cf8840a643091c149531fa3e6498a97dc21d02424bec91b531d83660f9a98dc5830b221ae298cc87f113d4c5e09081caa62b221c44e5313a5761082988c77725414c3e43d889b0ae54c3612e831500614c2e11380b701e54c2614e91fca60f034c0795305815a4c0e05991be8f4705540a98305102a1e8a96ac19b25a94c060d181a500614b561fb92d4a5ff069c8fe52fd8ae64bee93e8186a5f31dbc3ba8752918b02ac30a87bf11894bde21a90cca5eb1c6c3a952f38dae1e0238fc71f07ce4bc633e8780a5df175c976c79f0fc91c8e39183e8a5d70a74950820b23f9468e10d91d107ee468a974c7c1114215b2973c79325cb188493752e3904e228c2b652e18f564b7e44d856ca5bb1e2493152db853a1db43b883e904164a8296cc77707d14b5e0cd92d58e1e0f5a0b3c56702cd4b4e09e813700614b461c5820f22d54b3e456887f09b94b3647892cb914615aa964c57324fa0612963c24705214b1617382ed0c8a0aaa961c19b2583073c95fc7d3113a15b295ec24325771fb442452b9841e065a95bc713086a13fa95ac2a10bf94ace8af838aa5631c9428e52af82420602956c61f0b354aae05a80af00614aa60af84dca3471c3c0cd853f0f12087444d889d105a1f4c46383d7039e1cec8d180790bc2027c30988bf0ff60a62953c22901e54a2631b9288a54b012405e52a381a64a8614e82eaa527181c3c38547033a1c3421a873b252613fa479c73b0fb31f64479529f833e13fa94ec29705ad4a6e0b2838aa5331e2429d860f24314a5e0d4851aa52b18dc2405293907623c2948c1b30e4a146a947c8a30ae54a3606982eaa517034c927528981921202943c19b039d4a160e79283a376498a940c7190a3549ee069829d249f1904175524d8c960baa923c8711089488e38684fca433498c39d91f3918e22728f6c7ab113547a63d387dca3cf07fc45751e58b5a49aa2bfc8bd0afd233638688cca3a31e248e5c53f24c5471641987890a7e228c93151bd8c820ba28d9c1150d060c828d4c017004605328d1c7390b4e1cea8b8c62322e1467e11c92188eaf01243ab51918b5a46428c1c0492305200e1188802a31316cc8e55181881646028c2c23524f545f6362924ca2eb08748de48ff846a49722b7c78d0add23f62d7917c91f7159492748f98abe491a47bc46523d923d601d91f291df1c5c8d448eda46a488a474c22d23cd239e20591e891c3102c8e248db808a479246ac5e723a123362af91b2914b010c8ba48998b5e4612446c22d233d00ae209802a907b01148d144a38b4a462211ec22d04790a6e118829a853308c414c444d881e1132214c40d085110be206842e86e3101c1b8424f845e093a125c22f04950936117824c849308bc1244449881e11221b9c40706e50db6203836c86d7101c1b543d3880a0f4a121c22d048508fe116823e848b08b4122430784660c1a20fc40b083d106e205841a8847102c21144118822128a215c40d085510b6206842c88631034218449f8822127a253c411094d128620884a089ff157c27f44818ac612023edc83d0fb520d641e8834905320f441441ff914a07fa3ebc8a50fad21a645288689077229444647cd914a1f3200ac83b0029203641d880c8fdb20ec3f647bf90761efa3dcc83b0f71206641d88188f4f22643d347bd91321ef2465c8cd1195219e466886690f3238443c481b91c2206a43fc8e110fd231e47788ec910f23bc443486191de2182417c8ef105d20164778804915723dc45547ab91ee1eaa442c8f7110921ee47b887a90cb23dc432482d91ee20b240fc8f7103d22f646388d4912b231c44a4839918e20e2415c8c71055068646d81a09127236c449485991b62162405c8db10151eee46d87ba901323a440447e191ce1f823ccc8e70f3121b6473886c8ed723fc3b548b191f21daa457c8fd0ed522b647d876a915723d43b545e9917a17a22bfc8ad0afd22a6455857e8fc322a42bf47df916215fa3eec8af0afd07fe3ef81fe8fb71f840ff47cf8fba07fa3d5c7db03fd06863e781a0802b1eac00a47a78f4e00523d1c7a300291e863d080148f3b1e7400a47998f3200521ecc40507b10f4620283d087ab10141ea43d7880a0f5a27ec55f09f913662b084d889b7158426d44dd8ac2137223fc56308fd11f62b1847c8907158c2414447881e111a225c40f089511162078444894b104425252638aba15ba2b5c55d0ad515b62ae856ca4b71594931414f8aca053a914c2372451487620a921ca44f088c2b851eb8bce47aa8ecc0d923b1470620991c0a387104c8e151c98d0647228d8c413236145e62059178a35710148d551b7882646da8cec40d2339456e2a7915a891315a424445158aca145222cc41308b1114e209845288a3104c228515984724562258c4150961099611a8264855708dc155431b84720c6a18fc239063d12e620a84b88967105425944e58ace1392191c23906450c7611c831c864308e419044558826115222bc41308ad12de20a84b68a3b159428e45198aca146228bc5650a2d146e2b2851a876b0ed492d5217882a485a8fcc23723f116662cc9226a34b08e48d2527f830249f644f87cb91c21f2a93dc2650b8a0baa93cc505042949de0228420a4eb04cc8f1d1e3084149ce07e922e9107)) (q (ReplayFast.packedGroup 6 0x211440787c928f1535e1458c52a9ab10548e454d3869a090aa68c8410f3e21243dc85bd00aa1754a67c2f500dd53360ba8c532866329aa65c5650ad253262f78450a98f4f3465354c5966e2ccc2928b30a9871e2439e4a87950e149454054c18e4a06cc1f454bf87ee280aa5ec66f0e1e0c1aa5dc55d0a6e1a3c2b794b9a4721bba4eac9cf13aa27428c7c793231d52de1d8838aa6474c8c2ea54b5a6e24812a59c28b282d52c602d824ca8c301ec2319460a95f52bc19b83391bed52be6fc834d1c2545ce1639172a957124c28f94aaa80716bc1a482c728060912a56c7190a2952ae28a84f308c63002a54c4f31801529e2f88628a94b16341325173868e07048b98244a94717bc22a54a18bf6115aa4fc17509dd52760ca818d0429526e2a881a90ab152662a88559292f06a428e54958b7e014c126549386921a82a45c07b0bbe522aa48c5bd00aa10b2a47c37504c94d5e2df9356a91b16f42eb548b88ca1122a44c375063d521e235841ea90b1dd43b794838d621d3aa40c09101260fa29bfc6df26fd51fe0238244a8fb00fc01c8deaa8e7040c197830728e609129adc35926b51fce12682fd10161fcaa3dc0290185217642e87e4a8f322f4183883d07ee1a82a3bc029017d51d62d7866b04860c14a39c80f0fc551c60818671094951be3a5946d8b661aea40cc7010d6d01f618388190fbd015e93486a0802b08bc03e8057002951ae2c185910d651f0e3cc87c2a8d305ec9175467804202faa32c01b005202f29d4c05304da4ea2a31c6e90d3d5186279844aa8bf01bc8ff85d4a8bb22cc2ea545b8b7a17529d9d1972765516633b9204a83f507c1215457808e4c4c1205455807610848e3806ea8a7011ca14545189d24812a27c39b160d51362c5862ca8971edca1954498b161892440c8671101511e2d986b30b221892a22c4390f4d510e0848322a88305649bc943fa2de0602a1ec64d0ba950ee2f791b6a87316cc3a586b2a86f06dc2ac54358a0212c29e2d3c5153d3cd62668f34a857011ca158242a86701540385431808605ec14093a8a85f164435a53d582ea4f52a16c677241950ae3f2879f279950a69898242a84f01540bd8070a8330114210941910815096a0d888ca84750441225421857e0902a0fc7eb108e107aa0ec06f04820bd42ea541b8b7a1f94a0cc79f282f19542ea5415910622baa09c039066e2232a08d2ed0ba94a3e9478826a5df1694977888ca81f465c038540da32e09023cec84d0f394f5e07d833527ad502e021834102f64f5aa04c5ef2361501e01080bca80b0b5406154038fd61ef405554018b7a10a29ffc50123614ff604085e708954fee32a8ac4a7f314042a853f7899a10829fac82727e71f340c053f18cee1aca9f7c1150d060c8a9f6c5ef0c494a7604a929ca7d7230430853e98006001414d87ff060d4f9e1cd8b96a7cb195430953e38cf20c728c0c5a923014f8624691b6a7bf1eec3f353dd8e020f0a9edc1e122814f663a586b6a7af04c43e2888ca7ab1b8c1e153d38b7a015421753d180864f3e09887c504854f362de91f4a797042c0a553c993f227dc29289fca78f19dc90e53c595460e5c4f853c383260efa9e0c4050e1e22aa9dfc04708364ef695d8240a77708dc11a82e8895b12b427253b98f2a1982978c68125e14ede3638303072a0db29dac70f0e751af6018925d0d794ece021823ca7630bac17682a1275f09542cd53ad8ede1dec33053ab8d8a056426e534b844603249a58572a75301c49d3d19704854e960ac878d274708849bed37d03014e860d987250a314d0e3c49342819f033c0688030a73f066c38783d4a73b1b340af8370a73714fc0e7539982b21b1426d5397904620c29cacfe504fa396a9c9c54711e54e4641788b0a71f0c043438362a71b3a1c13e9018a71716c42105389a3e61cf2479c3f711e54e1e9c3828b04fa3f4a9c3ce4b04fe38529c2c89f1142237c46586f30eca196a8e7c573188220a641488a6a35b457c018830b07113056043823723592d2e60a91cf16954dde1cd937698830e6c0ab86c706e130568e78c410c1e30529c1c2c3057640629c0c6090e794dfe0b884e4a6fb49f42b949d58a4a27529bdc70d24314de636286ee961b055c0ac8b0ca6ef055c9b453758346078a9b9ceeb11ee43cc2359126a6e3044c0878214a6df14ec29e852315194db60f491fb034a0aaa9b5c53b0a7a14d454353698f1a4b2611092c8a6cf005c01080c2a6cb069c10a5363834e0fa29b0c8d70d314ce60af9338a6bf0c949a28fbaa53f1c4c94f535d834e48229adc6790d7147b60d393088fa3036412e82ec82fb15740ac91ed0ae5038e0cd840504361f440e480e301d21f3c3e5817c8fa31f543e887cb0f5603940be534da69a06b418d53598b661ad29abc053049d4cf6325933ca6ab083c1c6534da34a4d3418e535389224d4692680dd0c9647e4244534f823e08640e651d1843a474299bd33703994d363408518a69712049a4c867114146ae18191aaa68f14dc1109342a68b042418d5343a4c61ce68f987388ed720a43b552198f1248629a0d25d05d94cfe20a84130a2d4cf606e82eca677069c0f353398d9a0dba435c7db10d54cde3eb883291e7066c38788f3039d4cd60c98148a66701ac97d5331809202ea997c79f11514ca612882e905ce1dec994532d84a2) (q (ReplayFast.packedGroup 6 0x674a5e8307060a14cc27e83f702ae22244478823106a1f6c620801525ad06e66f185ad0846211445e88490f9220fc407840b0596313c2b38565059a372c20a91c91a9208cc3358c1d1baa53a46708339107a03ec34f821903720c149e4853f0d414f262b3855b0aca15a461b8c2502be4e6406587cf90fe1f3a60ecde3108a22f442487c90b5a307439485670aca10548e48d4929d2155467081b7107930766f185670aca10548e48d490cd60b2c0ba94eb0d310b366f185ad0846211445e883f10da0b2c0ba8669093e129407e82cd2792307434c94cd8dc6486a9e4c2cb02ea1dcc3be838f29c930761658565185a27560ac82210f12273e93f9262859b378c2d684230cd2211445e82cd139e1a82166c5ad084620fc4368669094a03f4165849f108a4f2416689cf8e6635e2166c895117a16b42a493a50d310b2e1658dcb059a536a165c2cd1baa273c1658dbd1b2a11742b38565082a47246a494e919c2011426480fb11ce21243e4812d038a35e2462c4cd0982275467042cd939e0b2c6de8d9508ba17fc60e87790ee615942a88553036e0b3465b81e119c21d3c02294cd29be239c6008dcb109212743e4812c859b15942a98551139e36542d482cb1b7a177c2ff807b008223141668d78a89b0a0468447a58f4a2112933c5812899294e1a68d08939f159c2b289cf1b9610548e494e90966485ca6f8d4919c203d43318de3067228dc6ea84cb1b2a16b49174a378672159451b85510aa6365439481b70b5a1a84933883c939f273c65b856529de378c3348a531baa15442a98d950e5206dc0f08d790b5a1304670834b008a53b409a4a53a9de378c1658dbd09e612f452954ef9bbe28d4a6dcdd5059636f42798a5309763652529c2cb1b7a1594600845b1b29273e6ef82cb1b7a15944e78a351baa118c6ca94df1b9613cc25d8c00946b1d2c51549cf939e378c51a8dd522f2536c9e48a52a9b753a46e58d9509820b2c6de8d090b5e00fca6d845f0845536e01f85af10921fb415e8244a7930cfc6bc5179812a34c6103820d0aca536a51bc4cd1b2928d651b8a3494a7064c6b04a37807a28dc6704a359bc628d451bc2cb1bc653a46e584bd1b7a1de4a554a3599c2365426581c3059636f423188db22f2352442494f10f92372c07e812c9463108c95d947e944b159c2b2856908a61144014859109710b2e2b285690596470c65b42cb943e34c403c94cb1bbe178404a85651a1216ac165803f05b628945188553118b1ca46ef81b713d62312518cddf05962894515c5650aa128966bc8ddf012a1de43b98207041a37543a981e90e6a071c5294a1f8aca15a404985fb08b127de33c832089af532c6ef447b89ae135423d847923cd2756a748dca939f15944e789d50e5215424eac9d5139e30743bc87730aca15444f58a1b143212546e592170cee1d3a4f5cddf1b2a538422e8dbc819b1d6c93140cb819603343cc49d593d6273c2b289d5146a1d2c6f18d9529d228a42608dca93ab532c6de89eb183a15a4a7489d5092a372a4f5c5650ad2532c6de89eb146a289421a8a1e93d73384a658dbd139e15942b4874b1bc636542668a2913ab286421a8a20939f15946ea89cf13aa28da4f4c6370192479a4eacdd513d627a45158565139e27545188779040e08346bc81e903ce1cd41ad8ddf27920b441f883e9140527ae5158dd50aca273c4ea8a31040e08346bc81e707f60d6c4fb49e98aca27a429289ea946f28d4a778a36a79315949e454f18ace1594a6a49d188d2108a4e7d4f1040e08346bc89f7139e27440f480491a120cbc6a48c298212052a4e8c9cf29e205224e7cd791baa081c106856519c2079c0e289d11852273aa78c7790ee653c43a854eda4ce1a82614c523139928c6a768a2b945630a46f14a2b9baa28ac6ea8565146228d429d8a1a93ab2754a7a8a310a7e28d2a7ac5270a6628daa78c56729e553b6a7689f71baa159ca7894f38d5a13baa78c565141e28aea788a370a5628aaa78c52529df148451749f79baa15944fc89f70a4627caa76cd611a12539e19d8d7898531de43b986870ea130762b38565183a30a46ea94e7186e14a460554e79baa159c2b285350a423022614cc1d1b2a539c2b285530aa2159c0f094e9196e372c2608de30e96377c2358bba983b365460e8dbd0ace53845ff4c1d8aca159c6148569183a10d45ff54e7a99a3382a70c5650ad2470ca658cb708d6377aa6ec6f529af48e42b554cd899a130c6f194df1b95531e3dd87b2a7b300d407482bd1967503403a4c97996e168c64f94d729ba4f64644804529c21084420879f298e1b8c02294e1084221243dc87c9243605d464b8cbd069648bc005807118a5325e2d986b70d721d2c33b8679196632bc64b81c501fa0cc409953d9a9ba32dca7694e729d232bca6b85a329de53343dc884911761084a6384bb0dc64f6465954ef840e08342b2814903d21d2c2a854eda9d232bc65b94d70b46159c65e94e70982108442488410f721e7ca6694c729d71b8c27754e98ace1594a6c54dda9ba539e01d8c52a9cb1c1490d54dd996e535ca6e54e381f648bc0ba921aa9bb0c9465b85a329ba486c37194c7117632343f68242a9bb537464654e1899a130c65e8caf29bf19dc90b54dd864a090c3f587b72999536e0f18552a9b3042c25954798cd603ec210883f1092) (ReplayFast.packedGroup 6 0x36b20aec5f1055504062de8cf881ff19e41ac946e8153117c20f4059a2f2004600a82c7002233546738cdd199a0254103820d03ca01646738cdd199a131c23185651801016607384c70b4201044e88845117a20fc3cd840f1886159c2ad856509e613d466c841523923314119866b01521b9437387e10bc610f4457888301fe136426d8059085903fe2b385691846149c53e40e78b7a3342054c66b0d321ccc66440138326486a008c49d058e0054a7480130816168c0208469002202a46d98dc3097619a4211883f01c21f841168cfc81c316f46cf40a988d2010400a85a3081653a42ad807b01ce31346e880a9098e23d441f884910821e6c42587b90f3e112c22484f50516368c2de805508f2038421740e788d2010425d946110ae108a054d4e918e9004624e82c700260054a7480111b66374403d8c7529d203a405440e18bae01c437286e7282a4e62054c469098e01042d1842310921efc05481c71ae500462be849d058e004c2348041002a168c2ad84bb084620fc424886d0f7e05746258dc318e20b2c2528011001603fc08088890c72039c0df80e128aa0a1467e41bf90d61202073c469008206fc07380a8859711a402085a30976108c41f879b059652446cf43c580a609e412642cb989611a425d855b180618e438884690082168c25d8423108a22f42be85250d321b9437388ab115e226c16581f30ae50b2e434848082bb1274163801308d2010400a85a30976108c41f886d0afa15e403d84f3093e1294005815d1a223214420879f10921fb43dc84690082168c14285b9111a175416580710f160e84a20415d8afa0b1c24e8013097611a402080150b46108c41f886d09e6129424f800b10821e7c42288bd0af205741e286990e6631942dcc5a3050a175a1e2c5a3084621243dc86e9078a05d40c98c63050a01c21e2c6e90aca30449d28a1a82bb0b1c24e8013097615f42348041002a168c211883f10da13cc24f84a502ba01ec52988410f3e211445e88490f7e15e43b9877d0aca0f1493586990bae1ccc39685b90e561c141c78a29185a0d3c11093f310391cae2b28c3d146614fc1ce92c900d602a22dcc4ed185d0f1600a86e9078a11ee0c98cee878b005437386e90dca1b8c2be8a5319d631146778c5b06aa11ec1338279078a0dd46744013a9d200546c38d9b1b16168433484bd0b7221d4009872b19e9004e279840f28c2216c3d488710fba004c25248758b7a360a395cc47002a1b94373803f097a19a42d08c69050a11ec43a87ed057a090223dc5e30ab617944578883114613cc231807b0aca15a424f84a50016057408084dd059615cc23d8c24859706fc07382cb015116e66cd94e91b1612f433480150b42311c2ad8cf5045a16e42bc8bf911a61e7c13f85d68b7312f427986690b42103ca30885b0f5222f443887dd0d32127c25285b90b7616f4395872d02ba4b3a5fcc6990e6635a2597c10906411276163849c92b715a4a2a85d501be1934248449d893a01046c7449d9bb653a46e380150b4236dc03d8b2f1b1e130422f85670aca15a45ff8c0117f2108c24e843d12b620fa597c22d1a0929d62de8da6858f005460e8c7d189e0b1c6c7495b9096103c53a8448858f117c02080150b46537c6e3807b081e159c2b28569058e2ffc6008bf912b6108c24e883f14eb1e642138da6858f117c02080150b46537c6e3807b0efe1dcc2b382c71bb229d424a86550cc2303253ac5df0b46112c27bc84b107e107a163d4df1b8e0b1c5978687012a17fc68484f71812341227bc567040e083427b84951816303c3c4873711e2228c91b81e914e9302616380950ace15946048c13092e081c106856503d235dc53b83f707fa51cc5b783591a8d34263108ce18426081c2b48b3181e61242597c5670aca2cc424a8b2e858f34141638d76989f31f403d94df0ef2118c67085a300823424627841f10921efc5fd80ab1a020b1c6b94bfb8aca14b45fd4c4f88c602546274d09897652aa670c46329be02543bc8207041a15946c584f32956304429c81e914ed32de02080ab0f7e212420f4c7da9be02546d98db71b0e11a425d8c4f840e08342b28c011806149c0f48a72983b537c04a8207041a159466e8cd503ca33642798c1d150212ec6664c1d99aa3374a6f8cd909e6118c3bc94ab0aca2fee29c8c1094a713cca384a378cf204241ac832093d735c41978d1f1ab2350c1ba9154918b16c4a3f488f8aca15a48e148898aca15a45fd483591be22b2182c5650e96155a165d4c700dd00566ca8d791a1216c402380150ace0b2c0ba84ef0e02358419d83051bbe0b2412287eb108e27ac20f4305802a537c6e58305097628d46ea430591120c1441a48898b62342241ac015059605d42b3842110921fb427787011ac231f4684944d29ce090a00ac5670aca378c00a8d9529c216b46de845b08be375465b88c50aa615440db81e10e5233840228a5309ae372c20a91c9242e35243318a3689af19a4a769176802b36546f188c5002a0c1601d8c7c859b05d4a6641b9a4721bca00ac2cb02ea53346f180150cd206e42d68423108a22f434c82cd0e5228ac6ea42cd89e61cbc26b8dbc802b06e46f185ad0846211445e883f101e21241658c4f0ace156c2b28dcb082a47246a4801529d2338200ac66b0f9216b42058339107a03ec350869f0432)))) (q (q (ReplayFast.packedGroup 6 0xdd41e0412d850a16941a0940b001650c2080d4110485039e2b3856501ea03f425c8da280b350f424840518b7a31b402c85bd00a236c408083491ad901462de87df0e56039c3808875007631242dd85750af6159c2ad94df09de368c0ba84c301fa108441f884910da1f243dc8411094a04b40ce8051050a0402028c07500e2086c028804f0f9e13723efc5bd0fbe355a444d1551a251f7e02c85bd02020cec6b645cd8ace112638084ee80b3016443a43a9850a090a02cc5bd0892016426684c31b62537c6d14059889201142ba80590b7a0ea46d88701084221243f694e31a7e0d5c5b485cd048604021d4c449008a04042ba857b075111262de80590aea15ec0df810129d21cac0238da31b6213041d4d26b0842173495e43a783c2154a02cc5bd1aae15d41d494f118da01646d1887501fa130ca344059889216f46ab8c6d051a0ea42ba87790ee600440df8ca702020164084915506b2012401c817506ce053412181e10fd220ac1d386e30d6e1eee1258752889316f46ab8c6d051a0ea4a7885751b62040401c82430fd222f422488750982368a3d9c283048511262ba857b28c50ea62de844901ce0ea401b8c6c875304042de8d57050615d412187e91056112491080e718da05ec90d86e307511126108877d071216fc2de8d570aea16dc080828300b205d4636803904861fac3db8d1d00e20134070c29504c901662de8d57023204041418011194e15e4224805901c2011c43a40e18aea090c3f5884710ea15d42b28569083e11748e180e08af31dcc2b3877d056f1c14277429b8aca502414d87b304961de410682b7002a36c42d08cf91b3e34fc695822d081e19ac2f387df0fda31b4142941285371ecc1258011002a16f40808db1194e00543bc820d05360ade2f882d1010e0f9c155429b8b7a34fc19b8565281203842bd85791a5602046b683cd056e0a6c9f487fb0fc622623d9c7bb037e0d541ba934500221de410683e90f6602a2435c24d10b7204c3d7481d84de0a1462e47bf8692345a3dec5910b0a18b23d9c08700920d54084823906ea45642ca803104a64f0a125c1bf002200542b294e9049634046469409146a33f467a8d050b46116c25d841b107e21b45298ceb0f6645541ba87bb8efe084c17647b3837e455451b82390022323402480150efe1de4108820d0efa33bc1c583e9010e4c3499682891239092e0df8449049628d4395872d9aba0cec6bb424b889200542d281bf0022159405494090f521cb40708d87008e12ec210883f10261ecc4f58d7104de0cbc6a1915506ce092a3d9c33b1ae11ea6a74872b1ab60cec6b9472d837e00542b284f304fe1cac14a8ad7159a14d4571472b8e02004a388c71106520cec69c47119a9e0cbc69b457d8f722152224c015089215f437185a510ea09fc2eb88bb0fda08fc30ac2bb1ad115f622486e3002200542b28c97281209fc2be45e388b652a22bec0470b4a090c3f587e5108e1e7c20f85d701c228d422d8a748893112421d8d83002a31a401c85a504861fac3db921b232631a2224c43b002a16940df94e9002215940238c97048650243f587b7108e107c2108a35089212ec6d3921b02ea50cc63c44499b8e116c6d9443b84fe00520dfc011002a3224660844919ca10ec0df44d986ea0c7221dc5a5199a011c21d88410f3e21243f685b30afa128c661443b8aca502466a841f08b628d466e41bf99ce0044644844919ca005466085a5199a011c0df858508761364210443b8982485c66c41bf9982011c67381bf0aca502466a840f0b4a08b407385670c2a107c21084c119b210548e484b3199233141b180f5069210ec454807d0f3e0f342f1443b8aca15a421d843716e918562b2940919aa103c2d2822d01ce20fc42087e10f3e179c2f1ccc30afb169407385f105a209fca1e862889b321243f6827f04860d24664449d8aca15a40448458889333040088c89002a33342b285690892470c66a44498b4a011c22e841f10921fb413f9420858f19545e041bf8ace1594334866b19b2535466240ab83c215942a940a9992e328a008c011143e1dfc10982ea80b316f46d64011802a15940088059037e00fc05482bd05961fac3de84491b82154c03d81b7058e02aa224c0150b4a00fc15e82cb0fca1e7c13f8655089203842ea444988ca177c03d84488153025410982070ad22cc400a82cb0fd222f43f58847007e1694a748565146a154c2a881b70e52188424e80a91b66370c6b886690982524a24ec2cb0fc60af401f85a5045a15942b48d871b1621d46cd8d69081e01ec33487e1280610ec21b8b38889704240a242cb807e169415e827f048106fe0df8041006a31a20dfc01100b20b2c24e84d91b8201eca748dcf002a06fc04a82130ace081c2b28c8101e60a2c0748983130a12544c041bf8aca099c64080e9037e01bc3d987bb0896029a26cc2c11af9127624e84d9012a33822aac0df0921136626c8cf508be33f227ac6210aa113660088a2b0c422c6a24ec2c119e10b2e02c8011002a1dfc3b985ff0cc20b2c23285df00f6167c2b282c527ca230c3de849c859753a404a82130ace081c2b28db30caa03cc63880e905951276055844b836e154a224c5650fd61f9c3de88c1015618540db87290aa90f162df83c4859726ec4e2849513810b1e22f8d98838f16948c641bf80aa) (q (ReplayFast.packedGroup 6 0xb2a26ac179008e0c142d1872b037e110421088490fda13541658c5289ab05e402385a301ce1cac0df8441084221243f6805110821e7c2ea824100aa0bd4a2a4179860a05e4646449d838204ca0bcc0e700a2168c008803d08821084420879f0bae17543c588490f7220fc436879b093603f4343855b188a316c02a9491286610bca2a863702ee05e426a93790192237447287db115613e433684a489370c1407385a329be1a1c0288caf002200f42208421107e2124420879b0f721e7c24d849d0bae17543c58c7500aa50cc217939926f221ec46e449da9be0a2c63a449b802200f407385a30882108442487b909360a3463a449b807a509c63a43298682090a182c0e7060a0ca4022844129be31d42d1842110821e7c02880550516256a194c5a3037e092ca74872b1b9e34046ad80470f520a0ca12430581ce0ca418281bf04961cac6868d63050617a419d8d7c860b12741948305093609fc686449b8882126c2a68a351a0915362b294090bc633f224dc329093a09fc182c04501ce168c220842110821e7c422889510921fb43e480510aca175c371854d281216cc18284970cf21ad4394874b093609041a394d118c9153607385a3008a110421088490fda343412094d11901126e67e8d05093613cc22d854c860b03f40998243036e0c1224ec32901ce168c192849d04ce17a4220804501fa108442487c90fda04cc12181b71a1a0c16182849a8bd3168c2b3824b1a1a011c121942b0fd61b8c3db84ef02ea50cc640449d8652159c2b2849d037e092c3958d0d1ac60a0c918449d864a0ca42d18441008a03f421088490f921fb409981b7093a0c142f4824309351276686827f04850ca6194872b037e03f439581bf008a168c220842110821e7c42487c90e02159c24e8497293e04c22f4c27f093512762d182cd00a20dd41ab83c104ce505a24dcd05038a33c224bc49719d60d1c69c4497866a0cc4678432986520a2420dc28b18c50ca607385a300a20ca420d9419037d106e2d1841b28a6125c2d180510842212442087b90f3e175c371921b02ea50cc62d441b8b46014424e8cef0936119c20d884910821ee43cf85d70742316c01d9432893b168c023842110921fb4a10432981ce110425d81bf092e0ca424d872d064a01240f087cf0e21126e192804919de34140f08cf1029a0c9c0848cea892f00ec0238c5a865312ec2d1840d00a21594194849d0f36125c3f0800d045a08cc2178ceb092a0d64494449780a2159c2b28497093619c42178b7f00aa0d6462f449d8aca1f8c12183a71a090ca62d185dd0bbe1274a128cfc859b039c206805104221df41668011037e324467494e9045a169469083290bd21a7c3958d1507160a0c8aa8d130ce2346c328824b0486348c3f187df0fc11a7e69284c11a3517a616681bf19d20ca4a748d210b4a1a7c69285e90cd205d468d8651299a49aa34fc2cd037e33a419485a50e5634541418d1b0ca250a22f4c2cd037e00446488ce90652169411680e7081a014469285e91a2a0a0c374942b1a3517a6a748d211a4a19a43bc8567041a15942b4838f0326289c90d8a29144227d43718355075e1a7c68b8d1307ce28044688a05273a1f8438983cd104610f43ef86390bd10ca619487bf1a490ca6108877d0e5634541c5832911110b3607384411a36168c328842110921ee41668ce918ba2074a1942cd859a349422080e71a3619442d1842110821e7c0ba921b0dc61c049e68d15050633a2166c4411a3619442d18421108a22f443a8d210dce19a444c922f059a1a7a44cc34b1a2d21d668d85670aca10548e48d130dce11042d1865129be485c6928663067249ac91786e3293d1b9e2b3856501fa03ec69094d51a2519460238ce8888321d42208651068e35a4a6f84c31ae5194622094df10ea010c2d280e70ace19446c58c69097e0a141d48d8f0fd61b9c3db8701293e50ca328d4df008616942b384c318ea194414283a90e021fac27787b72325110643a804301ce01442b385650ad222646cd834d098a362c259921701ea00a4331859108b2361c2208c68913321d4021811901ce01442b385650ad213349168415239212cc90b8d4d01ea00a43318591066a11646e18c8508831694116840d00aa0ea43f1879b0f321f84220949090eb21d467a84cd1a2121d643a94df1a0119466ad811918ea48843284875898633d2373c6e70b3e28d46cc46e798d200dc08c92211aa6194690d828d02f61b8c90145cda922104642987ea856f00dca13429b8ee6159c3be9221056d039e67c8c6d00a21dcc3be85a5050a19446d184111b621b946d680e700221734653829b1aae1c1414a86e915b9039e334803901ce0d342628243279e1fa40ba88bd299a1a7a372c0390b4a52cc15f88bb0fda071a208cc6d050a10440df85cd0e560a5455e44118ca2368c20884c31b051046636828501ce502c6ab841118da0a1407380390b4a4f3c1a38d6c8ca31944a6f8db08ca3159c2b28415239234fc43a8651099a360a328cc6d050a504c3f488bd066e00e407394750fca1e7c3f1880f0cd6169462480510ab61a7c35093d70dce1b9462094bd104622b432885d490eb53a40df47df8bba177c24e8d1e8f9f04240a645cd8022329c0df856529d2368c6c184bb074e369a073c0fd01f6039c6d186831a7d10460ba85cc833b) (ReplayFast.packedGroup 6 0x371ea578e268f431a44a5c857283431b1c53a412397da2f2c5f9822301921e3424193490ae501fe34887850192158c10f86ef11c623743e6886903fe4f044558181030a120407c807f0e1a047c091806303421e826dec56d0d3e35f26d6c2210d8e055c3c68dac99d333a481889889b5b15cc44f87cb1046237c6d64db7806e216a6d6c36f03020ce43774d9f8f5e01ba6cac9f116ca2d4c5b08b5f0f1e08840ab86cd259215cc44f87cb10fe208c0c084dd06e2049402a85c310d721ac0374d839eea20747cc4d7d913e22743e587d3030207dc0ab81cd14bd35e63c286910ddd35c6363815723cd35b63c682210ae534d69b280b31a69358e1ce8a9290031edc4004d6188ba23823fbc7f710a646726aec37b04c9356622e8e1c9aaf208c9ce4d49872e2a4a6a3c0371c3134fe1d18a929a6b083c8ae8d2b810e0b9a692c11f26f9348e2b9812724fd3486084831e9a3f22d40a24d1d841e03ca68dd1ff00dd345e32584909a2b066c8ba4d0d95f62d143488b42817700a405d44b9a6e212e2648c52f086a449a4f0c9e11a1a32424e8c25113a129360938a4c9a2712148b44d0d9fc60b0c7f885831a1a3ac42358b1a9a1b311458d845d2009342636386f299f333e47f784611fd533e622e84672005337601d8cdc99d30bc45624ce1931e0bdc5494cdd80de330e8e388e0995f48e42b94ca781a60b9a648c9e1203131b64508a9b9196196a4f0c9e11922195463682c3056a3f247d7828905c20a3c54d4c9b851638fa648c9e119223fcc7f28fd505620a247db82e11f560a3c56282f5189a389264bc2e1052532464f08fd505120a545494c8995ea30f658a83f11655278661e89e118da0b0c15a8c5d1f5d320676f845d1db531f663e8feb08ca3a9a63ec46b08ba3aaa636c655164d278661e89e11fca0ac47db8c5d85c20a42582c45f1dc9278661e85b513c22c1456882909633021c05f4b0593c20a447f2858505c23edc26c8fc5079a2c524f0c6871fca0ee41d583b706ae2c9c7e2865913c22fe414849e185220e3c12382e11f6e0f3458c89e1160a31043638bfb903e2fea3e1c7c302652d4634b869516a1313e100820b01e5312e885912d08be3c52624c10d063d30f661e8655153609cc59382c3056a3e7c1708fae95a316143bb82e118912a6e2c18a9b15a2303416182b51fb23ebc22e855b18963f7261ecc3d1fca167454982b11f6e0b847d585bf1fe638941e28c4d10260bd4a2e4c4d8076216e02983c510b601ba625c777090a520422a4c4987d22fe40d59488988f089c0f14c45890a46da621c159259130f61458e24985f4c8c20f4c1d907e303e40983c4981b303416182c11d65303675282c51fc930260698bff844e03ca5fdc8dd0ddd2fe63bb82e107c92dfe2c2858106ea523c01183228eaf08d43ab4b758816464226bc4c509ad2ce633894729663537ca5a46bda7761af256bcf0d27612a1e11092fc82fb08840be480384724c3215cc2b9100513e629084f894fb09f49ec4a758f0a52ea51ac59f296528ce2d4941a946314949bd4a2b8b4650aa514c3412861289e3c39380944308749cd4a1f8f124d1a373c1110dcd178e2d885e2875316941d4432980860ca250dc5a324ed28160cf92b68adf15742b749bb8b6226ea14cc2b9053122260b68888838f00e40e34a018a862fea4f5c27926ad27460b294b6938b011ca3e44ad8dae12b247ac3f7273d235620588f4846308c446a48a5845a22924e0c56522b526ee023841e930b168c47049839c8a1174720495da70e09ec1448e22853301e42f0829892b7140422b4929916a05323d9c5a3008e1eca472c67906ae1ae21b7c6c706dd230e14e94c0915f021c04182ea9153498c9a48482913300a400d80f103be02f228cc1a90a31222612b838a90f70a1c9c3447f819211fa43ac22701a2085240ec4c7099a3e423efc5bf04991efe3df8337066a3e0a3dfcf41069a41b23d4c7a920f60d347a247a9866e0cd47cc474da1e20cdc831472da42a09940b192708dcf0834372d2f106411ad635a846708ba433235ad0bf08c242ea34fc69f0d6a2d7c08f8a0a8d6b04a409089f08d3f272c52a812714cd19b62fd80930a9e115a321c6430b3519460648637090517a6048850908ad178e0238a308ab7021c155454d8ee21ddc3a644f991f24c542b644d5843a073a24ec78d26f1126e3cd87e1086e524224bcdc3143e34d2220c78d04424c3c9cc443f869a0ce4675441b85a202fa182c357063d0b3633c948882f305e420d8d99049605e467a85a529be362c22080fd00860b3465191731ad10b360bc8cf529be362c20d8d990b660c1402180fd0882169411680e700a231a402a82cd0f5e1f8c459941c859b039c02a85652812361c1668235081a1e6c43694910f32020421f84391a5212944ae8acd0be2198c9d7441b82f233d402886e518d10c160bc828b18d106765438a8282f3168c182849b02f206741418cf1191a004401e81c1088203f419e9274833b05e424d830501ce168c0ce80110496323464f8cbb008e0ceca12419d8b46110402280fd084221243e487ed065233c4646833d093905e624d841b0e5606fc07e84410e0205e41338305059a125c1ab819c892f01142d1842110921f2413f8c8d19e2125c24e441b883605e618285a302f2011c26a8c9b0022110421088490fda))) (q (ReplayFast.packedGroup 6 0xef41dc84e71b2a18ac0879307042e089c34f87bf09f21f5444f866f177e2f545358543014a0fe40e8466f8f1e15ca27cc7cb10464e7450681570301043e1c782f50c96365417082470b061ddc3bf87710ef646dc078866f25fe22b4930810f02a213e43648827114620ec486890f177e2f544a1c52917c9243e3c785730442281c2918a0e921b220c5e48bbf175628145f248838f1e15aa364d39d06d60c0c5d344f993fe2e545c78b91170e2e4c11084f88cdf0e3c17a8d9505c216cc99a869f0d92192c2c191b70b6616142ce87770ee22b443a884d90aa619bca578055021e0214061803300de1ee445d948d0f531ea4794410f8eee1dfc3b8877b24c2147408781728f7f27fc5ca8b8b171e297c110853507f236f2337c7bf1e29056e947886b0522094c172825105c2091c14a838f0c9616cc2ff859d0eee1dfc3b886310ef619bc1db8229254e0254274818d032649840cc88ad02b62da45cc8bef17861e3c441415b8f16056c3e648ad810a16242c380b32479056e3c5815b121a220c5dc88ad14c524365ea8a6b115b1a5409486c8910720945348a67273a14d49658826904b087429e83f92509056e4918b5d16ca2d6c492815b14a91f365a98b9517162e3c5c886950a6a535c9bc46c99e720abc796466f90d6192c1488295071e09441728253251e0b8412382670bfe167431883c30c562e343378a1512a225345e68bef1786055c11086c914de1b2e1138825260d1b263c780a50a7a498c44f889d1142208c43088cb06e211d4239865b0d921b2c8fa8437265d19be19285b30bfe167431887cd121a243c5048a11140e19bc9838095104a272c0adc21d02b5209698284ee82b7158c363878b080e056a337c563121e2434363878b080e085c11389cb014a056e29e9263113e226c44e88a1104622ac3e9886111960dc41b684730cb607dc0ad866f086e172c26a83f300f91f363c58729064a16743188c41104e209443488cb0cb6172c45693070f9a1dc431881f3044208645e48bbf14d61204799843517c91f363638c41103e23743c586ef104e1f3444181570b3a473c0c08185006e4d240db930509ae4e645ee48ad9882207c46e882710d21f3441181570d8e101c10b822701e2473c5358943179225145df8563115a0604377913f0242046c33386a111a21f84065843709012e362d985ff0eee1dc44ff8b8d17322e545c5878b044215cc44e8861231a4c1c04a87510a3e11cc21a8b930a9e530452f8b87171e0fcc0908d7ca31b08041138a5f07d22e3c5c3812107e646322bfc57f0d414d263c581571882209c3e691cf030229ac0908bd4a51f2c9c1488251048e0a541c79349077a139c5928b0713c62c843c78221251e4e72982c5890b0e4c129a4c291048e0a54592878f245a05d49a4522d964a278c11089e3164a2c1c594878f239d27869d3806c90d716244f0922d10d54e7e0238422a57b4af4a2d539b80aa4e4668d945aa70322d40b9537b87b608529abc78f18da15ca435c86b164d4d1634a8bfa968b2d1429d8b2c90d716244358295268a4d5c1de89e2a6af16244359345164a0a5414882470f1e4d269a4838f13c62ca458383b709d22bd45908b1f273a1a5440f88dd26f14d261d889e2996700e46595345a68a2c942c4886b05220a54128838f0f1e4b249a3c157160d4d162c489e11a2e21ac06f82670b3a00e4120932d8fce202c17c5323822208528b7d16f0309453e8a78ed71d961174767530f9d0e39d42328df0a61b11746f391b71c894bf62e1843091cf117447352d7836606ac25b52cf8072071c02a9198a57b22cc40991c8a56f090417dc7e710160bea938c171071549ae0238242a4631ddc3b88752a45b0abc15f82bb10d60a441709048a407011c9015221a7d61f9a8b0d16101d947262e194b0a2e744a4788845f220d21ae43589e122e6472242dc03910b5485e1149306a4074ef44dd486ba3922784670886b055e0afc15d904905c240b41348ac501be18c45618a3b0f1e087472d92030a3e498c45088cb2186313432d52038eee1dc43a990df0a7e2b22435cce12392034c4f082af057e0aec2c38227015a02cc8c980b3044e034c06f85870b0a160c3bb877f20920b842ad902d26ca069c13483e7021a467c02690c91cb6170c01c886aa3e752bc70683351c7947264f08a9304fe09ec8e48b27164a1e3c3bb87710e9e1d4c34386ab0a3e537459451c993c22a4c8e48b26a3cf18bc9b251c984fe2c94595878f0c622c6c303853b03df196c96588ce83a7221450241d183a207bc0e951c7808609028c9c77f22be4d9410a92c50346097401841878eee1dc4a414183830e07c40c151918252492a8c6c19b249545e60fb81cca2ef4b543879390a2e70aec15f82bd1dc9289e29f91d123e6289a8adc53f23a246ec0e94ce199d23384593512d85ea268a893cbf322170bd44d650cd87322e5a3efc8130fbd42ee56290638746284a7e2c05f04c93efe7a08e4b04e638a27a0c28b04e240926eacac705e62fca162c2c51ba93c8602d87de9e2b3ffc79083391f7d3ace04480be9c3b3fcc759845f200d33a6674903105ea25fa6f1c1b307d533e667c90071fe6116c80a4ddf9c1e09cc7114ddb8e020f226ecd1c700e9357602f8d5c9bab3edc1598eb29a5703546954dcb8b7e0f143f7c7ef0ba90b1616282b51d45) (q (ReplayFast.packedGroup 6 0x884090927f246d348e3208b26904b2094549864119c24f9400389e312422c9458f8f0d04421e3c337889f104634fc5838d4902ae4b249be8d2304e2046457a836b0d4e0c041b14d3f84421dc43bd84e71642056469193eb15e920963208b2715261ddc3b889e316522c9458f88251a7e1744110866f113e237c37886870d1e1d3c59553eb8d4e358e1d787049a47358c69153e982b211049bc84c526f913f6389819f09f94f9611b8235194d4f661108d2b113e21fc3e586c502b213749b48181084e00dc0374759948e277c4f38129138d1bd626d933909260c0434246f18dea1d6437853d78d8a1bca9e7c6870e9d4f3632093c98c8a4f0e003862892bb21ec4ae53bd835212da9d2c78927494ec60d481e4a75f0edc14a53a787f64e1c29b853b177148f610e89729e731e3434a85351e71238e3c6853b247907c63c686c70dde238c46e88a310d2207c2b981f303e2120c8e48370a74b14ec2b553998d2a1a4456f53878f1a1a449c353898a6a14dc59b53878ad64d2644f889d11be231c377875f23ed4cbe902851c9837306c34a8b72a63f1474982c20909c94ba60938a3ea59b049c965c22102ae2f2a947c69716d14926348868f154936563c483fb1b2a49245ec52878e1e0f4a924c5410d2e1cf291ed2cd1b2947ce13f82691c6146363c492c8a27f388413f8e80a177278c1d08af49e7352e42b5476b8e1a1daa78ac53b04422dea760c28b04e209f47d44e37855e38da3ecc0a507fe04843ec42c59d820b126e3c22114ea1a3c3af8a1e83a304840e84dbd8a9e4a5a6dbd43f0ddd1f66307854703a21f6439e4b8d823e2e326cac78d07f6183c348853b0e7935f61c782949a571e342b94d1589261392475c8eb27692f9e97480ec979749fc2b640078c82001a5d3c30922f52e4e0b8838c972309f47944b8d87fa456a5bdd31f29852b460af84da950b14fc8e883fd2711297669592c4949b2a145268a5c950b047c0908b7a949b049c5424a4795a229345234ad1823e048457d418582ae1f2c46f818505163422556cdb726f929a69249262921f055c0ac8aac851f094414747a9851609f43d4890f203515f602a93d30afa01ba4a2d1f31b8d243e19c834d1f8524363fb91c88ed7101c366876b273922b63c4853724c521ae1d58364904b2a4c2e885ff0c622c943eac22126ad1b2e12883ab051d1626184920889ab07dc8ba410f9fe209f47334007800e043c562886b09aa16cc3bd87710e0a0e3c5f684e709da2f7c5eb8a131782056429a82210ada227c3e58185030209f4145901b099a3fc226ac00717da043c5938dd50f1a192c5e58ce101a621ac2c485870b061dfc3158bc109aa08a49838c450d96329c695855b1a6a02545e085ff0b0a1ddc53680c3043a14f400d9263113a21842398435121e2f9a365c0950452192c5e58b270b6616242c387770efe1dc43bd82e10d96209453646cb8bfe087429e9263113a1f4c43087d508e62eb421a94c117cd1356003810f19c221ac5628bc10c562c9c6ea878d01a61dec85d8a13270e08841e483c70ae622743e988ad09aa4b145d680210d9629b4052853d0fa9135618484d5241122b659380d304ba0dd43658a6d014a14f43ea8bf917591356104838c85cb055c1b7400785ca0bcc0878ce109aa329c06f864b10d616cc2ff859d0ee218c43bd8ac30f1e18ac8b48ab9128a277445682210dc61c14273838f157e24349ab81590b7e001c96485d700a6346a4a2c64b194e45a455d80d30b12161c2c1877f04524c1c695855b1a6a025455c85ff0b0a1ddc51d80c3043a14f400d9263113a218423984351582243e0d9851d02ce4812456cac70f1e192c55d8ca701a616242c385830eee1dfc31889dd04424d5c337889f113a1f2c41188790fa621844568a3b044e4c1c695855b01664d940d391932412054455588ed06020dba456c221014a14f423987d5086a2ac456081b30a3a124c55e812122ea13440fb86e903010b9643585b30ef61dc41728705071e043c2ff863109ce13b445644d5821e21ac2d985ff0ee218c43bd824709aa1c1427384ed121b0e3c45682f315862afc55e89dd15721e3c0ac85350442498c44f87cb104606049ce812715560ebc55148ad95262c9459089e30f1e056411092c905164d5a412c0b3015a45743a881d924c113560878ce110d60b941798dd50c962b0c3c58ab90c562aec17085ff0b0a160c3bb84d513ba08a42749307157a025462285350ad622743e9886108e610d456087bf29822ac43ea854f14751f5610e83f3250d1efe28d8515035a481226ac78b0c962aec170824701a616242c3877702b60884555866f113a1f4c43084d51476089c98380b3015a464a26ac5ff014a14f4239843515821efc0cc81b309aa0fcc55847bf87d22af455881211a290b96087886b0b6617fc3188a9316522c942e8878b0cb6233c451862b0eee1dc4441851f0ea1043e68b810f052209441238295071e0b941de83b909ce2e5c5098b6717da2f5c5ef81570442049c9fa939c85cb043c947829104a60b9412882950eee1dfc3b8877b0f7e0f0c11492a7012a06349308199115a2fcc5b38bed178229b43c688248f7f0a441238295076e2e5c364cbf314262fb427cc78d02b5043e325810f0921056e11091ce821f4a3c17a886b0522094c1288247052a0e3c133815b0dc6) (ReplayFast.packedGroup 6 0x110c1b9830d1a56226c482838f070e25148bd82e104122afc1f586c508822ac49e0849315921aa43424905844207c4179877b06e634ac44e88c7113e237c32080070eee1dc455e8f21159220963548d2488871fd40f882f30c820f2455183a1088607c400382c30576348c7ea4443800e422432a8d2321150d4e090924a824719041a98bf306a61904509844306a6048c32081f119d2120e9908b9688870d4c4838641142619040f8877b19d20dcc1288b670742110a1a9c1f1221607c417a896b06a607c417a81230c8233a4990899a86a707c417a896b03e20bd417989070c82192c318877b19d209441b9835307422662091c64109062fcc24188252856099c1c789070c822e5c09189aa8d931aa49f541238f1a1904325863104461b24695889f2696048a241c1f122161e3c0f882f5104a50ac133838f120e192c318896b133624144d089090442055c9bb8d2b239e4df4029889f113600dc41186f510ca01bc1b7890d09061ebc07d80ca904b19040f891270ef650ac483837304a2099c1c786410c9607c431883531426110e110878d0c821dec695889f11be20945ef93e917ad0d4e3c6866305ea25ac48289a1133224241108d2b113e226c43f881b11be21941a989a50d8a056422093d927d2110a1a9c17113460e3434a812706020d4415d8352888713749bc936926fa03f43d78425084e1a4c01b886d01961f843cc84a508861202483c007287a241c9f28f0d0fea2ab44a48911073624aa4a4d43d120e2524556c007120e4f944a98f0c92931fd400393e51e1a037c133878d122224ac1108d2b0d8e055c9bb8aad02b506e669586c50371241e32081f1000e241c78681f10c8250fa483c94905ea241aa1fc94b05ea242aa1ec64103e2001ca1593e51e1a50c64a582f3123950ae3208ce0a85305c49bf86450c921dec20a93f31e1a08d41c649cf8f12273aa13c74b0c5950962748b209a930eb46a4542189521a12a0ec2230ae5506ea608552a833158c502871326514f3e9e78db782ae1b1c6db54178eee1dc43a8531d86224c722a6c6870a994d2e37a890ca6431e34990527d8f0a08749a551db83360fbc8ed49cf8442049c29b89ce902f49f49314709844229d208dc2210aba1b1c0ab84070f164d2c29f9263113e226c3e58823278222ac0c0836f18821c2408d8037060e014c03787b7102d05160248144a82b17ac3135413834e502e18483e6a47308d411c83868de348e43785403800e4fae3bb87711a494d2e1fe934aa2f30864931889f113a1f2c3e9917903014d2e29f869126934d249315329910e22c28e4c8f507ee066c99b4f218f1e1a3c29b8bf90de21d7c32a87369b5b00e48cc81c69a4b1d3c691c5eb0c51190e323864297f31e1434786ee83e307c4691417f8a7204842b6927d02fd20960b8882526fd2c168688b0521852c8e1fe8a4a86e70eac1b946f591be1bd43439378923f049c34a8db6904b1a0c1c6481584a601821b9c25106e5201e0ab8221072634920f8c1f116491fd612882908bcb01240a3422f807615f20f8c22f03e213b44f141f1845e17940f8473d8eee1dc43a744fb8cde2274463878f0c0e14ec9ab86e90e790dce186838683e31dec003864b0c921914320882509f61fd406f878f0aba099c4f18b1d16520be459089d1100e1b145838813101e18a458d81f1072a2bd41b98883274a20549f5437382be101c3bb86310ef6227c44d887f104622ac26d84dd092647241b9830102061a14a5e88158d522caa0f8c63103e21a1c37a93eb113e15aa3fad3e517f113ee412864b0ef62ca458e89e313a22c1c36384070f1e15743bb8631131e2c8411180c92696057c3378433113e226c43f88ab0f56136c0cc84fb0926147459145e5845e13a44f1422f845e20542f28b0d0c8a192400387710ef62c1c48f87f5071e0e4c38286a715e91fd600386490c8a247c110866f113e1e3c9be8b210dea1a9c3fa491f923e2fe6490859a902b139c11747f595ea049c58f45e5904a09441d98292845f2ca45fc82210cde227c46f9329161a48b441282670c9618c42f282210cde227c46f882310fe226c3c7922d26fa1574583822f080e056c3638dad1a120dbc220937927d2137445585cf1e4203ec33487f5117a2054a5e86a097f34ca45fc922da89e2ca25fccb29044219bc44f88df0c62192c41282672652134c2f2822f96522c1c1cd822e955b4df4029889f006e237c03786f30fbf1f7c3d745e581be1792481c15726ee056c5568d088bcb05d43c782f9160e48b440393771a12204ca4a447d86222fe2117c2210f1e15745948b1d160e1b1c9bb840702ae19bc0ad937d113e226c117890d00a600dc46f88651156194423e806f1a121bbc33385e512061ebc2e785cb0fc14ca64128251000e1deca01932924e20e1c11b82e328160c341848f0d005a4b12a05cb2902ea42eca055403871e500ca05cb29044219bc44f88df0f1e2c849f48b1ea807209412886450c92001c3bd8171071a4dfc9f9c239082a1a0c2cd5321a642056a93fc1d90185251618683888f531ea44a248258c822c9c93f8824a7d7147c29d854d16551bd6366815f0eee1dec43f88230de949fe58d8a93164a2c7c3c7853509d22c84441889f11be13b4594895d0ba21b141c786f29a930c3492c4185844234ac0c2889e904b19044128b269a7f))))) (q (q (q (ReplayFast.packedGroup 6 0x3472484c0d102da018212bc0250042005c12b915f00c1241e1989054920b2fd453683f71759240e8468f4b06724142471c6a920691f36508821914d51dae2d58cb28deb08748ad45338a8e14cc60845cb8ac21daa24cc5f308a90b3e0428083042907be16781ef285510de042927e83df01f416781f1093219341798ac31baa08a406980f3012a191462280070c9a18a49f284e9091a07c417980df0efe18c4a188abb157e2ae478686c50c16198c0f782e10ab610dc69a8a3a886f1ddc3bf821d0a7a19bc44f889d10fe21842398435158206cc10a851d02a2124c26d41ef8c160bcc48d89190f1605d455e853503de220c2e785cb113a218423a8473083210dc3f087af00ea38dc71244998c822fcc03e864109d22fb41678641158a4f943c68007059e25741c7807d03e250c45e08bdf1e1a1b1424c83ad172e1bd444f8bd70a6a15aa24ccbc1071e240c5b3442786064ce2212c53d15950b3e32082cf1a2d07be305853503dd0b3e03e877b13a20b3c9d7807c859f19040f882cf084a2fcc5f78b6917ee2f0c30493a5113a231c6ca4425884a2e545b2807d09d21f32212c2cf03e210945a98b9b11c62e2a212c78d00fa001c9f281f1084a2dac4938b5b1e1a4e94274889f16c235f437a44258d8e0e549d38bdb1e722f12167c07d0c820b3c5f9895317de2e6406992a7012a13a45f086cd02be2f0c0f8860b0c962f34003894f1e1a198c4a8894d17b214d4441889f113a21fc43084db09ba11cc23a8499084e109421b84390832105c8f442cf80fa13a41678b9516ca1f361ca864117da1e2c5ee86c5120e4d145ea42cf80fa13a43c682cf1afa1f32167c0070c8219143148d7d0d8e0b3c483890516c1241e963939c859f1e34167490597763ce45e849039e722f5a475c13f076e487a42dc1d5018520961849209100b08241c447f18052051a3ecd3f306c51c2e11083a10e151f5629c8bca8e171a443c693488d9314f494245978a7e4a0c51044838446068203ec48300fa28422a6c3a1123d120e241807d0c822fb2241d3cd000e15349f281f100fa251c7868bef0f16192c5e482f31586034c24186450eee18c45ea8bbf0c16165c11380f3015a46dc0598dbd23262f945ca8529086a101c363839b215250641e1870b1755165e5ea8a6b0242165c3fa8b948b2f08643bb877107364f3a241c4830a9a01f45f8864b1792158c5f7878b128e089c9f280d30eee18c45ea80f3016602b48c98b950d8e0e6c0ab8bf911ba207c9e0836f17560c048a4454d83e20bd403e89a8890707c403e8bef14d62fc45ea878b0d1e1f645df44438d1e36da1b9c1211549048e10c92ae80fb190403e8a1300fa19045f9844300fa241c320877b09060dcc9f3877b0886241c241837304ce01f4091864101be2e5c1108d2b113e237c3c68902890701f42218483120d13ee15a8fae8907001c3208d2303e21ddc3b884830d521d3a241c48305860aec5628e2505164062241cac517ea2f043079394888701f422186410fea0f0c241444380fa19041e4895d158901f603e8a1500fa07c44838641000e1ddc3b88dd50fea110c27d882523dd13ee2218007120e1904364844303e201f40038645024619046ea864b179a1fd45cc80d30eee0f0c2a68a6f044e03cc6228d23178636f430584fb17d115365b4878f100d110e0f8807d000e241c3208dd50fea2e64110877717ee505430484430b2e29bc1ff853f0a9a28c490c838f17d21c3c5d7831103660a4c17083ea8b2f1c2c5d783f50e1e4a645e1454d82ae1e3c23ecd3f17b1110e5fb81f1078647bc5b483fb21150d4e29e917480fb07c448380070eee18c4221807d13fe1b1c1a991ef08fa285c354864127d511f63c7855d0c1211f44e58a070a761c2c50183f5278223aa23ec6090f1e0ffc8e88a2711421ba454d4353824601f422180d3120e190400383530d92001c0f88641120e048c069844300fa192c504835313fe19143bb83c308fa272c11380f3188a348c5038dbd0c16283c27dc435215111f63c7821d13e21b1c2b9889f11be1bbc34a8a0a86a727fc3c78a1706a6272c11380f3015a02cc503853b0d8e165c2ca855d0efe18c42b5889f11361bd49e08a0d23ce280a1a9c21d0342282a167c827103e228c46e856b0dde147c2a6407d888607c4179812301be241c3208007120a01f41c791ef07360b3c149847d170e0fd43648b9a859f0b3c3549402859f0e6c1108631173613ec5c5407d8246037c0f882f3088624144838641000e2424364807c823734fc0fb835280fb0c943c781f101a6198c3208645000e1ddc318941502360b0c15d82b1059e01f411380f30e16156c7db470b86224522167c3ff1291046e19282211a562274402889f11be1e3c17980d301be198c318811b00fa089c07980950e162e6c5e29377239e3424305824710b6329c14b82ce8e170884695889f1046226c3c7855d0c12371c3ea8b8f080e1b1c0ab9377239e0dbc455937d078a03ec3f894bc80fb0884695889f11be208c44d878f0aba297c48a891314e2101c36381571a120dbc45593c126fa172c2e780fb0e1601f208dc78f023625265cd81571a7e2f6a08dc2f30c62371c5c7811b26ed24261e18294920b0884695889f11be1e3c55592351205110e0f882f308861fd44ee44438f1e07c417989070aba1ddc318877b0442) (ReplayFast.packedGroup 6 0x387a32cc2ad0f5e1ed43fd88bd295e196480482311f7119662d684c122e240343748fce8b330ab42cc88011d122b14561865911d345d451d4801855a16bc996823e80d34f241688069194d166601c9403232e08f2034d3c90c464794077877f01e201f42e28d5d042a17ac11a8c4527920b4431180b7015e02d4156832501be1ddc3b8875111d20ebc1dd859904ca166c02680230cc64bf40da8505028e01a213ac8c50b62011c98940698dc601a4a398abd290609fc73394811d1101a6a55922f10020a2c0348ff1201a09d480d4801957a518c01d8f23100201ba474c5eb05a202dc156848d11d1365670783c691d303bc3bf80f10b8a357410a8c45064a037c6ca855302ea0eb40c9850504ca01349179473157a23a47138e191bee387c2d6927291d309fc7048e8911d239f2917d4ab29660a2c7f8900d20363ca407e85ad098248baa59c0730f5e1ee43fd8849295e3c8ca2a88d5296316b480d4f23a96208c479154b19f72133478b54af9f6208c47f554ab84fa2522a54cfab04f240627a9cf4d1eb613047a9549387322c1aa2ec0fd098648baa14c8c5257626ea8f4c2d5046e3c328f2c07d0d5a1aa43bd82350b8a47a42cc942928ba13ba7d4c365280e0d7a7a0c7770ee21d3c1688ca69c630d94707c37506c509d626091e484d709d41358e231c1e09dc70a426b9e820a0c1358e309e83524c72542759e820a3413a82811f51527e2d485a3203152562d285ab0b62441aa41ce191bee520c713549384de38a2a41c04523c9520602391e4a8ff16fc13792eea8fb00ec8f2547b8c46061a626c279189942bea3d84cd098642baa3dd09b098a424aa3ac0fb01fa38e2a39d4731bfe38142608e0ca8e751cc26684c31cfd51ce73584c51cc551c62619010a8df1394277546980922a6aa30c01b28f540aea30932f0aa538ae8158e591c2e09bc715502ba0563f8c13c8f9ea05709b4142902aa8c73fb478f84c51fe93c8e79184cd20114b0610e92c08fb31d2c2a994610a3a051c3ec54618e96154c28e810b022a0d8aa2ec3ad02ca49641ac9244a89f1e3c69f544d8eee1dc43a781870d5248fa8ccc0392332090a6ecc8e1007637628c9c239232545263419148a87f010c6ff54158b56090aa01c03900e9056ea0a8a6a80fb4ebc3b8815b0eee01f416e81870e9e1d4c05b93e58d5a4f9203ed40300f950f6627851ca7cb034c9f2864b0c8a1dec27785531b2a244c272841509523c32a15c6b10b6936562a984ef0efe03c48db8d951af90b1616281f0a83348b44f152c3843a4b0aa0acbab07e62c926dbc1210432247e1cd8db68f9b247c3e653cd87e62e827c5d371096531767c584c11ee5056e9d7815b279a3174169520388be11f62d8920282b74f9432480df279a02d405782d1194e094412993eb280611f4488894702b624aaa06c6c706d935f62778d7d0aa5501e0848146a8071dc43bd83b917314e5610c9316992f1dc43bd8b998d5a1c12534c29d0622490a403c29d05a911f60f79395135a4f645f7864117e61e3c50a822103de29bc23e8b69023e201c1288ca7053a2ebc0cd83ef14d214f45e14807942a2da43208bf30f1e201c5cc447d94de2fbc3208bf30f1e28543658b99192e055c23e53e78c924f9c35491e8992f07bc06993e50c920e3c4a993e723d21aa41af8313192e0b9c169825325554fae3bb877b006247a4354831306c6042c34253e988e6218444e53e78eee1dc43a781870d523c329cac1ef272a09444d68bef17ee034c6538297053a2ebc775930b14dd4f66069930aa79f02e416e5395a72a26b29d3c29d26c54e569ca85ff03de190415682670c62034c50a8bef17322fdc17c8bf30f12055c40688bb261648d4537859d23a20a4414a889f1142091c1c7882311960dc432d85bb0bad34262e18d08a72b07bc148937d85c20b529bbc6c7072a1e863c687a0a6e7525c2a84caf8f1a32bc24e51c5a63e26ba1eac5f3090a11421b7c36f03ee0f52364c2230d913bae10e91c525a923de775937311ee11b423490f6a6970fc45d046c9813e1b229a4c23705a501fe1d086c502b201fa127d1b326fd016e02d824ea2df05648b79378a68b161491a51cb8f0a472a98fc97307ee267297ec7770ee21aa43a8931d0aa54b1e1f783f114e1420e83f908b08ba420a957c3f1175d4a9e2a881e6a5071f2445d527f810e0b5293cc29506f60a42925c21912e535e646e8d78a46b17ac3124d2b844634aa8f4c5eb23cf188c2cd51cf918e1cda0adc78d258e056a8c9cbe9006145e628e8552a2c3458493148e38eee238c3108187247d06e63c681b8a2b751940a25149822a12da885c13f24212016184880507cd415602d92fca0a31e244544f398f1626aa790d40d00e138de00b94069bab04ec0f14d9589c249e26bec7770ef64c7a69ad2ed047d34963c28bf09a3b116c2348efe9a13016c3f94ce98b661892659c6a9061a0d7a5f4c77f021a4c8a5f0cf9120260cd483a4bcd94d62eac1fb8bf0955b149c5de4a9b8216051a52fc15706d528c61ba8290944f117c7bb4a218c0e486248ac53d1229283e5b08b5716c623e45af4a0d8cf20c7a504cb67175a0fbc53649d18f1a2fb24d0c0d100c125462de8a34929f01544a6c0392335252601c91990479247e10e82211395246e5df860717e1246651981c6922b1e3c8bc49138406)) (q (ReplayFast.packedGroup 6 0x16042c686ba86df0fc41b74371a72e0dc27a9d0af1ea5306e9248aa8980b30149478c1aaa1345249bf4931926a24c40185381a7020852a58d149278e0d7aa4fc5a90b4616b489e54118b4652c29efc03f048a4f7c0535269846e49a2991c1692646466e36a83889b4f0fdc5d04d8fa3ce1d3a6bbca73180e14fc6014d058efe084ca4f443b8876341263cc0e9119d10ee6c78da70c9a31e42d88d77002a10ec0289411038d369e63c8da70b62011c6bb85690922037c13e919a9b4f01546d34d77857635da5bdc78916f5541e07e84c50cd212926bcc1ad022d0e562d28285038e4bb4a46436f872a0c0c363870f1af2207c416836ea68714fc10e9342910f4d740d391fb03ce0124614487d910e21f2a82c6490f0153ee11380b703d14a1610e9284836306c4a7d550183664ac425a9500aa0706cca80c72507cd53fe6e684c31b2d53f610181e2a9cf104c2d994e6a9f706b401852b183664ac2a7cc71d0e42166aa7bc03b248f16b492354f58122115a3f8c0190fe153be3038d96a9db158c2ae8c1ea9d71e4c3a740038ac6157c00154e78bde166a27bc04109ee01ea2f3c5630abe02042f3844ca9c7162c31454b7a97a52dca6154e18046051aa6ed1951acd111e2ae8c028007213c3cd8859107e111c001841e80f7158c2af807aa9b713341a6812ea9af131ca61c55f0aba530a923c4c10842491ca66c55f0ac219a424f54c38e5e1522a5ec5630abe177c22254018ac61584a00432985060ca203dc07b088d107602284c3083a52ee92394b98abe158407e84a0a96f212c44854b58f364f4aa59c055085552be3f681c6a63300d403744dd8cde4c6426e54ab8e62169c30854a98d4a1aac32154a18daa1e02a4fc24705d94ab630c92aca907024ca5054818da61c12a3bc01b28ed51c6320916b27234e441745469a5e20c7299bc19b266e4b52a0fcf931eee116c7c4541d81b20992a01c02101aa09948b5528f8d1e4a3a9f5d16905f6115233dc67f0cf61e029f2c6d70f0219fc2724fed897a3fb2805c4c1201530166038b6d0d2230129e8d16528b54e66a51916905f7035417542cb857a0b2c13f82faa7230354155537d88d226129a4c6750ce61e02996c13b0286497239cc7890a6e1a5c38787390ad54c7611480b5260d4c4e36886cf0b35479e30d91e6a5fb0ee414a52838f2a499436786a50e0949ce9418132a4e31e3ca0e4075895e1472039c075000201ca41ec5ad107a19aca7646e78dce3eea56ed39915b944d625d84c722692bbe09e813724ba08540d292d295bb2da456e869715dd49a611a82eea4970fc45d2524582ca065a3e2c04304861f14095522fa20212fc87e512d963e44b45eb4c6d98da4422893d1271651480e102820b016e311c6ea8143019d47ce2fb8450a3d31ddc3b68660a3cb025416c517d82f2005209ac5b1098603f49e8412f826a001409748cf80aa19542cf828b272107e621a86370f0e181c297870d0cb6233c41d886909fe07e4240517994ca2e8c1fb8bcea2e328ec56483f7156140fe3c7878917e940ae2668274a01314848be4fcf8b62527a7d3c1e128d134963c68d249e83087c92549d18f1627424a2c6d912890b961cd82e49e4b1c9498e43a980720ea26a4c6d91a9136f638c8dbc988b1b7c93844ad8be631120b5c16b09591e8e0ab87a29e472ae45e1839917153bb655c8bc30746281a760c5f308a129a65348f0c91272f54533852717a51f663ec8c6c9087224c4214e7f8a6214f46164e2f8b62011ca0f4c97898a3bb2636d13509863e6246cc8db1d491f6626084cd0fb209bc7c648d38fb251c479647d98982133479247b58b5a011426692690d4501a6247806883df1ed40f7828504da40fa03ecb97072e284a034ce2f00fa01a416982e10cb101f6717806905ba38bc03e80690ef6325c4899349242e1f649f3841528dd1f663bb87711c5e1d4403e835f00d217ac24682d322d2313c311864901a64fcc98591788cc70c2492144d18f1e31b4931407d9c5e01a416e8e2f00d20b4c246916905c239fc37186ad0776139c3bb87711c5e1d4428f8069189e188c2f585ff055a01f439483250c62192406980f32616085c2a9902b0fb2147433180330096124c08c84d11d82234c7118df11cce480c73a48d38b421a6c46c88d30fda1e7c44685d70b7a386a760cec115864d5c56244d1958615b444f887909a22af2760c5a10d36234446c88d310261fb43cf83c5111a52347d14e7f80d238bc16982e12692188c03e8e7f01a603cc11483c7061a24747864e7f80d2244c03e877b071a485c1e34e338b4a01548cc47d5843a04843ea4e2fa79248c49e4942b01a64f2403487770ee203cc113822927ca1d3a707ce0f208240641368e869c1f383c712826f1c65383e14294a8979708845e54ddf843a28ea2ccc5991c41236e7ec845f1fb9200692d94a28ff7131c25d8e7e8f6b38bc710826f1d0116667138e191bca37dc46d8e1283df404c13c8fa680d319040344187a2ba4912034c069030e01f42cc86a90d5a07bc9be91e9123a196676091f31bbd166639e8069a792188c168806923ca329a034d3c900fa01a41b2835f021208e43bb87710ea2147c08c82d1016e02bc05a85eb012a0c9406f814702ea13a424684b50aa646dc28e81991e8225742e28abd123a4fac02685990cb201cc7138e190982) (q (ReplayFast.packedGroup 6 0x174c320925725165494155891d28264d7411dc92706fe08ec67e45d3ab2e24dc49a89210ba6252a2cac0cd091e2484acb89370b0e164c4a58595126a18a42e9c60b082636f44a08921126a10d486884130576401a2cac94b1256161c2c989590c4e174c0669597126e248430482670f0e18dc203856301be104c20a863905820fd449692b112821c342ca851f126a10d40fc911121ee11cc42f8e77115600ec366857c8c730334acb8937005a164c209841521a21cec155928d0eee525c31c473bab2e24dc0178027005a007c2098415256256644a0468b924200b42c98413082a1a2c7f290d1055e1cec824468b8826105415d83f5200e1a2c496473b85561a2e9588639ab3625022e9d431124116562098c91126913d6a938f4888ff0df41324479812a073a237c78d0ad5102601685930eee1c6c15582ea8597104c20a94ac83a71c3cabc415f9e1e03a474240cd819a1904ace40cd928e242cacb8937126a16542c38413082a088c165851f03a62504958892d019a057c4ac87890e1e498c44e88c7081211e42378953127a1acc347873708ba43c2237d59d019a565c49b840908f21d94165851f1216088c0af89590f12498c44e88c7113e21fc20a841303a62504958892d08de24ac95484e7127d11be36a846e88130b2c28f890b2b2e24dc111815f12b21e24931889d118e226c20a841303a62504958892d2b3a158c9e086bf0812254c23f893f0d9a24ac237c79508de1c3c39d873707e21a1c6b1892688ff102427389528813105436386c512564dfc49f415f882a104c0e98941256224b420285650596147c48582232b2e24dc49a959d0192158c3c989c10e32245c3c0819b02be254c3c6928525ca24820afd4a10da624ac49f815f25c10336165851f1216088cacb8937019203343ad848110ca4b7a066c90b2b2e24dc49a82cb0a3e032411180cd081211cc2ff81d312825674931889d0fa611fca88895888ff105420992b1125a147c0e7891723d2525a204d597126e242c064893504460b2c28f80cd03a62504ace89010826105404f89171b7a525c4ac893d0e0e1db43c492631136227443288c708fe12042e08639081211be2ff926e881319342048413082a11bc39b841709821a3c34587e11166174c89141d38596147c48582232b2e24dc49a959d019213c421a81d30bfe033423980a109ea2482066c85f10c6219445080cd0901074eacb8937126a10d4165851f1216088cace841303a63bf4931889b140a24840508f0105863b7a77ec78324dd2816acb8937110a2814496829d05b1074e4858223126a5674016801f017e074c05e42cbab2e24dc49a959d005a007c20982cb017e02f4ac889410a4610d477e90f283a749bc2919597126e1e0c3b69263274e226c0e9892c9dfb0ab432691252006168c13f8047256d0b2eacb89370c9a104c99f89410a4610d477e91250596400a99fc413082a4ac4ac8933f0a2a24b448b820b0e32493c4ac82971dd544c62619130ab3b565c24853b587ee4ed2acdc02f004e00b400f9599886a24c2acbc64b0826037424455958412080c0f35593a25e130c7c84dff897e12ec6ff559183524cfa8a1c0dd2285563e184919aab1b27dc8d98111029d562e0d1813b03cd472e11091cb10520b92ac4c22526c9387663e8e1ca76308949d855878746285aac2cf691fca0d3487355839e320d247a44f19ab063cb41998f18ab070cc41a58fc6ab031e04286957aaaff1d243a18780aafb16cc9bd557b8cf612da942c19b0a7a0fcc0529284962f2c5c1b78b0e9503148c29e8535150155e629f821d243155de2818726aaeb14ec29a8ade87270e4c55555738bd617b43c055718a6e2b4aab7c3a1154551262c09448a8af16c4a2b556baad62d9aab6c9dd05ee25aaab5c99905ee2a8aab4c29d05a54dee786859b0be20baa1bfc37f26f5274e52689d3025227eaab3c35b079155962f585f12519558e35785b4aac34cf424c9560aa93267caa48ab8a85f160ca175561a2d20ba2aafc2a105a9557633b84b69f9f52547e78ff30b3e3fc2aadc6a50d56166aaaccac717e60bdc4d65557a67a45a2aaac2f71579554e1fe8bb0aaa31ddc174554f88ee45a2aa6cf2906623f0aaa5d54b1f4209cc7f8554b84fe09a481951f18b2247c2aa4c2f71781551e022841eaa8b22bc06155438cee539aaa0c0b10fe149fe93f82dc8117057404582eca8a716c4a29553f8e964fb2a9ec74b19d154ee06982ecaa7317c4168855a91031b140ac86370192120444084daa3c7478c0974b938dbe2e4aa9bc501229147c615091f08ffb1ff440482fc98f300d463c55358bee141c22b5533a90649342295531811a121c229552f8a12075c2a9552d90da1292a25d44b0fd554ae23b9490aa5319dc28084b6aa4f0cdc1a4834d1e793d267a48335068e41827a4cf6b065e3d2256ec32515b9549612882ecaa47438426690bea8171c94a0541cf83360fdc0e75521849e45eaa8fc5830b221aea967c285259d547656482f7135d546e52a92c714c1546628093c6a5e7159c97951e5852e17fc8f25517a5e20c8aa8ac54323b529a62c28624911751ec53448678ea213fe2d9862883e710d4389819f140a13fc44581f310ce1202a89c19b07a15446320950f8f261982a86c1710dbe45ec1c6825107914c5611381e689ff498c98a84feaa17) (ReplayFast.packedGroup 6 0x52fc4e546cd8d9a2b42357c6af0d4e166a42fd3d3051a217a02bc5b1008e130402b532da9820c8a994d1a525614c5e0e380390fc61fac3f288130f6e1e7c4f583670bae4f54038531382ae056401753038366502a980c1b30e4a4e8425a83e6a5cb14ec2b852e1834e4c52912c225244a078a96fc7910daa1c127a4cf491fcd036e06d8030a5a702cc62352b7a6ce03ca959d1e7054a52142cd47fd844a08240f1841b815a02cc8ae42b3817202c43174131810e106a000c001001604c214cc2b30ffa0a62252c0fd0949233638c874e90b7151460c47f7810a216a2edd1b7256117663bd87710e0900be3fb802e8aeb176c2ba85d890fb21f4466401f803e4dea956c01f2af94aae00f955aa3cf007c8f352a9803e4d0294cc01f27cd47c600f91f09b1f007c6c75293803e53e20d8c01f03614a1600f9302a507007c9805203803e480a93dc01f250549ae00f9312a4d3007c9964aef803e2bba932c01f2565497600f94a8a4ab007c9565193803e464a91fc01f2899238e00f88e284af007c12b4643803e190a35ec01f0d79033e00f80ce95af007c56b51ad803e46b291ac01f25a5305600f8c149e1b007c7864803803e200a911c01f255523fe00f88fea3d7007c93251d3803e48fa8cfc01f233d1d5e00f8756a37f007c8e95189803e46228dcc01f237d07b600f81eca357007c8dc515f803e457a8aec01f22b918be00f862e8063007c018459b803e166a760c3f123550bee8b495331d820bea162c2e105ae0b128edc239046a0ebc2ca4409843a10220c2c78d030924f610e893c8c1f14bc30744f788be13da40ac0d9102907ce02381f2a39f0ebcac751658b625042194c5a5065101d60d68074a2c3007c868925c9ae3101c6b84f15844645820bfc21902fd1e8e3c48f14830b0e6c0c2423384661e8a5bac04716e9046e3c6811a9b5b0a146d64b8d84322e32542c78915092cc633b8b309cff150c73f4e33850a38ca6eac1a31ba9444606d8060a1f3153ca7d42e59ada0e6c172889ea1a308d411b8ca721a143c611a8290a1a343442488235046e46f2868c0dd0c9649a243ec87d11f113ee27d8fe4a1573a941598fae9d7b0abc15e8ebca0e3047c0358182a00f43847f0833720b53d2619c8fbc9e1f08e411b92429117007c4454f05aaae329a0c3c01f030d0b9636381570f96208c46f818105ca1bbc08c938e9e07192c24c4f018dee1bf43c04efd83c2358e04492a48fe701542e182710fe5358632e865f2691330e26484c32155324636885c89897081410581e697cf14b42a28539187d2e661fb8b6a940b087410d89a892b3147428b87190ab1254e5eb95551345252eab68a12928f16b421049419bfe381a49fc79524dd1f66797954b04e61f62466c6cd119924f629c91da926f1e5438249358f222e62498c6d50715033601d80cc925b4d6c0f344db8d8a125426d81f7244524ae2609112924f002c09547098d8e1c22490d1511da5247685f84c121a9245e3ba875092234404778846321e9242e6258f0321f2119477a470987361c2235ac6b521a2430c22d90de92031b1499488f8919b125456848639dde3c142608f0e90bf4594a4647ff80d254ea3fcc39d07462da23adc0d32a491cee6278c468e1b0fdc92a468ba39e22722c9c6710b2518e631b84d08c4f117c869460f886a2332304d0711d8e117c83545d3841a1e022cbc5b124d5165636a83868b27040c2c7c3cd060e1ffc8f54587834e0f8a279c0fd0f89129e2b0855f094d10562d893be8827088c5f344098f12165a165c069251908ee2ef845d0c2508062d48d6083e716c412040cd998601c202dc4f327f900be2e1805a805b1c14013c7750e9d007e11d81f3122e2564165894b019a007c496870f126a181cabc8946803f03340f9823b12b20b2c4a59597126e245c0178027005a007c2098415256208044a040cd8596033411d81f312b2245c2c383f707fe24b449092a3246a201a165c1f3019a08ec4ac891705960fdc1ff892d24f62482165c23b019a07cc48b8947043a4a2c14b8959005e009c016801f08261054775892d256249ec4a089210e1a4a644984201a52624c20f9c0cd005a164c2098415081207cc4a092b10402252c9458621055508060f98941059624d438c8413082a1474100893d0812147c958892d0476245c4a3821d019a161c2c9864d0ae218a444e87d32a2a249c034928d05a24c1a0f9c0cd03e6123c4a541f3ab2e24dc49a8435081208ec48b89470a4e08742ff85870b26193431b878f0ae218a40f9889d125a218414e8473012a0b4a204c23b122e565c49b80cd01a600b400f8413082a163c490893501860294247894b0c163c0421a8941081250f22c7c02f004e00b400f8931128e565c49b823b122e14f40668807125a066c10e80d3004e163c2098415091e252c31b878f0ae222743e981f312821c6428e893d040208248ed892700d20bb42ca8265260e087404a9175262e04643fc89108b2b087416e809522ea4c5c08c8911076e065a11dc0cd044e08ec05b93068477565c49b85870b26248411d8959126a18b4307868a8477161c2c985d30c5203340698409082636f44a085951242565c49b8227005a164c3209257251654941558935123a504c9ae84350475174e06680d30812104c6de89410b2a2484acb8937044e00b42c98935086a)))) (q (q (ReplayFast.packedGroup 6 0x4d2230ac011294115e600889288ad300443964567802221d22b2c011231d12e600892f0892f00449b2443f8022305221dc01126e10e9e008871e84ef0044930424b8022460a10ac01111dd08460089214841b00443ab4207802246fa0dfc011116905e600887808157004410a40a9871e257202cce731cc211a46f64051802219ec25c40158f261ab449a87750da249ec3a74013a6de1852008c011002a0144009827b002231a43ef8051049638bca29845f04222894638405785064bba00ac1bf18a50046008801300a20a0401c838f049600542cb87eb0f6e015c2bc8175286636c202bc24b0026014414094530aca02a421d85510e5200441c787730efa015c266805902ea539202cc24b0b2e1fac3db80392866368ca748cd0802b1594054843b0aa21ca4008801300a20a0401c824b1b3634f42d782430fd222f434d86e90029015e3348056802301440bc8119015600540088059194505e6054843b29be004c02882810496081c106856502f216c471785510aa61d2c0db81e3111e301c0bd883d0f8905e60288013199a05ec388405198b6004c1d3817b0ad20052009c27719ea014413b8c8d18b605e412580130dc61c040088d110f761334a3e401384ee05e400a8013198215a40ba87b484ef01440bc80a9087610fc13b80131a6110fe02880a9087610fc08c8d30887f10fc028c051037f31a40558c57037e316c1258c65092e1fac15d88c4892f011c423938a837f13342618c8529be31d2028c179002a01441258567092e02ac60081bf0f6a0a1427786e325dd1ed667a824b015210ec2b3856509de154437187010e521ed468840ab815202ac21d4497802a125c0bc824b02ea064c60081bf0ad20a14a0783a88ad3092c67a85a328ba3404a6f94f11a221cac67540598b62092c24b82852332037c2d8824b0ad2014414283a90fca1e7c02c44a38fca1e7ca2d429b80724bba0bcc4a31aa6046400a81790535128e6778c630ace331c13b84ef02ea354c25187111ac9304e01c93a88e23092c00a917d0e220ea2251d4e91ab6092c2609453050a005213bc6e30072092c00a8051050a4bba108cc8518ea13046344179840e08440cb817900a2537c2b380450b46304c6318c7504ee130c25184ee982701141038211032e01442b3849704f213bc37191f511721edc423807111aa05ec2618d5a907b03ec07e883d08ba373a603cccd19aa1174672472b8b5a301a388d197193d128e37193250841092e2518325015210ec1258c6518b6317c1a38c5702124f6c21fc01118a5092e125917d002a1c44655843f0e5606fa21fc24b087e1c442b383471ae61c042778175193e304c6b44cab802a092c8be8279092e10fc38885671a020e9c01b870109de05d40388cf518271ee4261884911a9092e1258d111afe0d1c2518d4d19ce042419280a908764f6c0088cbc8497092c6094c9f8072014c1368070982733c41a68cc90e220c94054843b0022327c0f09334849702a421d8349069633040088c8d03c2092a21fc49329be53a421f47df9a0a45f2388c7110fbe35946a7834919dd2b3601482aa8fbf1c442518d3704221df48be82470716455456644a389460cc419783a7815210ec2b281bf00220e9c64644a38e22128c19c8d4f1afe319401b801522fa319402982790e02486c0ba87df00e1128e18084a2981f09f4a2b424b8e220c9412581488947303c2518cf0981f3324388872b1a9d1c46607917d0e220e3c5664711871e1df4108824707161c44607cc0f1a220cfc6784c0f86860cec6bf4711871e45543888ceb064e33c2603c3391e69300660080450076315a600cccd006e31a2566cacd1802331c19d8cc898030d041a38d4e959b33bc660833d19e1128e2518d7f065e3532556c04523c5128e19b83491a7110fe2b28567087e53542518cd88f7719a433587bb1a0120f62b385651a8653546d947bba9e233aa3bcc339107911ee2cb85b125764e7a125c47b198102a612580a90a3e1de43b98207041a1d440f3851f0f7529de5698525159902a605485651403219c6088c190a56300a3ddc1190ef21dcc3dd486790ce14dc2908c1290cf301c2928c008eff05649d146158a4e29ec2928a768a4f149c29f8c12894737441a68d00887f10fc6738cc1066e331221fc43f1a9a0cd4688424b815215945008213955a29dc2908a7281cf16442c286288153092c109851f0ef21dcc2b480e708c6116c6cc80a90922037c63484a31a5217c416888670c55128e00a8c0f19e9092ea658cba81cf005410985691cfe361c6e084690b4632ac24880df18e20a2c1258d2f0be20b443148c4d0b66039c6e18055098e5152125c015181e33f2109c77f0ee6198430a85690aca084c2288d870c2a084c125449780a60154073424b802a168c2b4856508a201443268cfd04fe011c2ea88b91176211c3f6842109461324263824b092d303e01c82af09464b3c3f18c0f01cd126e207822d0b4a175424d88b28c2b0054028845b0c9a31a467a827d0b4a175445d87ed0c2a071a109cd990be2084c9274d8b802e519a69ec6690cd6362ca788d3c9b3332ec73f8dc108b6366273fc46708c2361a65dc5650ad2470c65d8d9908da328a65dc46708d232ea500c56514022a0c53c8529151528062b28a011cfe300a367c6d10d9e1dec92a93b8a61f0a0c140930e95a3) (q (ReplayFast.packedGroup 6 0xaee02a85bd0076168c14582ad0c52039c2d98eb5057a175417a94550afa133415d42bd807622cc45c879b108e4f4c46a8c690577134c2608e8d241a3ab2134c0071a223a947ec8e1701d23f8c1458fdb0b4600d402a806f19ba1ebc46d879b2a5645a2003c007057e0aec134902d21c6430c72d82af9a020bd462642698d1a0afc15d82af000e412415e8ee5055a430c72d82df21c609fc078808704d202cc21f885d98021fdc638443f9ed210fc42e832506820cd4845905f06ea19e418e831f021a125a134c0c328c201247b4843f04d2217606f8e3321911a3615f82bb000e0ab415e8ee5055e412486182df21c609fc72d90e3018251dc1668f69087e1a34134c32504d11a3601c888d28a61f8c26484c30f36437c86c81df18ea2cc221fcc5d1ed10b36043824b03b6017c21f426986820cd484582cd20bd001e52982692a72001c2f882bb055a35846a6925722d60304a3b8b1904160814019804903ce356c3469027218239448628f5d078a2174666468d855a17c48b5820b040a079c3468d5b8b66509a346d16b05763584156868d0cbe190410583a70c9a17c48688d65064a356c27a831f0c5a166c36e85649ab7197c320820b074e0814326861d1ab60f740bc831f0dbe0de4922861509dd35962d882430fca1e7ca2d85d50b7e40a26a6c2ad21a2294c2f8800704d235a415d8d611a9a4304862864d091e2c640248d651eb935a62d98cef0c5935962d28ccd0fca1e7ca2d90b89a9b0ab45298269000e197ca9c86410be243446a6862d19de159438d87510b8e166c25c83a726ba06cc2a94d4d85760ab452982691ac216cc6b28b191a9a0124346d0e51ece13343464d65891e001a6a6c5b3000e18742c2858114a60aec15682691ac2197ca9c86410c9a0304a3b8b19034e005c024848b2a7250ec02385b11ab60f740bc838104ca0c7c14a83250772090ca2986e10fca137c3cf92b11a99356e02385b107ce13d4392824328a61f943cf8d4d8aa2516c6a6468d869a514a0b3c22502cd126e846834d1e9509a615d82bd09363ae413480071dc616943268dcb1bd1126e15d82bd1dc61a3415d82bd1bd2434452985f1000e33bc15d82bd1dce001c3268a53091645a476f849b1db534de0848a9e99df18743c980110e7e33ba24dc0390b4a09fc15e82bb09351a3615d82bd1dc6169413f80070c9a294c2f882bd05760ab4245862d22d216cc76f8ee71db6011c6f4849b9dba16f4a2d8c2f117222ec24d88470fda4e2c34683a8800f001c0698a530be20ab469b8d39a7860bb269bca5305c2001c06980df0be20aec1568d5b2a7235941288253052a18ac07886291802039c2d98d37218239448628f5d069a38cc85c4d3784ce34dc1ed80ab021a522419283b728a6334427184e11a7134de904935d09ea06cca2992d70aa634dc91543198632166a6b2ca531ab654e400380d30be20aec156862b01e218a46b085810b6635941048fc506fe48226b2c087055a125c05580c307b6012427a83631545358613f827d1cb1356e15e82bb1dc6001c06980df14a617c415e82bb055a18a42d98ee71bd203cc1138edd1c660c941a683431d224cd47644d53a4d6081a6a7d15d0f7534c63a2869a800f0ab46988a532a7217c415d862b0c52338481880e7018251dc58c935d0b3a001c2d98295052209448ac803329120b7c19283b9076e090c3f187e50f361e7c6a790c11ca242e4a2d82f51c65353ea298d43092213bc23b84d31a9a10a42de881d21c9353686384c72195350e3368d3d8912124269cd22b0f6a34de2668c529a630af415d8edb05760af4771827f14a617c415686290b663b9c6f48edd0b7a2dd43cd94911a5f11dc2484a5385763af415782ad208e09fc529864d0c824a2c4579043017e012471a8f37208a34a602385a528b622e445d87b7108e1fb4a1988d5024e0ea2529c2ad102255949e1928c90234934248405b9f5e3f847ee8fbd1fbe3f9c263805b1022294a68fc2b105863eda617c5a3185d344685582b105823a8a682cfd905623ec2680c28b0b46372a67ec0530b7e517a67ac3451fcd33c616780be99df08442cd4ceb8b6618b2673d28301553396084803099b301a41034cd5a5261452668c10d02e533362d7804329a52a7e25c831e88b317dc22c45118a22174a28dd2930a3506be0d781ab0061159e2b39366822f05a408b4483954e2a942418a9e9993081495c4cc782ca02aa662d4c12291330609c814122c132f61148cbb81a602aa655c4f51e923c72651c3ad22150a9e15381af25b20baa64fc27d04fe3a22646d0cd158932168b082ee98eb134c9e990c898e3017c02e80aa98d316849fb4c65822a1a0ca444c63850a514a62fc3db015531768739585099a514a62dc5ad24ed315e014814a8af315e40ea80aa80b7116c02d4c5398a6315c7c784c71ee1315e25d84bd1ef1314e62e8f94982b1c3c1fb9342980f0d348154c0181e210fa577c0ab2506223a512c1b307d20f9c8b493f3256124a62d5823e802300446b048ef80223c0245ac01128d1223e0088d1e90eb0044ab9483d802256023efc0112af51eee00895888f6b0044abf437f80220dfa3c0c01127011df6008949c8ee70044a8b475780225412396c01126451c7e0088f8a8e2300449f246e580221b92368c01115dd0b3e00882ce8cf7004433d469b8022) (ReplayFast.packedGroup 6 0x29344e98a2c9d471a6c35c85810dc1079611381e49d4303c407780aa9d3f1efc2584e9d8b4a1f1274bcd0502f13a561d786af0e093a4e17482eb00ba373a746c0b3055d39fe36a83af126939ce3c886149c2343440bc82ed1a0a171c1324de98c8243443ca926b02f137961d692589ba3294c1e34dcf842209926e1c179042234141324dc186f602aa626cc4d227536ce5e98bb90a462f526d8c4c918a5368e62984cd2265366e97986db0b3527565ed8bd317a22ee45ea8a0b0a4627526ccc9a9133626b427c896a9b2b08844b54d87a55617626bfd293284135ce26184cd1e11359621d92049a9b3a4c74f84c11d2d289e5138f889a733a4c74e845d1d29347e68f84c90996426a68fd095099a42d2688c4c71ea9341636e86d90b3533761558591064531d63c890d10df21d5c95545f78bee05e262ec53525951bfe37c86ff02f1313626684cb220530be04582e8981b17c42cd4c01805205ca5b1c77d0786294e37d870302f1236e8ae8cbc90bb08141078cc1032d203686891ab05691ebe53683f317591a3611281e289f700ec2d1939a88ff18b438a859a889349ac382443f83160644055442d856a1dd449a43a78b8e11fa1c2d0d10f2648fc33042ff898e4392179c4e1058725642a942b58d5a0ac63c8874e855f0994941915f015509a63ba876d0e09001e1578269055a0ad432088af0562495c05f8033237a1934003865905e61a32157c2b1000e0abc15682b521a2001c32082b1267a495c8b5820504d250ec8de95390be21964148865f018251dc10583a7115e02fc02481e705fe356c28f82c285ff47ac2b28dbd0db61f7c55f8ab915762b0455e8495086a4002161c2b50562495c8de864112fe2b0c56482230ada0fec44f8aa310460d941b18309071e0c041ee8aab02f24ce437d8abf058313a41e342b185620b0c16f82c0859b077c0ec80aa8587001c68f84fa858309a415682b50c8222bc24780bf00920b34060803309163f3c3268007249e45a416082c31fe6389480c828b1ffa16f4a2d94d1185e22cc6348a1b19f21e6c80e84c303be4f4c80784d316610b0670b8fe305161a32158c269056a1904457864d000e0ab416080bf006601241588e171fb23f8c78e85a305163f6ca2d88b311721e6c3db884727a60adca198c6909a63f240ba84491fcd0ac615a8269055a190445782c1017e0124019864d000e0ac417f82df1a0a38447da8fb31e2e168c145945b116622e43cd87b7108e4f4c15b943318d2134c7d6817508923ee217fc269056a122ca1d865f055a0b040608641115e02fc024801728ee001c9279539034e0e9c17f81df01560e141bf42ffa52212dc9208bd517722f1c17f8bd2870b138c2e3838502e613b4370437f8aca469c2a842ff886a148c80142c1891e0ad615a800705820abe70b8fd91f3e0abc7f142c1856a0b0400382f385863fcc7128fab055e4062160c2b5055a0b041488ce08583034cab28d38856b0b0406f800706fe0bcc70b8fe51fb20ad47d7842d091a45a47ee8201109220347f1828b05fd10b600386551fc50bce1bf82c101be001c1618e2505e60b0c7f9803b1f9e4064145939b1ff90bce003837f0586389413482b11f6e0b0406980df055a10b411380b310ba0bcc166442d800e0dfc1618e2504d20ac47db80870582034c06f82ad0186012416680f105e70bcc7f98fcf203200ec7fe857d00aa5344269945518d2130c80e8b31201d0dfe16080d304d2001c1569565279218ac31488af05d616742d9953906fe3f647f18fe7000e385c145803b04d2434415680f10bb63f6c06194d1009231a478e437f84d20b0406982ad27920baca9c95650c5216cc2c0862b115e039c00390d101e2176c061946126ce10b402487af07b60dfc0558fc5063e4ebc21f47af9e320d8c5b3443f8f9a10fa2edc0d30166069c9ae8497100631c4317915d19a110b613482c1091a03c406982ad27920bacab286290b6618ac45780e7000e030ca309367009210b4a1d9539012a1ebc27492050bb6154c9208bc711262f4c21a90028f5f17fc3e6843f03660f6c78c836314aa2d945ae8b630a7a19bc21a93e8887f1c6c90480ab06fe05cc18f84e709c613843da817924821e0c5ec8bd514160b945c7442d85e6298c5df8ab907f208745ad93af05e6298c5df8ab9140e0fe43c78251052a2d6c5c583b905ca2f0a17ac4d309dd0bc65ed83ff14cd0b0613482ad0582012458c881085830b047e782ad04d2001c21f82f505e2204458c80330d1a0b0c71290191ffa16f402a945b11661e6c697842c8d1b3f3c70b8fe51fb23f8c7ed85bd00aa516c61788b308ba1e6c7ee954f085910fe16082cd1f9e0ab413480c1000e204416f8b19006610fc1618e251fe640641458ffd0afa01542699455099213342619015203a403c0ef8b30887f385c7f28fe3119e3f6a166c0071e560b0c78e42c1855a09a4a3b80c121a218ac9e480e719c222bc12a8251017e012440882df2a724ab40d3871b26ba0c7c14a93af0772449c6a1875103ce085c160878305ea2e5c5f682e514250b0679c899b12d60b944d442bf810e0b3499842bd9b2a0f2215dc30f006109a613482c1000e303468890d11d6237941608ea705820aec1578ea08577168c14582c10be20ab41708ea90576193432f8d6928b63ad445c82bd108e19ec46a84c11d59))) (q (ReplayFast.packedGroup 6 0x53c694891b2a7cf28346c1c111021a02aa4ffc49908ad20761ce89e287230e741c889fe84f7001c13d43e787ce156213dc27b08f917de3c887048be7360c40e93e6893317cc2fb402b893200aaa74c501096550bea178ce8a9cb2aa491f8a38a1cb43949bf48178306088440b54e3aa3e33a213bc7571aba09da3fcc7f913ba55bc56354dfa1a2081aa6ac6ab040d17d62fc85f50dfd534e36a8874a9a3454476554cb8c461122a5fc425158552a650a8ac8903b360c40e84c9227152863c88448a93b1e443a85493aa06520a015c02b02f151f60f8928ca8d3186c682945ea8cf366c277545f80d21ed2a2ac54f03d5513628284b6a55b0a84956543d8daa46b2a09d413152550c6277917b2a6e4dfaa13cac520c62fcaa10d1692519504e583839713c54c962fc93250555504617b89a8a81f16f47f546858ef61ddc3428642a8172af45c7839714154ff637b86fd10ea33a2576d14309212b9611b811527de0a8c0184ab782ba4a32521ca4315da2b9491f8ab6a7ef3c3417653f5aaca4a340348624a7d31f4435e53e7a212132c8804edd8b661d1476e53bb972613ba2c0c58129c54ab612f859aa2c728ec91f8ab094d31644534505d97862f042e88ab8a0071dec1c64f45a0060d1c1978f44a007417419a8f669fd709fc9774eab86ea12e49e142318462458c9fe4ea79d563fac7f784631d4d3fae22d845f1d5d3aae7558feb08d2400a14dc2850535110e3c28442803f434400f4f49a1a24ab2368c2250da12c8e7a48b2298d3011463445278a7a149a3fed0d10ff9222e787888aa5534eec9545299a1a24a628f8c58323e11de6266877895af434456b42f9800e0be217ec00705f90c1633c8304854f03541534ca382ca328a91bc78d246d4e2e023938a902b058c40a43df8d020f7a9f2c61d0c2e4e16868859a88870e6c22153378f164e123f9c0070fe51ce61f88738a4730fdc99b4dcb84f2372a8d6d23923594f560038b1aa793001c18c53c38c3e434492a91d30b914f065b98b5916e2074c52b53bf97862f143478bb8a68315045484a83a5724d0454153b9861a0d724d6c3a3135943968bd825f27e52b7e1a383491eb50c668728a92835706ac18c440995b22b7c2048a3ea3434684503534f83364d3a9d4c34906663f029cfcd611c2e0a2c7f1539b97e22efc2a08bd4a71f0e2491c915ea7134e2456150ff96b62ae41cf8bc29b6312fc6d890fea71328441d18beea7032f6c1fe8a66a6f72ae455e8ac32aea368a932d23924c90e861d08bd89a13423c684901ea14b11748524319a1a20c641f45371a06202aa9b7c71124a94d960d58ea0a6b7434406753559c8211ac7265203a4064c2a9a4d16905a52e6e5cd8a16a68729ac5b283ef17554d062a1854718694cfe0d59222a663118c02c532f8eaa0f9e466855286330a9418c83e697332e645ab532587ba0d8a963d2c72aa54b6696c8e56a64745a416a52c18cf63352929c537178939de1108a069be74b0451d4ded9cee37b422e8df29cef11ac22f8e76a2672e8453183f71789368e8998da324a6314a95cd36b25714a2e29a928aa5e318bc03052d9a1ba3f841ca90c6a57710ec3ef52b99aee4a2e29b853914f54a16145927784fa404a345c7890d16498a930c53b0a6a2f6a85dd0bb165147ae30e879323d646ac9794f8b8f2608d47c54d9b9b3605e292bcaf516472c8c595523f87ee074a90dc7930ea5114e1cf8b288123024422952158cee0d8a8fac0ad016600c28f1cb4516813ab60d48eaca37f4344955518f8a0615420f8c00703e1460e0b78eb8961b0fdc58a4181961a06028bec13b028600c2756c5d3034e3ab28a6cc9b229a3f8c1408e58a29b0a0c1468e169937326c844513b899a131485e4139828204e4018510ba9262ca2873c6df09dd439659483a313c543662838550a19b18f431f86af0bb1378e9d084b51bc5371e5928b2913c62cac6e38b1ea19704845254b45a7122d12864ce5120fe05ec7ae50b59fc2395c14290dca1573d2452a509b87e62952821c0ad0166410a53bca77159d285629d8a1487bf0f7c0888322a0931c949975043a2be00c40558111071901d601894a300e940c60d894f4a05700a4a51502986c649b41914b9b95920e5c5cd50279c9242c41428fd0a03b06fc0a3500f86123792296d0011822300c2968a78a0032a041094fdf884a3f7c5674ff395b2150c5204425884a28f429a8a3e884b14e42124fdf95c614c45204fbd8d361aca50ac54714811fe63fc8fbd073e28527decb69074627c27dcd0d125561d3a4f0c03913c131362648c4c951b1a3c55e49eb8a422a323f7c2790b7e1fbc4f54fb7a2be45741e34cfd84f233f27dac5810b1a1aca7d9c3a314dd3e3e7c78a6107ea29c27d8c5f902f13e7e2fc855a99033e7c6404fad87ba294a395c72b21cd3e7e232914c8e57430c7b4872b20bd3e560b88c5f22f53e3e1ff83f317613e2e12c8f369f130ffc5b54f718d3612e41b14f4987f20fec5384f3987ba1dca79bc6170c3a46ac74b4f35819e2ffa795cd0524b13c660ab93f51881120e2418aa89e2f4d548b54f09811e0aaa780c78b0de53b9668f8f549dbf062c0614edd90ea18a275ecea10fef01243fb4eb9815a4a126f1c7251bc53ab643a87269d5316cc00886ba980317242cd40c3859e030a526c021180128b633d920493a7) (q (ReplayFast.packedGroup 6 0x4f36748845f1ec14ea68d28caaa0f34ea480b832f20f14dce3ba877b1b354dc66c1831e998b33149f753138bde121c9b85215a292485425b52d1a852399a95ec45f08d644a2229c45315254846184900f0eea0f92900c0c1028645fe0ed8cf08c2745fc30951dfa3be39a42368deaa37b0a041469012a03f2da45808af12642277a636cc6d24a23e342608f74959b17e41ee8acd0ee523ce949851c872f0e5c27688f29a9b516c2ea85bf1c5923ce1cb88f31a9a407a60dcadd18362da280fd1bd11e60e5c77ad0d119fb33f49124d73800e2a5a6a6c13d026e407a565cacf2ae22b2a64bcd4d1ae6325c77a5061826e04f40eb9161087d3aee26f817891e70a4c4794e29a79a298a479c39711e638a43108ebb21a2187430b8eb720c14506010815c9e4b53047929169209306cca81830f20913aee1498eba9f7f014c2df92009d7723cc7df8e290c42347a714d51111e5340651d809f12fd23ce8de8293072e123c868826b228234042ff86190c3e3adc791897f15922b0c51d8a150f12377c04f88f324222ac2680d14104d60a4c1cb8e29091e19349d6929b1e4625fc5648a3b142a027c2ac8eef1d763c2c6808deea37b0a4c1358d1ea2830a4c7148fbf1572122c2ac892122d246f2830c00713610ffe1ff8b249e7b264c04f8a4e9c8726d404e8a7887ff2fc41ff8a6a9c530e5c714848f1c864a92375d46522810cb63c686ea86570cac1a2832d1e790cae7b5832b20c1484614e91bc9d9b3b346e550a3a7de1c948a450a1889e154a812c045007637f2810d1ab0e9d3b3609f8cfc9d6f341494d4e438322062c1674e29872e33248b54e05945a4ac26e5c13f244933f605c80b118d3457490840bb803602ea60ec867180526b64d6897e928325047024a9d87362e3a41ec4df10792a668db9090872f0e5c54c8a9d0c3243443ca861f089230743108ea8983b43448668c910d5d2a7649f839695330a4c0038397091e36c4107893128263efc549463f890e02aa31ed0d10c7a18fc6c34a95aa06154227dc16f22210e5e868839709f60a4c4768a950c32187c68292d0952b0e5c14988ed275a4b424c1c46b1cc91fce62284ee89f70a4c9e483978c9a3efc8518983055a1fcc27d8e41072e3b2a27dc5a309f638a495e8e4289f7168c27d80e91b963ada27dc03b0b4613ec67e90208fe7392c8128ed5214203a43f949839306428c2458fbf0526123c003897915322a744eb8a950f1a46f42f891691242356c9b98ed51bce3b2c75b8ecd1db24c4c60e8c6927454dce0748e4108be3912851d1bd0526260c7df82d11a3f001c5494d09930e25bc4c5923f12f9260e684898326e646f24c1cd0909163efc00391bd1f9e123c326808722d2424469490a31306347c84b8fcb211e4276a57945a9a5307849524d1f88ba429c84e8f511a523f32684cfbf05262ae21cbc0e9072e3422688cd1f1e9a34447ad4fb19f62156aad2d3551bcd0a660748298a2ff45fc20f4ab3959e2b4c51e923f15653b5ead28ed39da611a423590b29da73b5c2338ed2a6e7453c2459168a3e7292c04f898ea1534d8ca6091f2a14b137c9b94c5f99a2317a79dc33306963cea848d0a92122119c85255ad8eea1722854d0992166116c85450a3a14642dc84c8e4d1faa34a47ac55ab95462ac41f88ac880c3082c0305201a4021752a57d4af117556a605c80b124c9424684a84612121569e16780bcab4b426484a846d1d9516562ca8390ab472af450583a317b1568633d84b0935b26b44b5544394de0e8c53953c58c824fa2910c35f28860d92885c13b0419407e32092a8872f3904138901e87230e441cb93c495a348841204a7395a2285a4d8d10b152525d64d880a5014225d24d8ca73013a26c2acfc1e101815676a2b907eab37341412f929a8837434420d424b846e0124043915d0495114e2298af485df192c06e82ee8aab11dc2aa55998b4616a485b5597807601146fd55919b060c8aac7c3db03691a8e0df85e48d3b1a8c2bb869c872f0e4c4ee4391872227c41cb8b52ab1304441f4449b89363f22a26cd830641207657a881d15254d163b9934506454d2e055843b28992f9e8b889050ba229ba4f5cbe70a6e27aa5d7d34b178929be5378baf07ee2fda9c0d38116bd560619a9056aaff1b54786956e8bc744042f19012aafb299c5ed83f71749518e92f8750a17b2eac1f88bf091a74904a1490bf1eba12fc85e426f91a6518a080c5a504de16fc0804c019e1a0bbc1508d05180144168828feeaaf706c40485579972a2f945ee887d175555ce25a8c52a20b441419b9064aadf53e410349cd8252049c4e65565aaca2d6aab6c349065e41aa8cfcd83233d32aeac18caaaacb2f141fe8a62aab73ab40f142f185e22c7aaaacf451fc5554e3c787871869553e3a2873f1d2d53f610494fcaa9706c428e554583e254eaa95d2231b060d8aa93cc5312a554961a388c4aa2f1dec1755509aa1213baa8ac1f105d554160f89544a4eb011493a54fb9b0600c2a72c48f0c551ebe3d78b26a9a33b743155189891e517c3154db1a2d633826d1c1bf02952bbe11a837b15dd314e6d18c53099636c28a8c73f04224622767c27f1d4d34e655094e5154d24868a8892129a2116c7674393873a0e4a513cd39144e11942358f6ea9f3097c64854f5800e09fca2b52bb89321142288c5112575) (ReplayFast.packedGroup 6 0xe3c28f8ee721b215644ad85070f2e13bc1e181b702f20c9435f84e322963f0c1b1821706022fa45c7836d104e228c689c56d17a92fa61378c9728e603a46d6800927bd2f4e25a904b06c52d8e55e917115864a2c96c4a43a62e15620a7c0750be20b4411b849114862bb46899483090e1c645298b5907920f040c68193032a1df40258fc30a1e4c4c12e814e96b308dc1488a5304a609441e18b630326012c8184a43892201d411b8a43028a4cf2521c4910c4601d42f882d115da4cf468984912906121c38c8a4314a62d640c68193032a13a41b18fc3096a549a5acc23709de0f1c9bf84a92559290e5299483046e0edc14884ef1b361dbc507c25304aa2b5c0b58d7f2b9e1af2449c13b02861af22e5c7f5079106ae11b82df04a60a7ca7d40759022329c0d582d3102202dc05a8075112603bc078824714d251241c7928d1e921dec318877706c638c48cf8be9265a017c2ac8cc52b6a13945eb955317a22e3c5e985cb17b5224e1698811016e02d40c980ef01e240723ecc0b1017200c2225d10b021906ae311807527ea20420a2c73f0e8a1aa49b0410da8ca064c2f2407585a601d405b881080eb01d408682910cb206ac1e487010ab24cd40a241ab83261564a718145957a411c5229522821b0ab416980750356538c0868b992982155c8238049028a112c08383e2821b0b4c03a8a6910221f64a448111021a3a823ecc07529c64cd440885ff19564a343bb83e516b215645af8b6526d6548a0d5c1950326538c2748559208e1564534881101de35946298a8315a901d615680750356224c14883c90e02196499a8a0f20f21f645218952941f560c551489383560b4c9268491015e02d4449928c8357186c31182ad03560a4432c8193031a434427683c11a0a0e3483c88e50fb22af20d5c2d3032606540c6807509da13a4167862321a2493424880b5251a034c65e87770b8a3c346f988152446464c38a81b1035610ec3a5934314124004441889b110a283ca5192411e070cbc1a38f429be7188c868928d1e1a18c406980b5249a17fc1e0825d06ea490c911871503624d0c504843b0e9640043c788831136228444288cb2946283c32d9241299241726d6cc6d28e636b413748db94ae548a03ac2d3102202d4057862321a24934653928d1e061ddc78680751127188c8688f0d1126094c12893dd0e29224e31190d11e1a0f241df870104ba1c5203ac0b5015e434404a82ad11b6064c0cc84ed1126205491180750226154c56a852da00214b256ad0d52015224e86883c104ba01d42a98df315aa42d4296c52d11252b562a98ab915aa2b8c7ef92f69be7400485a8df28b9b17340e355d5a8d2517c37d83c68afb3fe42be9012aba71b3455f551b93e21dfc5b054a396be4f065d283ef14cd458ea2b9105a1d64b3c7324a43877e0dd4653459992a617cc2cc8a432a3a458c561459984fe0a2c2cc474d9cc657243a69105291a2b4a28dd20d29b2163428d531f920a45c4a8e82f7263d1c5638a941700ea154a963c1931851411e9c08b9925ae314a822c20b040a078a814d16105d53ebe04694a29c6b0d24a2b910897332e64963951a9bab3ebc8238e35072a41125cccb992a35236646c8ec51286117c313833720b1036e6ea902881af035c06d4b5996b24f02921c31724853b6ea2b8edb128541ae835847d128555b66c187729db7515cab64ea59d4a515c76d49178ede245aa64d343068e0cbc29a8f42a1ab43547b284c3217d200640094c8a05712c4902902b0f7d4d8610891e69f8717a431f4ee78ab2526c0c9868c8c4f189c7734f9d928e16b49b04e139f863e7413c8e12a62f07740eb80aaa1b31bec248864b2286294c3da90d88fb31f6498b55d1868e0d247bc4c578032315a98bcf2f18da51cc13785bf00a6572498b55778e8619fcabb52d1a5a2388aae7c355009551a631194689827304c79755cd94d2139c90649439fb2415c19b90c48d031a049b14521928614d42908bbcab97457c1c6525b980a571a0a7c71924b6053c28a915f03624444a5155c9a2ca16bc2d29108a60b4c1428b55c79fce11f48625135aafa2a0c8054a81950214b2808cdef27a63be27f6c52910f9398e73190111fd944be75389c5118a09142d28910a1e74784731828516ed178eae185e2a09719ec906500ba16a3f84a2b90be95a744d48054593a0ca412c87d859321e5291652285450a862b4a522ca450a8228f27f6cfed1fe9402e87e84bd22110bfe17f90c09cc7405c8058fee96ef44e488084c1225d247648e90e08ff71fec73184bd1cd514965be852516ed56ce5bb852316d9492e9258bda94b32de452c853d16d92e0e290853717052dbead98b6f0a422dc2ae2c76f26e54b5ea60914925ad295eae285350a72295aae2ca5b0a862dc296bc3e507c619fc96b5523aa463d924a1c943177d570e8808f0b08be4492296c52d0a52150c54552538a6a494aae0c1a90a2d56fe9dd83c6ab7b2a442958a8aab77016c7ec55b98ba24cda6bbc1bf015635fc0da4a83950635daa70c01729c156de38d88b4ab6b0d546628c52ab6714d42948b80a0f341e48a455b18a8255d45745079a98246ca803d079200d4d36a60934cab5f0cbc1a4906d20f60e5471e506b865e0d2423e906aa023131c25d901096b32dcc52b83f716b155c68a488c3236552be794834b2035)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d8c10687752b512b7e481849b89360d0c56f8cf51e392b7e19f833d1e59126e24d8adf1fae0d2c78d49c180ea240c0a091ed1f7646cc0a6c9c1029932ce0f582d114fb02e477c4903852a55aa18bc22313310a9e5228a82828301d40a08365120655ac7dd84912ae2254c92682d112ba15f44bf414d85fe12420a0c5ff00ea240c0a0814d14d20a9c4ae8b2f1f7634e20a6c1410292188c65990d10c3634140a0890300ea3cac75b8ff5021255c412f8317029a00643118e990dd605d403a85ff21a2257416982e105be1ed421f81b519aa10cc6ef956b2ab2254c34a8e63206229f476c4ddfa1fe2b0c6ef84250ada22744308d0108e5402e7dd956a996705044818075054e25749af8aa2828301d41af8903055a05041848cb30ab2402a50ad17115722b2450a9086a01725748b88ab91592285480590e119831a3caac4cb3a1a232ca0a0c07506be04240a08797054e4d120a0c075120605041b692210b1a53841328bca828301d41af8cc109d210fc1ef8141289229a43cb86e11a2e05e20a0c07506be062c0a081912b4e13a425a81751206042403a835f064a0ab486882d306da257414f9221006219f40269079208e254a83ccd170f693fd630d86232b36479a7e4d59d1f913ad619f833b202e3fd42348eb49ed7088c91e434386820cec1a18f6aa0b3121441e50479cc6271411e87eb0f6e01c43fdc7fb23c140c67278e410982391a4bec2d3053e25f280ed56524b5240e03a829486570cac48142a7854e0a7495282d2a0370a9c1914fdd8f16196a659c6230c36341465991e70c92097c9954c199b060c6a299c53318310cde82c90d3066e3f72808cf651fc20d3487050018b1a4b027efc37910e93d269b1941a9e8755e45ea4ef9915e0bac62580bc9ddf3c3418592a895cb2b9412d93f29d9f54745fa4ec586aa4b1a28dd4d90352146a537c25314dd3abe12986bc9d4b52242c6948e9d3357248b28ff50b423fc271ace35295d37ce7ae834d218936b6aab82d299b306c44794a81853e2a02304c349065e182264fcc9129bd01b601c806c983330642988c3e992f4ca418e4059992e0164998845b1bd5325e13e8ea697d349a48224bcba67a12423d4c65906ea1ea25accc9f20360a2c71341d394722a9c55481d3154127a62b189e894b34dfca78950892f725ec5534a5794ae2962540d16105cd29be17086bc92f72a944bd8aa9249214dc0af497d84a600c239cc97b12fa26044c58739130d283e5078a43851609fc7104a0fa4ee4b42172c22105c9205e803888b01d2205a445ce6504ea388240bceaf1e1653d477746ef8f1a1bba38ac28b04fe3862313ce0701d23a622bed47301d2325a289c62721891366168804b03550db644592ea85ff4934a419142829f00ec0228df680eb01d4168814f189e244c65e8075053a053c9ec857d05a2313c06f85f1055a17fc24691690a261564534862519d244d417f86e309ce1c0c5b1865905c213645298bd312b2477217fc3c909de0c94269836d15662f048998bc30ba20bfc85a451380ea0b440a7848d053e4f642be8913046e188c28987010df6205c1df93352afe55bc02582e113421c5240bc5130df61c0427387910dc6188c0a7807505a212348b493d90afa313c11b82ad064a01a466c95d517a616dc940852d102e43cc5dc88939d9e178a40bcab92b863a9c4e292ee8a27053c03a82d1091a45a49ec87cd0afa313c06f8237055a17fc1c783c7079213bca34832509a64a042898bc313a22ae45df8bc12b7215ca2bec817077a0ee42be80750522053c2f88a6919d2136615693d9053a15640a48b99226a136465588da902f15f403a82d1029e17c4674848d22d20a441338913189e037c15693d9197a0a741288559078644d419284ef09a60db489993bf2b8d0db6753912f0fc61e6c1b685430a6a4d021b6d5c3220a0db422f8def259e3be2388c23704aa0b846a9457d80ea0a440a782e10af91b5ea2f874926e515f6168848d22d2188c1488913189e17c411b8cbd04a209546a983c3064a188c0698ad71a620a441298c4f122632f49ec826701be0ab4277816b09a61c4436b86bd0e92283c019852d0a2615f423e8599a20a44022bec57d1c41144e2968ea7225e570c3f191050f3609d454095c306da117c808436d80b24f4c886414f9a2e01d45769483029e17c4674944901264fb4168829d2ac20db45bf8d5d0bfe224c521851314a6143440b45138792144c9d8859894873b9c86c83c89127124424383631486144cae68817aa92254c731881710c743cc13f8ad2902f56c44bf874da3c203a4431451383261e5c27783c726fe042c41e436d80ea2bb4049956104a2094c133829d0922121c23b814f27da1674a4185f119d229a416882ad0bfe0e3c1b6881716b20c74289850d0efa0f0c37184e70e9a2d7c5dc900724963a9423489428e9b398c4e282410fd61f94423879f1126401cad7874d05fe1fec9be8ec491272d946298119207e546a40bc2ad071e0edc1dc8893102e44d2449c89303d5205e2778797064a099c156822b2ada0d8c08c81bf0d7a00cc41e8e63047a1f8c40b94290f3644cc85c8e512922430240bc267102e2474451d2b92735205e2198a6f179a29cc4e892b90ad62f2c40b889d02a2055443080ab08e6143c07491991cc50db6ab082470922121c9f6859d19d2) (ReplayFast.packedGroup 6 0xb4430f864d04ce0ab42ff90d10cba05e4148829b14ae32ac6328a9f269a0f7c629946503ce085c23a8a7d94d230b4601852f186929a6618886688eb4b6471a8bb917aa15d42b688b9113a211c430847528ae23547104a5785a229f433f4a4194822de45c2854116e129065208b6d0a6e2dca520c5350a762df214dc1790aa20dfc74a9293116a16dc6558b5f18da09bc14d947293eb154438e8a528ff714ac0b9807521a21e5436784e707720ecc371848b05a645a432e81790c2a07ac33f8cab07ba22d233fc2ad14ae2d7c96c8c53173219fc94884b08c2b05e41bf8e95116a32ac5af857d133114ae0b980750c3243443ca86cf0916139c1dc83bd0766099c1c786e3055a04640a48c5708aa14ac02481e105a2075476293cb2b820f8c29286151db6492cadd452b80ea122c30c8c5708aa187c1c790d10cba052408c8267055a0a44825852b2b8234dc29286090c2b2d545778b79259627d2304d0070c123072292ce63125614945bb906a8a5705e42a88255252505ce868904302e51466aa08d2882e709a4868861502e629a497e84e7064a1b8c156835f12ba12d44a987fb1256398c56983a90fca1e7c2ba951d0a8a14dc2958a410a322b8a534c29514d2434430a849b2ad529a6276814909ce05cc868861504d229a4248920d0a320bfa0b9d0d102e6185630f861924d624da0b9c17306ca2b7a0b9c5590aa229a40b9826909ce4834a4b417394d217bc2ac81e105a6024c8b484ed09ce17640ee82951f8604140b9835f0286339402f92a882e704142ec85510a0e052c00b81730c2a402c96d8b2ea0c337f47b382851e39416e3c7877ea08f46f474082831c41410e1348f892939407e5229171123929de495886316ee29da7dccf651fc20cd482d4d358b4a34d42eb4b83a79a3d725c0d3fd288d14962928b83170a14ac5c0492b9256398a618c5230a7630c25bbc5350a52150461f492b8ff62ddc1ca90eb125644727c4c61b0e92532a677d1db19dd289630b8a248acf159c6c54be9a6be126a299d0d117d1149e2938532828b08d40a24f37a2d242a2795c1a921f13c3e32494f89d470ebca1e4c3da1a24fda1fdc3fb18793a562f695769d1b43448f84ce584723392606c237181938ce1138e8c855f08d41574db3802e4bc26c7c227208535a63b78ea28bb708d46b442f3815a176a104c20905e534863c98f3699df1b5474a4a25846a33ba392c725144915e6024857899fb3c3c9594bb1a1a2363a4f5c7911f71005686880148a4314846d9419d833a27acade4635a0c233f2319c6330c6a1f82292c52516f1146e28d85852419298624d8d211f750aee1b1804b057529667198e56890730bc105920887f3120c5b443ed87f20fb45304943a4ae2964855405b80b6250a1fdc3ed07f62ec20a6c4ef029a45ea75bc31f2b120c7252ccf8924ad053652c84ee828304142724111828233840a693af022132167148b1a98bb001ca0c45318a62293a431c8631cc505360a0814d19c1264604f8990829b05040888491029a0a541aa8c1385fe540c9a8414d828205346704b6fa8ee030497f832295f72b340bc414d90220a440a0811106c605341d580e70c56124457d80c10456012c16f825326a21c6c8cf4afb8922091c2f8811106c60c040a683ab071e05043158afb0ab60b7c32582ff1a863ccc99d8783042e449c0038eb7113e208ca068b43800e2c1a57dd45505fd05361b2811182823384088814d15ef064c14a414d822205340a4411182820444670432198da09bc142947282230c840a0811115f92bc61378c1328e5044624d80e7195612447f6811101ba1df2190c14106423382523c9df15f62c0457b8af1148e31725a0c31f063a04448fe4b0b96822c2c27c8b428fe709443f949c196ae426c57a432182822bf4655849b228a0a420a6c14101ce18ac0a68f2b00923acc0988dbd25fe0c8427481d503b6012405f8083198e27045794aef96de56cc5bc49c1809202fc04181db138206242bc432182822bf40a68f2b00920504073862b02624bfc5978fbb03b60124a3b80bf01060784a0b8d8b07862bbc64242e3844a32ac24d831f06420ddc1bc92ff034e1eec0f382e30f693fd61d892449fdb32ac24d83b1063d3cae0a08ce1029a05047958fd799562bf2795d47701ce1fd418f4eb78ae62c920a6c1410c56039c0a68eb71fae4d741128f2b228e505c0f481a502ba0baa7ebc137027a458477c4f2b829a418475b4ef9965e34840b287ba9d6f05040a68ce1208a53f43dd822526ea039c190862b28aa489427483b11bbf32ac579c00715e5335614a8aff8fea0f0a57ec00715e905360a0814d19c22bf40038af51f760f0ca8684ee95fb039c3fa8d2095e72bcc57e8af715f62bfc7f68af08c1323643048ea69623277c58092cb15e127b658889ed25962d32481c251188905360a683c3029a0504670849b0282001c80f414d829a0f240a0904509f709440f882ec829b05041478ce0828301d4481814121a23b340a08cd512060d7c27d86830299335653484fb8282240c66a813b0286434427d82d3053e0a74018922119eb1f4412e877b24c913ee09d814321a2442c0588031092213ec2774cd586ca240e03a8902938308948688fbb09362cbc0848d21027a069c66380d70921240e4818adf138229a40a08fbb165e0424690829d05a6)) (q (ReplayFast.packedGroup 6 0x434429186e30f2a49ac35384e7219a23bc383848b08ea3ab41ae895d010a12d4288852b03ce570410b872706122e6ca058ac30a6e149a295c35d1d5a0e5c2ff851f0a5602c40ef80b918e246b44bf8ac30446149a295c5ff0096556c10b852b0a4d14464ae870719663ab41cb82470bfe147c4bf85870162077c05c8c71235a2b0c11185108b0f0d741cb82470bfe012caad821715861444295c30b2789149e2958b9a88eb1c1c1238687055a17fc3e6835d12ba12d4293847506122e6ca5f852b8d162b0a23ac55922e211d489a45278f9a15644518b6315860c2428845238b66004435945178f0a45ba289c8670a462faa18bc31716c914462b6868b113e2b846ab8aae833b149c0ce40138aae004a23aca4515a9112e32e865f00b616cc3808fbc810b46dc9a4405b80b60214310811087f3063c0248189027e569a151d1c5273d096e89f827d051603a475841738ab205cca548ab282e734248b88140822f066c1ec4085822e02141b183250a2e016c15690d102e6096c27484b5054615641fc93010a5a314c55e8311a50a222a151c117010a434402d851702e6096c274822509160a8c792855126750a8e0428517022e0d94868805b02e6096c112836309d212d41d68301071e0c9432682ad0cbe197425c877324aa562c2db851f05460c844d18bd517a2088c2b6889f10464ce45c742a39d322af4a39826f18da00e4a11425b86c60d9430c861f09de0f1cae28e31061a4f0a0b9c117010a0d8c1808365071e145c30c861f00b64344148886b275e091c27795c502e615643e6844b0622495412d88a305460b4466295b509ca05445ea856d06d7227c411836b171d0a8e86882d305460aea225c173022e02144358363055a4fbc1fcc55918a644d20b9c05b022e4ebc277808510d60d8c28b817327de0a7466241738c3e186486895c502e6187c30c90d12b8a096615984e482e753f42724013829a149c009805914f105365078ea704fe570a042c14d02e651949528085010610fc2f241738a2e053408b86190c3e016c169829d02e61564156913504b213a40c9835f12ba12d480f425985a6156486884ef0456571412c83c711da257450a42598fe213bc0b8825906aa56fc16f825f1aee4ab212cc397036b25149564173a1a20a449d7829509de1fc411583552b8a55a41698559055a434489a825505be2b5c0df8d7f0a5a06d405584e10e9a471448e414d8a2e045c30c861f00b6434409f813b09de571432f814d02e60f1c1af8397041a19741698f3902f105ce28b8117028604ec9e2414da1a2045c0a1813b05220a54225897c828305cc72b4117828213a412c85170c32187c02d90d10cbe197423a83c11a0a3a5c755818d032a064c1fc8cab029a02e4168858716be045c0f38c530416144208bd49b059a3a5408b916088eb096423a849b09b3257455144758a2e0e5c245865d0cbe09640a0805b12ba11d437584af826e083223ac2ad05a645a42578559203a11d44908eb515ba144a257c19121a218d423a91fb0dce07a212cc5170916197432f814109d20a541d88193032a09642579465153e0fe2257c29105a613641fcc55919562d7c46d8c531732540cad04259832a064c1d88619207a11540a6829104b2079c10581a703521c7c45a8c5319562d7a12cc0b905a2187c868949b0aa231c412a902924aa12bc66c414d83263b9c0f541418282016c1e485170282016c868865f0cba13bc14883c304b20dec9b741418a2e016c14a87f90c32187c868865f0cba122c4ae84ef2b8a05e41fc814d0282126c5208ee51549053600c801b08aa053454f8fbb15450fe62a8837f0e3a1ce4a908a6107f105060a593cb0281145e02d811088eb25ec5b4417381d23b8202dc05b02e60a6e310807480b714ac02d829b08ea186430f90d10f2a13b493584e702e61b8c32e848b0cfe0ebc19282ad06c612d4629878105a250ec7b8817907be145c393830f205202e49bd89a31506222c0358a0a8f030ab40f587808cff186430f90d1077e3a5c7558cab0cfe50ec52b47fb84fe0a2c6fb467f83d60b4c8b4867e8a5705cc29583af064a11d430c861f21a21e54a4d85510a3e016c276926b09ce0e3c37182ad0cba122c40b943b17a63dc41b188f327860c042db82470d9e2f5450587fb04424b8a40bc79521a2187c30c926b06fe0ebc2ac949b0a3e0e3c37182ad03c627d410b9255278605e42db82471d2a0c941b183010d9e2f542b6889f10461fee5058a5f171d1b3e63683211a6a09ba295c4750c32187c868879509da0a6c0b983bf0a56154202dc05b0d9e05cc14d84750c32187c868879509da49ac27386e3055a197424587fb08965504a1d865927864a94800851b14ee2af23fdc355064a1b8c15682d322d218245e98781aad22d8c43191348c13434428d95c114ee29f42f1c88b0bc6205c145898080b71b3c14d84750c32187c868879509da49ac27381730dc6315c0a483bf0c320ab432e848b2096115475595c114ee18241688587157a2d7c9258d6100b518263048b5b1482224c55246cf82e60a6c23a86190c3e434427684e70ab21544a4d81e103ba0b4c32e86cf075e37a49498c9105be31c43c046cf89da0efc30f86190f2a14ae32e8e9729f24a4a23ac07502e50a6e295817300ea43443ca86cf09ce0ee41d986e30ff6025403a848b2876) (q (ReplayFast.packedGroup 6 0x184aa54339a18a415c19c8f5c8cff19040bc463b857e284230fc74f2b5a4082087c715021d1856233845d1f09178e7348e6108ca37aa2b3c0c103be33c2288d02b10010b8e128933c803f16043708edc802714442d98013003e016c38082e28a2314442b3801f00b6178c38d93528c131d0c2f1c1f114a515f662984828acf007c0884525a752314a289cb171699004e2888513003e004c354873f0e8a16cc86885250be22042292c59b04220a42289c013003e0ee40884511803e096a25cd39b24c2110c5dc44b190ce14ec2894443a4a64e6a1bfcb0713c62ca42218b2a857f088c6ca401f8026007c15f861d0c2e434432e829104aa354a19bd4770a210afe02d87bd003e1bec38084e700261e5424583bd07720ecc371865d057e4e6419b94770a222a7c90288af017e00cc0038b1f195631b4137947315f226345808b0313be2904367940f01ca18ec10f9050866f05e43de8267071e12c49069159000e315c08c8b1f09720cdc1bf91a70a490cde8ee815d191213c46ea833711b208c225cca41162112c600386150962228c523815f202112c630a81ea857f1bec151c8750c59057e5918942803f190400982910026007c3c9815f00b62894151819315fa32ac25c825527c90a8e7c583c2829b05344f2415f8026007c86883b705221904277825523d5007e32f80130962064c57f80130962064c1c783ab06b63a6402d848b0cba0a449cc8325048e13bc08c80070546120c00f831102be0afc27192010e9a36620afc2a309060c44277811909c248044f1815f131d0c465a28541169d057e10f89ed02be3c643478b12857f001c32682671cc61394982823f041e2ddc3f3924f10160afc3a682fc803f016c277865d0a3e007c1bf89ed02f2278c74a898f1a4a087c2728f1902a20c42258c65d00b6004c24587bd24ce12c49ac8aff076213a49cc86e1000e05e40c683b10ace2c7c62991a51fad159e2a8918f192e35e47f68af48a5f29a461a852f185912c600983b70756197431a805b091619741489399000e091c24184ef0962314c26f817921460d8a258c65d00b612c400fc775003d12c6003887502f20dfc74a898f09ca15f4107855b249d120e58589e687cb0304024917e86234e8c587414d966a2c2427c8b3281b7140c75d401fa14a1562009c0130e02004c276801e80b316dc2cd401f829a004c868865d003e016430b861d24d655bc1df4059803e122c00984e700b61bec3de865d0f2a1b8c9cc838f00b204640a4904b01b657040038a7713a9036e0a481e106fe2cbc00393d515ea322446c4059877e001c57a87a91525007e245865d0026139c02d831121a2185c30e926b0f2a0ebc37182070f6a05e464f858d0b6e1c642588451003e0d54192800727aa036c92782bf1d4e01644e28feb152e2b4cae140db864a43441079269240214b449585e2803f0d8c00f8acd16de081406d431180260ebc24584e70f2a1b8c02d86fb0f7a499c32e864d02f221d4316859d28064e6418882ab15f64c941f0837f064a41241f2865905da083c9008ab9000e187a1f2c2651f8a53842b380070c110c46927941d05d10b8e07386b8854727945998b3716122cd43848b2c84b7016c315401380b6004c6704173800e0c42009c013091650ec32e865f00b6362ca3b80c121a2096c274819503260f9430b861d05461cfc472954f02e50a8e30e8617145a0a8c1e08d211a0a16343da82e318a62d7a151ce99145a05d419283ad1ee20d8c151925f042219645788d7287cb1ef493384830c6a0a8c1f24483834e381495343e5945a1b946558b5f06422a8a151c3ad06c61b843b9837f2675096e86883c707920a8c12d86170c3a3484aa78d051c62172212dc2a307920f1c3de926704b616cc1ab862d181a17b443a83e506fa30ba151c3c707920d54900837b2b7d096e1e483c71c620d8c7ef830928e1004e009814d80b63382009c0130916197412d814d0781096e30e86170f26016c0a683c709d206540c980db06ae1cfc35493e5042236c406c817281b70d8c25a83250f26001c9ea93991ee24f9406d825b18a6016454b425b8e86154c74982112562022a0b9cdcf090638420a6c61d0c2e43446908d0504be172200fc79306c63dc49f285c704222bec92f80232309004e02d862b0916197c32e801f2732016c00981eb03260f2419293d5000e2a4c02cc0590299004e1c7805b02e64a4468f867f1646004a0b9c05b0bfe05cc151825b00b24f520a6c007029919fe0ce825b0026001c4ca8997270e264a009c0070025007e77383c90c6a016c93387bd0ab214cc8b5801f1aba4c5c1b18e3116fe1eec1e346358b663ef230fcea7138a09043f2879f0aea2444ae18b7728ad161e25f90928a57128c12045278aba15842b18c2283bb49dc740405ba1a2016c0ee85b30c361cfc3a285230c42149c35c8d171a61149e02d81dd0c4205145e54523a55649ac3ab45118092052a23ac4ed0d6d07760ee8b8100b5112e10f80ec83bb07742258294842f1e1439b41dd8c32016c2d981dd0d6e51b433a8de883bb016c0ee84ed0a450776225861900b616cc2ff90d1072e085c4ae85230f2a49ac35384e7219a23bc906848b010a11d40a1813b22163ab40ee95c1228e4a8439341dd83ba31c435e44758fe24a94169829d02e5085e22583970c32016c2d986870bfe) (ReplayFast.packedGroup 6 0x572162c0c329ca00aa104c0070af9030e015848f00e9023e28f81ea80a305cc8cc8e1c8057014401582c506c603c40778d8303e2001c1d58291048e08d400f8253251a47d40478ea119a24a341dc83ab003e13842be848d22d20822028c2c5005603c40778291046a094ca95402b8af21c0c37d82c501e203bc1488051016602b411a848d0b6a094c12a8031250600ac061843b262a33642a840518af20ecc028801f000e1492028c2c50af21bec38182d5016e0ab407880ef05221b8c27382e107ce1d5445192d917324e048d3805118a50ffe4f18b2907fe15ae27c8b06858b164c1dc83ab05220b74133848d000e091c2b59169058a4a322c9c2dd000e15e41d98c4f188e007c292c38f0e060f9c5238525163d15e600f8afe8ad7007c06f814d02e6242c5138e1d0b5e301c02a8ee921d2119487743f3963a29941f98ba28a2b14f4298450b8caa3a02212c25724450fb61f6874d1381106ea26838c881313846b243df961a2caa1e0c7b50aa6137c4ac4311891e2c9a17ecd1b0bad08a69ae8a94830f4d6c98b401f89da007a030c1872989007e0308229003e04fc90b841b05f9007e114801f00c21ff40cb42fd81de15e200fc193062203bc03080b709d2123417e8229091e06343be82cd034606a48e090d123ea26841e0832519460f7c31580e7003e1c1c1b143df8e3e001c5498b1b021e33e413f827d04ea3a046ff8e7c878309741e042fd852a123427482fd031a064c1d883b700c208a424783df0e2a1cec0778ea1059a1eec9f381a923822bcc0038b1b13022ea435a43df80c20ec41db8229062203bc75087bb035230646ef43118e76018217ec19300c202dc39d41b18ab243820c3c31123c5030e86885b520410186061806121a2164c2768229091e485c04a80af016a03bc8ae8187015604640cc895d03620bf43d2895d11d22b0a17eca3d159e10948ba41b193a22bac3c78ae682e737b42f14061891a123c0618075031a064c2c984e909da0ab4114817521a20b7416a80b501de3a848b481b1064a0eb41ef8b3100c2102429682fd02e62af217ec0df05f910261ef84ed0326123c0618075031a0b7475081b101de13a41148b3121a202d424682d522d20eb4030850b064a02542c982ad02ea037c0d984092afa44cc5e6853505f9102635a939f11a61022285c325091a030c16a9169055a05d406f94ad0a5a166417e827519f22ee217ec5992482564c13f82fc80c3154c2ac850b0e8e018403486a904221b844be43df83620eb4192818d0186123c03a82dd1d42123416a916901de02d48688193071e13a4276822902ea037c1b18301096a360c37383df24461454030804d0a3e156412386e5119a1e0c5ec8bd50ad6227c411940d171d06c6246848f018601d416a9169031a0b7475080ef016a43440c9838f0b2613a4276822901be0f040d8868708ea2cc44c694ad0a5a1c244ca829d26862824441889f11be1acc5b4849d16c126567dc892a8363123424780c300ea0b548b482dd031a064c27484ed055a06c43aa899527022e646299365036612ca4cac7550d6a40746028d611fcd06c627683c1091a123c061807505aa45a416e80b521a206342a9850b0a0a06c24c6d1690aa6142c03082e106fa25f20d8c1b104ba01823d2c4251fe5164e3d28294864f425485f9065064e164a3d2c0c321e208a42468267055a05d424780df0326063403a80d3263a20549838cbd244606c4abd843b0aa614b47e7859905fa33e44c642fd83e61e943f587e72b261edc405807305fa1954741498d9bb238822ccc5991fdd25ee880865522052446ae18d1d1221222e3a58f888a17142c2a9476d89562562372ce99064225ec13746b38d6619545f04361896a0d82061c4ed018626341f0c95d1a3d030e247898d242e03bc0c681930452037c274848d26ce0b3c75080c30066001caa283a70dca0c941d6918504ca0b841f0858b0b1a16043cb82ab1aca3f3c39483cb0366154c296892b0eda490412287e9107210023b6c173152d1b969b383a728c22c7c5498ea503e2043c17583e10eda1e5c37285530a0a25f419046e591162cc437292410a5a09fcac9488b9116314c073902a9327012476f498d852a0634114921705220b3c1db83b10326123c274848d01a632f4a3e916905c2023c0038b1b15fa32ac59886b71ad225f4372852d0e2a260667c8f030d69174e9478b5116050f861f085d292fb1d1c3a085d292f72784a3943e187c23ec24a1d085211a130483f440988122ad40cd8a3e9257431c86e8a591fc124766b4817891e742546618f5491b7478c95c83111665236682390268f7f1c643df408f811e360c1ed8cdc91275714272488b8eaa32ac0af8a412a462d7a435c34704e9219ea4f91cc90c756047ec481784c2166a3d4c23f232e01b220ac46708291e96a2b916322011e066ac8e248a133d14aa69554812314240484773a57a119487a474d962a0fbc525473999022c12390c5ad0f491c7638e8ef11e22119c785471d8e3a441c23491368e3b11b423591008e2b50bc073801e87db0fb44e04709998e360c37347078f76079c0d1944d075a0c8a2d7c5af1299077652181dc8dd709f48024531969214c459946e7811e563a372d3a123f20aac39085148d9f488c48946b3a02a3e4c19a90768c77488c079451d8c76087c4d440618a3a)))) (q (q (ReplayFast.packedGroup 6 0x1e34371892f14c624cc2f58e29157241743de9549003e281c7768d6d2b72227c44d85a711be219478086c30d82461c2ef8bb91a7e07ec94a848d176d1ef6371905d177e1ef44c6c01f2a911ef63718a071dda1bc22f5cda714c511fe3a58d5b0f7a499c2f5847f287126061b2835f0092567c0f0801f280d11fe2d988ef0bda11fa4bec00b00c61f120c8c01f0322062cad34919899a316a485c0df055a488c026894c91035234a2d949127a62204a1943e7921624641f38ec6923341ec48c865520fa242c32680df10220b44a9c80c126ba18aa48ccfc720f6001c836874f1c79242e7e3907b000e38f4967906c920f015498c43a582f60e92469c19113251d3e2d282852139128e2d284a3238d1cee2d2828500aa0fca336c3af2335184e2d4861287cf03a471e43a1891e016a16dc00d00250b1e1f38074842b1404a4141eda8b647fca19408d8f263382016c707005a0b1c04682db1dad050e0bc88ef263607b2046c3a1058e00b438382ad016e02c404692f92122085423b814308ce42c472488d91fa2246484f4143a12e390484785cd1f9502360a1808d016e1c1c2a787410e9a12b48d888ef26350e86163802d0e0e0e8484c8ed305b7453c33682da874300b438380b7211602340a195111faa0a54248956b23da0bfc197854f2b1a414a163c02d0e0e0ab41639099216e0e843f68e4d038e3f521d0c849130a3932163c02d0742425c38382c687431c1c1d082c7aa220b1a1d0c8d3017200b43839599028642241d08f57055a551c42487ed2a4a3f4a1d0c1e1279642c485684bb17710856248821508a9023604680b70e76023438382270eaa075c65d820f2615023638380270bee13bc04687930eaa1cf486883a128de083c159874e91d30cac472cf3b120e3d6a1d0c08d0f261c1c39e8755004e17dc277849109c20e843f980dd05991fce822874f9a860b621d0c70701ba1fda046d3d90e0e1cf43a791af0eaa1d34336808c805b050c38383a123de1e440168143074247bc38383910d4a1aac56b80d521a23c343c891b52a6617f42cd8255052517f638b92b48743050c1d087f30ff10e8686887910daa1c1435583a10e8246ac12f86d52b52454c49843a18f221b5438286a50d560e168688f0d02f10bbe50583a116bd050e0a1835d052a0e142a781430e0e10b4a1583650d521d1c3a084ef11ca23a486892991b360a8416d85fd05de470a474cdcf004647b419148cd89de233447648e589de233636f929902f10e163838143070a312c3aa87098d621aa456b43858e0e0e140a181eb016202e438392f9085a1c2447695a904ba46b2384c14306ba48cc24881eb016202e438387550d621aa4aca92f9085a43443849091119a00c416a911104c248a2466c11528dd1c260a192332a91050e38381430276233491888d3016e442c1cb87090921234e38382dc919b1c1c0f082dc9153434490148838f224544a504843872224823fec67906b23be461447f7a62e1d5238fc71f044a13ba3d0c73d2a1d1d368a1951109211c5616f82d48de31bc46b64709a1a2035c244955705a9009e3b780268e0f4f6402d46e79f9a11747ea42bbaba20aea372c5ab15a11856a0f86151ee611847b742578786095c1e44459881202aa046d24d05d6023422c46e19086108a359c2df052104160828ea08d130a546704633a1a2460c8a946098ef6505c76e9230894b004c3aa443d8e022392065c0fd006e16f43cd886d0c661f84a4884a5087a032c24045e393222cb22d7c143009516662a3853d169d165602d82dc892f0624a7e441b892e106a2c9c23529a912760f086a2886b10d4944406782b215f43c482210ae6227c43f93ab11be11043628c4303721dfc24e8a750f42019c2d0945b01fa49ca2bec06b0746463227fc5ef09fd15e62ca87f88a8739dc5df4525891e25fa23dc4c908ce11ea1ffc68f0de222b201fc03f04810fce01c8f2087cf123c00943dba8c60d8a0c3c3c71f5a0c8a0a6c78d05c9034610d809f0395030e12e8a5c809f013c006801f078e38c4aa2405181a24ada027c2dd001a007c1e380b521a20d8c2da8e31061a3bba015c173050a3872006c00d044e0f6c983400f80de47fca46400d801a0ee41f3802a801b0f6c015801f001a30240a4400d805643441ed800d0276050c79a400d801a00ac1aa83db003e123c3f880750c5601a46279209156d003601583db189e244c006822703d204ec0a18186801b00ac148824707b6001c62782dd06aa0eac192811904ce0e3c00f848d029a120c0f880c30a8627b41ff87552412154c74c800d28422562006c48f13a2007c3e680df15361404019873900a238744858173047a0fcc0ad87af001a003c02a804f0d121f8c31988a887ff0ffc6e343e7803e05221edc02b01de03c40df90d10092007c14883db0fee31c401891f50fe10f6e14880ef01e206fc868825324450b163c8873d2b6e0ac215dcdf31fb1082607383228187001c00f8a511492271c27c8a4e80570aec51882090056030c14882bb003e0f0c247862b01ce1e445a082e10df62bea15dc7f519560824061802b003e123c31583c30c125274273871b0e322bca104c2c500d20ee41d580c300560a44247848d2732039c123836321a2007c0698253251a0c3c80d832305760f6c0788ea118be138c8c49291242a0822187c029061e) (q (ReplayFast.packedGroup 6 0x77c86890c1059246543f388c1295619343b9819101de265c0568ea10876147402f80308323494458c8567209a1a0c0c890668ee702dc5764107820e163a335c1050bc9170605e927f0181163e08a845d08c2440226bc11508ba3fc2209c54f229106461a580fb0cd6163a08ac1151dfe17fc3b941778e8e156208ac11502ea43d42339125028e3e1c0228177036e433c80282c92a4a0d1c3f587c729b604bc095912b098603d40c84177a1ea119c8928115003e051c7c385a90182519480282ad02ee05d4867834728ba0646891867728a1045687a8467224a17fc0c881150e9a15620bbcc072255045687a8467224a433c0ef81b70322051c7c380450b5217fc08a912b1cea05dc26189f5224619dc26b9005059254943f187eb0f361f1c20984ef240a1c0407a90a702f604aa209ce75018e134c8878055085e10ac8ce85c1090240ec43282df11360b5415f856d164905de8928e75219e06dc2098177059a138489180fd24ea135e1a39004882713bc38090a7067a05ec5564177808a134c063910f00aa108441f879b085e10ac2e0848110ca226c15f8d12822b43d42339125219e06dc0c881471f0e01142d480951b7236ec266834b0e62135c3bc912320de045434184b713da36f406389bd145e30d410f856d0826226c0bb927501f21eaa0c8d0f508ce44940a38f8701e203bc0c889f5899a130c89591230cee27049a54191832243d23d4c0010f5106460038e75181e40120a3c049020f07840c88147020b041c082946483230784024819093db077c20482cc8acf02fc2b3808308110096010802493c31dec6b44995846e3c3211dc5a9047526062d1945a92f304fc77c424b803e092a28ed5451b61106e29b841a857f0afc28e413182620146247805092d71f3400f8f6a925708d47194911a1a23002466c83d1459220e1138eb8804b00946d9439d873a41c21cdc39b1e31210e8689020906b439462246ed846e4ab22e5c5b32a9d16064eb801f12f112765d78b5a885b0ee421642d3891e0b7402882d288f3474491f8eeb113a17fc14b87d308f20b5a21bc0130cc1106e11092dc861f20d437642f39be209f475841d384de127473141b58432086c4b541878b960f0a062c01f001a0efa042cbf50a7e29b2028c187010a007c11b81d300a2188c062953b10863c14a0b89e10aa613bc2548d7c818b0144168891303a60c3c3118085003e17c411b82e1091a275403a93eb2942031449087430e9208445d892f309dd031611b88ed036a1fe2028c00703e2074c00f830f00a200843e8815d0e363744179405183a60c3c0288c4f01a607c41768007018a0bce4ae8a92818b16040f88007030e0e9ca4787b5241247e494080c5163624445218d1e80a3034c0f882ed03a6061c04280f100a2160417941d38c5601d40e98295064a0a740c380df0ab225748b882a71255074e1689307053a061c042801f0bfe074c8b6825112ba34e40a4849a83a70a740c38085003e17fc5f482951732074c1c88c9a861f02144cb42f3932e034c17082652a721c6c73980f105a2007c27789951f29061e00f88830e0e061c179874301ce0c3c3da8e7321cd0c3e0698227046e1dec03482e1083605b46c79306830f220c0428187061d0bce06988830e0e089c04285f1046e4db4a0b953905e60bb2187cc09044e08dca9c82f3282e54ea0c3c085132e007c441870701ce034c0428c092a7202cc166843724123124187898100d2061a441d3d90c5502162d98085294d210e0698c3c810b007c03a829505a217c4a9e8ce913aa1cfc24680850e8a244c4218921119a1fe2421c5f119d254f42d982370d5a49ac441838b1085279e14883c893c301d444549d58c4201d443e49c781a62b5a467c007163d22665e0878717891f7e9ff85010b2254c425b889908750b6e7068f831f320b6c7cd8f790fbe155601d8655119e15544ad42db9f320b6c796800700b6037c4e38e0c85b70b6c79680070fbe383414a89d501be338216dcf2d000e1f7c16d8ce101be38344eacf99138f4b3c7c147df9f32001c706864d0fbe3cb24e2c48f131d14ae02385a5000e09fc295495b8b460a2c9e894908fbf1d3c7c1479d850a015401c83f3048225341ca874f043e1f8c3c5944129690f562f7850112b60f5401484b70fbe16143a4865f27d914c602a879d27a5145671b805d00be0b32062ca4b0a62145406249c18cee10224d4c62f1125122634284888bfb07843aa455b8c8a17f21c6d5cb071a02d448943fb9f4e078446941e38ab63c240f143f587f62dac3948c8907ea2d5a4d0c01f001a0f224cbc00d0529265600f8d5d1d7a0af24c9c2650b1a56421b9c37325d228e21b9c11f06e51ef620287bc932352146824901a622484a471c09505b921f614a895d1571112686886ad0f2210b4311861b08911ef6389855f120117ae35682e58f224cba109c21305ca2f0a109ca6317420fbc5ad85eb178a321486886ad177e084c15a949d0c46186c935945f00b5084e2f58bc50e32084c2f58bc50e322ef45318ba107de2d6c2738bb91cfe2eec43e8b8a85cb298c5d083ef16b617ac5e28c8521a20b94310879311c61982172cbbf0f1a298c5d083ef16b617ac5e287bd1322007c0348a0705ca1d6c5c549918f7a2efc2488a6317420fbc5ad878d267a09449d78b8b05ca281a3decbc1177e) (ReplayFast.packedGroup 6 0x227c44d8bbb10f221940b884e9091651bc503857d150e2edc24981fb024a120426785df0c251dce08286e31e461e4c2478bbf133e2f145c5822303422ee238cc48f27aa1c3602d926e88374ae45df410597861c643b9801f01a62ae432c879927aa1eac0828119029253845df85432572298c5dc8bc5083622743e9870d17424a8c14e87710c9219146779184820b298c2ac87a9020a2a0c95c885a8f57007c50347a982422ee23ccc00727b22c6a3b9d54927aa016c49f47198ee61c643c986610c424f5238cc773178655240038b1b25d6007c069930b042654ec9468ab9229a1c643bcc6ad0d4a1aac37683be8e334a3497580d32616084c8a6877901a64c2c52987190aa51de602887548ee72f0c0f889d50c9219143bb89ea8e9b06dc3a68a19139a27ca3a6c11f02422db232bc1490cad0c5600d8315271d1c8694e92d48dd71f74429842e85e7043c375845f05e51bae3758e748d3b2e44704466789d212d2332c1932795193e7ae827b9bfa3c740038f6720c209ec7b481c714663d7a13dcf5d023a193c7a5827b1e39193e327805b0caf037c6fe8f5d1e3a09f400381f30fce202c17c464fa1a2193c7ae811d1ece40947af865708fe3d9422d8f612876122c27f46579e960b6c24d86e9281e3c72327cb830bde37f47b3828b1d22001c7ae84691eca356c16d8f1d1eba11f4a2b8b8309820f547b145e381a60a741738803016a313a1f4c29d05d60b9c12987772ad24cfc1f445c38c421e822cac9750bc6292a2c7cbb917b6181c5eb43e3853a0f8c10589008b032f6454e8a0a8acf3ec417092c48a4b190468b44f38e962e02241c0790a6106d60da8f4113951136169859485fb0fbc4ce405380a600ec2d185bf05f9103e460823a87ef03ec09543cf8e821d1c10843a58b66474c4774371899a16b4a3c434da2d243da187d49323f10c1e292898884e30a2c56d426d808a1334099424d80aa170c138824c84930dc496a419194e60484abe414ba27648aa099c721128d003e02a800e823b004c08ac48f00ea041e028947c820b3e441458e0681f31a8446b88d481ef07dc44e87d3272902061d7893080ef166c8d588750ea501be4a98cc11d9d01b608487cf02962cbc79b80d712f100ce08a845d08ca3bc4018c11508ba00c40248f7500da001c019801f016a02cc4cb810f1496275c0908a96806700c401984d70b56045422e80491eea01bc00382450fce230403691090bbe4304a55864d15d901b626b811508ba01dc08a845d021e045422e80f921fa135c2c7803100923dd4733803300de16ac12285df00da1f9c46087e3109603dc08285590322154c39486b10d5202044ac86e5209a082c4ca864d1a7904163f587c70fc608b40db8107023a13ca07cc11508ba135c01880491eea399c00d803300de16ac122806d01f21f8c3cd822d081e04cca2c40f9801603ec83383571452425a07bc11508ba001c26b803100923dd4037810f12521fac3db80b50166292c00f80df00da399c0398007021e399c0bd8121212e2a5c3808291075603ae123848280db045422e84d7006200cc0248f7500de399c116806d003e02d408780071252277c07c87e280db135c08a845d00da01de16490c080db045422e84d70b1e00c400d803300923dd40378e670b5608b42ef82450fc61fac3f3880f10961f1c460806d20ce03ec03b80f9025606dc075904d01020642075c5ab048a1fac3e390670fce230407b80eb218103e6343817b212e1c0408e8b690de22de207bd0c120ce0f3c08780fb0d0e364c6c885ff01ee399c4f8817b212e1d3440c40f782ea04ac55183f7052a0ec41de861116a60e3c5b4864f0cae1b1c18740eb821e2a8459c829121fa0b84aae945902ee036a03bd06707960c1c33890fd2a065572036c0310066135c2d5811508ba006c0248f7500de09143f4882b1cce19e4506836700da425c14083a480db045422e80310066135c2d5801b00923dd403782450fc60d9c4098e67291240cc1368053049100c608a845d0b1e135c018832500da3dd4037c347218101b60f0810527b500c6003803109ae16ac08a845d1cce00e412287e711821fac3db87e31096163c0368e670072037c087806f00aa43b2036c0bd00ee0642018c4d70b56045422e8e6700720914018858f08c207847ba91091cce00e43f587c7020e06dc13e87eb0f6e1f8c01c91091b263644116811d0f8a13cc00580f701f2133c036887701d603943d5411d8f36103c0ba817b023a425c38084ef0267134c87680550f3210e42154107836e04cc09780fd01f605ec87e9067212e0d5c20988188063045422e8d931b22163c26b85df020e3dd41a68e67006211340db90c10592465439887eb0fd21f9c3e388bd118204bc47e869d295605ec33386650f16193c45588dd1e011136a82811508ba135c2c781071eea00c4733834d0d0e16ac2ff82ad114a1fac3e3844d01be265c08787a902f6425c2ac8553154a1c6415a804e889b045422e81071eea135c156858f114a1f8c05e80770fce230442585ab0323177c2ac85530e5213c4308844d0c9a34ba018c6870b56177c92880310ab2154c39484f103220ab445287e30fce212c46086110c9a159c24880bd08ee01dc22645679cce03c4077810f0876434448541918182037c4cb810f000e432c2c04031a4a2399c34385df03b2))) (q (ReplayFast.packedGroup 6 0x2c7c5d283010de64f643af858f14ce045c14b82ca86a306145ea434f803e282c4818bd526422e3a199c38f2b46240c2c0433192d648ea17cce97153d07be12a81ee858f292c10d898e854f0ea401c944a849f0d643e74237846e093c1568175052a15644ae82a7053a45c472b90dd1fc21cec8634237849e0b1c11b80b9010e31a2163c13f08e9093e23a84ed010e093ca3582aa849f007c11b80870182362c91a835d07ba089499d92451f6a0a541328cc9032e2704aab949884931a1c08c8362846314fc10e91d12376073a109c1290d2a0b6a0f7d3911879067e7c783df149505f612e9264820b3c3494640e386620ccc16d40c78be2014402d862c81171e4c009926e80ff0ba43c98565011649ba01fc007163600fc03f93d9133d01fe082807f178621f41dc8b5b0e322e2c0cf880717420c0c063849d127e2f040718a07071e05f45e2826703de109c52f8247267a0ba45db8297250e20cc434865083df041403f8bc310fa0ee45ad87191716067c4038ba10606031c5e2870f093a24fc5e08007104e2084434882f1d8208c41e9419f858e21f203fc87d018e041403f85830b22271c15082d50c32096a03fc0c7178a00fc08281ef17824f6403a899f00fe2e2c4038ba1033e2efa03fc6e302fa031c5e28933125e041417182510c261b2c5db82e9140e2d6c31b829d1742101403f8bbb049e54320f7c10502fa07bc0638bc5007e0e849d691e9177e4e9c5d0819f17160b8c12886130d963c5c22a8a0716b612748d9870b292e12c20cfc36f16b60edc0a68a0682fb00fc9ec8524818f00fc8f68bbf1742157420292e710fa2f0403a838f27b2267c11180c70ef61dc43bb86490c96191439e9231236a27ac5db86870a3e2ef45e180c9195e489c0cf8bbb1136229c3ed888502a2345427e40c7820a4b9c01f8bbf10fa0e3c03a8bc102fa2e2c0f780c71786038c3c8842d140e46d45ad8bb90a424b320f7c01900520492063c03f177e04149ec899f04464344063824704a60b7427c82d50172281c16f915d0835031e363803f177e1e3c8f68ba1080a1574868933d2ac20bb45db8dbd018e036431b8bbd033e1c4c4558d711136281c93192350a3e312a0bec10525ce00fc5df93d9133e2f043c791ed1742101417182510c261c643658bb7039255841748a07178603246de82971ada2ef444d819f0e2620b40be83d917760c04a8641c9803207ba071c105077a21f201fc34f01c60d3c5c58249091e0be401f81c91132041417182512a7618c4109882f178610145e28bb717761c3c2b186c51161084e124810504a254ec3bd8ca7052e072417c821314c6066c96a83d1071a0c045b983ab070d0726124810503920944653829d174107261a78249020a0fa45c4403f849204140e48a6306a20d3c0828b8b120600fc1d58b5a86a31eac124434f8492007c50384070492123c17c889914c62f141a7844306a22f0c12386c7267a329ca9d8bb7052e0a74318856322ee2e82221d2fd02090d3e109824914c6007c3a686568427092408283e904250be61248105069e0be416587ff00a2091c216801f06a2281a1e5c4ab1af10d465e184f9177d0be639482f914c50d3e531834f0e520be617c8b5a869f041412487ff04a22e2a124c24914c61ca417c8b5b06da084c4ea82dd24fe4a94240864e8493298c43e810504922d6c1a883bd069d0d461248b5b06a2298a124c99f0796041443e83b7036a110c5318b8b1782041443e83b7140e055c20383b911322f141c78bc30d8e096c4038ba103361c3c4f48bb7249a4cf414b824704911206531810510fa0edc26744438fea04121fec89d0fa6226c4168721039d0f2e38692db07960a5c2a143cb8e1a1e4c221438d85f229ea1a8c2f907fa0c94503811f09010d3e17c8729064a21f4082834f0fea11d41e1434f85f221f43948325266a0c946028bb902520b6a17ccbc505f24bac320887d00ea201a17cc76f174107261f48ba081c71c645c5403f820a094408f82190ee6099c86880071786038c4cf82f9194e54ec4048297053e1dec3f2838d07de066c1e888311066206c3eb8351069e0724349803e81c704141718bb70ac6094408f83ef07960c94071815102b22eec36f8b93236613921c6c30107191dce1c7887c8edf1dbc3b94651921a19423b9c3ef03362f0c5dc9191177d1dbe43e876f020a0ef4503476f87de0c9408f8105077a120238cc105076621f2309c105076221f22bec6a90d62166a1f4c0d321a20fa22a1c05b05a9133e3d48a0684630a5c118924d25122eda240c1490c9d110e5d08a63177e3bac5e2441b844a339a0f7c0291501049675792a8820b04944c6810503de453455c4105a7aa049408284810bfe016c4ea80d32616110c951841b17822ae45df85430c621744268448185aa049414e95490887034c985821283df04949ea954901a6007c98581050dc60f1c55c81ef06ea2404109939e83df041437181252a92007c1e493d501a64c2c55c87ff083615640f741258e322ae43c9876f178a110c9ea8105024a1dca221c48f133e2efc9ea864d020a1b8c8688007071e43fc7768f23253649646a4900f04be0c2c5d09255278a468c9e78a62824b049496d8ba0824b1e4c5e2870f091e2efc4cf82230f262f143b787830c9a1b8c0038bb9277e110c1ff8a75115a1a2c14587650d8a) (q (ReplayFast.packedGroup 6 0x194401d8611004a09c4272804909ba135c6eb86491b6a3acc1568d75069209d2211c4d70b5a108c422889509ba157c2ae85df0a921ccc6bd4271800606fc328803b09ae195c13844e589ba135c68185df1a1509c626e84d719b6177c67141bf804a000c27b84dd09ae157c2ae8ca11b2e363439781bf1b0a09c43f188910a9606dc6b180c10a56332a138c79b0ca212c46c041bf88c252da012c0030c32000c13884e509ee32840038ccb01de03c40df84dd1b2e135c6c6872f003e158486886a303aa4c2c8fa875518e200945a344e5803e13dc26e84d70ac21a2434984c7098213946588dc5009203c407790d1153610ec0ea930b23ea1d540038d7518e200943988b468d2700ec26b85df1b4a12c48c589468bbf16b42ef468989ba338c26e84f71972001c26b8dd7098e012407780f1003e157c2b086891b9a2a6c0ea930b08b22cfc2548b3c8d1353dc26b42718006135c08c8651006e09c427286578d261b2c370865684e3194434484d7071e123c00184dd1b2e36342658d93052a09c2344c651091e000c26e84d70d12365c6c68d51099600346c982718caa09c2344c4d70d121a4c36586e188ce3692365c4dd1b551a4e258918b12311a2601b84d7023213942d684dd084620fc3cd84b11b56195e26b85ad0846211444a94c31b491946001861989ba319c2e7803e8c23135c2d684f709ba32e465885df88ce1b84a6145cf98ee119c63f400389ae13740018d970c32173c6b3873121a2051c66585630abe15842ae80070bbe02c405c8611184e30fc61d862f186a0b3426280d709563622308c55f0aba153c5f245df8abe15745a4854f169d173e0018619028e332c26b84dd1b2e169c2af8c6719e6156439485cf0fc61f9c43688c12a0e36243ef8d850bbe001c30886551b25173e26b827d199914ae15688a519e5000e30c81470c32135c32b92470d12135c32b9247000614ac3ef8cd68a57133448c86510b9e20fa001c4d70cae16b426e8003099a14aa2e7c79b0b9d000e62a8ce319a612c422e80028a57137426b855d0a56300c0188ddc8d13137426b8ccf1b4236ac26686510c92367232bc03b008a315230cc4f70c323282328c55f0aba14046164649893a215c473461989ee186465684d709825334438884509ee32d446a8c508c3313dc32486191951192627b8c9d0abe157428082152a6e324c96b8c95079a2ed230cc4f709ba32e42ef845d093a212c45f84f709ba32e426b8c9d000e4752309c5630ac24152232c46508d6361227bc4dd09ee365c6c0858f9b2631e463344f78c26163c26b85ad09ee010426e86191b7e36ac29584cd098e338c6eb810b0a0253a4a9885510aa613843fb46198b5a13dc020846b097220fc422879b112a50046ce861929ae369230cc55f0aba14046084613808213746d48ddd18f612e48c584b08b1f163c26b45cfa80237222c7c041248e372467f8da118e616f4a0082850f362dd22c0c5630aba123c267848b17fa02844dc40db8cf6412c06d921c8aff366c28391428ae30b4c02d45658cba197c466452b928e14a68c594008a171fb444b4283850631641468d0685070a0c1408c7a89bb137402d85630aba12345e444dd89ba158c2ae848d000e2cea272c4c7099a336a168c05105a213760098007099e1a2226bcc831b5e3784687940110aa1fb400381c6899f158c2ae848f0916016c59d44b98b52521a258c5630ac252ca24ec45d29791206003827d048111162b1855f0bbe1174222884b107e26ea208c007008e158c2b0827d00aa0904208842a888719542954441891a016a213d30f02e60a34213442d800e504a03ec01f091e01f2213c4d722e509de1d3827687bf14d42948b4887a7492c5af43d19d0a405c39d911c871b43448b0829f22ba02aa17ec97305fa26621c3c0cb12a50d4637683c6869f220c5ff43338a163a0a177c22722fa4b4ca7d8362859723dc01f428f88d600fa0ccc787272503ce00f8da3009203ca065c0cb003e06641478a6702921a7c5dc8007163e007c177848f17ae2d7c50582cb07d22e945ea83ef12290b2e5ec801f05de123c5eb8abd079217447ab428f800e4f6458f4199919e123c5eb8bd50f1e007c505822101a62d7c9ec8bb914ce052434f853d0ae222743e98199012a313c1478ba525424c245ed858f0ab22a147c9868700ea1762147c3ef269d06665c6835317b606640cd93091749032e00380cb17b22f540698b1f2616299c147864b249a4a8c14b8ba505963bac5ed42cb86664932147c0cb17b2034c58f930b051e0b2c199c0510bd50a3e0658bd9178e123c5eb801f14162f5411084b90b1e18e40038b1f25fa4f6455e85591485032e371801f06662f4406595a3157a2f5400f8a0b091e2f5c2e882210371032e2478bd7127624e4371801f1416037c1338bd5051e08840ac86c50f1619bc26e92c9113e226c02a88df10ca032a147c38f051e1602065c1590d8a088426e84410f164de40dc877f259219a42e780370196367a199c6e3064a007c505848d06660d3c1a883ab17aa05345c74351957a123c5eb85d1178e18dc3c5893b1272007c5058bd504424d5c33786f10b4e227c46f86f30d821b0c01f86070c0215fa1a7c01f0dc60ccc2478bd7091a2f1c31b878b14160d3c55e85d117aa0d4411093570cde2e3c44f889b000e2e9c8bd88df105a) (ReplayFast.packedGroup 6 0xc343875d09ce300c6db8c16807b004404780a5007a11ac063806d0386079467181c11af5079613880028387004401e845f00da334c0e08d6e811f00242b1855d14fe023c2468976811f004401e855d001229e423580c700da000c06f81c30832023c2808ce31b5653fc0c78ddc838700242ae8563091629fa063c0090022031c247848b0ac6157453f8bfd013e26e2063c0c7055a158c2ae81c317fa157406382ad03860044004848d1c85070e001842309fe09d2063c0c7003e1234004806d007a00442b1855d14fe2ff451194ed08d2048466d40c783860024008855d01fe016c13a80c714f1070e008828f007903fe79e8b32818f01b40088ce30386375a004c06d03d6031c001825b018e01b401e80110006157c2b0855d091a122c0048c37182211ac20c8ce3090a15443a08747185a05e426f94fe8013031c245848d0012106401f40098a9e031c245851f036e01b4008803d0082158c2b0855d0a0203fc2d4846b09722d2c41f82ad0f3632dc004842b199e10746d040ff80da00f400186870ed21d8c3ae855d19c636aca7f818f186630d432d91d70e6d031e036803d0022158c2af855d184a031c5fe846b01fe14042a78c1f03ca53fc67141e58022114400140ff8ac615745fe855f184a06a4036801104ea07942c08490818f15742b1803d0022000c5fe845f08d6108c6df858109e501b601e80110006158c2ae806d08c2117c23584231b7e03fc2d9874b1a8215641148d6f08822ecc06383cd1a59096e3a5848d0916096a230c5630aba2ff4220c06d2285108e01e801108be11a46da4419807a0044001845f08d611a46df808f1b690a06a35845480db01b41404189888213fa081c5b30e8a197c312406daa5e040c243848508460464008843f08320624036441980061a1c2af81f50eba15746088a1d173a141c48f88ef182d01b6001951900da00f420c80108207000ca8c806d002200f4020840b0ac615842ae916912c22ff423581891b5637346a58d331bba31fc081848288a317bc2c08ce88847000ca8c842326fe149a211c0032a324dfc036803d002215842ae848b091a302c047841988d636ac6e68d4b06d3050c048c86f109a0162036c0110006157c2b0855d0472455433c8359146e0a04a8c806d003254d40488485091a4dfc6058c37137e027c544854f11de1ada048c09108aa45a439142818022062401f8275807a004423584691bad093e3fe824e80f7027c4e1403d8022000c01e848d0916360403d808f0b1e365a047c74b04b501ee047801100f607ac13a403d802201ec66585630aba0a045fe855d0ac626e42af8c2512c2258c01e85610922025c2c08d9708da11946c685011b1203f46c98c670a623602140c01100f6023c13a855f0aba158c61281a9188d09d666585630aba0a0413a8a7e85031574140827514f10a0624690d10916000c2af855d04ea2a2c4bb8a8f0142292c2208d9708da11943038d8d090a113c2838a910e8e05e46cd8d67290a33cc1a38a5a84eb07046b3408f802215842ae808f1512149c2468c0b013e26fa047c08f0abe15842ae8c370a4e153c246848b181630ec12d94ef1871023e03d808f1b1901ee03d801084e316cc267953e80f736046c99401109e216403d8d850f3622cc2de8c67031228d46cb4189800616cc2f78581170218a4220805b08a2115400f8f2b0fe101ee001856300f6179ca4584631a4e365c6c685b30e96031a02cd401096231ea008cca10312321c6528c51007612c442a87b9002205d40c9943319320a046454011996a000c01f80111972119c6588ca518a212c442888710b5206246438271195a0164277937f22aa32540a1c6710206129a02cc0030ac21b8c380885f1931004601f8143000616cc20c8275170232d432e865f00223aa48688635064a1b8c37b8c8b1fd621d402c42758286000c2d98189190e1d2c39f87451962434422d84bb195232b42f79543285a4f1c0858d9b0c8e143c2b28d231f5e115421f829b005a1fc20a1c0030b66062464385630aba050ca16867709be09d439f874502f243443218c1e84eb06246438003285a139c9f84143807e000c2d98189190e158413a8ca90bde108c230873f0e8a200486884851d2e366c698817902862e7c8aa94e70b8e0d6c64a8c8f06d23262230c5ef000616cc9f6862d196a004486894e7191636b413f82551579108e00185b30ac615842ae84f30e96197432f89650aa2307c2bf8c2a84eb000c2d985630ac21574219845b196213cc3a594990cba197c4b28551183e30ac2f6857e831332d40c48cb1194a3284264818e831332840c484c3195a32d4138c0030cee3294a00884f10b206fc65c849d195254a428094350052154426f874713fd06fe33b874b170250e48c7865d11dd06260c48c50831f14a450d4189994a3284258879b107e286c65a4025817a06240c782ce800713dc26e84d70006009432881bf04e232846cb8d8d099612f46658d8919e609d43f194dc84eb1e6c42582751b0a1184a5e4275821601247598d63041a36043098d1884e306fc328800309ba135c2638dd71a0609c43f1879b09623692138d1951ae906fe32880250006137426b81bf0076184413884e504ea177c2858dbf08b6108a285c04909ba135c2af855d1d66358c15681b71af61ccc1a4854b0a16231213ac003037e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae247954504a60e1a061c07b00ee03f498a81a918124344113958b23ea013419280b7003e037c09680c304ce00341d5955d000e00fc0a180eb2a89050e920814307be056c26189491cc9056e87d8e7b082e25320a1c9491281030e03d8077044e562c07e812d25c2302486891f501de02dc00f80c3078d04b63c886ad075e0f6a07ecc0900ee4344113807b2b1647d405b81d518e25512067c269293902b605b810680ef302405b810700f61d54868807b003e089c4438c0901de02b405980b7091e01dc8af80ab03464a0c30492f913ee572c9c782630b26095a03bcc09016602dc03d801f044e221c07780ad019e1e4435586a501fa4a0c97c80770ea6159c8ec40fd981203bc113807b01e6079a067c01f26360f0c8f7803f27c2424203dcc0901de02b4059801f059a434431784ef1812078405990d1015a03bc166862f22be153c05b807b019e03f43a086ab0d4a040c78686fe82070a541f040fd803e031401385f709dd033e24780510e861d2c7a480e71682377a03dcc09015a02cc86880ef059a457c0f081d9016e123c06782ef06c601ec011925f00a23d2410440cf8c5e007ca79407b9812078405680b321a203bc166915f0c5e076400f82ef06c6008c92f82b509dd01b60f88ce1011a10da01ec007131e01b40f8875b007a01ec0ba838f000e0f2406387d502b2023e2738b20807b01ec090821900da0e3c00383ab075e031c29c856d113e1f2c0c1803d16522a4c14583ff165500f603d838f091e01b41d580c70faa07dc10c8539024205d41d7856d113a1f4c0e6954504be0df41ba947d00a206dc047875506c61fc401e40c7800e2c9201ec51f0e52123c036800700f60ebca3e8121043206dc1c787d50ada07dc44f889d0f961f4c0c181cb006a02546278589241e1ebc8fc82ab007a1774145827d2b723fc41799180811f43440908175036e0e3c0f886872ace1aa4358859b23560aa40bc920f0f5e056c3a386f10a7219547c9406d800e023c0364091800e007c4f1408f800e0e3c5928007268e1f5203dc00700db016400f898e80b3001c4f1403d83e2001c3ad8a9280231e3c26a87d48013434400480110d4a00c639f83a480230e8400485b30f2a1bdc1514009891e0e846c5879500261c1413486d5052a373c1cb4003802236040088cf71b5200240018031007a333c024814706b63694332807a807b004467b8da900b200f46d0806d1b4a132463183471ad501b600880030cee00c43808cf7001250e43ef8dab088a3672018c01119ee36a402c8009000635540188da5028e333c01e83291b421f8c0df87df109601b2018c0111aaa36a402c8cf70062333c264812c80630044001808f1aaa36a402c8cf7050a0024a1684e100620244717846707ca016c6d54091802233dc19d8d6a811f00446d48cf700f7368425d94f480db367424e8daa80b30044635403d898652ec46a40318216012400f8a9b21a207540ed91f5019e05bc0554011802200c46c48cff0b62104463940318062319c25888550f5a213c42c803d1b2e1e6c45989511b2500f6001867700120b44693824d0bce34646c28235281217bca73850d02060842018c03d00620c9403d805910aa1fb4036407b807a31ec13e8d0680db165c6834031807a00c4001867700121ae43808d5f00b231ec42a803b0f720a0ca1982b702ea337c02493ca807b00c400186770b4616f4a00879b116600f435c86e30e02175c1418ced0b72318201ec325280221543f6800300da00f462c835b0f663182036c32528021e6c41f884f10b221543f68003001223541d4806d197e132468187df037e33ec24e8d0a80db0c94a0088550fda0ea401f80030012051c0858d0308ce116c6858cfb287615940c4403da802213c42c8003001231540c784c918ee1f7c0df8c6f093a31fa018c59d006201643cd883f1376238462c4031807a000c2d980091bba00c423387df1ba500f600185b30b0619dc004940110aa1e6c3f6883f00da342c9c5807b1b7e02248d891b7007a143c24384c908b2338c07881db254901ee004845b1bae051c6bd8ce3068e0ea463f406da80221543f6800908ba119c01e8db519f6051c6b78cd30592549201ed4010f3622cc41f88550fda1ee42de80030b6600243b381f503fa1d743ef8d03008e4e2c2e783a90b720a142a6943280230044036803d199501b603d94b910de2134008806c80f7004401e8ccb097e36346b3807b01fa158c2b08cf3011e024402182450fc61e6c43684a70af6319c02a8430812316946c9408f8006359c86882ad059211fc6cb407b868e33ca01ec011092600240a3803d028621bc426806d8962319a01ec0030abe15842ae8d3b22aa28dc9bf93a1186d004600884bb0986124c1b4803d007612c402a88550f361ee43f688b300da01ec65f8285038e533c4c0407b8012000c2b1855f0ac201240a38d45047245540848a37049e4dfc9d080d7184101b60048cdf028e374a01ec00918aa051c63b4011802220fc3cd80588023157c2b080910942127c0028577084100262af855d001200f45458563184a0044246807b182100f606380090022000c3b3856303ea07f43ae85610aba023c01e895f18162ff42468e43166601b433b8503088e15640bb84e909ce137c50e8c1702f21534321947b16e101b62ae8561181613a450e937f173a) (q (ReplayFast.packedGroup 6 0x424401f4131826204b450482f705f904c64038ce0825b2a8c51d83ef156103f61ab801f087a1aac075d14513cd02064f2809f12d101de5908b25195e2ca203ad0d11e190176040801581d6089400a85b30e9601740d3935d09da24b202ec0fd002a1d2c03a805d00ee54e40988c4b025904c607e80eb00ba01dc0c583e481fb03ac11280150e9601d402e8077228e07a48fd81a502ba04b2075c0150e7e1d14075807502620efc1e494d318e903ae03b807501d6017400983e081d701d402e807701d633848f4921a81d701d407e80eb002a1ab402e80770e8e1d040ef81d91b1604c41ab83c704ee4eea098c07500ba0f8207ec0eb002a01d402e8225027e03f409887470e820764922856919921472098c13f243d03f603a805d00ee01b2075c0150d621aa403a805d00ee4344075813f03d61d1c3a0806d027e0894936904526ea0d741918f0d02f20e0428e40eb802a1ab403a805d01021d2c3a2873f03d6451cab3835926ba13bc8bd81f10a3a030c0bc408180ea017403b81f12a1e338203ac131002a02043a5805d00ee01d410783e5189501d609880eb00ea005404085b30e960174868924f05d603f478681db00921aa46d14131802a02043a591470262545c00a80810e7e1d1402e81f102f104c600a80810e96454c0f585b300ba01dc86885f126da0894098867922aa30342e58d050b8a004c1c54131810217c400a85b30e7e1d1402e90d126ba0aac09881791e1a1aa462b41318be216cc3bd867303de303207ec5b31896348c1754075802a02043a5807515ee487a03ac075010103ae00a80810b6654e49ae8679181a09541484003800607fa040c0eb2a1e020407e813119a903f607e80eb00ba005486887910d561a9497a81430e2e07bc8d54143802a03ac477413180ba04c403b9352826300549ae8357052903f62a782ff00ee03aca87849081d701740f8408180ba0204075923101fa04c412582ea826304f409b916081fb02044759231002a017411281e71896069c90f83bd2636078c17540eb81022bdc0f54081852a03ac0eb813d026e0204112849722c202aa075c081002a0174112904524da489438083b72636078ca8a4081802a01dc02e94772b3e089414a83b707620ef498d8a0d26ba078ca88881080bb01dc02d8081005a03ac0a1805c81d7434416e80b9010200b493f915d059a0784664408181020a6c03b951117950206040829b05ba077c05c82d524fe00543a0874700ee43441e7851505420b7c1708c7501d646e40bc870904a22782040c29b01fa04c40a18187053604c400a814305aa1aac2fa808082870b7416a92312a1e01dc11284af1896079c0d494831a7904c614d805da462543c02e40fd802a1aa4358835b189630f414d82dd017200541ad959518960b5435886a921a203f420d82a1102d03f635886ad0d521c241a840818e221de203dcce5271d006e92682fa802b005414a807b003601dc04080fd02221d5207ec54f05fd020603b849080bb01dc5e5401b80ee004c3c885b510861cf400a90d104aa187a00ac05d00ea001c00a801b010603f402e807721a2020467081f1011a00fc30e861701ba03647d78921072e1d0c6e1408181fa083c00d808100ee0f9207ec077003603f4096d24f19c103f602e80150036020403b90d10be203f438d935d021233840f8808d0c3a0be207ec05d0be2005400d80811e12057421f8c5681d70b7c15740c38b8e09948a08e928107207427684528103001c00d801500ee2bd4036849a80bb006c03b87a119c1006e00a801b005a0efc38380810eaa1cf42e1807721a2020c05880b903b2077c8af805d0155020e03b87f281031c1c2fe82dc803701dc00d805b027a04dc8b0873d0fee058c35e401b8b8601dc00d87550e7a1fcc03b8ef500361d540ec877d0b86017606e8490803701dc02d4015a1a2017400a8ecd0059005602e801b1b96017400d90d1010602043c980150f423ccc27786170c3a52c4ae280c322a651ba061c6410f69020e02e801b00ee43440f58ce10f2600543d084ef0c2e18743a195c50cfd020603b8ce080bb017403dc7a100eb01dc009405d80ee017403a8ce080bb006c03b82dd19c1006e03b807b0172338402e807b003601241b1925f06ca01dc00994ea80f701dc03d808100261e82040c08106c6020c0ef81d900f6017403b80c319c20b54a1580eb025a0ac438d80fd2b2104b602e807b01020d8c04180770186338416a80b121a23edc16680fd85be2f2a075c58d062620341c683c6810702041b1807b00ba01dc3aa8083018701d409880e716dd020e310879328ee0f6a040c07b00ee03aa03dc05d00ee0d940f0813b0bfa0d7c92f949d0ea21e4c088405da1a201ec04080c300ba0d8c185916080bb020c0f0917d122e017493240c380f6434493483af075a01ec102820b06c6079c2a79508810301ec10782050416012465183631c62079c1b2837908260204a37407b818601ec024836480f7434403d80c3250603f40968171028607841b184ef070624d20a1c171122e24d4277412d8156076c1b240fd82ca106a061c077018603ae00985fc818701dc1b18377059a129203dc07702da0b343aa87071b1501de061807b00ee03f498a81a918124344113958b23ea013419280b701be001c01f80eb07be04b4aae88f30152050a096c1070ea9) (ReplayFast.packedGroup 6 0x32c0f881cb0166001c46d8a4b024215647c98f910caa0c42059c03103e2089c069953b04a643445ff91f5087602cc941834f251a12348b493150aa25264a808f9e8267001c0f880310eb62c1a083c78b164d0416148803081ff1d947ee40f9a74a181c99b40e78ba6343206dd1690bf63f0a052cf7705923c7a050c19306b6052402e881881030c341b1400580a21d0c3a58f49010200142ec81ca800b007c00284ef18ba1b7ca2f95208103007c8688081111613ba040c0510e863d24311861b003e001486884e70dae54848f7404192620e42002c0050c36188c868888b0082007c01680510e96154c27786d70292032c7a984a90209010602d800580ba1d2c02080a11db23b542d082770e523b2c0528ed1010219a426080c301b6044437186991f3a154c468800509e254b206dc5a1003e05246f3832501f1029605080411d9609dc3a4874b014a041c08840a59d923b642ec948101b612d40618ec311d201141b840a184ee039c06094610142481425b850509c23a82050c74b0182007ca3085e51ea6032c06040819db23b247658ed1069619a413640418e9609dc3a480412902017408880e70aa602040658f5307aa14140f883c0810301443a18f49003e1d2c0a4945f0dbe4882020c05d05020104276800704e10106140874b0bb21d2439483250506036c040908d210a250c83f8669008204ca040c74b05020a0c08c92df04ee147c083859509da028452580ff037a15b444f87cb03020202050c0a5007e02844bb89712596259a052c09d014a26cc4db896d136a0564a2742838e960d8c25a8f5301961652140c2770e96044400f84ee84ef1874868827723a64f943da85c7072d09de3a58743206a07c42c6805d0c2e1d2c3a1903521a21d248f5867b09164e64161855304165404784924e84eb052434f80c284e725ac5028a6a84e31d640a480c284c705243ac90bb0185097630384d10dd21e8a12dc33f067a0b6a12bc8f31986161a127c01f0a85053e023814e849b01140218d468497010c9d980708473442c93482ec846b00cc89b411382264ef2114c31b0d020c7a10cc36506c6360c1bb8322842b2b2c104d57515d2150456c4205868e0d2416d41ff87024dc20fec90902d305a436741f580ba18aa001c19b000620cc1eb41e5880e10145c3414382864a5a0c7c9fb0c0e27f2061cf4d1e36030c7ac8dfb1eae0a142d88295000e063c06f894f1e9d030eacb8dfb1eae030c420879f12a23d3a0d0c3dd0555063e02d8030818716a420f842101860b6c7a6846b08ba119c7478f511eaa0224a9a84ad11de3d3c6fd8f570bfe19542aa895b2a1e11dc14040c38d0e3d347a98d1108d6117474787df1ea1023e34b82da8107066c364803e807b0c9499a8caa8063001c018848f164e001c5928007031e00c4aa2947d05be07c4110878f0cde227c4118083007a2c1c3e8825f0196030c04a88af12560044525403d800e00f40189545048e4e7404740c3800e00c4aa2947d05be2ffc5258913007a063c14b80c315fa047c3bf808e8187001c73f91cf03d23bac58a4083800e2a4c01e8031003e041c0418289050e504c7438e7f03d2181c01f403d8062001c18880071526001c0f88031031e030c3e8954528fa0b7c00f90d10632031c04682210ba206e4590834f1496037c0d0803d12b906860658030831f024401840c38062031caa28247000e15ac046c007165101fe0658011824214e4008406d807a032a018c1a1011a338486881f10cc2185c30e80311a42097c682807e80630684670808d03e2198403681f10342338430b848b27d600c400389b10c3a00fc0c7808d00ba0e5c49087430f6a084406187250aa500c60d0808d19c243440f88661002600c20d0c8cf0342001c592898f04462cac3c4853724c622843e08a9319c21e542458659007e2c7406484ed13c601ac22591f303b2310c5438b210232049c36981e515e906860038b25000e07d44f18b29119e2cac347898f1526088c29b81fd1496305458a81ff034226c4144900f0d7e0cc20d0c1a114ea2c1c35f900e83ff001c57a808324f907f60038b291656233c4c7822303ea278c34781fd010632bca1241fd800e2ca40fe8ca3136107f6003898f044606846518b0683eb001c59488cf16561a3c3c2898f1526338410f83a300d645bc5908b25030a4da429b8a75150e4bec58381fb0ebe04640938a4b1e2a1a2c57a80950bfe14cc0f5803f26fe05cc10a924e83df06e4139939c83d3001c59541e599c207c421b866110ea176c1b241e38ff61a720ecc38f052a07643ca926f091e016c0ec879521a20e3c0f181e5219a07a4a6988750bda17c49b180c283d307641c781e9126e1b5421641e98bb6078a0f2c38f03b21e5402e83910daa534c675893683c70e3c1cb41d9871e0e5c1c788ed0ff24f2412e825f21a2076414f917d27720d7492a830b0fb20b720ecc64121a20bac16a820f128a49520ebd587159107363a0874702f100c693d86170c3a163401894a08397014494641c39c8239349aa930c83830f3ca8540f3803e052411380f2837f0d0c7938345202d069622e90d28013002449f41a384ba3a8a0c7c48f0c42005406041898d6a00fa0b8c179252627fa0b2cd250de505763738fca804b0124012915a82b700e4a1f404b8172012a0a1d169249d02ee05d85e4827f))) (q (ReplayFast.packedGroup 6 0x551c2ea81f508ba19346fa8e8b1d4204420b5c4c9025d016e028805a822b1a5c38783f1143d027610d91d123760272086c29d242100160028754802f005c010817c817f02fc16e40cfa8b20d82045c655000e2c9a029cdf7099a389a028c115003e123c06f80cf09e6014431594d109fe017437b84ef09a61b7c26f8c5d295a14b414d822e80a30ab4067848f022a13cc2468051003e037c5c0874500ba1cfc868810d23ce0844149816b0a221efc74f84ef0a5a1b8c356805301163ada029c283064e408c85880531c9105ae36d8756821b033c2478b8121a2007c33986a50cee034c277946f02d6080c0b740cf800a033c08a801f091e037c2ff82950342134c27381cb27b2032c318895d0f9a15644518ac7045e04340eb88ed0ff24e249ab868f174e2f9c5bd4209a31e3aea0d0c115003e072c2ec84ee800b045400294170395033e08a848f034218ac00280ce8343082408a801f0342001c1314209891e0824315422fa162392484f822f2129093e00f806928cd082603481ca83a3007c24789d282df05bc31d417f82fe03a495f81d083d74ce4414856e83c331b4137947f1e5d075612d832a8333086c04f8198839f00fc0b8c7a500ba082209ec137044a079a04ec53f234602740e740b183c22b0c2768bef02e204dc11290d11fea2e540588087000e2c9405c8c6900ba0edc5f88b6506de0a745d540b1827a02c410592ff026e08940f394c10aa104f60f08ac3026e02c466483b716ca08947fa8b9509da2fbc5d5836f027902c609b84e9044a07845618ff502e2434406380b90162353c634877d035207520f0c29b00ba2fc48688171016202e48ae84ed17de04dc11281e10cb2091c2748bdd0d8a065c1c78bd50d1e2fe446e881f273a2e541d6837516ca11d41f380e3051639720f0c01f00b613b45f7805d1a4a2fc48688171016202e48ae8bbf026e0894274819717ba0e3c5ea865927ae1a3c12388dd103e4e745ca83ad08ea44f463685f30fbe00ca0eac5211e85062e09b922482e304dc0b88b650d1a06a40f5851f044a49b42748ca31e8505c602e81370d1a06a40f5851f044a4dd49368bd517e21a5c85e832517ca2eac0b884eb1e862f7425983b5092a27dc86d417197aa2fc43898bef06de47dc5ca88f1107623e427e8bdd09264dfa09ec05d17e104ee145827f1c4904362478ac4808301043fc40d7a3be04f205fc013021902b65b492af17ed004e09b818b0026002427740138026062c09b84ee80271c0400980b7001a00c2009c18b0e02004c05685b501621bec38180491d8a43440f08491017e04ec88580d702e2412c242851a82e31a142448c9102e102fe09b81db0922012406e8da2815b04dc0c58049066e02fc1f283af1499004e0568012831707840ea81db03160a0465d418b80923b140c590d103aa076c09b84e7049e49a4055862f010e304c9278490849f54341e1418b83b6075486882b3015604dc273824f03161b7c93483c2849f076c0ea90d1056602ac024810b22c1062e8688258827b37bc4c18e82826f04dc127818a826f062c09b813d044a0e340ea844c8317062c01840618d6e039c03090e085630f4489c42afa51e14dc53a875f0d15062e0c590d1102a1b42082c791020907fe33e81fe84f3005c67a405384f2014a12dc25b11c90a061018280855700e4240415b808e056a154c02906290a8e30d855a84e3083c138429b84ce00c2032c06512f906b60d6876c851f43444c84283871e15e2140c20f0c6509ee10789c084ef007c1fc427184061022136d44322e1089e1138f911eea12ec7c64227a45e1324ac94213904a198c36e86d919f907f629d8a2081ef14e43ea80f70ad907d6735845f1cf107a61b2801d1f5106f68f282308333181c0cc41b586820cec13d41a1891e07d20c0c21f142504ce09982d682b306d41c38ecf156228ec2a2923882af37041764133a2d20b2a083c5b1129d041635585228033006400ec04905ba006402485708033040c0c98019266a01740c3805900620ecc1c78007160e2bd458f8b2b02ae273c59240198062040c1dc8017003a00648be819300da0e3c0f8800702320a441238105086e041c3c98dc6820b00c408183b9075601b489381051685041e00382c700620ee41d581f1086e1e4c1bf82f0820b001c00e8019002e046409c917d00b20b1c1cd40f382920174a8f40d589d2139c1e4408b83fa24c203bc007165201dc01883ab000e041412389e30ad62c9203bcaff006100f6036803100ee449c1de805907662d0c0ab83b915fa031c1c7803d03d2273c896407781162bf403b803d03d1022e0638031076e0eac02c814d168501de37187290f2e01b41c7832500ee022c01881f1078613ec128950d0dbe035417481790bf20682045c06d018e001c4c7822300620ec49bb8b0680ef1b8c06380070d22263c1118076807b01b401e933d0116124201ec06d002603cc343803100da00f41de800700ba0b1c1c784e900ed03ce018803d077a064c0f8950f00da449c57e800700ba292c109912c807b00c40f88afd04a2095402e83c301e60b1401e40f38df2164a048ce2528ae39a2036c103000e024402e8a4b01be01b2059c2690561024604880b3026600c40f8953b048e1d6c2478007245a040c0068687011a1b1c620810717f502ce04880d3016603cc97e80308167) (q (ReplayFast.packedGroup 6 0x3c00282e513410016002806d00a200fc15181c300a201b400f802d001e1cf484192a3025a09f40ae4005800a01b400f800d005a01440078149007e030c8a780ef01e202d406590af0e7a10ec0924005a2d201b400f800d005a003c00280850a0205247a980ca810b01b402891c305b101f60b6816880d3017413a404f82be069c1fa400f80a2007c007804f0d521ab4358807d00d202141e3809904d60b52042c07d00620214007804f0d521ab43588069019e007c86884ef091a0d7416a916901461d043a38553049e05e40d682a50dbe0c8a051c01f001e013c24682d522d201f424786ad1f9e02141ae84ef21a204fc9c4942711da568c0b5830b188a4dfc29a88f719f207d44858332810b0264067801f0cd60b72027c07d0062013c10d8084809f003c161800f010a04743aa8147010a0474027409980fa00c2042c07d0062033c00f81e880ff188ca15407d932e003c028942b001e1aa44e3806c801f003c067806d05a600fc05780b500a2501407880ef00fa034c2469169052a00341ad829114de4ae421d8559019608d430a801192f61954898400f801e033c069801100fa2b1c564801f147601fc04289dd1ada226c442853f0f9a123455d803f0c6e183c12e8ac1260645c2042cac7003e27746b6889d118e28ec29f80850ebe00fc55e860701bd021600f87cd14ea2af203fc9dd1ada227c46f853f11da2aac8e586c725960c0412486ee80fb034c247806d00222b14067801f0f9a2fd4536808508f22eb41f4806c8023034c03680cf003e123c0088bf5142629b48e8889f1136208c416807d00fe2eb414e83e3194e0c04184824714be2e5a03fd23f037a3baa03ed0d104ce007c247838f00fa509c36a801702d219b48e7830111ea2eb2008c0110caa014415a4011819e026400f801117ee034c3e6806d04ce2f1495c848d179e18e405180b5015e01fc06b91690065035e00f8a17091e40fc65381a31736310c2738be280ff02645e2848d019e007c3e680d325722f3c31c80a3012a29c450b828700fd028e028806d014609f416c916918f9028e02880cf0ab2035a04cc0cf003e1f3403680d3007e4ae4303848d09a218e43b0863124324a8c8bc401181a6123c81f826700da033c00f86e30ba2004404c83a31396474445088cb1dda181c91f865b140618c4951409981a6174407c80118ba201b406982ad019e0c9400f9587142e25544ab8a711ada1bc499b889f1136169c3e588df105a05943af86c10d862f1430087e1106e2344350811b0022048c20080a3013206ec15c812a81f303e401f40d3891a01445e48bf1019e29ac0698ac3026601b41298bbf0276151c31b87870cb607e4464821717c9094e48d8132842f231c9da88c31755034e0368133019e034c86883e9179a0a5408e800d06b60b4c148864f01e2094c31d843b0ab2228c065920b12f504ce2478bec81bf1a3c10b40cf915201b2007c2c3091e01b445492fd00a2123427385591146003c06f8ac5007e0ccc4bd8387082e0ebc8ed801f026603bc078866b0e5a033c485920681bf0ebc4ae400f858601b445488a30ab2123402892fd0dc6007c140800f051a409c8d0829b1735003e4518559003e1f3424780df158a00fc561833312f60adc01d8b9b1576502c3038639082e003c88d4281858601b445488a30ab2139c246805125fa007c24787010e061bec0ee8ac5070e00fc099897b01e219ac14086150be6195462642c380a201742f5428d80a2156445190b3226e0a3474142b7a162195485942b582764e3214dc60700f90a0600f92bb0932115452688fa84e300cc8b9426b8dda54ea131d16119cd096e2cf91670dc90966868922305a502ee46980ba84af0074672424d80b6040a047c127011d08ce19c80e307ce0d2c79f418f831e00fa103c6a500ea081a117c01d111d086e08e82dc83cf1d1c35b41cb84ae030a0bec24d1e3d05be02e855282d7007c7764167826e08940d481e6825f047416c412b84660f62088c96f130e14fc4c5402b87da1c6c0af400b8f9204bc02283f7039604ac00584c30f7200ac71c816f051641ca015c7b90fda01143e483f702d604bc261812b001603d40e584cd07ce08bc33b802b022250e40be8e0f1c56384c16488c482231c0410d402b8f9204bc022812b01ea13341fb81cb07ce1fb408887b902d6130c005822f023205f4015870112b900ae33b95292aba140ca2c84df04e21414a1c82590d6e3ed42ac8167007e096c8bd802b059a23fc02580768057387401587392706231212dd41d13da0f1c13141679bca50740b342598a9e096435884e9139109663a38384845f38ec7e083a920e907d60fa88d883971ee43f687c902d604bc26180450256002c07a81cb045e096412d817c84c7109c8a7425b86ea257212cc7b90fda1f240b5812f09860114095800b01ea072c32c817c845f0c144ae817c843709ac0bec59702f907d61ab8c6483971fb43e4812f008a13343dc8007118a389c7ff8b592865068622e803e82231fb41338597008a1f2409580f5001604bc261816b07ee1ee4088817d808a01c47118e211c3e168ca94945909a6386c2de842f0f3620fc45995470baa1e0432684f282df01c471c4111899a0f9c2668045023201c474494731d0a168c34184b5229254dc13884d309ce141473c8e710b7a10bc3cd883f1166) (ReplayFast.packedGroup 6 0x104141916d041e19e405982e6804700c47468003002e1bdc37e875703a207040c78387020a0a0427681a30cb209d402980231561005e2768003038200c43bb80171d1a1964174829d03462ac41c38c91237e0744140818f004704545614017802e070407c401780624934150829d000619d400b8727053e07043718023070e00a419281d10b6e09848a182a50a1a141c0a792410396015c1134029838200c40da895d2b55008e018924d05420a740018675002e1c9c14b84ed03820a041c391430a0e00fc2a0824903464e7c067908702f6056200bc7770eea13b400181c100ba24d42c981490346063c34f8f0f0726030a001c4ed004607040d18031002e112414085d912ba0d7c1b283010232006408493e920521af414b82a1053a017c558922127de07942c28259121e093c001910b0899000e38791711476033c00191c901ca0442011c031002e17640e482ed01b20d7c12b8364802f1764018801705d20bb414e820f1262075200bc0230062070496f82810bb21b5400b802909da07040c7827f034506be02d82d4804700c413485d9004600640d781d583822fa40c741b5a73e06d20d7d3a7053a46a481481af02120faa011c2690062008c9d384ed0382068c1c8895d06e6030a011c1c1031e008c0ea42c389da068a011c31b063a008ca52427f811e0e1a118caa1155228e41188aa684db55cc1c341c18f2a02da0dac29f00b62b140228655019e063c16e80b51fca0aac3f187eb1026211c1e2902d1fca430c4dd817121be08bc146864f2b0a06d419a81c12116523c82f41e7a28600fc219860708e501ee47687f9100a09b2007c00f1d0a381c6038e648053007435e802900f503ce380819306b6079c35b814901e6315c8da8456848b174478041c7850a071c976825a825304a4327417d85be2b5a0adc15b018a0474192835b0d621aa43568fcf09de0edc0a7805d02d205940609459055a05f403a83a7039a00fc07c8477070e4904113824504fe1f8c56281710f3619541999491223505f6062933d01f1056e02e82c2829f053c0ad817c85870474060806905a90b06703879d1ef901a606082c3018a1ab435486b101f24cf4376806905810b0e161811d00ba201c06042c389d20b0c9ee42c5865e3cfa161c05d02ca27dc2748b9304a2376a0fcc1f917d9081e67c8615238e128c3f390eb221a103c88d40d7a1a2081a002c00501ad098e8688262857f00142e04111800a044205dc005017502fe00280be857343442be4159800a0562139c00504e508e68688238804b00140124131800a04c215bd0d10fb10ace8688c688553001429242a5a1a245f214dc005060d01be002806e835f43440d7428d800a1452140c0051d9d09ae86889a88273434409c425d800a34f212cd0d11125094e002959e849f001415f424d800a0c5a082d0d102090926002931e845f0014694422b800a340210bc005135907e6002941083eb43446c341d1a1a21aba0e1d0d1056506f60028efc8377001495241ad800a28120d3c0052ab1068e002894a831f0014ab5416d800a51da0b5d0d124b905a60028e3682cb0014a32415da1a246e205ec0050179030600280c0829700141154147800a26620a2c00512fd04fe002898e827700144ce4133800a268a095c0051355048e002899a823700144b940fd800a269207cc005092103c600289ae81df00144d3402b82be00ac3a940df84ca1b7c8d640d78a32567a069cb770a5d033e0228e1700da396c72884431ca5032e19a864e818b1e4c05bc06d24dd02d62d2859f1fc902be03693ac808b00fc05790c108d6011477140b3853a5132022c005007e02bc23390dd00660224694864f008a16a43ef90d70986108442487ed1cb20aac7f140af80da438a051c06d2a1d026603682d88127272c7d98a3a810b01745b5407d8b7a16fc817406d823a0932034c709028a1c52029c29d2aa24e9a028d1171f0213148904027800a0b34060401f8296193a007c0531c31001603693d9000900365cc864e800b0214002805105960014036805105b20034049848d08a90036002806d00a20b2c2fd82d8800b0034034802700da02dc00780051732434405780b501de007c2ac807d1bb64f748af9365084901f603680b7001e0014ab280ef003e03c4117805100fa06748d890910c2a08d419e8289013207440bd8332810b00142ac4069801a01b4077801f016e003c078822f00a2123c0348085007e028c845907f1c7e42042aa90888147193c028914d014605ec8648e5b08ba4f8472a40a38936026603680b7000a003c00f848f13b227e44fe818f139248fc1f489ee810b01b4077801f016e003c078822f000a0144ab2807d0aae46c434f861480fb01b405b800f000a230c5cc4069a1a201b405b800f015e02d400280c522be3a840138b990bc60f8a013c06d001e03bc00f80b701e208bc34f864e801b01b4028955e800b00140068701000a003407e806d001e007c1e183c921a21d6c128807d20050036036801f005a0a54007800d0ff2003c00f8274801b001435586a500ea007c036800f000a1a94355829500a20b54135839100d10016002838f00a2003c00f800d016647ba006c05100ba0b94028802721a2007c002800f071e01b43fc807d071251bc00691b2800b1234002400d91120aa412c400580da0144991805d00a2)))) (q (q (ReplayFast.packedGroup 6 0xfc8b48206809301b404380130916012462580770286001c043848b23860314069806d1f9e004c01a82670c9a081c01f404980920634024808705220b3416f8057835e009a024c0870522002402482cd05be06bc02b4049810e122c03680130012031403b820f24f20f0c27784e1293246dc79b859128d601ba009c01300920afa043c29500da070416e805680f301b43268ef71dd208ec77d4035806a4b9c01f8077055a01b404b9107013601e4894845b046a0b540439019045e3e5c60385592932526c89e81df0cee1acc22c409b80da00d401f848b052a09c48b4812e812f00fc0198079891645a40d7803480770edc23a4035806a0a540048056806b00fc003806d006a3c4438e80331de237c401d8eb1052a01b4788848b22d23afc2f082670c9a515c37287290aa2140478384c109863c4c0798e9a806b122c036803522d209c201ac03508d6099c3268e670532413201ac06d209e025c03c81b704ce01b4743911f01d200d405394c7120d025e01f809700da09c204bc48b22d20aa492793eb018a082c391819f0089023e720808f00da3932047c09b0146392470a80cf0592027c04b8e15019e0b2402480a31c92119c25d808f1c8e0274085820d10e650a2051c09b012e06f40d08e44812f001c04d8e151c82030c04b8e490992027e4ae8414812f3854720803f08ba39143ef8e47098621ac067408f9c82027c04e808f1c92094c05180c308ba130c0b68e452a52391a047c4c90976030c7238049017602cc33b808f03b64f2c16780968147390412980c328520d1c067409f9c82393c81884cd098e030c1fd8e48813b0e5c725865905264fea04dc5ff2b4a00fa04bc11318e20a92042c2770049019e031806708ee03e2033cb5d00ce021452a806315fa063c04b809504360a5204bc05d16d62d6c031824d16ca2d9c972853b113a21840f3408581b2018c5b3814716d6001c57a8b5b03320422033c06716ba02148f782e30ff1021607b8b69028e018c5b3878b16ca49c444f889d10fe21840c780f514aa05d40318b67028e0b8c5a986cd22862d6c219809f0a7a11cc238860b0c0a2bd4a2e932706a6066c5ab406796ba2da45b28067267a2d7c12380f514aa2d9491b889f10460214128810516a50216031818e80cf2d745b4806316ce051c4f882f701ce2a8a031c0e5038202740428147022227c404b806316ca2da45ad809d036e1934491892516be076429d80c9043e019c53a82af0eca1b0c36086030c1a1bac828409796ca04444f88b691ada22843e0889f0f961e340a380c916b602740db821f124624940768097013601740ec8b6b2592060c0aa81530f860abc94786b708d639aa04ecb6514aa04440a38b5b0a7a001c3208af5014602742ac81490d3e189a088c0f514aa009c04e844c82134c9c5ab409d836e2d945ad853d012a051c04e8b6701f2063c3c79227267a4c9c171889f048e2d5c5a98823033645d434f8295071e04169ce80f789d22d8204ecb6500da051c32680c516d602744038b5681eb2d9412684ed09d22da45b08b5f0f1a1b142b9889f11be03d41c78bf9010903d60c58137044a065c0b18161056e009a073c2e307864c845a940e589162d7206cc05d001a1e44036932e801b1ab402e800c81af02e42d740d381a6280202cc02700b1009600980248043008413c40b3826e234a058c003034d005600a91b4811f080c13d407780da47a203ac39903dd01be101821880c3087407b405f836e064202bc02700ed014e14282a6809f04dc159404180ba0104027813706c6199c245806d004e47a416a8c5322d25262027c13706c60c0427483bb075a0e3c01f80b1026649845ec8b8f17a2088c0f54041831a0edc1dd832500da089409b81b702ea0d8c333805d004e0e1c0378c6d008209bc19082db01ea3a72020d473000e219c025826f04c609f402683f2804f001c01881f1020604741db83bd00a6543c0138041027a06a40278060808304740f8950f02be001c52589c5007e03042cc8140804f040c0c980270062040c08e805303e2543c1db815f077a001c020402782060634112851f02060474018805303e2543c1de83b1076e0e3c0038819004e49b41fa8b2b15ea144c9c38b28804f00c4003802702da0a4416f822919562bd2029c03d0205010623a88db01ce06c2015c4b5241a0d8a006c00d0ab21bdc38081cd02d618f407c400d8dee1bf4006802b0d760aa434d402b8d4a035c03a85c904aa000a006c4ed02921bf42d986ab09da139c371869f001a0104015864e80830ab414e8de3033a3df47038f91072a3c9a00cc49b17d2006413c8ce48053081c11a402380da196416a82dd03ba0b7c00bc0c5059a1562001c0030e0204740e086e30062005c0118325075e201c16e801305aa0d8c0a793ef09ce0e1c13681e103be0a3416f8992804713b400b81c100061c040d1818f00ba0a0408e8031070e023c00982dc802f070400b8a3b0052063c0e082c3023e008a014c1c1002e28ec00183bb0052068a011c1c1158a000c1c78022805307045628003071e0e1c090802389ce2b0c82d8abe802f000c08e8031017e000c00b810f0382078c2668386802f1c045ac4003802e000c01880230dee1bf447787570c8a0b840fa82d503822e02011c0311d1a000c00b86f70dfa1d5c0e884ed0382068c0c780230726) (q (ReplayFast.packedGroup 6 0x2aac0a689dd28ba13a4ae9405980b2037468f807f270a097c48840598d520202028c02d156201ec0a2922711362214432929f086600c655c843522862aea016c06d1a3e00c416a400d9a3e01b403d814504460b540188ab1005a347c03682d5001a00c614e8d1e805b01740428ac8801b2ac403d81450f1e020c51d4005800e03640368729001a0e3c7e781af00ba086c0a58019000a056c15484772286037499e814f06c6055c3ef80db048e0af4180815104ce00b40e98c6d28e609042e687e500a21e7c32a825a805b093c0008bd506d619ba006c07f01b213bc0069431054620d2006c02d0062036402c806703d20064006914280b30c948ab8274806303640188293048e09440468059018e13e45a14099876e019a04bc3410c9d024e1b18066803f09bc102801e8117126c1b28066810f06cc98440858e1e07f401f407d8d8e0e64122401ba906006a000c00117ad01ee0008ac480f30004045407780022c9a039c001030101c6000813080df00040fc40698002509a032c00120c5018e00080b080af00040d1405380022412027c00113a101360008c8c809300043cb4043800204aa020c00114d900f60008b96806f00045f9403580022fb2017c0011425008e0008bde802b00045fa400d800203e499e87470e82084400682b900ba000485080f8801b00043a3802f039a1d2c07c848702de0054175800d07020b8c011830e801b000401787470e82084400680f9090e05bc00a82eb0e96247401a830f05ba05a403480e0806b00040b780f9005e1d040068747123a13a40e68487002a052c0ff402f8002121407c4029800200f2002c0850009008e000813103690076000825c8033000407c40179476000453682f70235003e000838680170cbc1f34009895620f2000c035006200fc1568009000200d4036864d02e609c4145829b01d23f3c70e82ab0e9e1f9c46080788013122c00591690132000601f800b006a0004004800f078e00641bd801700da043c15a84670045005e245800f000200d4004800b078e006400e837b055a01b47e7864d02e2004c16a82df002e00a200ec06d2645006600582ad001e00d4004800107920c941e38367091601b432c932300da3f3c00e802f006e0062017c06d223e410417a802e806f01b432687ef20721d3c7d5401d80da3f3c326803300321fbc00e85d528b601f422e9036803b22ec45b87ed118208fc7d2823b1f410066036864d1a9a22ec3f6823f0f023862005c035006100060078019075a0eec06280350002002ca4d85590efa01047da941d0cb1002e062800b03ba0002005c51f1146059c0694001803a003c0428019075a0c940ba80c5006a01b43268001006e010c7128e1b1bee167ca2d88bb042a386471094370015010e01a800f010a031432685a50092010c080888d0fca1e7c10a945b0baa39bc71685b7051a0992024c5a500da19347008e0b28b60b249768928806f000400e800f010a00641928175018a01b47438e091c460b240368e871cce11f423d813500663a049fc8e7c80030074007808500320c940ba80c500da000402490191ff63ca402a803700e21ee44248fcf1fe20334a2e8421099200cc80693f92025012619280c500da00e402494330f621f94a4a824280933dfc88f82c90b56092c3b58065036e07142ac9118800300d4007801907762b1c00e8085075a0c940ba838f00da193402480390b4a014c44681010fd61f943e387b70f3e01c403985d5009a16dc2dd826520723cc4164800100ca071c0d68a75158501260078085029e00d4245800f00320eb40ba80c500da19340248ffd0b3e3efc7d1804f0b1616dc8db85d51fee22e442382011fd1013e132828d042a3fe2024c06d0c9a50cc3dc88bb1f9e516a00ec00f010a05d4036864d019e011432780b5006e4e7c00e81ed1fb500769cf8035001e006401f8171019e02143278037008a0c940ba80c500a6223486387eb000e15643e3824b036e249a00cc01d01820ab401a8009003205d406288a30ab20ac40ee8c1a803b0024007818d03260064062803500da122c06a801d00921df416691c103521c7c62983d303110126245804922d2015a024c00f018a064c6258551031a122c01a80d5003a002400c817500ee525c333804907a602b4031869501c60f9a024c03500da1cac01f939f1546306c0d28232803b1eec79b8c4b2a02154200cc0c508e9003e00480c50c82003c35b8019046e21741754019806a00c405b8783015e01dc062801904e601b400e807b01264e2410b95a3007e228c054880724c61b2456483fd03ee05fc4ed401d801e02dc00c80c528d601b424581770091006601a8031001e190445780b9009e00fc0378397018a51ac00c848b236d006606286b71f6a00d40369091051a037c277400f803200d432088af0062031404a80a9042a01bc00e804b0ab206fc0078cc925420d94118400f806a00c432088af003201bc00e8007018a02a410a806d0096156456380af00ee02549c4807b2b46024c0eb88072586003c37a817b13b501be05e804f03b1012654c803e8033023c00c80350c8222bc062887b157a06ec2ac8d10803300d4320803100da012403788070c8222bc00c406f806a1362024c23906c9006600c8fba806b0a5403680870026031401a82670c9a122c02488a30182156415682d51f9e) (ReplayFast.packedGroup 6 0x1e0498667000d00260048066800b0014033404d82b6019a023c32500e10116192818680870c9460c4007800e09ba020d56300cd00f619289e080730c9445a4037a75e019a019c00719f100c60039240805f0eac03340278d4e019a012c0071fa500860038fd4803f0d5c033401d800e3f82009c0072025002e0038f268013056c2ac400780020a54011801f00120474705801300160edc1dc8267003a001c01780290436056c04884c9007a3a0a00fc02300120474003803f04ce002c19280130b2e1f943cf87e30f361fac1db83b9071e0074017868728a600a4226815b007a007c7cb84c9226d007e3db80470b62102c00e822d003e130c264911b20ee041c02a85cd01f65114440401f8f3a3e02009c00b003a047400f803f00260024734803904ce0c94003823d220e41a47bb80fb0fd608b401482d521de103402a85cd0f4e11dc21c834c803f002408e8e691de603a40039107259e43ba004c0230042099c0058325029e50543f1801f00120094017815b07720edc06780270d0e00fca29946b08ba00c426187e50f3e1e6c2d5838f003a022422a91b108ee540c02f80330fbe39f4a3a8e6d0f8a260451585bd0852194c127916e8067002c1338325029e50540048025004e3a042218e6e8063002c0ad83b70772381c7018089095a54d4024855902f20064277949b03be138c31f40258012099c0058325029e50543f2879f0b56399c32a8e6728b6397a004c01f04ce002c192814f282a1fac42387e30f360edc1dc8025005e00c40ad8027137600cc04484ad006e514c261946b08aa46c423b804909de134c00494b3222900de005815b076e0ee400e803d1f2100c6017800b004a007c1338325029e50543f58847076e0ee400e8c63130a28cc100846702b651ac01884c3006e00f62ac801909de526c0ef9143090e304c0e180aa806f01248869113095a46c400484ee8063002c1928025005e0ee400f8267029e50543f58847130a119c1008a3305221a1c00385ab076e0e3c160828d02b615647bd8019005213bc0ef80d70112121c0ae402f801600741b140278fd6211c23389ba804b009400f800b076e0ee400e83630522009c0148031005e4402018c00b000e01141338325029e50543f488390e6a0714201402780f2002c148801d06c6007c1db83b9004e00be00c84ef02b60a3432580490ab2154410482b7038635e2013c26700160c940a794150fca1e7c013800712a243ac32a8735038d009e4a890b8804b047432780a5001600741b186870b560e3c7ba879d1ed9007e10d802880170a54033801f003a142402280a10015007e08e806704ce00dc012800700ce007427a802f003e053c01881f3004e1f9432a879f038e15d439486e30d6d00de08e821b004600c403c802680630cbc0654027803a417c1a38f46803f00740678347065e37e2005c01d0692002a00ec0010062047400e801f0fea4f8c4038701004e03aa00fc01d00ce00c408e801f004608149cf80452b0a00d632a807a803f007400382670fea008c00f4031803a001c0118030803b000414a8029052a0d5c08e85b505220ee41aa83b705aa557c170817d05be3dc40248755000b00142f4801c803f019c00f9457057500c60338031011e030c1a38045229a3f24093873b210100c619d8096805f00bc1a38862805f0b14327402d8772019a015d3972a25007e0338cab234a007a011c0230052040a011c01b00da02fa010d1430031006e14a8000802b01dc14e8052801b0304403957c8003000c000806f00190006000806d001a001c3c78015044219bc44f889b11be20b403185d107460bdc0c286f103721bcc09f813302461a3c34a80fd0ebe03c4033805d05aa0db408d82970276018408b80950602086c8bd401580c6015c000878f001a001c2e88015027e04cc010846f007e227c44d88a110fe237c44288cb00fa048c01580f1004603bc00d807d024617443c787650de60e7c274806701fa0434016402b8d1e181c07f832c8047005400680010266015c010846f113e237c03e8123113a1f4c003813f00da0174043811b027624f403383ad1a920b54150828f253601fc37640218a6e14e4078805d0235006e00d84e901f9006e3de93d709b604ec1c7839f01e2084c033401580020bdc0064001806e013c01a8043000e01dc036800d0002006c01080150a6e13a4032802f00d64da40fd88e31e290086010805d0081006e010804100ba00dc01186c50042010400080350086088c00a801b14ea04dc112838f248a0132010c00d006a001c03b8037009e000402884e9007a013402c803100ce35241c780230d8a14e4021822300da0a2416a802124760a7c3438139005651ca02cc287007b008c00080510062019c021822303720a2c0218d2b113e208c111808f075a01d401e405180860194999802e8063010c695889f0f96088c1cf8695073a32bc01784e9004500b6804813a8037010c00a803700e60004347800d008601a40178015004601ac28b400d9586073c0068a3b00ba00fc018802d003500c60288ac100f60514913889b10ca00c2028c03f005b2b2403d81450446347c031860711862ac43878a8d0d15003601f8019005a2ac40cd807b028a489c44e87d301a204640db822b00a22b0400683ef025a45c4430889f10fe018c8a18433089e11cc238860500b2))) (q (ReplayFast.packedGroup 3 0x4400a4005800e024c000802f00b60b7427785b5052249fc16a803f000a017405c8049001e077c01985fb15ca09aa002c093000e000402d829105aa052c00787710092016c3aa955f05be0012007c02f100e0b8416f956c800f016c004800700020a4404c805d026e089402d803b00960b540d58caa8013023c010802510f60a5401a400780120a4412383b1000e016c2748af7032a0b54403829705c20b7c0218cab007600f459881cd00624f045338b8f17b22e94181802b276d0026003805b0046003c00b80470251001e02d8037000e023c010802510f600d2003c037089a13a4011800f000e0024018816528b1) (q (ReplayFast.packedGroup 2 0xb54002808b00820004013817c801300140168002800b00141c7801a800f0a4c0004005800a016c0044005800a001c02240058046001c02d800509de007c10d82d500020a44156803f009a002c05c81c305c20b7c09282cd0796520c019400b809200fc27781650ab2228c00c8033003a002c0099059001a) (ReplayFast.packedGroup 1 0x400180290529000e011800500060a540028701000a000c1d9800700b61c0c14882d51956201c1708038800f008c004800700b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38425 : (runProg 6 (evenMask 217) (s38425,get4 s38425 0) p38425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s38425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R Z7266 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4984 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1522 u32 32),(R (R Z5797 u102 102) u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2756,(R (R Z6739 u68 68) u99 99),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z213 1),Z3721,(R (R Z7634 u94 94) u99 99),(R u1 Z213 1)⟩,⟨Z984,(R Z5173 u106 106),Z984,Z984⟩,⟨(R Z2001 u40 40),(R Z6024 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3930 u32 32) u96 96),(R (R Z7763 u98 98) u116 116),(R u1 Z424 1)⟩,⟨Z1235,(R Z5336 u112 112),Z1235,Z1235⟩,⟨Z2326,(R Z6212 u82 82),Z2326,Z2326⟩,⟨(R u108 Z3113 108),Z7014,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4777 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1382,(R Z5577 u112 112),Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R (R Z6535 u98 98) u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7143 u99 99),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7334 u99 99),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z5029 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1736 u36 36),Z5823,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2794,(R (R Z6760 u68 68) u82 82),Z2794,Z2794⟩⟩,⟨⟨Z263,Z3761,(R (R Z7657 u99 99) u116 116),Z263⟩,⟨(R u87 Z1053 87),Z5223,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2105,(R Z6063 u98 98),Z2105,Z2105⟩,⟨Z2990,(R Z6901 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z472,(R (R Z4272 u32 32) u96 96),(R Z7796 u99 99),Z472⟩,⟨Z1286,(R (R Z5367 u32 32) u96 96),Z1286,Z1286⟩,⟨Z2349,Z6272,Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R (R Z7044 u82 82) u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z643,(R (R Z4851 u32 32) u96 96),Z643,Z643⟩,⟨Z1410,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2543 49),(R Z6579 u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R (R Z7178 u82 82) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7395 u116 116),(R u1 Z42 1)⟩,⟨Z887,(R Z5069 u112 112),Z887,Z887⟩,⟨Z1887,(R Z5870 u112 112),Z1887,Z1887⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z6819 u68 68) u98 98),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3813,(R (R (R Z7694 u94 94) u98 98) u116 116),(R Z297 u102 102)⟩,⟨(R u24 Z1090 24),(R (R Z5263 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2144,(R Z6104 u82 82),Z2144,Z2144⟩,⟨(R u63 Z3019 63),Z6944,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z499,(R (R Z4536 u32 32) u96 96),Z499,Z499⟩,⟨Z1302,(R (R Z5399 u106 106) u112 112),Z1302,Z1302⟩,⟨Z2365,Z6419,Z2365,Z2365⟩,⟨Z3209,(R Z7098 u99 99),Z3209,Z3209⟩⟩,⟨⟨Z688,Z4891,Z688,Z688⟩,⟨(R Z1442 u96 96),(R (R (R Z5722 u32 32) u96 96) u102 102),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u49 Z2606 49),Z6624,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3395,(R Z7223 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3672,(R Z7587 u94 94),(R (R Z139 u68 68) u99 99)⟩,⟨(R u87 Z962 87),(R (R Z5127 u32 32) u96 96),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1932,(R Z5983 u68 68),Z1932,Z1932⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6840 u68 68) u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z354,Z3861,(R Z7729 u94 94),Z354⟩,⟨(R u87 Z1168 87),Z5302,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 Z2219 108),(R Z6160 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,(R Z6988 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),(R Z4633 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1338 u82 82),(R (R Z5536 u32 32) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6484 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7120 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z715,Z4940,Z715,Z715⟩,⟨Z1493,(R (R Z5741 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u49 Z2707 49),(R Z6707 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z7244 u82 82) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R Z7271 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z5004 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,(R Z5802 u102 102),Z1659,Z1659⟩,⟨Z2768,(R (R Z6745 u68 68) u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R (R Z7640 u94 94) u116 116),(R u65 Z227 65)⟩,⟨(R u24 Z988 24),(R Z5179 u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2029 u99 99),Z6032,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2968,(R (R Z6882 u68 68) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4007 u32 32) u96 96),(R (R Z7767 u98 98) u116 116),(R u65 Z440 65)⟩,⟨Z1262,(R Z5343 u102 102),Z1262,Z1262⟩,⟨Z2330,(R (R Z6224 u82 82) u116 116),Z2330,Z2330⟩,⟨(R u63 Z3125 63),Z7026,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z594,Z4781,Z594,Z594⟩,⟨(R Z1390 u95 95),(R Z5589 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2529 113),(R Z6547 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z7150,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7344 u94 94) u99 99),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),(R Z5037 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1786 u36 36),(R Z5838 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2802 u102 102),(R Z6767 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z269,Z3765,Z7665,Z269⟩,⟨(R u87 Z1064 87),Z5234,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2121,Z6071,Z2121,Z2121⟩,⟨Z2998,(R (R Z6908 u82 82) u99 99),Z2998,Z2998⟩⟩,⟨⟨Z478,Z4401,(R Z7815 u116 116),Z478⟩,⟨Z1290,(R (R Z5371 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2353,(R Z6312 u98 98),Z2353,Z2353⟩,⟨Z3177,(R (R Z7050 u82 82) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4855 u32 32) u96 96) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1420 u32 32),(R (R Z5658 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u49 Z2547 49),(R (R Z6591 u99 99) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z7185 u82 82) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7442 u94 94),(R u65 Z66 65)⟩,⟨(R Z938 u23 23),Z5075,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1894,(R Z5918 u99 99),Z1894,Z1894⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6825 u68 68),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R (R Z7703 u94 94) u99 99),(R u15 Z309 15)⟩,⟨Z1094,(R (R Z5267 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2154,(R Z6128 u94 94),Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R Z6971 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4542 u32 32) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1306,(R Z5408 u112 112),Z1306,Z1306⟩,⟨Z2369,(R Z6440 u116 116),Z2369,Z2369⟩,⟨Z3217,Z7106,Z3217,Z3217⟩⟩,⟨⟨Z692,Z4907,Z692,Z692⟩,⟨(R Z1446 u96 96),(R (R (R Z5728 u32 32) u96 96) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6663 u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3420,(R (R Z7227 u82 82) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z155,Z3686,(R Z7595 u98 98),Z155⟩,⟨(R u24 Z971 24),(R (R Z5142 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1942,(R (R Z5992 u68 68) u98 98),Z1942,Z1942⟩,⟨(R u49 Z2920 49),(R (R Z6846 u68 68) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3868,(R (R Z7733 u98 98) u99 99),(R u24 Z365 24)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5309 u112 112),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6172 u82 82),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3086,(R (R Z6992 u98 98) u99 99),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4735,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1343,(R (R Z5540 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6496 u94 94) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7126 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4947,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5745 u32 32) u96 96),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2724,(R (R Z6720 u68 68) u94 94),Z2724,Z2724⟩,⟨Z3493,(R (R (R Z7248 u82 82) u98 98) u99 99),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R Z7282 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R (R (R Z5008 u32 32) u96 96) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5807 u102 102) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2775,(R (R Z6749 u68 68) u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3742,(R Z7644 u98 98),(R u65 Z238 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z5189 u112 112),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6040,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2978,(R Z6890 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4080 u32 32) u96 96),(R Z7774 u99 99),(R u65 Z449 65)⟩,⟨Z1268,Z5350,Z1268,Z1268⟩,⟨Z2340,(R Z6232 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3138 63),(R Z7034 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4792 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1396,(R (R Z5602 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u113 Z2534 113),(R (R Z6557 u98 98) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z7167 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7356 u98 98),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5047 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,(R Z5846 u106 106),Z1791,Z1791⟩,⟨Z2806,(R (R Z6776 u68 68) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z281,Z3774,(R Z7682 u116 116),Z281⟩,⟨(R u24 Z1078 24),(R (R Z5247 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2130 u106 106),Z6087,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3009,(R (R Z6914 u82 82) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z483,(R (R (R Z4518 u32 32) u96 96) u102 102),Z7838,Z483⟩,⟨Z1294,(R Z5385 u102 102),Z1294,Z1294⟩,⟨Z2357,(R Z6340 u116 116),Z2357,Z2357⟩,⟨Z3195,(R Z7059 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4869 u102 102) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1428,(R (R Z5662 u32 32) u96 96),Z1428,Z1428⟩,⟨(R u49 Z2551 49),(R Z6600 u99 99),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R (R Z7192 u82 82) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R Z7567 u94 94),(R u1 Z90 1)⟩,⟨(R u87 Z948 87),Z5086,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1918 u102 102),(R Z5955 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2866 24),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R Z7710 u94 94),(R u79 Z331 79)⟩,⟨Z1112,(R Z5282 u102 102),Z1112,Z1112⟩,⟨(R Z2159 u44 44),(R Z6136 u99 99),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3049 127),Z6976,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R (R Z4547 u32 32) u96 96),Z512,Z512⟩,⟨Z1311,Z5417,Z1311,Z1311⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6455 u98 98),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R Z3226 u94 94),Z7110,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z696,(R Z4917 u112 112),Z696,Z696⟩,⟨Z1468,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1468,Z1468⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3451,(R Z7234 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3701,Z7611,(R Z165 u36 36)⟩,⟨(R u24 Z976 24),(R (R Z5147 u32 32) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1946 u40 40),(R Z6000 u68 68),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z6855 u68 68) u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3878,(R (R Z7740 u98 98) u99 99),(R u104 Z394 104)⟩,⟨(R u24 Z1194 24),Z5327,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2295,(R (R Z6192 u82 82) u94 94),Z2295,Z2295⟩,⟨(R Z3095 u44 44),(R (R Z6998 u98 98) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4755,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1366,(R (R Z5555 u102 102) u112 112),Z1366,Z1366⟩,⟨(R Z2478 u40 40),(R Z6504 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R Z7131 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4968 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1507,(R (R (R Z5749 u32 32) u96 96) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2733 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R (R (R Z7254 u82 82) u98 98) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R (R Z7290 u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R Z5022 u102 102) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1730,(R (R Z5813 u102 102) u112 112),Z1730,Z1730⟩,⟨Z2783,(R (R (R Z6754 u68 68) u82 82) u98 98),Z2783,Z2783⟩⟩,⟨⟨Z256,Z3756,(R Z7650 u98 98),Z256⟩,⟨(R Z1046 u23 23),(R Z5204 u112 112),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2087,Z6055,Z2087,Z2087⟩,⟨Z2986,Z6897,Z2986,Z2986⟩⟩,⟨⟨Z459,(R (R Z4209 u32 32) u96 96),(R (R Z7791 u99 99) u116 116),Z459⟩,⟨Z1280,Z5361,Z1280,Z1280⟩,⟨Z2344,(R Z6255 u98 98),Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z7040 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R Z4815 u32 32) u96 96),Z618,Z618⟩,⟨Z1403,(R (R Z5606 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u113 Z2539 113),(R Z6564 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R Z7171 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R Z7368 u99 99),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5059,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1875,(R Z5857 u112 112),Z1875,Z1875⟩,⟨(R u63 Z2820 63),(R Z6812 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z290,Z3799,(R (R (R Z7688 u94 94) u98 98) u99 99),Z290⟩,⟨Z1086,(R (R (R Z5259 u32 32) u96 96) u102 102),Z1086,Z1086⟩,⟨Z2135,Z6095,Z2135,Z2135⟩,⟨(R Z3015 u106 106),(R Z6921 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z488,(R (R (R Z4525 u32 32) u96 96) u106 106),(R Z7850 u116 116),Z488⟩,⟨Z1298,Z5392,Z1298,Z1298⟩,⟨Z2361,(R Z6408 u94 94),Z2361,Z2361⟩,⟨Z3200,Z7081,Z3200,Z3200⟩⟩,⟨⟨Z678,(R Z4879 u112 112),Z678,Z678⟩,⟨Z1435,(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),Z1435,Z1435⟩,⟨(R u49 Z2595 49),(R Z6617 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,(R Z7201 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R Z7580 u94 94),(R u1 Z103 1)⟩,⟨Z952,(R Z5108 u106 106),Z952,Z952⟩,⟨Z1923,(R (R Z5963 u68 68) u82 82),Z1923,Z1923⟩,⟨(R u24 Z2877 24),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3849,(R Z7721 u94 94),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5294 u106 106) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2210 u44 44),Z6148,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3057 127),Z6981,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4552 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1324,(R Z5523 u102 102),Z1324,Z1324⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6464,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3233 63),Z7116,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,Z4923,Z706,Z706⟩,⟨Z1473,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1473,Z1473⟩,⟨(R Z2672 u36 36),Z6696,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3458,(R (R (R Z7238 u82 82) u94 94) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3710,Z7629,(R u1 Z200 1)⟩,⟨Z980,(R (R Z5161 u102 102) u112 112),Z980,Z980⟩,⟨Z1989,(R Z6016 u68 68),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z6862 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3882,(R Z7747 u98 98),(R u1 Z411 1)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),Z5332,(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2314,(R (R Z6200 u82 82) u99 99),Z2314,Z2314⟩,⟨Z3101,(R Z7005 u99 99),Z3101,Z3101⟩⟩,⟨⟨Z576,Z4768,Z576,Z576⟩,⟨Z1371,(R (R Z5568 u106 106) u112 112),Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z7136 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4975 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1517,(R (R Z5789 u102 102) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2744 113),(R Z6735 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,(R (R Z7261 u82 82) u99 99),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7268 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z4991 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1526 u32 32),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2761,(R Z6740 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R Z7635 u94 94),(R u65 Z221 65)⟩,⟨Z985,(R (R Z5174 u106 106) u112 112),Z985,Z985⟩,⟨(R Z2002 u40 40),(R Z6027 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6879 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3987,(R Z7764 u98 98),(R u1 Z426 1)⟩,⟨Z1236,Z5339,Z1236,Z1236⟩,⟨Z2327,(R Z6219 u82 82),Z2327,Z2327⟩,⟨(R u108 Z3116 108),Z7015,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4778,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1383,Z5580,Z1383,Z1383⟩,⟨(R u113 Z2526 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R Z7144 u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7339,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z5032 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1737,(R Z5824 u112 112),Z1737,Z1737⟩,⟨Z2797,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z265,Z3762,(R Z7658 u99 99),Z265⟩,⟨Z1057,(R (R Z5224 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2107,(R Z6064 u98 98),Z2107,Z2107⟩,⟨Z2991,(R Z6902 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z473,(R (R Z4377 u32 32) u96 96),(R Z7805 u116 116),Z473⟩,⟨Z1287,(R (R Z5368 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2350,Z6288,Z2350,Z2350⟩,⟨(R u127 Z3165 127),(R Z7045 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,(R (R Z5655 u32 32) u96 96),Z1414,Z1414⟩,⟨(R u49 Z2544 49),(R Z6580 u99 99),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R (R Z7179 u82 82) u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R (R Z7434 u94 94) u98 98),(R u1 Z43 1)⟩,⟨Z888,Z5070,Z888,Z888⟩,⟨Z1891,Z5882,Z1891,Z1891⟩,⟨(R u127 Z2846 127),(R (R Z6820 u68 68) u99 99),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3816,(R (R Z7695 u94 94) u98 98),(R Z298 u102 102)⟩,⟨(R u24 Z1091 24),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2145,Z6112,Z2145,Z2145⟩,⟨(R u63 Z3023 63),Z6959,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z502,(R (R (R Z4537 u32 32) u96 96) u112 112),Z502,Z502⟩,⟨Z1303,(R Z5401 u106 106),Z1303,Z1303⟩,⟨Z2366,Z6420,Z2366,Z2366⟩,⟨Z3211,Z7103,Z3211,Z3211⟩⟩,⟨⟨Z689,(R Z4894 u112 112),Z689,Z689⟩,⟨(R Z1443 u96 96),(R (R (R Z5723 u32 32) u96 96) u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7224 u82 82) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3675,(R (R Z7588 u98 98) u99 99),Z146⟩,⟨Z963,(R (R (R Z5139 u32 32) u96 96) u102 102),Z963,Z963⟩,⟨Z1933,(R Z5984 u68 68),Z1933,Z1933⟩,⟨Z2912,(R (R Z6842 u68 68) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u24 Z356 24),Z3863,(R (R Z7730 u94 94) u116 116),(R u24 Z356 24)⟩,⟨(R u87 Z1171 87),(R Z5303 u112 112),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u108 Z2225 108),Z6163,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3071,(R (R Z6989 u94 94) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),(R Z4635 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5537 u32 32) u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6488,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7122 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4941 u32 32) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5742 u32 32) u96 96),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2712 49),(R Z6708 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3488,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R Z7279 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5005 u32 32) u96 96) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5803 u102 102) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2769,(R Z6746 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R Z7641 u94 94),(R u65 Z232 65)⟩,⟨(R u24 Z989 24),(R Z5183 u112 112),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6035 u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2971,(R Z6883 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4008 u32 32) u96 96),(R Z7768 u98 98),(R u65 Z441 65)⟩,⟨Z1264,(R Z5345 u106 106),Z1264,Z1264⟩,⟨Z2331,(R Z6227 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3126 63),(R Z7031 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4783,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1392 u95 95),(R (R (R Z5599 u32 32) u96 96) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2530 113),(R Z6548 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z7159,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R (R Z7350 u94 94) u116 116),(R u65 Z29 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5038 u106 106) u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1787 u36 36),(R (R Z5839 u106 106) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2803 u102 102),(R (R Z6768 u68 68) u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z272,Z3767,Z7674,Z272⟩,⟨Z1074,(R (R Z5236 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2122,Z6072,Z2122,Z2122⟩,⟨Z3002,(R Z6909 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z480,(R (R Z4428 u32 32) u96 96),(R Z7816 u116 116),Z480⟩,⟨Z1291,(R (R Z5372 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2354,(R Z6316 u99 99),Z2354,Z2354⟩,⟨Z3183,(R Z7051 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4856 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1422,(R (R (R Z5659 u32 32) u96 96) u112 112),Z1422,Z1422⟩,⟨(R u49 Z2548 49),(R Z6595 u99 99),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z7186 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z3642,(R Z7449 u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R Z939 u23 23),(R (R Z5077 u32 32) u96 96),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1896,Z5922,Z1896,Z1896⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z6826 u68 68) u116 116),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R (R Z7704 u94 94) u99 99),(R u15 Z315 15)⟩,⟨Z1095,(R (R Z5278 u102 102) u106 106),Z1095,Z1095⟩,⟨Z2155,(R Z6131 u98 98),Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R Z6972 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4544 u32 32) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1307,(R Z5412 u112 112),Z1307,Z1307⟩,⟨Z2371,Z6443,Z2371,Z2371⟩,⟨Z3220,(R Z7107 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z693,(R (R Z4910 u32 32) u96 96),Z693,Z693⟩,⟨Z1447,(R (R Z5729 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2652,(R Z6664 u116 116),Z2652,Z2652⟩,⟨Z3434,(R (R Z7228 u82 82) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3688,(R Z7596 u98 98),Z158⟩,⟨Z972,(R (R (R Z5144 u32 32) u96 96) u112 112),Z972,Z972⟩,⟨Z1943,(R (R Z5995 u68 68) u99 99),Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R (R Z6847 u68 68) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z370 24),Z3873,(R (R Z7737 u98 98) u99 99),(R u24 Z370 24)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5310,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 Z2278 108),(R Z6184 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3092 u44 44),(R Z6993 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4740 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1362,(R (R Z5541 u32 32) u96 96),Z1362,Z1362⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6499 u94 94) u99 99),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R Z7127 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4948 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1499 u95 95),(R (R Z5746 u32 32) u96 96),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2727 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R (R Z7249 u82 82) u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3557,(R (R Z7287 u82 82) u116 116),(R u1 Z15 1)⟩,⟨(R u79 Z755 79),(R (R Z5009 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2776,(R (R Z6751 u68 68) u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R Z7646 u98 98),(R u65 Z239 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z5197 u32 32) u96 96),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2083,Z6043,Z2083,Z2083⟩,⟨Z2980,(R Z6891 u98 98),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4145 u32 32) u96 96),(R Z7783 u99 99),(R u65 Z450 65)⟩,⟨Z1271,Z5351,Z1271,Z1271⟩,⟨Z2341,Z6244,Z2341,Z2341⟩,⟨(R u63 Z3140 63),(R Z7035 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4795 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1397,(R (R Z5603 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u113 Z2535 113),(R (R Z6559 u98 98) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),Z7168,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7359 u98 98) u116 116),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z5049,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R Z5847 u106 106) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6777 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z284,Z3793,Z7683,Z284⟩,⟨(R u24 Z1079 24),(R Z5249 u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2131 u106 106),Z6088,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6915 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z484,(R (R (R Z4519 u32 32) u96 96) u102 102),Z7839,Z484⟩,⟨Z1295,(R (R Z5386 u102 102) u112 112),Z1295,Z1295⟩,⟨Z2358,Z6343,Z2358,Z2358⟩,⟨Z3196,Z7062,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),(R Z4870 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1429,(R Z5683 u112 112),Z1429,Z1429⟩,⟨(R u113 Z2572 113),Z6608,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,(R (R Z7193 u82 82) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z7576,(R u1 Z91 1)⟩,⟨(R u87 Z949 87),Z5087,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z1919 u102 102),(R Z5956 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,(R (R (R Z6830 u68 68) u94 94) u99 99),Z2870,Z2870⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3843,(R Z7711 u94 94),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5284 u102 102),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2189,Z6139,Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6978,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4548 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1312,(R (R Z5510 u32 32) u96 96),Z1312,Z1312⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6456 u98 98),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R Z3227 u94 94),Z7112,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z697,Z4918,Z697,Z697⟩,⟨Z1469,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨(R Z2668 u36 36),(R Z6691 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,(R (R Z7235 u82 82) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3703,(R Z7620 u116 116),(R Z166 u36 36)⟩,⟨(R u24 Z977 24),(R (R Z5158 u102 102) u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1948 u40 40),(R Z6007 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6859 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3879,(R Z7744 u98 98),(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1195 24),Z5328,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2300,(R (R Z6195 u82 82) u98 98),Z2300,Z2300⟩,⟨(R Z3096 u44 44),(R Z6999 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z562,(R (R Z4757 u32 32) u96 96),Z562,Z562⟩,⟨Z1367,(R Z5558 u102 102),Z1367,Z1367⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6512 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R Z7133 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4970 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1508,(R (R Z5750 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2738 113),(R Z6729 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3501,(R (R Z7255 u82 82) u98 98),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R Z7291 u82 82) u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z5024 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u36 36),(R Z5816 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2788,(R (R (R Z6755 u68 68) u82 82) u99 99),Z2788,Z2788⟩⟩,⟨⟨Z260,Z3758,(R Z7651 u98 98),Z260⟩,⟨Z1048,Z5205,Z1048,Z1048⟩,⟨Z2089,Z6056,Z2089,Z2089⟩,⟨Z2987,(R Z6898 u116 116),Z2987,Z2987⟩⟩,⟨⟨Z460,(R (R Z4211 u32 32) u96 96),(R Z7792 u99 99),Z460⟩,⟨Z1282,(R (R (R Z5364 u32 32) u96 96) u102 102),Z1282,Z1282⟩,⟨Z2345,(R Z6256 u98 98),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z7041 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4827 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1404,(R (R Z5607 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R Z6568 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z7172,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7374 u116 116),(R u1 Z39 1)⟩,⟨Z875,(R (R Z5062 u32 32) u96 96),Z875,Z875⟩,⟨Z1879,(R Z5859 u112 112),Z1879,Z1879⟩,⟨(R u63 Z2823 63),(R Z6814 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z294,Z3800,(R (R Z7689 u94 94) u98 98),Z294⟩,⟨(R u24 Z1087 24),(R (R Z5260 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2141,Z6096,Z2141,Z2141⟩,⟨(R Z3016 u106 106),Z6928,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z491,(R (R (R Z4527 u32 32) u96 96) u106 106),Z7851,Z491⟩,⟨Z1299,(R Z5393 u112 112),Z1299,Z1299⟩,⟨Z2362,(R Z6411 u98 98),Z2362,Z2362⟩,⟨Z3201,Z7095,Z3201,Z3201⟩⟩,⟨⟨Z679,(R Z4886 u106 106),Z679,Z679⟩,⟨Z1436,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1436,Z1436⟩,⟨(R u49 Z2596 49),(R Z6619 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,(R Z7215 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R Z7584 u94 94),(R u1 Z104 1)⟩,⟨Z953,(R Z5111 u112 112),Z953,Z953⟩,⟨Z1929,(R (R Z5964 u68 68) u82 82),Z1929,Z1929⟩,⟨(R Z2880 u40 40),(R (R Z6837 u68 68) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3854,(R Z7722 u94 94),(R u79 Z344 79)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5295 u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2212 u44 44),Z6155,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z6982 u94 94) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4593 u102 102) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1330,(R (R (R Z5533 u32 32) u96 96) u102 102),Z1330,Z1330⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z7117,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,Z4925,Z708,Z708⟩,⟨Z1490,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1490,Z1490⟩,⟨(R Z2673 u36 36),Z6700,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3460,(R (R (R Z7239 u82 82) u94 94) u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3716,(R Z7631 u116 116),(R u1 Z201 1)⟩,⟨(R u24 Z981 24),(R Z5164 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1990,(R (R Z6019 u68 68) u116 116),Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z6870 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R Z7755 u98 98),(R u1 Z414 1)⟩,⟨(R (R u24 (R Z1204 u23 23) 24) u32 32),(R Z5333 u106 106),(R (R u24 (R Z1204 u23 23) 24) u32 32),(R (R u24 (R Z1204 u23 23) 24) u32 32)⟩,⟨Z2315,(R Z6203 u82 82),Z2315,Z2315⟩,⟨(R u108 Z3107 108),(R Z7007 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z579,Z4770,Z579,Z579⟩,⟨Z1375,(R Z5569 u106 106),Z1375,Z1375⟩,⟨(R u49 Z2515 49),(R Z6527 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z7137 u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4976,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1518,(R Z5791 u102 102),Z1518,Z1518⟩,⟨(R u113 Z2745 113),(R Z6736 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3517,(R (R (R Z7262 u82 82) u99 99) u116 116),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7269 u82 82) u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R Z4995 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5800 u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2765,(R Z6742 u68 68),Z2765,Z2765⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z7637 u94 94),(R u65 Z225 65)⟩,⟨Z986,(R Z5175 u106 106),Z986,Z986⟩,⟨(R u104 Z2006 104),(R Z6028 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,(R Z6880 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4005 u32 32) u96 96),(R Z7765 u98 98),(R u65 Z434 65)⟩,⟨Z1259,Z5340,Z1259,Z1259⟩,⟨Z2328,(R Z6220 u82 82),Z2328,Z2328⟩,⟨(R Z3119 u116 116),Z7023,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z590 u44 44),Z4779,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1387,(R Z5583 u112 112),Z1387,Z1387⟩,⟨(R u113 Z2527 113),(R Z6539 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z7148,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,(R Z7340 u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),Z5035,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1782,(R Z5828 u112 112),Z1782,Z1782⟩,⟨(R Z2800 u102 102),(R (R Z6762 u68 68) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z267,Z3763,Z7663,Z267⟩,⟨Z1058,(R Z5228 u106 106),Z1058,Z1058⟩,⟨Z2108,(R Z6067 u99 99),Z2108,Z2108⟩,⟨Z2992,(R (R Z6906 u82 82) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z474,(R (R Z4379 u32 32) u96 96),(R Z7812 u116 116),Z474⟩,⟨Z1288,(R (R (R Z5369 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨Z2351,Z6292,Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z7047 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4853 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1415 u32 32),(R (R (R Z5656 u32 32) u96 96) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u49 Z2545 49),(R Z6587 u99 99),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7180 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R (R Z7435 u94 94) u99 99),(R u1 Z44 1)⟩,⟨Z889,Z5072,Z889,Z889⟩,⟨Z1892,(R Z5886 u82 82),Z1892,Z1892⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6821 u68 68),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3817,(R (R Z7696 u94 94) u98 98),(R Z299 u102 102)⟩,⟨(R u24 Z1092 24),(R (R Z5265 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2146,Z6120,Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z6960 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z506,(R (R (R Z4539 u32 32) u96 96) u112 112),Z506,Z506⟩,⟨Z1304,(R Z5402 u106 106),Z1304,Z1304⟩,⟨Z2367,Z6435,Z2367,Z2367⟩,⟨Z3214,(R Z7104 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨Z1444,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1444,Z1444⟩,⟨(R u113 Z2633 113),Z6659,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R Z7225 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z147,Z3680,(R Z7593 u98 98),Z147⟩,⟨Z967,(R (R Z5140 u32 32) u96 96),Z967,Z967⟩,⟨Z1934,(R (R Z5988 u68 68) u94 94),Z1934,Z1934⟩,⟨(R u49 Z2914 49),(R (R Z6844 u68 68) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3864,(R (R Z7731 u94 94) u116 116),(R u24 Z359 24)⟩,⟨(R u87 Z1174 87),(R Z5307 u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2241 u99 99),Z6164,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3073,(R Z6990 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4658 u106 106) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5538 u32 32) u96 96) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6492,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7124 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,(R Z4943 u102 102),Z719,Z719⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R Z5743 u32 32) u96 96) u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2717 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3489,(R (R Z7246 u82 82) u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3551,(R (R Z7280 u82 82) u116 116),(R u1 Z10 1)⟩,⟨(R u79 Z750 79),(R (R Z5006 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5804 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2770,(R Z6747 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R Z7642 u94 94),(R u65 Z233 65)⟩,⟨Z990,Z5186,Z990,Z990⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6036 u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2975,(R Z6884 u82 82),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4077 u32 32) u96 96),(R Z7772 u99 99),(R u65 Z446 65)⟩,⟨Z1265,Z5346,Z1265,Z1265⟩,⟨Z2338,(R Z6228 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z7032,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4785,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1393 u95 95),(R (R Z5600 u32 32) u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2531 113),(R Z6555 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z7160 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7351 u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5039 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5843 u106 106) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2804 u102 102),(R (R Z6770 u68 68) u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z275,Z3771,(R Z7675 u116 116),Z275⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨Z2125,Z6079,Z2125,Z2125⟩,⟨Z3004,(R Z6911 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z481,(R (R Z4472 u32 32) u96 96),Z7817,Z481⟩,⟨Z1292,(R (R Z5383 u102 102) u106 106),Z1292,Z1292⟩,⟨Z2355,Z6319,Z2355,Z2355⟩,⟨Z3189,(R Z7052 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4857 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1423,(R (R Z5660 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u49 Z2549 49),(R Z6596 u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z7190 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7450 u98 98) u116 116),Z88⟩,⟨(R Z940 u23 23),(R Z5081 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1897,Z5930,Z1897,Z1897⟩,⟨Z2859,(R Z6827 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z7708 u94 94),(R u15 Z318 15)⟩,⟨Z1096,(R Z5280 u102 102),Z1096,Z1096⟩,⟨Z2156,(R Z6132 u98 98),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z6973 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4545 u32 32) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1308,(R Z5413 u112 112),Z1308,Z1308⟩,⟨Z2373,Z6448,Z2373,Z2373⟩,⟨Z3224,(R Z7108 u98 98),Z3224,Z3224⟩⟩,⟨⟨Z694,(R Z4912 u102 102),Z694,Z694⟩,⟨Z1452,(R (R Z5730 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2656,Z6667,Z2656,Z2656⟩,⟨Z3437,(R Z7230 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z162,Z3697,(R Z7604 u99 99),Z162⟩,⟨Z973,(R (R Z5145 u32 32) u96 96),Z973,Z973⟩,⟨Z1944,(R (R Z5996 u68 68) u99 99),Z1944,Z1944⟩,⟨(R u49 Z2929 49),(R (R Z6850 u68 68) u99 99),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3874,(R (R (R Z7738 u98 98) u99 99) u116 116),(R Z375 u40 40)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5311,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6187 u82 82),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3093,(R Z6995 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4742 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1363,(R (R Z5552 u102 102) u106 106),Z1363,Z1363⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6500 u94 94) u99 99),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7128 u98 98) u99 99),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4950,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1505,(R (R (R Z5747 u32 32) u96 96) u112 112),Z1505,Z1505⟩,⟨(R u113 Z2731 113),(R Z6723 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R (R Z7251 u82 82) u98 98),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7288 u82 82),(R u1 Z18 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5010 u32 32) u96 96),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5811 u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2778,(R (R Z6752 u68 68) u82 82),Z2778,Z2778⟩⟩,⟨⟨Z247,Z3746,(R Z7648 u98 98),Z247⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5199 u102 102),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2084,Z6051,Z2084,Z2084⟩,⟨Z2981,Z6893,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4147 u32 32) u96 96),(R (R Z7784 u99 99) u116 116),(R u65 Z452 65)⟩,⟨Z1273,(R (R Z5352 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z7036,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4797,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1398,(R (R (R Z5604 u32 32) u96 96) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2537 113),(R (R Z6560 u98 98) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z7169,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7361 u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5050,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R (R Z5849 u106 106) u112 112),Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R (R Z6782 u68 68) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z285,Z3794,Z7684,Z285⟩,⟨(R u24 Z1080 24),(R Z5251 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2133 u106 106),(R Z6091 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3013,(R Z6916 u82 82),Z3013,Z3013⟩⟩,⟨⟨Z485,(R (R (R Z4520 u32 32) u96 96) u102 102),(R Z7841 u116 116),Z485⟩,⟨Z1296,(R Z5388 u102 102),Z1296,Z1296⟩,⟨Z2359,Z6348,Z2359,Z2359⟩,⟨Z3197,Z7067,Z3197,Z3197⟩⟩,⟨⟨Z669,(R (R Z4872 u102 102) u112 112),Z669,Z669⟩,⟨Z1430,(R Z5698 u112 112),Z1430,Z1430⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6615,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3355,(R (R Z7199 u82 82) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,Z7577,(R u1 Z92 1)⟩,⟨(R u87 Z950 87),(R (R Z5104 u32 32) u96 96),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1920 u102 102),(R Z5959 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u24 Z2872 24),(R (R Z6831 u68 68) u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3847,(R Z7719 u94 94),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5288 u112 112),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2203,Z6140,Z2203,Z2203⟩,⟨(R u127 Z3051 127),(R Z6979 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4549 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1317,(R Z5514 u106 106),Z1317,Z1317⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6459 u99 99),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3228 u94 94),Z7114,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z702,Z4920,Z702,Z702⟩,⟨Z1470,(R (R (R (R Z5734 u32 32) u96 96) u106 106) u112 112),Z1470,Z1470⟩,⟨(R Z2670 u36 36),(R Z6692 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3454,(R Z7236 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3706,(R Z7627 u116 116),(R Z167 u36 36)⟩,⟨Z978,(R Z5159 u102 102),Z978,Z978⟩,⟨(R Z1950 u40 40),(R Z6008 u68 68),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z6860 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3880,(R (R Z7745 u98 98) u116 116),Z406⟩,⟨(R u24 Z1198 24),(R (R Z5329 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2303,(R (R Z6196 u82 82) u98 98),Z2303,Z2303⟩,⟨(R Z3097 u44 44),(R Z7000 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z565,(R Z4761 u106 106),Z565,Z565⟩,⟨Z1369,Z5561,Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R Z6519 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4972 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1509,(R (R Z5751 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2739 113),(R Z6730 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3503,(R (R Z7256 u82 82) u98 98),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R Z7292 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R Z5025 u102 102) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1734 u36 36),(R Z5817 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2790,(R (R Z6756 u68 68) u82 82),Z2790,Z2790⟩⟩,⟨⟨Z261,Z3759,(R Z7652 u99 99),Z261⟩,⟨(R u87 Z1051 87),Z5206,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2096,(R Z6059 u94 94),Z2096,Z2096⟩,⟨Z2988,Z6899,Z2988,Z2988⟩⟩,⟨⟨Z463,(R (R Z4212 u32 32) u96 96),(R Z7793 u99 99),Z463⟩,⟨Z1283,(R (R Z5365 u32 32) u96 96),Z1283,Z1283⟩,⟨Z2347,(R Z6260 u99 99),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4838 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1408,(R (R Z5621 u102 102) u112 112),Z1408,Z1408⟩,⟨Z2541,(R Z6571 u99 99),Z2541,Z2541⟩,⟨Z3319,(R Z7175 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7387,(R u1 Z40 1)⟩,⟨Z885,(R Z5064 u102 102),Z885,Z885⟩,⟨Z1885,(R Z5864 u112 112),Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6817 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3805,(R (R Z7691 u94 94) u98 98),(R Z295 u102 102)⟩,⟨(R u24 Z1088 24),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2142,Z6100,Z2142,Z2142⟩,⟨(R Z3017 u106 106),(R Z6935 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z496,(R (R (R Z4528 u32 32) u96 96) u106 106),(R Z7852 u116 116),Z496⟩,⟨Z1300,(R Z5397 u106 106),Z1300,Z1300⟩,⟨Z2363,(R Z6412 u98 98),Z2363,Z2363⟩,⟨Z3203,(R Z7096 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z685,(R Z4888 u106 106),Z685,Z685⟩,⟨Z1440,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1440,Z1440⟩,⟨(R u49 Z2597 49),(R Z6620 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R Z7216 u82 82) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R (R Z7585 u94 94) u116 116),(R u65 Z126 65)⟩,⟨(R u87 Z960 87),Z5112,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1930,(R Z5968 u68 68),Z1930,Z1930⟩,⟨(R u104 Z2888 104),(R (R Z6838 u68 68) u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3858,(R (R Z7727 u94 94) u116 116),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5296 u106 106),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R Z2214 u44 44),Z6156,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),(R (R Z6983 u94 94) u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4604 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5534 u32 32) u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6480,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7118 u94 94) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z710,(R (R Z4926 u32 32) u96 96),Z710,Z710⟩,⟨Z1491,(R (R (R Z5739 u32 32) u96 96) u112 112),Z1491,Z1491⟩,⟨Z2700,(R Z6703 u116 116),Z2700,Z2700⟩,⟨Z3463,(R (R Z7240 u82 82) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3718,Z7632,(R u1 Z206 1)⟩,⟨(R u24 Z982 24),Z5166,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1998 u40 40),(R (R Z6020 u68 68) u116 116),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z6871 u68 68) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R (R Z7756 u98 98) u116 116),(R u1 Z415 1)⟩,⟨(R u24 (R Z1205 u23 23) 24),Z5334,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2318,(R Z6204 u82 82),Z2318,Z2318⟩,⟨(R u108 Z3109 108),Z7012,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z586,Z4772,Z586,Z586⟩,⟨Z1376,(R Z5571 u106 106),Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R Z6528 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z7141 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4978,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1519,(R (R Z5792 u102 102) u112 112),Z1519,Z1519⟩,⟨Z2750,(R (R Z6737 u68 68) u94 94),Z2750,Z2750⟩,⟨Z3519,(R (R Z7263 u82 82) u99 99),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7270 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R (R (R Z5003 u32 32) u96 96) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5801 u102 102) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2767,(R Z6744 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7639 u94 94),(R u65 Z226 65)⟩,⟨(R u24 Z987 24),(R Z5177 u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 Z2007 104),Z6031,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,(R (R Z6881 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4006 u32 32) u96 96),(R (R Z7766 u98 98) u116 116),(R u65 Z437 65)⟩,⟨Z1260,(R (R Z5341 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2329,(R (R Z6223 u82 82) u116 116),Z2329,Z2329⟩,⟨Z3124,(R Z7024 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),(R Z4780 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1389 u95 95),(R (R Z5587 u32 32) u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2528 113),(R Z6540 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z7149 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7343 u94 94) u98 98),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R Z5036 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,(R Z5834 u112 112),Z1783,Z1783⟩,⟨Z2801,(R (R Z6763 u68 68) u82 82),Z2801,Z2801⟩⟩,⟨⟨Z268,Z3764,(R Z7664 u116 116),Z268⟩,⟨(R u87 Z1063 87),(R Z5231 u112 112),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2109,(R Z6068 u99 99),Z2109,Z2109⟩,⟨Z2995,(R (R Z6907 u82 82) u98 98),Z2995,Z2995⟩⟩,⟨⟨Z475,(R (R Z4380 u32 32) u96 96),Z7813,Z475⟩,⟨Z1289,(R (R Z5370 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2352,(R Z6311 u98 98),Z2352,Z2352⟩,⟨Z3175,(R Z7049 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4854 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1418,(R (R Z5657 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u49 Z2546 49),(R Z6588 u99 99),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7184 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7441 u94 94) u116 116),(R u1 Z45 1)⟩,⟨Z917,Z5074,Z917,Z917⟩,⟨Z1893,(R Z5914 u98 98),Z1893,Z1893⟩,⟨(R u127 Z2849 127),(R Z6823 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3823,(R (R Z7701 u94 94) u99 99),Z300⟩,⟨Z1093,(R (R Z5266 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2153,Z6124,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6970,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4540 u32 32) u96 96) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1305,Z5407,Z1305,Z1305⟩,⟨Z2368,Z6436,Z2368,Z2368⟩,⟨Z3215,Z7105,Z3215,Z3215⟩⟩,⟨⟨Z691,Z4905,Z691,Z691⟩,⟨(R Z1445 u96 96),(R (R (R Z5725 u32 32) u96 96) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2635 113),Z6660,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z7226 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z152,Z3684,(R (R Z7594 u98 98) u116 116),Z152⟩,⟨Z970,(R (R (R Z5141 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨Z1941,(R (R Z5991 u68 68) u98 98),Z1941,Z1941⟩,⟨(R u49 Z2917 49),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z364,Z3866,(R Z7732 u94 94),Z364⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5308 u112 112),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6168,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3082,(R Z6991 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z545 79),Z4733,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1341,(R (R Z5539 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6495 u94 94) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z7125 u94 94) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4945 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5744 u32 32) u96 96),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2719 49),(R Z6719 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,(R (R Z7247 u82 82) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3553,(R Z7281 u82 82),(R u1 Z11 1)⟩,⟨(R u79 Z751 79),(R (R Z5007 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5806 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2773,(R (R Z6748 u68 68) u82 82),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R (R Z7643 u98 98) u99 99),(R u65 Z237 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5187 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6039,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2977,Z6889,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4079 u32 32) u96 96),(R (R Z7773 u99 99) u116 116),(R u65 Z447 65)⟩,⟨Z1267,(R Z5348 u112 112),Z1267,Z1267⟩,⟨Z2339,(R Z6231 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z7033,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z603,(R (R Z4788 u32 32) u96 96),Z603,Z603⟩,⟨Z1394,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2532 113),(R Z6556 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z7162,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7353 u98 98) u99 99),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5041 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5845 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2805 u102 102),(R Z6775 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z276,Z3773,Z7677,Z276⟩,⟨(R u24 Z1077 24),Z5246,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2128,Z6080,Z2128,Z2128⟩,⟨Z3006,(R Z6913 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z482,(R (R (R Z4517 u32 32) u96 96) u102 102),(R Z7837 u116 116),Z482⟩,⟨Z1293,(R Z5384 u102 102),Z1293,Z1293⟩,⟨Z2356,Z6320,Z2356,Z2356⟩,⟨Z3194,(R Z7058 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4858 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1424,(R (R Z5661 u32 32) u96 96),Z1424,Z1424⟩,⟨(R u49 Z2550 49),(R Z6599 u99 99),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R (R Z7191 u82 82) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R Z7486 u116 116),(R u1 Z89 1)⟩,⟨Z941,(R Z5084 u112 112),Z941,Z941⟩,⟨Z1911,(R Z5942 u116 116),Z1911,Z1911⟩,⟨(R u24 Z2863 24),(R Z6828 u68 68),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,(R (R Z7709 u94 94) u116 116),(R u79 Z328 79)⟩,⟨Z1101,(R (R Z5281 u102 102) u112 112),Z1101,Z1101⟩,⟨(R Z2157 u44 44),(R Z6135 u99 99),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3045 127),Z6974,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4546 u32 32) u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1309,(R Z5414 u112 112),Z1309,Z1309⟩,⟨Z2384,(R Z6452 u94 94),Z2384,Z2384⟩,⟨(R Z3225 u94 94),(R Z7109 u99 99),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z695,Z4916,Z695,Z695⟩,⟨Z1454,(R (R Z5731 u32 32) u96 96),Z1454,Z1454⟩,⟨Z2658,Z6668,Z2658,Z2658⟩,⟨Z3445,(R Z7232 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3699,(R Z7609 u116 116),(R Z164 u36 36)⟩,⟨Z974,(R (R Z5146 u32 32) u96 96),Z974,Z974⟩,⟨(R Z1945 u40 40),(R Z5999 u68 68),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z6852 u68 68) u99 99),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3875,(R (R Z7739 u98 98) u99 99),(R u104 Z383 104)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5312,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R Z6188 u82 82),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R Z3094 u44 44),(R Z6997 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4751,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1364,(R Z5554 u102 102),Z1364,Z1364⟩,⟨(R Z2477 u44 44),(R Z6503 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7129 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4967,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1506,(R (R (R Z5748 u32 32) u96 96) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2732 113),(R Z6727 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R (R Z7253 u82 82) u98 98),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7289 u82 82),(R u65 Z19 65)⟩,⟨Z758,(R (R Z5011 u32 32) u96 96),Z758,Z758⟩,⟨Z1729,(R (R Z5812 u102 102) u112 112),Z1729,Z1729⟩,⟨Z2781,(R (R (R Z6753 u68 68) u82 82) u94 94),Z2781,Z2781⟩⟩,⟨⟨Z251,Z3749,(R (R Z7649 u98 98) u116 116),Z251⟩,⟨Z1023,(R Z5201 u106 106),Z1023,Z1023⟩,⟨Z2086,Z6052,Z2086,Z2086⟩,⟨Z2984,Z6895,Z2984,Z2984⟩⟩,⟨⟨Z455,(R (R Z4148 u32 32) u96 96),(R Z7785 u99 99),Z455⟩,⟨Z1274,(R Z5359 u112 112),Z1274,Z1274⟩,⟨Z2343,(R Z6252 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z7038 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4798,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1402,(R (R Z5605 u32 32) u96 96),Z1402,Z1402⟩,⟨(R u113 Z2538 113),(R Z6563 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7170 u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R Z7362 u99 99),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5053 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,(R Z5853 u112 112),Z1874,Z1874⟩,⟨(R u63 Z2814 63),(R Z6791 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z287,Z3795,(R Z7685 u116 116),Z287⟩,⟨Z1081,Z5255,Z1081,Z1081⟩,⟨(R Z2134 u106 106),(R Z6092 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3014 u106 106),Z6920,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z486,(R (R Z4524 u32 32) u96 96),(R Z7849 u116 116),Z486⟩,⟨Z1297,(R Z5389 u102 102),Z1297,Z1297⟩,⟨Z2360,Z6404,Z2360,Z2360⟩,⟨Z3198,(R Z7071 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z671,(R Z4873 u102 102),Z671,Z671⟩,⟨Z1434,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1434,Z1434⟩,⟨Z2594,Z6616,Z2594,Z2594⟩,⟨Z3357,(R Z7200 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R (R Z7578 u94 94) u98 98),(R u1 Z100 1)⟩,⟨Z951,(R Z5106 u102 102),Z951,Z951⟩,⟨(R Z1922 u102 102),(R Z5960 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u24 Z2874 24),(R (R Z6835 u68 68) u94 94),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3848,(R (R Z7720 u94 94) u116 116),(R u79 Z341 79)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5293 u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2204,Z6147,Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z6980,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4551 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1318,(R (R Z5521 u32 32) u96 96),Z1318,Z1318⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6460 u99 99),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3229 u94 94),(R Z7115 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z704,Z4921,Z704,Z704⟩,⟨Z1471,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1471,Z1471⟩,⟨(R Z2671 u36 36),Z6695,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3456,(R Z7237 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3707,Z7628,Z194⟩,⟨Z979,(R Z5160 u102 102),Z979,Z979⟩,⟨Z1977,(R Z6015 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6861 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R Z7746 u98 98),(R u1 Z408 1)⟩,⟨(R u24 Z1201 24),(R Z5331 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2312,(R (R Z6199 u82 82) u99 99),Z2312,Z2312⟩,⟨(R u108 Z3100 108),(R Z7001 u99 99),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z567,(R Z4764 u112 112),Z567,Z567⟩,⟨Z1370,(R Z5567 u106 106),Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R Z6520 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7135 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4974,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,(R (R Z5752 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2743 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,(R (R Z7257 u82 82) u99 99),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7333 u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R Z5028 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1735 u36 36),(R (R Z5819 u106 106) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2792,(R (R Z6758 u68 68) u82 82),Z2792,Z2792⟩⟩,⟨⟨Z262,Z3760,(R Z7656 u99 99),Z262⟩,⟨(R u87 Z1052 87),Z5222,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2104,(R Z6060 u94 94),Z2104,Z2104⟩,⟨Z2989,Z6900,Z2989,Z2989⟩⟩,⟨⟨Z471,(R (R Z4270 u32 32) u96 96),(R (R Z7794 u99 99) u116 116),Z471⟩,⟨Z1285,(R (R (R Z5366 u32 32) u96 96) u106 106),Z1285,Z1285⟩,⟨Z2348,Z6264,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R (R Z7043 u82 82) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1409,(R Z5632 u106 106),Z1409,Z1409⟩,⟨(R u49 Z2542 49),(R Z6572 u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R Z7177 u82 82) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7392 u116 116),(R u1 Z41 1)⟩,⟨Z886,(R Z5066 u106 106),Z886,Z886⟩,⟨Z1886,(R Z5865 u112 112),Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R (R Z6818 u68 68) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3810,(R (R Z7693 u94 94) u98 98),(R Z296 u102 102)⟩,⟨(R u24 Z1089 24),(R (R Z5262 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2143,(R Z6103 u82 82),Z2143,Z2143⟩,⟨Z3018,(R Z6943 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z497,(R (R Z4532 u32 32) u96 96),Z497,Z497⟩,⟨Z1301,(R Z5398 u106 106),Z1301,Z1301⟩,⟨Z2364,(R Z6416 u99 99),Z2364,Z2364⟩,⟨Z3208,(R Z7097 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z686,(R Z4890 u112 112),Z686,Z686⟩,⟨(R Z1441 u96 96),(R (R (R (R Z5721 u32 32) u96 96) u102 102) u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u49 Z2598 49),Z6623,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R Z7218 u82 82) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R Z7586 u94 94),(R u65 Z128 65)⟩,⟨(R u87 Z961 87),(R (R Z5116 u32 32) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1931,(R Z5980 u68 68),Z1931,Z1931⟩,⟨(R u104 Z2899 104),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z353,Z3860,(R Z7728 u94 94),Z353⟩,⟨(R u87 Z1167 87),(R Z5297 u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 Z2218 108),(R Z6159 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),(R Z6984 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4606 u102 102) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5535 u32 32) u96 96) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6483 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7119 u94 94) u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z712,Z4938,Z712,Z712⟩,⟨Z1492,(R (R Z5740 u32 32) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2706 49),(R Z6704 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R (R Z7242 u82 82) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3719,(R (R Z7633 u94 94) u98 98),(R u1 Z212 1)⟩,⟨(R u24 Z983 24),(R Z5168 u112 112),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1999 u40 40),(R Z6023 u68 68),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6873 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3886,(R Z7758 u98 98),(R u1 Z421 1)⟩,⟨(R (R u24 (R Z1207 u23 23) 24) u32 32),Z5335,(R (R u24 (R Z1207 u23 23) 24) u32 32),(R (R u24 (R Z1207 u23 23) 24) u32 32)⟩,⟨Z2319,(R Z6211 u82 82),Z2319,Z2319⟩,⟨Z3110,(R Z7013 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4773 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1381,Z5572,Z1381,Z1381⟩,⟨(R u49 Z2524 49),(R Z6532 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R (R Z7142 u99 99) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4980 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R (R Z5796 u102 102) u106 106),Z1520,Z1520⟩,⟨Z2753,(R (R Z6738 u68 68) u98 98),Z2753,Z2753⟩,⟨Z3521,(R (R Z7264 u82 82) u99 99),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38425 ok38425)
